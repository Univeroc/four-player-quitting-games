"""Experiments 1 & 2 from Round-2 ChatGPT Sparring + Anatomy of Monster_2 K=16 (2.46e-4)!

Computes on Monster_1 & Monster_2 (Core4_SharedTwo3Cyc):
1. Exact W_+(R(J)) and W_-(R(J)) table for ALL 15 nonempty exit subsets J.
2. Anatomy & resource replenishment J = W(u) - c*W(w) along our brand-new Monster_2 K=16 (gap=2.46e-4)!
3. Experiment 1: Maximum legal 1-shot Nash jump resource replenishment J(u, w) across B!
4. Experiment 2A: Maximum exact backward Nash chain opponent absorption hazard H(W) = min_i(-log S_{-i}(W))
   and exact global gap G(sigma_W) (WITHOUT requiring periodic closure!).
5. Experiment 2B: Direct survival-weighted exact initial-gap G(sigma_W) optimization for non-periodic
   finite chains H = 8, 16, 32, 64 on Monster_1 and Monster_2!
"""
import json
import math
import pathlib
import random
import sys
import time

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "track_a"))
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "track_b"))

import fast_solvers as fs
import hybrid_aps_4d as hyb
from crack_exterior_and_m3 import compliance_orbit_K


def W_plus(v):
    # Centered x = v - 1; note 0-indexed players: x0=P1, x1=P2, x2=P3, x3=P4
    x1, x2, x3 = v[1] - 1.0, v[2] - 1.0, v[3] - 1.0
    return 1.0 + 4.0 * x1 + 9.0 * x3 - 8.0 * x2


def W_minus(v):
    x1, x2, x3 = v[1] - 1.0, v[2] - 1.0, v[3] - 1.0
    return 1.0 + 4.0 * x1 + 9.0 * x2 - 8.0 * x3


def W_val(v):
    return max(W_plus(v), W_minus(v))


def eval_finite_chain_exact_gap(R_packed, Q_seq):
    """Exact limiting-average initial gap G(sigma_W) for finite chain Q_seq (length H, Q_seq[t] = (q0,q1,q2,q3)),
    followed by all-continue forever!
    Returns (max_gap, gains_4, min_opp_hazard_H, S_opp_4, u_init_4).
    """
    R0, R1, R2, R3 = R_packed
    H = len(Q_seq)
    # Forward survival & compliance payoff + backward exact best-response stopping
    c_list = [0.0] * H
    sp = [[0.0] * 4 for _ in range(H)]
    co = [[0.0] * H for _ in range(4)]
    rc = [[0.0] * H for _ in range(4)]
    rq = [[0.0] * H for _ in range(4)]

    for t in range(H):
        p0, p1, p2, p3 = Q_seq[t]
        ev = fs.eval_single_phase(R_packed, p0, p1, p2, p3)
        c_list[t] = ev[0]
        sp[t][0], sp[t][1], sp[t][2], sp[t][3] = ev[1], ev[2], ev[3], ev[4]
        co[0][t], co[1][t], co[2][t], co[3][t] = ev[5], ev[6], ev[7], ev[8]
        rc[0][t], rc[1][t], rc[2][t], rc[3][t] = ev[9], ev[10], ev[11], ev[12]
        rq[0][t], rq[1][t], rq[2][t], rq[3][t] = ev[13], ev[14], ev[15], ev[16]

    # Backward compliance starting from r(empty) = (R0[0], R1[0], R2[0], R3[0])
    u = [R0[0], R1[0], R2[0], R3[0]]
    # Backward best deviation starting from max(r_i(empty), r_i({i}))
    b = [max(R0[0], R0[1]), max(R1[0], R1[2]), max(R2[0], R2[4]), max(R3[0], R3[8])]
    for t in range(H - 1, -1, -1):
        ct = c_list[t]
        spt = sp[t]
        for i in range(4):
            u[i] = spt[i] + ct * u[i]
            cont = rc[i][t] + co[i][t] * b[i]
            b[i] = rq[i][t] if rq[i][t] > cont else cont

    S_opp = [1.0, 1.0, 1.0, 1.0]
    for t in range(H):
        for i in range(4):
            S_opp[i] *= co[i][t]
    hazards = [-math.log(max(1e-300, s)) for s in S_opp]
    gains = [b[i] - u[i] for i in range(4)]
    return max(gains), gains, min(hazards), S_opp, u


def experiment_1_and_2a(name, pay, R_packed):
    print("\n" + "=" * 76, flush=True)
    print(f"RESOURCE TABLE & EXPERIMENTS 1 & 2A: {name}", flush=True)
    print("=" * 76, flush=True)

    # 1. Exact W_+, W_- table for all 15 nonempty subsets
    print("  Subset J       | Payoff r(J)                 |  W_+(R(J)) |  W_-(R(J)) | max W", flush=True)
    print("  ---------------+-----------------------------+------------+------------+------", flush=True)
    for mask in range(1, 16):
        s = "{" + ",".join(str(i + 1) for i in range(4) if mask & (1 << i)) + "}"
        v = pay[mask]
        wp, wm = W_plus(v), W_minus(v)
        print(f"  {s:14s} | {[round(x,2) for x in v]!s:27s} | {wp:+10.3f} | {wm:+10.3f} | {max(wp,wm):+6.2f}", flush=True)

    # 2. Experiment 1 + 2A: Sample 120 exact backward Nash chains (length up to 80, NO periodic closing!)
    #    Track: (a) max resource replenishment J = W(u) - c*W(w) and ratio W(u)/(c*W(w)) on legal 1-shot NEs,
    #           (b) max opponent absorption hazard H(W) and min exact G(sigma_W) achieved by exact backward chains!
    rng = random.Random(2026)
    r_self = [pay[1 << i][i] for i in range(4)]
    lo_b = [min(pay[m][i] for m in range(16)) for i in range(4)]
    hi_b = [max(pay[m][i] for m in range(16)) for i in range(4)]

    max_J_gain = -1e9
    max_J_info = None
    best_chain_H = (-1.0, 1e9, 0, None)  # (H_val, exact_G, len, end_reason)
    best_chain_G = (1e9, 0.0, 0, None)   # (exact_G, H_val, len, end_reason)
    chain_hazards = []

    for ci in range(100):
        oct_mask = (ci % 15) + 1
        w = [
            rng.uniform(max(lo_b[i], r_self[i] - 1.5), r_self[i] - 0.03)
            if (oct_mask & (1 << i))
            else rng.uniform(r_self[i] - 0.1, min(hi_b[i], r_self[i] + 1.8))
            for i in range(4)
        ]
        # Store backward steps; forward sequence is reversed!
        bwd_q = []
        mode = ci % 4
        end_reason = "max_len"
        for step in range(80):
            nes = hyb.find_nonzero_1shot_NE(pay, w)
            valid = []
            for it in nes:
                q = it["q"]
                v = list(it["v"])
                c_val = (1.0 - q[0]) * (1.0 - q[1]) * (1.0 - q[2]) * (1.0 - q[3])
                if c_val > 1e-6 and 1.0 - c_val > 1e-5:
                    J_gain = W_val(v) - c_val * W_val(w)
                    if J_gain > max_J_gain:
                        max_J_gain = J_gain
                        max_J_info = (it.get("kind", "?"), round(c_val, 4), [round(x, 3) for x in w], [round(x, 3) for x in v], round(W_val(w), 3), round(W_val(v), 3))
                    in_q = all(v[i] >= r_self[i] - 1e-6 for i in range(4))
                    valid.append((q, v, c_val, J_gain, in_q))
            if not valid:
                end_reason = "int_Q+" if all(w[i] >= r_self[i] - 1e-9 for i in range(4)) else "no_valid_NE"
                break
            ext_v = [t for t in valid if not t[4]]
            pool = ext_v if ext_v else valid
            if mode == 0:
                chosen = max(pool, key=lambda t: t[3])  # maximize resource gain J!
            elif mode == 1:
                chosen = min(pool, key=lambda t: t[2])  # maximize absorption 1-c!
            elif mode == 2:
                chosen = max(pool, key=lambda t: sum(1 for x in t[0] if x > 1e-5))
            else:
                chosen = rng.choice(pool)
            bwd_q.append(chosen[0])
            w = chosen[1]

        if bwd_q:
            Q_fwd = list(reversed(bwd_q))
            g_ex, _, H_val, S_opp, _ = eval_finite_chain_exact_gap(R_packed, Q_fwd)
            chain_hazards.append((H_val, g_ex, len(Q_fwd), end_reason))
            if H_val > best_chain_H[0]:
                best_chain_H = (H_val, g_ex, len(Q_fwd), end_reason)
            if g_ex < best_chain_G[0]:
                best_chain_G = (g_ex, H_val, len(Q_fwd), end_reason)

    print(f"\n  [Exp 1] Max 1-shot NE resource replenishment J = W(u) - c*W(w): {max_J_gain:+.4f}", flush=True)
    print(f"          at {max_J_info}", flush=True)
    haz_sorted = sorted(chain_hazards, key=lambda t: -t[0])
    print(f"  [Exp 2A] 100 exact backward Nash chains (NO periodic closing!):", flush=True)
    print(f"          Best hazard H(W): H={best_chain_H[0]:.4f} (S_opp<=e^-H={math.exp(-best_chain_H[0]):.4e}), "
          f"EXACT G(sigma_W)={best_chain_H[1]:.6e}, len={best_chain_H[2]}, stop={best_chain_H[3]}", flush=True)
    print(f"          Best exact G:     EXACT G(sigma_W)={best_chain_G[0]:.6e}, H={best_chain_G[1]:.4f}, "
          f"len={best_chain_G[2]}, stop={best_chain_G[3]}", flush=True)
    print(f"          Top 5 hazards: {[(round(t[0],3), f'{t[1]:.2e}', t[2], t[3]) for t in haz_sorted[:5]]}", flush=True)
    return best_chain_H, best_chain_G


def experiment_2b_direct_initial_gap(name, pay, R_packed, P_seed_K=None):
    """Experiment 2B: Directly optimize the EXACT survival-weighted initial gap G(sigma_W)
    for non-periodic finite chains H = 8, 16, 32, 64 (ChatGPT §5.2)!
    Uses fast coordinate descent + multi-scale restarts directly on eval_finite_chain_exact_gap!
    """
    print(f"\n  [Exp 2B] Direct non-periodic finite-chain initial-gap G(sigma_W) optimization on {name}:", flush=True)
    rng = random.Random(31415)
    for H in (8, 16, 32, 64):
        best_g = 1e9
        best_H_val = 0.0
        n_starts = 12 if H <= 16 else (8 if H == 32 else 4)
        for st in range(n_starts):
            if st == 0 and P_seed_K is not None:
                K0 = len(P_seed_K[0])
                Q = [[P_seed_K[i][t % K0] for i in range(4)] for t in range(H)]
            elif st == 1 and P_seed_K is not None:
                # Subdivide P_seed_K evenly to length H
                K0 = len(P_seed_K[0])
                reps = max(1, H // K0)
                Q = []
                for t in range(H):
                    k = (t // reps) % K0
                    Q.append([1.0 - (1.0 - P_seed_K[i][k]) ** (1.0 / reps) if P_seed_K[i][k] < 1.0 else 1.0 for i in range(4)])
            else:
                sc = 0.4 if st % 2 == 0 else 0.15
                Q = [[(rng.random() * sc if rng.random() < 0.45 else 0.0) for _ in range(4)] for _ in range(H)]

            cur_g, _, cur_H, _, _ = eval_finite_chain_exact_gap(R_packed, Q)
            step = 0.15
            max_passes = 30 if H <= 16 else (18 if H == 32 else 10)
            for _ in range(max_passes):
                improved = False
                for t in range(H):
                    for i in range(4):
                        old = Q[t][i]
                        for d in (step, -step, -old):
                            nv = min(1.0, max(0.0, old + d))
                            if nv == old:
                                continue
                            Q[t][i] = nv
                            gv, _, hv, _, _ = eval_finite_chain_exact_gap(R_packed, Q)
                            if gv < cur_g - 1e-10:
                                cur_g, cur_H, old = gv, hv, nv
                                improved = True
                            else:
                                Q[t][i] = old
                if not improved:
                    step *= 0.45
                    if step < 1e-5:
                        break
            if cur_g < best_g:
                best_g, best_H_val = cur_g, cur_H
        print(f"    H={H:2d}: EXACT initial gap G(sigma_W) = {best_g:.6e}  (min opp hazard H = {best_H_val:.3f})", flush=True)


if __name__ == "__main__":
    data = json.loads(
        (pathlib.Path(__file__).resolve().parent / "track_b/adversarial_monsters.json").read_text(encoding="utf-8")
    )
    drift_res = json.loads(
        (pathlib.Path(__file__).resolve().parent / "m1_m2_drift_split_results.json").read_text(encoding="utf-8")
    )

    # First print anatomy + resource flow of Monster_2's brand-new K=16 (2.46e-4) solution!
    m2 = data[1]
    pay2 = [tuple(r) for r in m2["payoffs"]]
    P2_16 = drift_res["Monster_2_Core4_SharedTwo3Cyc"]["P"]
    V2_16 = compliance_orbit_K(pay2, P2_16)
    print("=" * 76, flush=True)
    print(f"ANATOMY OF MONSTER_2 BRAND-NEW K=16 SOLUTION (gap = {drift_res['Monster_2_Core4_SharedTwo3Cyc']['final_gap']:.6e})", flush=True)
    print("=" * 76, flush=True)
    for k in range(16):
        pk = [round(P2_16[i][k], 4) for i in range(4)]
        c_k = (1 - P2_16[0][k]) * (1 - P2_16[1][k]) * (1 - P2_16[2][k]) * (1 - P2_16[3][k])
        vk = V2_16[k]
        vn = V2_16[(k + 1) % 16]
        J_k = W_val(vk) - c_k * W_val(vn)
        in_q = "IN_Q+" if all(vk[i] >= 1.0 - 1e-5 for i in range(4)) else "EXT  "
        act = [i for i in range(4) if P2_16[i][k] > 1e-3]
        print(f"  ph {k:2d} [{in_q}] act={str(act):10s} P={str(pk):30s} W(v)={W_val(vk):+6.2f} J={J_k:+6.2f}", flush=True)

    # Now run Experiments 1, 2A, 2B on Monster_1 and Monster_2!
    for m_idx in (0, 1):
        m = data[m_idx]
        name = m["name"]
        pay = [tuple(r) for r in m["payoffs"]]
        R_packed = fs.pack_payoffs(pay)
        experiment_1_and_2a(name, pay, R_packed)
        P_seed = drift_res[name]["P"]
        experiment_2b_direct_initial_gap(name, pay, R_packed, P_seed_K=P_seed)
