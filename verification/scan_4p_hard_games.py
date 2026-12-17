"""High-speed structural scanner for hard 4-player single-state quitting games.

Goal: Systematically explore the hardest 4-player quitting games where:
  (1) No pure equilibrium exists (including no-quit and any subset J != empty);
  (2) No 1-player stationary deterrence equilibrium exists;
  (3) No stationary tiny-rate equilibrium exists (LCP(0, -M) has no nonzero solution, i.e., Q-matrix core);
and measure their periodic certification gaps E_1^per, E_2^per, E_3^per, E_4^per (and non-periodic
finite-support gaps via our Dense Compression framework!).

Strictly writes only inside verification/
"""
import itertools
import json
import math
import pathlib
import random
import time


# ---------- Fast exact evaluators (float, verified later in exact Fraction) ----------

def has_pure_eq(payoffs):
    """Check if any pure absorption subset J (including J=empty) is a 0-Nash equilibrium."""
    # J = empty: all r_i({i}) <= r_i(empty)
    if all(payoffs[1 << i][i] <= payoffs[0][i] for i in range(4)):
        return True, 0
    for mask in range(1, 16):
        ok = True
        for i in range(4):
            alt = mask ^ (1 << i)
            if payoffs[alt][i] > payoffs[mask][i] + 1e-12:
                ok = False
                break
        if ok:
            return True, mask
    return False, -1


def has_single_quitter_deterrence_eq(payoffs):
    """Check if some single player k quitting with p_k in (0, 1] is a stationary 0-equilibrium."""
    for k in range(4):
        rk = payoffs[1 << k]
        if rk[k] < payoffs[0][k] - 1e-12:
            continue
        # Need p in (0, 1] such that for all i != k:
        # (1 - p)*r_i({i}) + p*r_i({i,k}) <= r_i({k})
        lo, hi = 0.0, 1.0
        feasible = True
        for i in range(4):
            if i == k:
                continue
            a = payoffs[1 << i][i]
            b = payoffs[(1 << i) | (1 << k)][i]
            t = rk[i]
            # (1 - p) a + p b <= t  <=>  p (b - a) <= t - a
            diff = b - a
            rhs = t - a
            if abs(diff) < 1e-12:
                if rhs < -1e-12:
                    feasible = False
                    break
            elif diff > 0:
                hi = min(hi, rhs / diff)
            else:
                lo = max(lo, rhs / diff)
        if feasible and lo <= hi + 1e-12 and hi > 1e-12:
            # Check strict > 0 feasibility (p=0 is excluded unless lo==0 and hi>0)
            p_cand = hi if hi > 0 else 0.0
            if p_cand > 1e-12:
                return True, (k, p_cand)
    return False, None


def period_K_gap_fast(payoffs, P, all_phases=True):
    """Fast exact evaluation of max unilateral deviation gain for period-K profile P (4 x K)."""
    K = len(P[0])
    # Stage probabilities for each phase k
    c = [0.0] * K
    stage_pay = [[0.0, 0.0, 0.0, 0.0] for _ in range(K)]
    # Also precompute opponent probabilities per (i, k)
    c_opp = [[0.0] * K for _ in range(4)]
    r_opp_C = [[0.0] * K for _ in range(4)]
    r_opp_Q = [[0.0] * K for _ in range(4)]

    for k in range(K):
        p0, p1, p2, p3 = P[0][k], P[1][k], P[2][k], P[3][k]
        q0, q1, q2, q3 = 1.0 - p0, 1.0 - p1, 1.0 - p2, 1.0 - p3
        c[k] = q0 * q1 * q2 * q3
        # Enumerate 16 masks directly (unrolled via bit ops)
        probs_pair01 = (q0 * q1, p0 * q1, q0 * p1, p0 * p1)
        probs_pair23 = (q2 * q3, p2 * q3, q2 * p3, p2 * p3)
        sp0 = sp1 = sp2 = sp3 = 0.0
        for m23 in range(4):
            pr23 = probs_pair23[m23]
            base = m23 << 2
            for m01 in range(4):
                mask = base | m01
                if mask == 0:
                    continue
                pr = pr23 * probs_pair01[m01]
                r = payoffs[mask]
                sp0 += pr * r[0]
                sp1 += pr * r[1]
                sp2 += pr * r[2]
                sp3 += pr * r[3]
        stage_pay[k][0] = sp0
        stage_pay[k][1] = sp1
        stage_pay[k][2] = sp2
        stage_pay[k][3] = sp3

        # Opponent-only probabilities (8 masks per player)
        ps = (p0, p1, p2, p3)
        qs = (q0, q1, q2, q3)
        for i in range(4):
            others = [j for j in range(4) if j != i]
            j0, j1, j2 = others[0], others[1], others[2]
            pj0, qj0 = ps[j0], qs[j0]
            pj1, qj1 = ps[j1], qs[j1]
            pj2, qj2 = ps[j2], qs[j2]
            b0, b1, b2, bi = 1 << j0, 1 << j1, 1 << j2, 1 << i
            c_opp[i][k] = qj0 * qj1 * qj2
            rc = 0.0
            rq = 0.0
            for a0, w0 in ((0, qj0), (b0, pj0)):
                for a1, w1 in ((0, qj1), (b1, pj1)):
                    w01 = w0 * w1
                    m01 = a0 | a1
                    for a2, w2 in ((0, qj2), (b2, pj2)):
                        w = w01 * w2
                        om = m01 | a2
                        rq += w * payoffs[om | bi][i]
                        if om != 0:
                            rc += w * payoffs[om][i]
            r_opp_C[i][k] = rc
            r_opp_Q[i][k] = rq

    c_tot = 1.0
    for ck in c:
        c_tot *= ck

    # Compliance value at each phase
    V = [[0.0, 0.0, 0.0, 0.0] for _ in range(K)]
    if 1.0 - c_tot < 1e-14:
        r0 = payoffs[0]
        for k in range(K):
            V[k] = [r0[0], r0[1], r0[2], r0[3]]
    else:
        inv = 1.0 / (1.0 - c_tot)
        for k in range(K):
            n0 = n1 = n2 = n3 = 0.0
            surv = 1.0
            for step in range(K):
                ph = (k + step) % K
                sp = stage_pay[ph]
                n0 += surv * sp[0]
                n1 += surv * sp[1]
                n2 += surv * sp[2]
                n3 += surv * sp[3]
                surv *= c[ph]
            V[k][0] = n0 * inv
            V[k][1] = n1 * inv
            V[k][2] = n2 * inv
            V[k][3] = n3 * inv

    max_gap = 0.0
    phases_to_check = range(K) if all_phases else (0,)
    for i in range(4):
        co = c_opp[i]
        rc = r_opp_C[i]
        rq = r_opp_Q[i]
        # All-continue value across K phases
        co_tot = 1.0
        for ck in co:
            co_tot *= ck
        if 1.0 - co_tot < 1e-14:
            val_inf = [payoffs[0][i]] * K
        else:
            inv_o = 1.0 / (1.0 - co_tot)
            val_inf = []
            for k in range(K):
                num = 0.0
                surv = 1.0
                for step in range(K):
                    ph = (k + step) % K
                    num += surv * rc[ph]
                    surv *= co[ph]
                val_inf.append(num * inv_o)

        # Best stopping value via exact backward DP over the cycle:
        # Since optimal stopping either never stops (val_inf) or stops at some phase ph* on the cycle,
        # compute v(k) = max(rq[k], rc[k] + co[k] * v((k+1)%K)) initialized at max(rq[k], val_inf[k])!
        # Wait: exact Bellman fixed point for optimal stopping on a K-cycle is achieved in <= K iterations
        # starting from v[k] = max(rq[k], val_inf[k])!
        v = [rq[k] if rq[k] > val_inf[k] else val_inf[k] for k in range(K)]
        for _ in range(K):
            changed = False
            for k in range(K):
                cand = rc[k] + co[k] * v[(k + 1) % K]
                if cand > v[k]:
                    v[k] = cand
                    changed = True
            if not changed:
                break

        for k in phases_to_check:
            g = v[k] - V[k][i]
            if g > max_gap:
                max_gap = g
    return max_gap


def optimize_period_K(payoffs, K, n_restarts=35, seed=0, all_phases=True):
    rng = random.Random(seed)
    best_g = 1e9
    best_P = None
    for r in range(n_restarts):
        mode = r % 5
        if mode == 0:
            sc = 10.0 ** (-rng.uniform(0.3, 3.5))
            P = [[rng.random() * sc for _ in range(K)] for _ in range(4)]
        elif mode == 1:
            P = [[(rng.random() if rng.random() < 0.4 else 0.0) for _ in range(K)] for _ in range(4)]
        elif mode == 2 and K == 2:
            a, b = rng.uniform(0.05, 0.8), rng.uniform(0.05, 0.8)
            P = [[a, 0.0], [0.0, a], [b, 0.0], [0.0, b]] if r % 10 == 2 else [[a, 0.0], [0.0, b], [0.0, a], [b, 0.0]]
        elif mode == 3 and K >= 3:
            # Sparse phase-separated start
            P = [[0.0] * K for _ in range(4)]
            for i in range(4):
                P[i][i % K] = rng.uniform(0.05, 0.8)
        else:
            P = [[rng.random() for _ in range(K)] for _ in range(4)]

        cur = period_K_gap_fast(payoffs, P, all_phases=all_phases)
        step = 0.25
        for _ in range(85):
            improved = False
            for i in range(4):
                for k in range(K):
                    old = P[i][k]
                    for d in (step, -step, -old):
                        nv = min(1.0, max(0.0, old + d))
                        if nv == old:
                            continue
                        P[i][k] = nv
                        val = period_K_gap_fast(payoffs, P, all_phases=all_phases)
                        if val < cur - 1e-11:
                            cur = val
                            old = nv
                            improved = True
                        else:
                            P[i][k] = old
            if not improved:
                step *= 0.45
                if step < 1e-5:
                    break
        if cur < best_g:
            best_g = cur
            best_P = [row[:] for row in P]
            if best_g < 1e-5:
                break
    return best_g, best_P


def make_candidate_game(core_type, rng, pair_mode="unpunished"):
    """Generate a 4-player quitting game with a known hard single-quitter Q-matrix core
    and structured/random multi-player collision payoffs."""
    payoffs = [(0.0, 0.0, 0.0, 0.0)] * 16
    if core_type == "SV_2x2":
        # Two disjoint wars of attrition: 1<->2 and 3<->4
        payoffs[1] = (1.0, 4.0, 0.0, 0.0)
        payoffs[2] = (4.0, 1.0, 0.0, 0.0)
        payoffs[4] = (0.0, 0.0, 1.0, 4.0)
        payoffs[8] = (0.0, 0.0, 4.0, 1.0)
    elif core_type == "SV_2x2_a2":
        # Tighter war of attrition: sum of payoffs = 3 < 4!
        payoffs[1] = (1.0, 2.0, 0.0, 0.0)
        payoffs[2] = (2.0, 1.0, 0.0, 0.0)
        payoffs[4] = (0.0, 0.0, 1.0, 2.0)
        payoffs[8] = (0.0, 0.0, 2.0, 1.0)
    elif core_type == "4cycle_a2":
        # 4-player FTV cycle with a=2 (sum = 3 < 4, impossible without collisions!)
        payoffs[1] = (1.0, 2.0, 0.0, 0.0)
        payoffs[2] = (0.0, 1.0, 2.0, 0.0)
        payoffs[4] = (0.0, 0.0, 1.0, 2.0)
        payoffs[8] = (2.0, 0.0, 0.0, 1.0)
    elif core_type == "4cycle_a3":
        # 4-player FTV cycle with a=3 (critical boundary! period-4 tiny-rate -> a/3 = 1!)
        payoffs[1] = (1.0, 3.0, 0.0, 0.0)
        payoffs[2] = (0.0, 1.0, 3.0, 0.0)
        payoffs[4] = (0.0, 0.0, 1.0, 3.0)
        payoffs[8] = (3.0, 0.0, 0.0, 1.0)

    # Fill multi-player masks (|J| >= 2)
    for mask in range(1, 16):
        bits = [i for i in range(4) if mask & (1 << i)]
        if len(bits) == 1:
            continue
        if len(bits) == 4:
            payoffs[mask] = (-1.0, -1.0, -1.0, -1.0)
            continue
        if pair_mode == "unpunished":
            # Quitters get 1 (cannot be deterred by collision!), non-quitters get 0 or 1
            vec = [0.0, 0.0, 0.0, 0.0]
            for i in range(4):
                if i in bits:
                    vec[i] = rng.choice([1.0, 1.0, 0.5, 0.0]) if len(bits) == 2 else rng.choice([0.0, 1.0])
                else:
                    vec[i] = rng.choice([0.0, 1.0]) if len(bits) == 2 else 0.0
            payoffs[mask] = tuple(vec)
        elif pair_mode == "anti_sv":
            # Deliberately lower non-quitter payoffs on cross-pairs {1,3},{2,4},{1,4},{2,3}
            # while keeping quitters >= 1 so 1-player deterrence is impossible!
            vec = [0.0, 0.0, 0.0, 0.0]
            for i in range(4):
                if i in bits:
                    vec[i] = 1.0 if len(bits) == 2 else rng.choice([0.0, 1.0])
                else:
                    vec[i] = 0.0
            payoffs[mask] = tuple(vec)
    return payoffs


if __name__ == "__main__":
    t0 = time.time()
    rng = random.Random(20261209)
    hard_hits = []

    print("=== Scanning structured 4-player Q-matrix cores with unpunished collisions ===")
    for core in ("SV_2x2", "SV_2x2_a2", "4cycle_a2", "4cycle_a3"):
        tested = 0
        passed_filter = 0
        hard_k1 = 0
        hard_k2 = 0
        hard_k3 = 0
        hard_k4 = 0
        best_hard = None
        for trial in range(120):
            mode = "anti_sv" if trial == 0 else "unpunished"
            payoffs = make_candidate_game(core, rng, pair_mode=mode)
            tested += 1
            if has_pure_eq(payoffs)[0]:
                continue
            if has_single_quitter_deterrence_eq(payoffs)[0]:
                continue
            passed_filter += 1
            g1, _ = optimize_period_K(payoffs, 1, n_restarts=25, seed=trial * 10 + 1)
            if g1 < 0.01:
                continue
            hard_k1 += 1
            g2, _ = optimize_period_K(payoffs, 2, n_restarts=30, seed=trial * 10 + 2)
            if g2 < 0.01:
                continue
            hard_k2 += 1
            g3, _ = optimize_period_K(payoffs, 3, n_restarts=30, seed=trial * 10 + 3)
            if g3 < 0.01:
                continue
            hard_k3 += 1
            g4, P4 = optimize_period_K(payoffs, 4, n_restarts=35, seed=trial * 10 + 4)
            if g4 >= 0.01:
                hard_k4 += 1
            score = min(g1, g2, g3, g4)
            if best_hard is None or score > best_hard["min_g"]:
                best_hard = {
                    "core": core, "trial": trial, "mode": mode,
                    "g1": g1, "g2": g2, "g3": g3, "g4": g4, "min_g": score,
                    "payoffs": payoffs,
                }
        print(f"Core {core:10s}: filtered={passed_filter:3d}/{tested}, "
              f"E1>0.01:{hard_k1:2d}, E2>0.01:{hard_k2:2d}, E3>0.01:{hard_k3:2d}, E4>0.01:{hard_k4:2d}")
        if best_hard:
            print(f"   Hardest hit (trial {best_hard['trial']} {best_hard['mode']}): "
                  f"g1={best_hard['g1']:.4f}, g2={best_hard['g2']:.4f}, "
                  f"g3={best_hard['g3']:.4f}, g4={best_hard['g4']:.4f}")
            hard_hits.append(best_hard)

    out_path = pathlib.Path(r".\hard_4p_scan_results.json")
    out_path.write_text(json.dumps(hard_hits, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved {len(hard_hits)} hardest 4-player candidates to {out_path} in {time.time()-t0:.1f}s.")
