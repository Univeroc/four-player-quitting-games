"""Campaign 1A: Exact Stage-by-Stage Normalized Nash Cost & b-Cycle Anatomy of Monster_1 H=64,
PLUS Push Monster_1 to H=88 and H=112 (< 1e-6 -> < 1e-7!) with SciPy SLSQP + Exact Fraction Certification,
PLUS Test Exact Periodic b-Cycle Closure (K = 18..32) seeded from the middle cycle!
"""
from fractions import Fraction
import json
import math
import pathlib
import sys
import time

import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "track_b"))

from slsqp_macro_monster1 import (
    load_monster,
    eval_stage_vec,
    compute_all_date_constraints_and_jac,
    solve_discrete_minimax_slsqp,
    exact_fraction_verify_discrete,
)


def inspect_normalized_nash_cost(R, Q, label="Monster_1 H=64"):
    """Verify exact telescoping identity:
       b[t, i] - u[t, i] = c[t] * (b[t+1, i] - u[t+1, i]) + delta_i(q_t, b[t+1])
    and print stage-by-stage delta_i, normalized cost eta_t = max_i delta_i / (1 - c_t),
    and cycle-level metrics!
    """
    H = Q.shape[0]
    c, sp, co, rc, rq, *_ = eval_stage_vec(R, Q)

    u = np.zeros((H + 1, 4))
    b = np.zeros((H + 1, 4))
    u[H] = R[0]
    b[H] = np.array([max(R[0, i], R[1 << i, i]) for i in range(4)])
    for t in range(H - 1, -1, -1):
        u[t] = sp[t] + c[t] * u[t + 1]
        b[t] = np.maximum(rq[t], rc[t] + co[t] * b[t + 1])

    # Compute exact delta_i(q_t, b_{t+1})
    Db = rq - (rc + co * b[1:])  # (H, 4)
    delta = np.where(Db >= 0.0, (1.0 - Q) * Db, Q * (-Db))  # (H, 4)

    # Verify exact telescoping identity!
    lhs = b[:H] - u[:H]
    rhs = c[:, None] * (b[1:] - u[1:]) + delta
    max_id_err = float(np.max(np.abs(lhs - rhs)))

    S_c = np.ones(H + 1)
    for t in range(H):
        S_c[t + 1] = S_c[t] * c[t]

    print(f"\n=== NORMALIZED NASH COST & EXACT TELESCOPING AUDIT: {label} ===")
    print(f"  Exact identity max |(b_t - u_t) - (c_t (b_{{t+1}} - u_{{t+1}}) + delta_t)| = {max_id_err:.3e}")
    print(f"  Total initial gap G = max(b[0]-u[0]) = {float(np.max(b[0]-u[0])):.9e}")
    print(f"  Tail survival S_c[H] = {S_c[H]:.4e}, tail contrib S_c[H]*max(b[H]-u[H]) = {S_c[H]*float(np.max(b[H]-u[H])):.4e}")
    print(f"  Sum_{'{t<H}'} S_c[t]*delta_t (per player) = {[f'{x:.4e}' for x in np.sum(S_c[:H, None]*delta, axis=0)]}")
    print("  t |  1-c_t   | max_delta | eta_t=d/(1-c) | S_c[t]*d  | max(b-u)  | active support")
    stage_rows = []
    for t in range(H):
        md = float(np.max(delta[t]))
        onemc = float(1.0 - c[t])
        eta = md / onemc if onemc > 1e-12 else 0.0
        w_contrib = float(S_c[t] * md)
        gap_t = float(np.max(b[t] - u[t]))
        act = [i + 1 for i in range(4) if Q[t, i] > 1e-4]
        stage_rows.append({
            "t": t, "1-c": onemc, "max_delta": md, "eta": eta,
            "Sc_delta": w_contrib, "gap_t": gap_t, "act": act,
            "b_t": [round(float(x), 6) for x in b[t]],
        })
        print(
            f" {t:2d} | {onemc:8.5f} | {md:9.3e} | {eta:13.3e} | {w_contrib:9.3e} | {gap_t:9.3e} | {act}"
        )

    # Identify cycle blocks and compute block-level normalized cost:
    # (sum_{t in blk} S_c_rel[t] * delta[t]) / (1 - prod_{t in blk} c[t])
    def block_metrics(t0, t1, name_blk):
        c_prod = float(np.prod(c[t0:t1]))
        sc_rel = 1.0
        tot_d = np.zeros(4)
        for t in range(t0, t1):
            tot_d += sc_rel * delta[t]
            sc_rel *= c[t]
        norm_blk = float(np.max(tot_d) / max(1e-15, 1.0 - c_prod))
        b_dist = float(np.linalg.norm(b[t0] - b[t1]))
        print(
            f"  Block [{name_blk:14s} t={t0:2d}..{t1-1:2d}]: c_blk={c_prod:.5f} (1/c={1.0/max(1e-15,c_prod):6.2f}x), "
            f"max_tot_delta={float(np.max(tot_d)):.3e}, NORM_COST={norm_blk:.3e}, ||b[t0]-b[t1]||={b_dist:.4f}"
        )
        return {"t0": t0, "t1": t1, "c_blk": c_prod, "max_tot_delta": float(np.max(tot_d)), "norm_cost": norm_blk, "b_dist": b_dist}

    return b, u, delta, S_c, stage_rows, block_metrics


def solve_periodic_minimax_slsqp(R, Q_init, maxiter=300, ftol=1e-13):
    """Direct periodic all-phase minimax SLSQP on Q in [0,1]^{K x 4}!
    Minimizes e s.t. for every phase k and player i:
      1. U_i(k) = (sum_{s=0}^{K-1} S_c(k, s) sp_{k+s, i}) / (1 - c_tot)
      2. U_i^{(d)}(k) - U_i(k) <= e  for d = 0..K-1 (quit at phase (k+d)%K) AND d = inf (never quit)!
    Wait: simpler & EXACT for periodic: we can enforce Bellman inequalities on auxiliary variables V_b[k, i]:
      V_b[k, i] >= rq[k, i]
      V_b[k, i] >= rc[k, i] + co[k, i] * V_b[(k+1)%K, i]
      V_b[k, i] - U_comp[k, i] <= e
    WHOA! Look how clean that is! Only 4K + 4K + 1 variables and 8K + 4K = 12K constraints with EXACT analytic Jacobian!
    Let's verify: if V_b[k, i] >= max(rq[k, i], rc[k, i] + co[k, i]*V_b[(k+1)%K, i]) and co_tot < 1,
    then by contraction mapping V_b[k, i] >= b^*[k, i] (the exact best-response stopping value)!
    And minimizing e pushes V_b[k, i] down to b^*[k, i]!!
    """
    K = Q_init.shape[0]
    n_q = 4 * K
    n_v = 4 * K

    # Compute initial V_b from exact DP
    c, sp, co, rc, rq, *_ = eval_stage_vec(R, Q_init)
    c_tot = float(np.prod(c))
    # Compliance payoffs U[k, i]
    U0 = np.zeros((K, 4))
    if 1.0 - c_tot > 1e-12:
        for k in range(K):
            surv = 1.0
            for s in range(K):
                ph = (k + s) % K
                U0[k] += surv * sp[ph]
                surv *= c[ph]
            U0[k] /= (1.0 - c_tot)
    else:
        U0[:] = R[0]

    # Exact best-response V_b
    Vb0 = np.zeros((K, 4))
    co_tot = np.prod(co, axis=0)
    for k in range(K):
        surv = np.ones(4)
        acc = np.zeros(4)
        for s in range(K):
            ph = (k + s) % K
            acc += surv * rc[ph]
            surv *= co[ph]
        val_inf = np.where(1.0 - co_tot > 1e-12, acc / np.maximum(1e-12, 1.0 - co_tot), R[0])
        Vb0[k] = np.maximum(rq[k], val_inf)
    for _ in range(3 * K):
        Vb0 = np.maximum(rq, rc + co * np.roll(Vb0, -1, axis=0))

    e0 = float(np.max(Vb0 - U0)) + 1e-3
    x0 = np.concatenate([Q_init.ravel(), Vb0.ravel(), [e0]])

    # Also keep exact U_comp as a function of Q, OR introduce U[k, i] as equality constraints:
    # U[k, i] - sp[k, i] - c[k] * U[(k+1)%K, i] = 0!
    # Wait: introducing U[k, i] makes EVERY constraint purely local (stage k and k+1 only!) and O(K) to differentiate!
    # We must ensure 1 - prod(c) >= 1e-3 (avoid trivial Q=0 where U is underdetermined).
    # Actually computing U(Q) and dU/dQ directly is super fast for K <= 40 and avoids equality constraints!
    cache = {"x": None, "val": None}

    def eval_U_and_jac(Q):
        c, sp, co, rc, rq, dc, dsp, dco, drc, drq = eval_stage_vec(R, Q)
        # Solve (I - C_shift) U = sp, where C_shift[k, (k+1)%K] = c[k]
        # Exact formula: U[k] = (sum_{s=0}^{K-1} P_{k,s} sp[k+s]) / (1 - c_tot)
        c_tot = float(np.prod(c))
        denom = max(1e-12, 1.0 - c_tot)
        U = np.zeros((K, 4))
        for k in range(K):
            surv = 1.0
            for s in range(K):
                ph = (k + s) % K
                U[k] += surv * sp[ph]
                surv *= c[ph]
            U[k] /= denom

        # Implicit differentiation of U[k, i] - c[k] U[k+1, i] = sp[k, i]:
        # Let A be K x K matrix with A[k, k] = 1, A[k, (k+1)%K] = -c[k].
        # Then A * (dU[:, i] / dQ[t, j]) = e_t * (dsp[t, i, j] + dc[t, j] * U[(t+1)%K, i])!
        # Let Ainv = inv(A) (exact closed form: Ainv[k, t] = prod_{m=k}^{t-1} c[m] / (1 - c_tot))!
        Ainv = np.zeros((K, K))
        for k in range(K):
            surv = 1.0 / denom
            for s in range(K):
                ph = (k + s) % K
                Ainv[k, ph] = surv
                surv *= c[ph]
        # rhs[t, i, j] = dsp[t, i, j] + dc[t, j] * U[(t+1)%K, i]
        U_nxt = np.roll(U, -1, axis=0)
        rhs = dsp + dc[:, None, :] * U_nxt[:, :, None]  # (K, 4, 4)
        # dU[k, i, t, j] = Ainv[k, t] * rhs[t, i, j]
        dU = np.einsum("kt,tij->kitj", Ainv, rhs)  # (K, 4, K, 4)
        return c, sp, co, rc, rq, dc, dsp, dco, drc, drq, c_tot, U, dU

    def get_all(x):
        if cache["x"] is None or not np.array_equal(x, cache["x"]):
            Q = np.clip(x[:n_q].reshape(K, 4), 0.0, 1.0)
            Vb = x[n_q:n_q + n_v].reshape(K, 4)
            e = x[-1]
            res_u = eval_U_and_jac(Q)
            c, sp, co, rc, rq, dc, dsp, dco, drc, drq, c_tot, U, dU = res_u

            # Constraints (all >= 0):
            # 1. Vb[k, i] - rq[k, i] >= 0                         (4K)
            # 2. Vb[k, i] - rc[k, i] - co[k, i]*Vb[k+1, i] >= 0   (4K)
            # 3. e - (Vb[k, i] - U[k, i]) >= 0                    (4K)
            # 4. (1 - c_tot) - 0.05 >= 0 (keep away from Q=0)     (1)
            Vb_nxt = np.roll(Vb, -1, axis=0)
            g1 = (Vb - rq).ravel()
            g2 = (Vb - rc - co * Vb_nxt).ravel()
            g3 = (e - (Vb - U)).ravel()
            g4 = np.array([(1.0 - c_tot) - 0.05])
            g_all = np.concatenate([g1, g2, g3, g4])

            n_tot = n_q + n_v + 1
            m1 = 4 * K
            J = np.zeros((3 * m1 + 1, n_tot), dtype=np.float64)

            # J for g1 = Vb[k,i] - rq[k,i]
            for k in range(K):
                for i in range(4):
                    row = 4 * k + i
                    J[row, n_q + row] = 1.0
                    J[row, 4 * k:4 * k + 4] = -drq[k, i, :]

            # J for g2 = Vb[k,i] - rc[k,i] - co[k,i]*Vb[(k+1)%K, i]
            for k in range(K):
                kn = (k + 1) % K
                for i in range(4):
                    row = m1 + 4 * k + i
                    J[row, n_q + 4 * k + i] = 1.0
                    J[row, n_q + 4 * kn + i] = -co[k, i]
                    J[row, 4 * k:4 * k + 4] = -(drc[k, i, :] + dco[k, i, :] * Vb[kn, i])

            # J for g3 = e - Vb[k,i] + U[k,i]
            dU_flat = dU.reshape(m1, n_q)
            J[2 * m1:3 * m1, :n_q] = dU_flat
            J[2 * m1:3 * m1, n_q:n_q + n_v] = -np.eye(m1)
            J[2 * m1:3 * m1, -1] = 1.0

            # J for g4 = 1 - c_tot - 0.05
            # d(-c_tot)/dQ[t, j] = -(c_tot / c[t]) * dc[t, j]
            for t in range(K):
                other_c = float(np.prod(c[:t]) * np.prod(c[t + 1:]))
                J[3 * m1, 4 * t:4 * t + 4] = -other_c * dc[t]

            cache["x"] = x.copy()
            cache["val"] = (g_all, J)
        return cache["val"]

    def obj(x):
        return x[-1]

    def obj_jac(x):
        g = np.zeros(len(x))
        g[-1] = 1.0
        return g

    bounds = [(0.0, 1.0)] * n_q + [(-5.0, 8.0)] * n_v + [(0.0, 10.0)]
    res = minimize(
        obj,
        x0,
        method="SLSQP",
        jac=obj_jac,
        bounds=bounds,
        constraints=[{"type": "ineq", "fun": lambda x: get_all(x)[0], "jac": lambda x: get_all(x)[1]}],
        options={"maxiter": maxiter, "ftol": ftol, "disp": False},
    )
    Q_opt = np.clip(res.x[:n_q].reshape(K, 4), 0.0, 1.0)

    # Independent exact periodic gap verification
    c, sp, co, rc, rq, *_ = eval_stage_vec(R, Q_opt)
    c_tot = float(np.prod(c))
    U = np.zeros((K, 4))
    for k in range(K):
        surv = 1.0
        for s in range(K):
            ph = (k + s) % K
            U[k] += surv * sp[ph]
            surv *= c[ph]
        U[k] /= max(1e-15, 1.0 - c_tot)
    Vb = np.zeros((K, 4))
    co_tot = np.prod(co, axis=0)
    for k in range(K):
        surv = np.ones(4)
        acc = np.zeros(4)
        for s in range(K):
            ph = (k + s) % K
            acc += surv * rc[ph]
            surv *= co[ph]
        val_inf = np.where(1.0 - co_tot > 1e-15, acc / np.maximum(1e-15, 1.0 - co_tot), R[0])
        Vb[k] = np.maximum(rq[k], val_inf)
    for _ in range(4 * K):
        Vb = np.maximum(rq, rc + co * np.roll(Vb, -1, axis=0))
    gap_all = float(np.max(Vb - U))
    gap_init = float(np.min(np.max(Vb - U, axis=1)))
    return gap_all, gap_init, Q_opt, U, Vb, res.nit, res.message


if __name__ == "__main__":
    name, R, pay_list = load_monster(0)
    sol64 = json.loads((pathlib.Path(__file__).resolve().parent / "monster1_slsqp_discrete.json").read_text())
    Q64 = np.array(sol64["Q"], dtype=np.float64)

    # 1. Exact Normalized Nash Cost & Telescoping Audit on H=64
    b64, u64, d64, sc64, rows64, blk_fn = inspect_normalized_nash_cost(R, Q64, f"Monster_1 H=64 (G={sol64['gap_exact_frac']:.3e})")
    print("\n--- Block-level Normalized Nash Cost Summary (H=64) ---")
    b_pref = blk_fn(0, 7, "Prefix")
    b_cyc1 = blk_fn(7, 32, "Cycle1_full")
    b_cyc1_act = blk_fn(10, 32, "Cycle1_active")
    b_cyc2 = blk_fn(32, 48, "Cycle2")
    b_cyc3 = blk_fn(48, 64, "Cycle3_tail")

    # 2. Test EXACT PERIODIC b-CYCLE CLOSURE on Monster_1 seeded from Cycle1 (t=10..31 -> K=22, plus K=18, 20, 24, 26, 28, 30)!
    print("\n" + "=" * 80)
    print("PART 2: TESTING EXACT PERIODIC b-CYCLE CLOSURE ON MONSTER_1 (K = 16, 18, 20, 22, 24, 26, 28, 32)")
    print("=" * 80, flush=True)
    # Extract active cycle t=10..31 (len 22) and t=14..31 (len 18) and t=32..47 (len 16)
    cyc22 = Q64[10:32].copy()
    cyc18 = Q64[14:32].copy()
    cyc16 = Q64[32:48].copy()

    periodic_results = {}
    best_per = (1e9, 0, None)
    for K, seed_name, Q_seed in [
        (16, "Cyc2_32_47", cyc16),
        (18, "Cyc1_14_31", cyc18),
        (20, "Cyc1_12_31", Q64[12:32].copy()),
        (22, "Cyc1_10_31", cyc22),
        (24, "Cyc1_8_31", Q64[8:32].copy()),
        (25, "Cyc1_10_34", Q64[10:35].copy()),
        (28, "Cyc1_7_34", Q64[7:35].copy()),
        (32, "Cyc1_sub32", np.vstack([Q64[10:16], Q64[16:26], Q64[16:26], Q64[26:32]])),
    ]:
        t0 = time.time()
        g_all, g_init, Q_p, U_p, Vb_p, nit, msg = solve_periodic_minimax_slsqp(R, Q_seed, maxiter=350, ftol=1e-13)
        print(f"  Periodic K={K:2d} [{seed_name:11s}]: ALL-PHASE G = {g_all:.6e}, INIT G = {g_init:.6e} (nit={nit:3d}, {time.time()-t0:.1f}s) {msg}", flush=True)
        periodic_results[str(K)] = {
            "seed": seed_name, "gap_all": g_all, "gap_init": g_init, "nit": nit, "msg": msg, "Q": Q_p.tolist()
        }
        if g_all < best_per[0]:
            best_per = (g_all, K, Q_p)

    # 3. Push Monster_1 finite horizon H = 64 (refined), 88, 112 BELOW 1e-6 -> 1e-7!
    print("\n" + "=" * 80)
    print("PART 3: PUSHING MONSTER_1 FINITE HORIZON H = 64 -> 88 -> 112 BELOW 1e-6!")
    print("=" * 80, flush=True)

    # First refine H=64 with maxiter=400, ftol=1e-13
    t0 = time.time()
    g64_ref, Q64_ref, u64_r, b64_r, nit64, msg64 = solve_discrete_minimax_slsqp(R, Q64, maxiter=400, ftol=1e-13)
    gf64, _, _, _ = exact_fraction_verify_discrete(pay_list, Q64_ref)
    print(f"  H= 64 [Refined     ]: float G = {g64_ref:.6e}, EXACT Frac G = {float(gf64):.6e} (nit={nit64:3d}, {time.time()-t0:.1f}s)", flush=True)

    # Build H=88 seeds by inserting 1 copy of best cycle (cyc22 or best periodic!)
    cyc_ins = Q64_ref[10:32].copy()  # length 22
    cyc_ins24 = Q64_ref[8:32].copy()  # length 24
    seeds_88 = [
        ("CycCopy24", np.vstack([Q64_ref[:32], cyc_ins24, Q64_ref[32:]])),
        ("CycCopy22+2", np.vstack([Q64_ref[:7], cyc_ins, Q64_ref[7:32], cyc_ins, Q64_ref[32:44]])),
    ]
    if best_per[2] is not None and best_per[0] < 5e-3:
        Kp = best_per[1]
        Qp = best_per[2]
        # Repeat best periodic cycle to fill 88 - 7 = 81 stages after prefix
        reps = (88 - 7 + Kp - 1) // Kp
        Q_from_per = np.vstack([Q64_ref[:7], np.tile(Qp, (reps, 1))[:88 - 7]])
        seeds_88.append((f"PerK{Kp}_Tile", Q_from_per))

    best_88 = (1e9, None, "", 0)
    for sname, Q0 in seeds_88:
        assert Q0.shape == (88, 4), f"bad shape {Q0.shape}"
        t0 = time.time()
        g88, Q88, _, _, nit88, msg88 = solve_discrete_minimax_slsqp(R, Q0, maxiter=350, ftol=1e-13)
        print(f"  H= 88 [{sname:12s}]: float G = {g88:.6e} (nit={nit88:3d}, {time.time()-t0:.1f}s) {msg88}", flush=True)
        if g88 < best_88[0]:
            best_88 = (g88, Q88, sname, nit88)

    gf88, gains88, u88_f, b88_f = exact_fraction_verify_discrete(pay_list, best_88[1])
    print(f"  >>> H=88 EXACT FRACTION G = {float(gf88):.9e} (seed={best_88[2]})", flush=True)

    # Build H=112 seeds by inserting another 24-stage cycle into best H=88!
    Q88_best = best_88[1]
    seeds_112 = [
        ("Cyc88+24", np.vstack([Q88_best[:32], Q88_best[8:32], Q88_best[32:]])),
        ("Cyc64+2x24", np.vstack([Q64_ref[:32], cyc_ins24, cyc_ins24, Q64_ref[32:]])),
    ]
    if best_per[2] is not None and best_per[0] < 5e-3:
        Kp = best_per[1]
        Qp = best_per[2]
        reps = (112 - 7 + Kp - 1) // Kp
        Q_from_per = np.vstack([Q64_ref[:7], np.tile(Qp, (reps, 1))[:112 - 7]])
        seeds_112.append((f"PerK{Kp}_Tile", Q_from_per))

    best_112 = (1e9, None, "", 0)
    for sname, Q0 in seeds_112:
        assert Q0.shape == (112, 4), f"bad shape {Q0.shape}"
        t0 = time.time()
        g112, Q112, _, _, nit112, msg112 = solve_discrete_minimax_slsqp(R, Q0, maxiter=350, ftol=1e-13)
        print(f"  H=112 [{sname:12s}]: float G = {g112:.6e} (nit={nit112:3d}, {time.time()-t0:.1f}s) {msg112}", flush=True)
        if g112 < best_112[0]:
            best_112 = (g112, Q112, sname, nit112)

    gf112, gains112, u112_f, b112_f = exact_fraction_verify_discrete(pay_list, best_112[1])
    print(f"  >>> H=112 EXACT FRACTION G = {float(gf112):.9e} (seed={best_112[2]})", flush=True)

    # Also audit normalized Nash cost on best H=112!
    inspect_normalized_nash_cost(R, best_112[1], f"Monster_1 H=112 (EXACT G={float(gf112):.3e})")

    out = {
        "H64_refined": {"gap_float": g64_ref, "gap_exact_frac": float(gf64), "Q": Q64_ref.tolist()},
        "H88_best": {"seed": best_88[2], "gap_float": best_88[0], "gap_exact_frac": float(gf88), "gains_exact": [float(x) for x in gains88], "Q": best_88[1].tolist()},
        "H112_best": {"seed": best_112[2], "gap_float": best_112[0], "gap_exact_frac": float(gf112), "gains_exact": [float(x) for x in gains112], "Q": best_112[1].tolist()},
        "periodic_results": {k: {kk: vv for kk, vv in v.items() if kk != "Q"} for k, v in periodic_results.items()},
        "best_periodic": {"K": best_per[1], "gap_all": best_per[0], "Q": best_per[2].tolist() if best_per[2] is not None else None},
        "H64_blocks": {"prefix": b_pref, "cyc1": b_cyc1, "cyc1_act": b_cyc1_act, "cyc2": b_cyc2, "cyc3": b_cyc3},
    }
    (pathlib.Path(__file__).resolve().parent / "monster1_campaign1_results.json").write_text(
        json.dumps(out, indent=2), encoding="utf-8"
    )
    print("\nSaved Campaign 1 results to monster1_campaign1_results.json", flush=True)
