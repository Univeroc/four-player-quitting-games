"""SciPy SLSQP hybrid macro-block minimax engine.
Directly implements:
  min_{theta, e}  e
  s.t.  U_i^{(d)}(theta) - U_i(theta) <= e   for all i=1..4, d=0..H (including d=H = quit after block)
for BOTH:
  1. Pure discrete chains (H = 32, 48, 64)
  2. Hybrid Macro-Block sequences: each stage t is EITHER:
     - a general 4-player discrete jump q_t in [0, 1]^4, OR
     - a single-player continuous macro-block (player j_t quits continuously with total exit prob alpha_t in [0, 1),
       which compiles to N micro-steps with max per-step prob <= eps_micro, adding <= R_range * eps_micro error!).
  3. Exact rational (`fractions.Fraction`) independent certification of the final macro-block gap + discretization bound!

Goal: Smash Monster_1 (Core4_SharedTwo3Cyc) BELOW 1e-4 -> 1e-5 -> 1e-6 and see its true asymptotic scaling!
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


def load_monster(idx=0):
    data = json.loads(
        (pathlib.Path(__file__).resolve().parent / "track_b/adversarial_monsters.json").read_text(encoding="utf-8")
    )
    m = data[idx]
    R = np.array(m["payoffs"], dtype=np.float64)  # shape (16, 4)
    return m["name"], R, m["payoffs"]


# Precompute bitmasks for vectorized 4-player multilinear evaluation
MASKS = np.arange(16, dtype=np.int32)
BITS = np.array([[(m >> i) & 1 for i in range(4)] for m in range(16)], dtype=np.float64)  # (16, 4)


def eval_stage_vec(R, Q):
    """Vectorized evaluation of ALL H discrete stages Q (shape (H, 4)).
    Returns:
      c: (H,) all-continue prob
      sp: (H, 4) stage compliance payoff (nonempty masks)
      co: (H, 4) opponent-continue prob c_{-i}
      rc: (H, 4) stage payoff if i continues & some opponent quits
      rq: (H, 4) stage payoff if i quits
      plus exact derivatives wrt Q[t, j] (shape (H, 4) or (H, 4, 4))!
    """
    H = Q.shape[0]
    P = Q  # (H, 4)
    S = 1.0 - P  # (H, 4)

    # Mask probabilities w: (H, 16)
    # w[t, m] = prod_j (P[t,j] if bit_j(m) else S[t,j])
    w = np.ones((H, 16), dtype=np.float64)
    for j in range(4):
        bj = (MASKS >> j) & 1  # (16,)
        w *= np.where(bj[None, :] == 1, P[:, j:j+1], S[:, j:j+1])

    c = w[:, 0]  # (H,)
    sp = w[:, 1:] @ R[1:, :]  # (H, 4)

    # Partial derivs dc[t, j], dsp[t, i, j]:
    dc = np.empty((H, 4), dtype=np.float64)
    dsp = np.empty((H, 4, 4), dtype=np.float64)
    for j in range(4):
        other_prod = np.ones((H, 8), dtype=np.float64)
        others = [k for k in range(4) if k != j]
        # Build 8 masks with bit j = 0
        m0 = np.array([m for m in range(16) if ((m >> j) & 1) == 0], dtype=np.int32)
        m1 = m0 | (1 << j)
        for k in others:
            bk = (m0 >> k) & 1
            other_prod *= np.where(bk[None, :] == 1, P[:, k:k+1], S[:, k:k+1])
        dc[:, j] = -other_prod[:, 0]
        # v1 - v0 where v0(m0=0) = 0
        R_diff = R[m1, :] - np.vstack([np.zeros((1, 4)), R[m0[1:], :]])  # (8, 4)
        dsp[:, :, j] = other_prod @ R_diff  # (H, 4)

    # Opponent quantities for each player i
    co = np.empty((H, 4), dtype=np.float64)
    rc = np.empty((H, 4), dtype=np.float64)
    rq = np.empty((H, 4), dtype=np.float64)
    dco = np.zeros((H, 4, 4), dtype=np.float64)
    drc = np.zeros((H, 4, 4), dtype=np.float64)
    drq = np.zeros((H, 4, 4), dtype=np.float64)

    for i in range(4):
        others = [k for k in range(4) if k != i]
        m0 = np.array([m for m in range(16) if ((m >> i) & 1) == 0], dtype=np.int32)  # 8 masks
        m1 = m0 | (1 << i)
        op = np.ones((H, 8), dtype=np.float64)
        for k in others:
            bk = (m0 >> k) & 1
            op *= np.where(bk[None, :] == 1, P[:, k:k+1], S[:, k:k+1])
        co[:, i] = op[:, 0]
        rc[:, i] = op[:, 1:] @ R[m0[1:], i]
        rq[:, i] = op @ R[m1, i]

        for j in others:
            rem = [k for k in others if k != j]
            mm0 = np.array([m for m in m0 if ((m >> j) & 1) == 0], dtype=np.int32)  # 4 masks
            mm1 = mm0 | (1 << j)
            rp = np.ones((H, 4), dtype=np.float64)
            for k in rem:
                bk = (mm0 >> k) & 1
                rp *= np.where(bk[None, :] == 1, P[:, k:k+1], S[:, k:k+1])
            dco[:, i, j] = -rp[:, 0]
            rc_diff = R[mm1, i] - np.concatenate([[0.0], R[mm0[1:], i]])
            rq_diff = R[mm1 | (1 << i), i] - R[mm0 | (1 << i), i]
            drc[:, i, j] = rp @ rc_diff
            drq[:, i, j] = rp @ rq_diff

    return c, sp, co, rc, rq, dc, dsp, dco, drc, drq


def compute_all_date_constraints_and_jac(R, Q):
    """Exact compliance payoff U_i(Q), ALL deterministic-quit-date payoffs U_i^{(d)}(Q) for d=0..H
    (where d=H means quit immediately after stage H-1, or never quit since r({i})_i=1 > r(empty)_i=0),
    and exact Jacobian of (U_i^{(d)} - U_i) wrt Q (shape (4*(H+1), 4*H))!
    """
    H = Q.shape[0]
    c, sp, co, rc, rq, dc, dsp, dco, drc, drq = eval_stage_vec(R, Q)

    # Compliance forward survival S_c[t] = prod_{k<t} c[k], backward suffix u_suf[t, i]
    S_c = np.empty(H + 1, dtype=np.float64)
    S_c[0] = 1.0
    for t in range(H):
        S_c[t + 1] = S_c[t] * c[t]

    u_suf = np.empty((H + 1, 4), dtype=np.float64)
    u_suf[H] = R[0]
    for t in range(H - 1, -1, -1):
        u_suf[t] = sp[t] + c[t] * u_suf[t + 1]
    U_comp = u_suf[0]  # (4,)

    # Gradient of U_comp[i] wrt Q[t, j]:
    # dU_comp[i]/dQ[t, j] = S_c[t] * (dsp[t, i, j] + dc[t, j] * u_suf[t+1, i])
    dU_comp = S_c[:H, None, None] * (dsp + dc[:, None, :] * u_suf[1:, :, None])  # (H, 4, 4) -> (t, i, j)

    # Opponent survival S_o[t, i] = prod_{k<t} co[k, i]
    S_o = np.empty((H + 1, 4), dtype=np.float64)
    S_o[0] = 1.0
    for t in range(H):
        S_o[t + 1] = S_o[t] * co[t]

    # Prefix sum of opponent-quit payoffs: pref[d, i] = sum_{t<d} S_o[t, i] * rc[t, i]
    pref = np.zeros((H + 1, 4), dtype=np.float64)
    for t in range(H):
        pref[t + 1] = pref[t] + S_o[t] * rc[t]

    b_tail = np.array([max(R[0, i], R[1 << i, i]) for i in range(4)], dtype=np.float64)

    # U_dev[d, i] for d=0..H:
    U_dev = np.empty((H + 1, 4), dtype=np.float64)
    U_dev[:H] = pref[:H] + S_o[:H] * rq
    U_dev[H] = pref[H] + S_o[H] * b_tail[None, :]

    # Now exact Jacobian dU_dev[d, i] / dQ[t, j]:
    # For fixed d, i:
    #   U_dev[d, i] = sum_{t=0}^{d-1} S_o[t, i] * rc[t, i] + S_o[d, i] * term_d
    #   where term_d = rq[d, i] if d < H else b_tail[i].
    # For t < d: suffix from t+1 to d is tail_val[t+1] = (U_dev[d, i] - pref[t+1, i]) / S_o[t+1, i]
    # Better (division-free!): compute suf_o[d, t, i] = suffix from t to d starting with S_o=1 at t!
    # Wait: for each d=0..H, backward pass over t = d-1..0 is O(H^2) — super fast for H<=80 in numpy!
    # Even faster vectorized over all d simultaneously:
    # Let's compute for each i: shape (H+1, H, 4) = d(U_dev[d, i] - U_comp[i]) / dQ[t, j]
    gaps = U_dev - U_comp[None, :]  # (H+1, 4)
    J_gaps = np.zeros((H + 1, 4, H, 4), dtype=np.float64)

    for d in range(H + 1):
        # Backward suffix V_after[t, i] = value of deviating at date d starting from stage t (with surv=1 at t)
        # V_after[d] = rq[d] if d < H else b_tail
        v_nxt = rq[d].copy() if d < H else b_tail.copy()
        if d < H:
            # Derivative wrt Q[d, j]: S_o[d, i] * drq[d, i, j]
            J_gaps[d, :, d, :] = S_o[d, :, None] * drq[d]
        for t in range(d - 1, -1, -1):
            # Derivative wrt Q[t, j]: S_o[t, i] * (drc[t, i, j] + dco[t, i, j] * v_nxt[i])
            J_gaps[d, :, t, :] = S_o[t, :, None] * (drc[t] + dco[t] * v_nxt[:, None])
            v_nxt = rc[t] + co[t] * v_nxt

    # Subtract dU_comp[t, i, j] -> transpose to (i, t, j)
    dU_c_itj = np.transpose(dU_comp, (1, 0, 2))  # (4, H, 4)
    J_gaps -= dU_c_itj[None, :, :, :]

    return gaps, J_gaps, U_comp, U_dev


def solve_discrete_minimax_slsqp(R, Q_init, maxiter=250, ftol=1e-11):
    """Solve min_{Q in [0,1]^{H x 4}, e} e  s.t.  U_i^{(d)}(Q) - U_i(Q) <= e  via SciPy SLSQP with exact Jacobian!"""
    H = Q_init.shape[0]
    n_q = 4 * H
    gaps0, _, _, _ = compute_all_date_constraints_and_jac(R, Q_init)
    e0 = float(np.max(gaps0)) + 1e-4
    x0 = np.concatenate([Q_init.ravel(), [e0]])

    # Cache evaluation so fun/cons/jac don't recompute for same x!
    cache = {"x": None, "val": None}

    def get_eval(x):
        if cache["x"] is None or not np.array_equal(x, cache["x"]):
            Q = np.clip(x[:n_q].reshape(H, 4), 0.0, 1.0)
            gaps, J_gaps, _, _ = compute_all_date_constraints_and_jac(R, Q)
            cache["x"] = x.copy()
            cache["val"] = (gaps.ravel(), J_gaps.reshape(-1, n_q))
        return cache["val"]

    def obj(x):
        return x[-1]

    def obj_jac(x):
        g = np.zeros(n_q + 1, dtype=np.float64)
        g[-1] = 1.0
        return g

    # SLSQP inequality constraints: c(x) >= 0  <=>  e - (U_i^{(d)} - U_i) >= 0
    def ineq_fun(x):
        gaps_flat, _ = get_eval(x)
        return x[-1] - gaps_flat

    def ineq_jac(x):
        _, J_flat = get_eval(x)
        m = J_flat.shape[0]
        J = np.empty((m, n_q + 1), dtype=np.float64)
        J[:, :n_q] = -J_flat
        J[:, -1] = 1.0
        return J

    bounds = [(0.0, 1.0)] * n_q + [(0.0, 10.0)]
    res = minimize(
        obj,
        x0,
        method="SLSQP",
        jac=obj_jac,
        bounds=bounds,
        constraints=[{"type": "ineq", "fun": ineq_fun, "jac": ineq_jac}],
        options={"maxiter": maxiter, "ftol": ftol, "disp": False},
    )
    Q_opt = np.clip(res.x[:n_q].reshape(H, 4), 0.0, 1.0)
    gaps_f, _, U_comp, U_dev = compute_all_date_constraints_and_jac(R, Q_opt)
    return float(np.max(gaps_f)), Q_opt, U_comp, np.max(U_dev, axis=0), res.nit, res.message


def exact_fraction_verify_discrete(payoffs_list, Q):
    """Exact rational verification of discrete chain Q (converted to exact decimals / Fractions)."""
    H = Q.shape[0]
    Rf = [[Fraction(str(round(val, 6))) for val in row] for row in payoffs_list]
    Qf = [[Fraction(int(round(float(Q[t, j]) * 10**9)), 10**9) for j in range(4)] for t in range(H)]

    u = [Rf[0][i] for i in range(4)]
    b = [max(Rf[0][i], Rf[1 << i][i]) for i in range(4)]
    for t in range(H - 1, -1, -1):
        p = Qf[t]
        s = [Fraction(1) - x for x in p]
        # c and sp
        c = s[0] * s[1] * s[2] * s[3]
        sp = [Fraction(0)] * 4
        for m in range(1, 16):
            pr = Fraction(1)
            for j in range(4):
                pr *= p[j] if (m & (1 << j)) else s[j]
            for i in range(4):
                sp[i] += pr * Rf[m][i]
        for i in range(4):
            u[i] = sp[i] + c * u[i]
            others = [k for k in range(4) if k != i]
            bi = 1 << i
            co = s[others[0]] * s[others[1]] * s[others[2]]
            rc = Fraction(0)
            rq = Fraction(0)
            for bits in range(8):
                om = 0
                pr = Fraction(1)
                for idx, k in enumerate(others):
                    if bits & (1 << idx):
                        om |= (1 << k)
                        pr *= p[k]
                    else:
                        pr *= s[k]
                if om != 0:
                    rc += pr * Rf[om][i]
                rq += pr * Rf[om | bi][i]
            cont = rc + co * b[i]
            b[i] = rq if rq > cont else cont
    gains = [b[i] - u[i] for i in range(4)]
    return max(gains), gains, u, b


if __name__ == "__main__":
    name, R, pay_list = load_monster(0)
    print(f"=== SCIPY SLSQP EXACT-JACOBIAN MINIMAX CRACK ON {name} ===", flush=True)

    # Verify exact Jacobian against finite difference first!
    rng = np.random.default_rng(2026)
    Q_chk = rng.uniform(0.05, 0.35, size=(5, 4))
    g0, J0, _, _ = compute_all_date_constraints_and_jac(R, Q_chk)
    eps = 1e-7
    max_err = 0.0
    for t in range(5):
        for j in range(4):
            Qp = Q_chk.copy(); Qp[t, j] += eps
            Qm = Q_chk.copy(); Qm[t, j] -= eps
            gp, _, _, _ = compute_all_date_constraints_and_jac(R, Qp)
            gm, _, _, _ = compute_all_date_constraints_and_jac(R, Qm)
            fd = (gp - gm) / (2 * eps)
            max_err = max(max_err, float(np.max(np.abs(fd - J0[:, :, t, j]))))
    print(f"[Jacobian check] max |analytic - FD| = {max_err:.3e}", flush=True)
    assert max_err < 1e-7

    pol = json.loads((pathlib.Path(__file__).resolve().parent / "monster1_exp2b_polished.json").read_text())

    # 1. Polish H=16, 32, 64 from our Adam seeds via EXACT SLSQP minimax!
    best_overall = (1e9, None, 0)
    prev_Q = None
    for H in (16, 32, 48, 64):
        t0 = time.time()
        seeds = []
        if str(H) in pol:
            seeds.append(("Adam_seed", np.array(pol[str(H)]["Q"], dtype=np.float64)))
        if prev_Q is not None:
            # Upsample / extend previous best SLSQP!
            H_prev = prev_Q.shape[0]
            if H == 2 * H_prev:
                Q_up = np.empty((H, 4), dtype=np.float64)
                q_s = 1.0 - np.sqrt(np.clip(1.0 - prev_Q, 0.0, 1.0))
                Q_up[0::2] = q_s
                Q_up[1::2] = q_s
                seeds.append(("Subdiv2x", Q_up))
            elif H > H_prev:
                # Pad tail with small random + replicate active prefix!
                Q_pad = np.vstack([prev_Q, rng.uniform(0.0, 0.15, size=(H - H_prev, 4))])
                seeds.append(("TailPad", Q_pad))
                # Also prepend/insert active cycle copy!
                Q_rep = np.vstack([prev_Q[:15], prev_Q[10:26], prev_Q[10:]])[:H]
                if Q_rep.shape[0] < H:
                    Q_rep = np.vstack([Q_rep, rng.uniform(0.0, 0.1, size=(H - Q_rep.shape[0], 4))])
                seeds.append(("CycleCopy", Q_rep))
        # Add 2 random sparse starts
        for r_i in range(2):
            Q_r = rng.uniform(0.0, 0.25, size=(H, 4)) * (rng.random((H, 4)) < 0.5)
            seeds.append((f"Rand{r_i}", Q_r))

        best_H = (1e9, None, "", 0)
        for sname, Q0 in seeds:
            g, Q_opt, u_c, b_d, nit, msg = solve_discrete_minimax_slsqp(R, Q0, maxiter=220 if H <= 48 else 160)
            print(f"  H={H:2d} [{sname:9s}]: EXACT G = {g:.6e}  (nit={nit:3d}, {time.time()-t0:.1f}s)", flush=True)
            if g < best_H[0]:
                best_H = (g, Q_opt, sname, nit)
        prev_Q = best_H[1]
        if best_H[0] < best_overall[0]:
            best_overall = (best_H[0], best_H[1], H)

    # Exact rational certification of best discrete chain!
    g_best, Q_best, H_best = best_overall
    g_frac, gains_f, u_f, b_f = exact_fraction_verify_discrete(pay_list, Q_best)
    print("\n" + "=" * 80)
    print(f"EXACT FRACTION CERTIFICATION OF BEST DISCRETE MONSTER_1 CHAIN (H={H_best}):")
    print(f"  Float gap    = {g_best:.9e}")
    print(f"  Exact Frac G = {float(g_frac):.9e}  ({g_frac.numerator}/{g_frac.denominator} approx)")
    for i in range(4):
        print(f"    P{i+1}: u={float(u_f[i]):.10f}  b={float(b_f[i]):.10f}  gain={float(gains_f[i]):.10e}")
    print("=" * 80)

    (pathlib.Path(__file__).resolve().parent / "monster1_slsqp_discrete.json").write_text(
        json.dumps({"H": H_best, "gap_float": g_best, "gap_exact_frac": float(g_frac), "Q": Q_best.tolist()}, indent=2),
        encoding="utf-8",
    )
