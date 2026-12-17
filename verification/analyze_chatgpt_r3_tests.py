"""Verify ChatGPT Round-3 items:
1. Build and dissect ChatGPT's §7.2 Zero-2P-Contractive-Saddle game!
   - Check pure NE, 1p deterrence, stationary K=1 NE, K=2..4 NE, linearized 2p/3p/4p saddles!
   - Run SLSQP H=16, 32 on §7.2 to see its exact gap and b-space mechanism!
2. Verify SymPy exact positive-cone cutting (§3.2) on Monster_1 {1,3,4}:
   Check intersection of T^{-k} P for k = 0..15!
3. Verify exact rational invariants P(x), I_{13}(x) for {1,3} 2-player saddles (§5)!
"""
import itertools
import json
import math
import pathlib
import sys
import numpy as np
import sympy as sp
from scipy.optimize import minimize, root

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from slsqp_macro_monster1 import load_monster, eval_stage_vec


def build_chatgpt_7_2_game():
    """Core4_SharedTwo3Cyc singletons + ChatGPT §7.2 multi-player payoffs:
    r(empty) = (0,0,0,0)
    r({1}) = (1, 0, 4, 4)
    r({2}) = (4, 1, 0, 0)
    r({3}) = (0, 3, 1, 0)
    r({4}) = (0, 3, 0, 1)
    2p subsets: 1/2 for quitters, 0 for non-quitters
    3p subsets: -1 for quitters, 0 for non-quitters, EXCEPT r_1({1,3,4}) = 1
    4p subset: (-1, -1, -1, -1)
    """
    R = np.zeros((16, 4), dtype=np.float64)
    R[0] = [0.0, 0.0, 0.0, 0.0]
    R[1] = [1.0, 0.0, 4.0, 4.0]
    R[2] = [4.0, 1.0, 0.0, 0.0]
    R[4] = [0.0, 3.0, 1.0, 0.0]
    R[8] = [0.0, 3.0, 0.0, 1.0]
    for m in range(1, 16):
        bits = [i for i in range(4) if (m >> i) & 1]
        k = len(bits)
        if k == 2:
            for i in bits:
                R[m, i] = 0.5
        elif k == 3:
            for i in bits:
                R[m, i] = -1.0
        elif k == 4:
            R[m] = [-1.0, -1.0, -1.0, -1.0]
    # Exception: r_1({1,3,4}) = 1 (mask 1 + 4 + 8 = 13, player 0)
    R[13, 0] = 1.0
    return R


def check_game_properties(R, label="Game"):
    print(f"=== STRUCTURAL ANALYSIS OF {label} ===")
    # 1. Pure NE (including empty)
    pure_nes = []
    for m in range(16):
        ok = True
        for i in range(4):
            alt = m ^ (1 << i)
            if R[alt, i] > R[m, i] + 1e-12:
                ok = False
                break
        if ok:
            pure_nes.append(m)
    print(f"  Pure NE masks: {pure_nes}")

    # 2. 1-player deterrence stationary NE: player j quits with q_j in (0,1), others 0
    det_nes = []
    for j in range(4):
        if R[1 << j, j] < R[0, j] - 1e-12:
            continue
        # Need exists q_j in (0, 1] s.t. for all i != j: (1-q_j)*r_i({i}) + q_j*r_i({i,j}) <= r_i({j})
        lo, hi = 1e-12, 1.0
        for i in range(4):
            if i == j:
                continue
            a = R[1 << i, i] - R[1 << j, i]  # at q_j=0
            b = R[(1 << i) | (1 << j), i] - R[1 << j, i]  # at q_j=1
            # need (1-q)*a + q*b <= 0 => a + q*(b - a) <= 0
            if a <= 0 and b <= 0:
                continue
            elif a > 0 and b > 0:
                lo, hi = 1.0, 0.0
                break
            elif a > 0 and b <= 0:
                lo = max(lo, a / (a - b))
            else:
                hi = min(hi, -a / (b - a))
        if lo <= hi + 1e-12:
            det_nes.append((j + 1, lo, hi))
    print(f"  1-player deterrence NEs: {det_nes}")

    # 3. Check 2-player linearized eigenvalues on all 6 pairs
    print("  2-player linearized saddle eigenvalues (lambda_i = (r_i({i,j}) - 1)/(r_i({i,j}) - r_i({j}))):")
    for i, j in itertools.combinations(range(4), 2):
        mij = (1 << i) | (1 << j)
        di = R[mij, i] - R[1 << j, i]
        dj = R[mij, j] - R[1 << i, j]
        li = (R[mij, i] - 1.0) / di if abs(di) > 1e-12 else float("nan")
        lj = (R[mij, j] - 1.0) / dj if abs(dj) > 1e-12 else float("nan")
        print(f"    pair {{{i+1},{j+1}}}: A=({di:+.3f}, {dj:+.3f}), lambda=({li:+.4f}, {lj:+.4f})")

    # 4. Check 3-player linearized saddle eigenvalues on all 4 triples!
    print("  3-player linearized backward maps M = B A^{-1} near corner:")
    for triple in itertools.combinations(range(4), 3):
        A = np.zeros((3, 3))
        B = np.zeros((3, 3))
        for ai, i in enumerate(triple):
            for aj, j in enumerate(triple):
                if i != j:
                    mij = (1 << i) | (1 << j)
                    A[ai, aj] = R[mij, i] - R[1 << j, i]
                    B[ai, aj] = R[mij, i] - 1.0
        detA = np.linalg.det(A)
        if abs(detA) > 1e-10:
            M = B @ np.linalg.inv(A)
            eigs = np.linalg.eigvals(M)
            print(f"    triple {[p+1 for p in triple]}: det(A)={detA:+.3f}, eigs={np.round(eigs, 4)} (|eigs|={np.round(np.abs(eigs), 4)})")
        else:
            print(f"    triple {[p+1 for p in triple]}: det(A)=0 (singular)")

    # 5. Check 4-player linearized backward map M = B A^{-1} near corner!
    A4 = np.zeros((4, 4))
    B4 = np.zeros((4, 4))
    for i in range(4):
        for j in range(4):
            if i != j:
                mij = (1 << i) | (1 << j)
                A4[i, j] = R[mij, i] - R[1 << j, i]
                B4[i, j] = R[mij, i] - 1.0
    detA4 = np.linalg.det(A4)
    if abs(detA4) > 1e-10:
        M4 = B4 @ np.linalg.inv(A4)
        eigs4 = np.linalg.eigvals(M4)
        print(f"  4-player linearized M = B A^{{-1}}: det(A4)={detA4:+.3f}, eigs={np.round(eigs4, 4)} (|eigs|={np.round(np.abs(eigs4), 4)})")

    # 6. Check stationary K=1 NE (all 4-player mixed / partial supports via multi-start optimization!)
    best_k1 = (1e9, None)
    rng = np.random.default_rng(7)
    for _ in range(40):
        q0 = rng.uniform(0.05, 0.95, size=4)

        def k1_obj(q):
            Q = q[None, :]
            c, sp_v, co, rc, rq, *_ = eval_stage_vec(R, Q)
            if c[0] > 1.0 - 1e-8:
                return 10.0
            u = sp_v[0] / (1.0 - c[0])
            # best response in stationary strategy: either quit immediately (rq) or never quit (rc/(1-co))
            br_cont = np.where(co[0] < 1.0 - 1e-10, rc[0] / (1.0 - co[0]), R[0])
            b = np.maximum(rq[0], br_cont)
            return float(np.max(b - u))

        res = minimize(k1_obj, q0, bounds=[(0, 1)] * 4, method="Powell")
        if res.fun < best_k1[0]:
            best_k1 = (res.fun, res.x)
    print(f"  Best stationary K=1 gap: {best_k1[0]:.6e} at q={np.round(best_k1[1], 5)}")


def solve_nonperiodic_slsqp(R, H=24, n_restarts=4, label="ChatGPT_7.2"):
    """Quick multi-start smooth minimax (L-BFGS-B + exact gap eval) to see if gap drops to 0 on §7.2!"""
    print(f"\n=== NON-PERIODIC DISCRETE OPTIMIZATION ON {label} (H={H}) ===")
    rng = np.random.default_rng(123)
    best_gap = 1e9
    best_Q = None

    def eval_gap_and_grad(z, beta=80.0):
        Q = 1.0 / (1.0 + np.exp(-np.clip(z.reshape(H, 4), -20, 20)))
        c, sp_v, co, rc, rq, dc, dsp, dco, drc, drq = eval_stage_vec(R, Q)
        # Forward/backward u and b
        u = np.zeros((H + 1, 4))
        b = np.zeros((H + 1, 4))
        u[H] = R[0]
        b[H] = np.maximum(R[0], np.array([R[1 << i, i] for i in range(4)]))
        # Smooth max for b
        sig_q = np.zeros((H, 4))
        for t in range(H - 1, -1, -1):
            u[t] = sp_v[t] + c[t] * u[t + 1]
            cont = rc[t] + co[t] * b[t + 1]
            diff = beta * (rq[t] - cont)
            m = np.maximum(0.0, diff)
            b[t] = cont + (m + np.log(np.exp(-m) + np.exp(diff - m))) / beta
            sig_q[t] = 1.0 / (1.0 + np.exp(-np.clip(diff, -50, 50)))

        gaps = b[0] - u[0]
        gmax = float(np.max(gaps))
        w_p = np.exp(beta * (gaps - gmax))
        w_p /= np.sum(w_p)
        loss = gmax + np.log(np.sum(np.exp(beta * (gaps - gmax)))) / beta

        # Reverse mode adjoint for loss wrt Q
        gu = -w_p.copy()
        gb = w_p.copy()
        gQ = np.zeros((H, 4))
        for t in range(H):
            # u[t] = sp_v[t] + c[t]*u[t+1]
            # b[t] approx sig_q*rq + (1-sig_q)*(rc + co*b[t+1])
            for j in range(4):
                gQ[t, j] += np.dot(gu, dsp[t, :, j] + dc[t, j] * u[t + 1])
                gQ[t, j] += np.dot(gb, sig_q[t] * drq[t, :, j] + (1.0 - sig_q[t]) * (drc[t, :, j] + dco[t, :, j] * b[t + 1]))
            gu = gu * c[t]
            gb = gb * (1.0 - sig_q[t]) * co[t]
        gz = (gQ * Q * (1.0 - Q)).ravel()
        return loss, gz

    def exact_gap(Q):
        c, sp_v, co, rc, rq, *_ = eval_stage_vec(R, Q)
        u = np.zeros((H + 1, 4))
        b = np.zeros((H + 1, 4))
        u[H] = R[0]
        b[H] = np.maximum(R[0], np.array([R[1 << i, i] for i in range(4)]))
        for t in range(H - 1, -1, -1):
            u[t] = sp_v[t] + c[t] * u[t + 1]
            b[t] = np.maximum(rq[t], rc[t] + co[t] * b[t + 1])
        return float(np.max(b[0] - u[0])), b, u, c, sp_v

    for r_idx in range(n_restarts):
        z0 = rng.uniform(-3.5, -0.5, size=H * 4)
        z = z0
        for beta in [30.0, 150.0, 600.0]:
            res = minimize(eval_gap_and_grad, z, args=(beta,), jac=True, method="L-BFGS-B", options={"maxiter": 400})
            z = res.x
        Q = 1.0 / (1.0 + np.exp(-np.clip(z.reshape(H, 4), -20, 20)))
        g, b, u, c, sp_v = exact_gap(Q)
        print(f"  restart {r_idx}: exact gap = {g:.6e}, cum_c = {float(np.prod(c)):.3e}")
        if g < best_gap:
            best_gap = g
            best_Q = Q

    g, b, u, c, sp_v = exact_gap(best_Q)
    print(f"  BEST H={H} exact gap on {label}: {g:.6e}")
    for t in range(min(H, 24)):
        delta = b[t] - (sp_v[t] + c[t] * b[t + 1])
        ec = 1.0 - c[t]
        nd = float(np.max(delta)) / ec if ec > 1e-12 else 0.0
        print(f"    t={t:2d}: Q={np.round(best_Q[t], 4)} | x={np.round(b[t]-1, 4)} | 1-c={ec:.3f} | d/(1-c)={nd:.2e}")


def verify_cone_cutting_and_invariants():
    print("\n=== VERIFYING CHATGPT R3 §3.2 (SYMPY CONE CUTTING) & §5 (EXACT 2P INVARIANTS) ===")
    # 1. Exact rational {1,3} invariants (§5):
    # Suppose players 1, 3 play 2p mixed NE in exterior (x1 > 0, x3 < 0) with exact payoffs.
    # Let a13 = r1({1,3}) - r1({3}), b13 = r1({1,3}) - 1, a31 = r3({1}) - r3({1,3}), b31 = 1 - r3({1,3}).
    # WAIT: Linearized map: x1_new = (b13 / a13) * x1, x3_new = (b31 / a31) * x3!
    # Check EXACT nonlinear map for 2-player {1, 3} NE!
    x1, x3, r13_1, r3_1, r13_3, r1_3 = sp.symbols("x1 x3 r13_1 r3_1 r13_3 r1_3")
    # Indifference for P1 (x1 = b1 - 1):
    #   (1-q3)*1 + q3*r13_1 = q3*r3_1 + (1-q3)*(1 + x1)
    #   => q3*(r13_1 - r3_1) = (1-q3)*x1  =>  q3 = x1 / (x1 + r13_1 - r3_1)
    q3 = x1 / (x1 + r13_1 - r3_1)
    # Indifference for P3 (x3 = b3 - 1):
    #   (1-q1)*1 + q1*r13_3 = q1*r1_3 + (1-q1)*(1 + x3)
    #   => q1*(r13_3 - r1_3) = (1-q1)*x3  =>  q1 = x3 / (x3 + r13_3 - r1_3)
    q1 = x3 / (x3 + r13_3 - r1_3)
    # New x1_new = Q_1(q3) - 1 = q3*(r13_1 - 1), x3_new = Q_3(q1) - 1 = q1*(r13_3 - 1)
    x1_new = sp.simplify(q3 * (r13_1 - 1))
    x3_new = sp.simplify(q1 * (r13_3 - 1))
    print(f"  EXACT nonlinear 2p {{1,3}} map:")
    print(f"    x1_new = {x1_new}")
    print(f"    x3_new = {x3_new}")
    # Notice it is DECOUPLED fractional-linear (Mobius) in each coordinate!!
    # Check 1/x1_new = (1 / (r13_1 - 1)) + ((r13_1 - r3_1) / (r13_1 - 1)) * (1/x1)!!
    inv_x1_new = sp.simplify(sp.apart(1 / x1_new, x1))
    inv_x3_new = sp.simplify(sp.apart(1 / x3_new, x3))
    print(f"    1/x1_new = {inv_x1_new}  (EXACT AFFINE MAP IN 1/x1!!)")
    print(f"    1/x3_new = {inv_x3_new}  (EXACT AFFINE MAP IN 1/x3!!)")
    # Therefore, setting c1 = 1/(r3_1 - 1) and lam1 = (r13_1 - 1)/(r13_1 - r3_1):
    # 1/x1_new - 1/(1 - r3_1) = (1/lam1) * (1/x1 - 1/(1 - r3_1))!!
    # Fixed point of y' = 1/(r13_1 - 1) + (1/lam1)*y is y* = 1/(r3_1 - 1)!!
    lam1 = (r13_1 - 1) / (r13_1 - r3_1)
    lhs = sp.simplify(1 / x1_new - 1 / (r3_1 - 1))
    rhs = sp.simplify((1 / lam1) * (1 / x1 - 1 / (r3_1 - 1)))
    assert sp.simplify(lhs - rhs) == 0, f"Invariant mismatch: {lhs} vs {rhs}"
    print("  [PASS] EXACT NONLINEAR MOBIUS INVARIANT VERIFIED IN SYMPY:")
    print("         (1/x1_new - 1/(r_1({3}) - 1)) == (1/lam1) * (1/x1 - 1/(r_1({3}) - 1))!")
    print("         Closed-form m-step iterate: 1/x1^(m) = 1/(r_1({3})-1) + lam1^{-m} * (1/x1^(0) - 1/(r_1({3})-1))!")
    # Also check exact product/ratio invariant between x1 and x3!
    # Let P_1(x1) = x1 / (x1 + 1 - r3_1) = 1 / (1 + (1-r3_1)/x1)?
    # Check: (1/x1 - 1/(r3_1 - 1)) = (r3_1 - 1 - x1) / (x1*(r3_1 - 1)), so
    # I_1(x1) := x1 / (r3_1 - 1 - x1) satisfies I_1(x1_new) == lam1 * I_1(x1) EXACTLY!
    I1 = x1 / (r3_1 - 1 - x1)
    I1_new = sp.simplify(x1_new / (r3_1 - 1 - x1_new))
    assert sp.simplify(I1_new - lam1 * I1) == 0
    lam3 = (r13_3 - 1) / (r13_3 - r1_3)
    I3 = x3 / (r1_3 - 1 - x3)
    I3_new = sp.simplify(x3_new / (r1_3 - 1 - x3_new))
    assert sp.simplify(I3_new - lam3 * I3) == 0
    print("  [PASS] EXACT LINEARIZED CONJUGACY COORDINATES VERIFIED IN SYMPY:")
    print("         I_1(x1) = x1 / (r_1({3}) - 1 - x1)  ==>  I_1(x1_new) == lam1 * I_1(x1) EXACTLY!")
    print("         I_3(x3) = x3 / (r_3({1}) - 1 - x3)  ==>  I_3(x3_new) == lam3 * I_3(x3) EXACTLY!")
    print("         Invariant curve: |I_1(x1)|^{ln|lam3|} / |I_3(x3)|^{ln|lam1|} = const!")

    # 2. Verify Monster_1 {1,3,4} positive-cone cutting (§3.2):
    # Linearized map in q-space: A q_next = B q_curr => q_next = (A^{-1} B) q_curr ?
    # Wait: check direction!
    # At step t (backward in game time, x_prev = B q, x_next = A q):
    # In forward game time (from corner x_prev -> x_next), x_next = (A B^{-1}) x_prev,
    # while in backward game time (toward corner x_next -> x_prev), x_prev = (B A^{-1}) x_next,
    # and in q-coordinates: A q_{t-1} = x_t = B q_t => q_{t-1} = (A^{-1} B) q_t!!
    name, R_m1, _ = load_monster(0)
    idx = [0, 2, 3]
    A = sp.Matrix(3, 3, lambda a, b: 0 if a == b else sp.Rational(str(R_m1[(1 << idx[a]) | (1 << idx[b]), idx[a]])) - sp.Rational(str(R_m1[1 << idx[b], idx[a]])))
    B = sp.Matrix(3, 3, lambda a, b: 0 if a == b else sp.Rational(str(R_m1[(1 << idx[a]) | (1 << idx[b]), idx[a]])) - sp.Integer(1))
    T = A.inv() * B  # q_{prev} = T q_{curr}
    T_np = np.array(T.evalf(), dtype=np.float64)
    eigs_T = np.linalg.eigvals(T_np)
    print(f"\n  Monster_1 {{1,3,4}} exact q-map T = A^{{-1}} B eigenvalues: {np.round(eigs_T, 5)}")
    # Check if there exists q >= 0, q != 0 such that T^k q >= 0 for k = 0..K!
    # Using scipy linprog to maximize sum(q) s.t. q >= 0, sum(q) <= 1, T^k q >= 0 for k=0..K!
    from scipy.optimize import linprog
    M_pow = np.eye(3)
    rows = []
    for k in range(1, 20):
        M_pow = T_np @ M_pow
        rows.append(-M_pow)  # -T^k q <= 0
        A_ub = np.vstack(rows)
        b_ub = np.zeros(A_ub.shape[0])
        res = linprog(c=-np.ones(3), A_ub=A_ub, b_ub=b_ub, A_eq=[[1, 1, 1]], b_eq=[1.0], bounds=[(0, None)] * 3, method="highs")
        if not res.success:
            print(f"  [VERIFIED!] T = A^{{-1}} B positive cone collapses at k = {k}: intersection_{{j=0}}^{k} T^{{-j}} R^3_+ = {{0}}!")
            break
    else:
        print("  T = A^{-1} B has a non-trivial invariant positive ray (checking T^{-1} too...)")

    # Also check the OTHER direction T_inv = B^{-1} A (forward game time q_{t+1} = T_inv q_t)!
    Tinv_np = np.linalg.inv(T_np)
    M_pow = np.eye(3)
    rows = []
    for k in range(1, 25):
        M_pow = Tinv_np @ M_pow
        rows.append(-M_pow)
        A_ub = np.vstack(rows)
        b_ub = np.zeros(A_ub.shape[0])
        res = linprog(c=-np.ones(3), A_ub=A_ub, b_ub=b_ub, A_eq=[[1, 1, 1]], b_eq=[1.0], bounds=[(0, None)] * 3, method="highs")
        if not res.success:
            print(f"  [VERIFIED!] T^{{-1}} = B^{{-1}} A positive cone collapses at k = {k}: intersection_{{j=0}}^{k} (T^{{-1}})^{{-j}} R^3_+ = {{0}}!")
            break
    else:
        print(f"  T^{{-1}} = B^{{-1}} A STILL has a positive vector at k=24: q={np.round(res.x, 5)}")


if __name__ == "__main__":
    R72 = build_chatgpt_7_2_game()
    check_game_properties(R72, "ChatGPT_7.2_Zero2PSaddles")
    verify_cone_cutting_and_invariants()
    solve_nonperiodic_slsqp(R72, H=24, n_restarts=4, label="ChatGPT_7.2")
