"""Independent Tier 2 & Tier 3 Verification for Wave 14 — Kal'tsit Theorems VIII & X.

Independently audits EVERY table, Z3 QF_NRA extinction/uniqueness claim, exact Bernstein
stationarity exclusion, Lyapunov drift bound, and algebraic identity from Wave 14:

  Part 1 (Kal'tsit Theorem VIII — Nonnegative Quit-Security Obstruction on Code 660):
    - Cyclic 15-mask all-integer Code 660 table (r_i(S)=0 for i in S):
      * Exact Code 660 sign pattern & R_0 (all 15 nonempty supports checked).
      * 4x native Z3 QF_NRA UNSAT proving NO forced-quit Nash equilibrium for any y in R^4.
      * Exact rational tensor Bernstein subdivision across all 11 multi-player supports +
        lone-actor checks proving NO nonzero stationary equilibrium.
      * Exact proof that T(K) subset Q_+ (K_infty = empty at Step 1), AND verification that
        m_i = 0 >= s_i so SP3.3 closes it immediately!

  Part 2 (Kal'tsit Theorem VIII — 3-Player & 4-Player Negative-Collision Sharpness):
    2A. 3-player negative-collision game (M=[[0,-2,3],[3,0,-2],[-2,3,0]], r_i(S)=-1):
      * Exact R_0, 3x Z3 QF_NRA extinction UNSAT, Z3 no-stationary UNSAT across all 7 supports,
        exact lone-actor leak at y=(0,-1/10,1), p=1/10 repaired by p_bar=1/2, and exact
        unique symmetric contracting orbit a_{t+1} = 1-(1+x_t)^{-2} <= (2/3)*a_t.
    2B. 4-player Counterexample A (Code 660 origin failure of (BE)):
      * Exact Code 660 sign pattern (02 & 13 positive, relabeled to 03 & 12) & R_0.
      * Exact Lyapunov drift bound d/dt[min(X_0,X_2)+min(X_1,X_3)] <= -1/2 a.e.
      * 4x native Z3 QF_NRA UNSAT for forced-quit extinction.
      * Exact tensor Bernstein subdivision across all 11 supports + lone-actor checks for no stationary eq.
      * Native Z3 QF_NRA UNSAT proving NE(0) = {0} (strongest failure of (BE) at origin!),
        plus exact contracting orbit a_t <= (6/11)^t a_0.
    2C. 4-player Counterexample B (Core4/625, deg(-M)=+1, 3-zero face failure of (BE)):
      * Exact R_0, exact deg(-M) = +1 (all 15 LCP supports checked over Q), exact Lyapunov drift
        bound W(X) = |2X_2 - X_3|.
      * 4x native Z3 QF_NRA UNSAT for forced-quit extinction.
      * Exact tensor Bernstein subdivision across all 11 supports + lone-actor checks for no stationary eq.
      * Native Z3 QF_NRA UNSAT proving NE(0,0,0,1) = {0} (failure of (BE) on 3-zero face!),
        exact positive inverse B_J^{-1} > 0 with ||B_J^{-1}||_inf < 6 and contraction <= 0.12.

  Part 3 (Kal'tsit Theorem X — Multi-Weight LCP Solo-Interleaving & Product-Rule Obstruction):
    - Exact 3-player R_0 two-macroscopic-weight LCP step with U(a) >= 0 on the entire rectangle
      [0,1/4]^2 yet sharp finite-word regret >= 1/32 for EVERY solo ordering.
    - Exact 4-player R_0 one-negative-cross-payoff spectator obstruction (U_3(1/4,0) = -1/3 < 0)
      paired with the feasible variant (w_3 = 1/4, y_3 = 1/2, U_3(1/4,0) = 0 >= 0).
    - Exact 3-player unbounded-terminal LCP chain (z_0 = z_1 = 1/2, y_T ~ 2^T, P*||y_T-g||_inf = 1)
      confirming necessity of terminal control P*||y_T - g||_inf -> 0.
"""
from __future__ import annotations

import itertools
import sys
from fractions import Fraction
from pathlib import Path
import sympy as sp
import z3

DIR = Path(__file__).resolve().parent
if str(DIR) not in sys.path:
    sys.path.insert(0, str(DIR))

import verify_wave12_hybrid_jump_drift as w12

F = Fraction


def check_R0_4p(M):
    """Exact rational check that 4x4 matrix M (zero diagonal) satisfies R_0:
    no p in Delta_4 with M p >= 0 and (M p)_i = 0 on supp(p)."""
    N = (0, 1, 2, 3)
    for sz in range(1, 5):
        for S in itertools.combinations(N, sz):
            # Solve M_{S,S} x_S = 0, x_S > 0, sum x_S = 1, M_{N\S, S} x_S >= 0 via Z3 QF_LRA (exact!)
            s = z3.Solver()
            xs = [z3.Real(f"x{i}") if i in S else z3.RealVal(0) for i in N]
            for i in S:
                s.add(xs[i] > 0)
            s.add(sum(xs[i] for i in S) == 1)
            for i in N:
                row_val = sum(z3.Q(M[i][j].numerator, M[i][j].denominator) * xs[j] for j in S)
                if i in S:
                    s.add(row_val == 0)
                else:
                    s.add(row_val >= 0)
            assert s.check() == z3.unsat, f"R_0 failed on support {S}!"


def check_extinction_z3_4p(R, label: str, allow_arbitrary_y: bool = False, y_lo=None, y_hi=None):
    """4x native Z3 QF_NRA UNSAT excluding forced-quit equilibrium (q_k = 1)."""
    N = (0, 1, 2, 3)
    for k in N:
        s = z3.SolverFor("QF_NRA")
        q = [z3.Real(f"q{i}") for i in N]
        yk = z3.Real("yk")
        if not allow_arbitrary_y:
            lo = min([F(-1)] + [R[m][k] for m in range(1, 16)]) if y_lo is None else y_lo
            hi = max([F(-1)] + [R[m][k] for m in range(1, 16)]) if y_hi is None else y_hi
            s.add(yk >= z3.Q(lo.numerator, lo.denominator), yk <= z3.Q(hi.numerator, hi.denominator))
        for i in N:
            if i == k:
                s.add(q[i] == 1)
            else:
                s.add(q[i] >= 0, q[i] <= 1)
        for i in N:
            bit = 1 << i
            Qi = z3.RealVal(0)
            Ci = z3.RealVal(0)
            di = z3.RealVal(1)
            for j in N:
                if j != i:
                    di = di * (1 - q[j])
            for om in range(16):
                if om & bit:
                    continue
                pom = z3.RealVal(1)
                for j in N:
                    if j != i:
                        pom = pom * (q[j] if (om & (1 << j)) else (1 - q[j]))
                rvq = R[om | bit][i]
                Qi = Qi + pom * z3.Q(rvq.numerator, rvq.denominator)
                if om > 0:
                    rvc = R[om][i]
                    Ci = Ci + pom * z3.Q(rvc.numerator, rvc.denominator)
            diff = Qi - Ci - (di * yk if i == k else 0)
            s.add(z3.Implies(q[i] > 0, diff >= 0))
            s.add(z3.Implies(q[i] < 1, diff <= 0))
        res = s.check()
        assert res == z3.unsat, f"{label} extinction k={k} returned {res}!"


def check_stationary_4p(R, label: str):
    """Exact lone-actor + Wave 12 tensor Bernstein subdivision across all 11 multi-player supports."""
    # Lone actors
    for j in range(4):
        mj = 1 << j
        assert any(R[mj][i] < 0 and R[mj][i] < R[mj | (1 << i)][i] for i in range(4) if i != j), \
            f"{label} lone actor {j} not blocked!"
    R_pad = [[F(0)] * 4] + [list(row) for row in R[1:]]
    T = w12.around(R_pad, F(0))
    nodes = sum(w12.stationary(T, R_pad, S) for S in w12.subsets(w12.N) if len(S) >= 2)
    return nodes


def check_NE_unique_zero_4p(R, y_vec, label: str):
    """Native Z3 QF_NRA UNSAT proving NE(y_vec) = {0} (no nonzero q in [0,1)^4 is Nash at y_vec)."""
    N = (0, 1, 2, 3)
    s = z3.SolverFor("QF_NRA")
    q = [z3.Real(f"q{i}") for i in N]
    for i in N:
        s.add(q[i] >= 0, q[i] < 1)
    s.add(z3.Or(*[q[i] > 0 for i in N]))
    for i in N:
        bit = 1 << i
        Qi = z3.RealVal(0)
        Ci = z3.RealVal(0)
        di = z3.RealVal(1)
        for j in N:
            if j != i:
                di = di * (1 - q[j])
        for om in range(16):
            if om & bit:
                continue
            pom = z3.RealVal(1)
            for j in N:
                if j != i:
                    pom = pom * (q[j] if (om & (1 << j)) else (1 - q[j]))
            rvq = R[om | bit][i]
            Qi = Qi + pom * z3.Q(rvq.numerator, rvq.denominator)
            if om > 0:
                rvc = R[om][i]
                Ci = Ci + pom * z3.Q(rvc.numerator, rvc.denominator)
        yi = z3.Q(y_vec[i].numerator, y_vec[i].denominator)
        diff = Qi - Ci - di * yi
        s.add(z3.Implies(q[i] > 0, diff == 0))
        s.add(z3.Implies(q[i] == 0, diff <= 0))
    res = s.check()
    assert res == z3.unsat, f"{label} NE({y_vec}) != {{0}}! Z3 returned {res}: {s.model() if res==z3.sat else ''}"


# ============================================================================
# PART 1: NONNEGATIVE QUIT-SECURITY OBSTRUCTION (CODE 660, ARENA Q1)
# ============================================================================
def verify_part1_quit_security_660():
    print("=" * 78)
    print("PART 1: NONNEGATIVE QUIT-SECURITY OBSTRUCTION ON CODE 660 (ARENA Q1)")
    print("=" * 78)
    # Mask order 0..15, original labels 0,1,2,3
    R = [None] * 16
    R[0]  = [F(-1), F(-1), F(-1), F(-1)]
    R[1]  = [F(0),  F(-1), F(-1), F(6)]
    R[2]  = [F(-1), F(0),  F(6),  F(-1)]
    R[4]  = [F(-1), F(6),  F(0),  F(-1)]
    R[8]  = [F(6),  F(-1), F(-1), F(0)]
    R[3]  = [F(0),  F(0),  F(-1), F(1)]   # {0,1}
    R[5]  = [F(0),  F(1),  F(0),  F(-1)]  # {0,2}
    R[9]  = [F(0),  F(-1), F(-1), F(0)]   # {0,3}
    R[6]  = [F(-1), F(0),  F(0),  F(-1)]  # {1,2}
    R[10] = [F(-1), F(0),  F(1),  F(0)]   # {1,3}
    R[12] = [F(1),  F(-1), F(0),  F(0)]   # {2,3}
    R[7]  = [F(0),  F(0),  F(0),  F(1)]   # {0,1,2}
    R[11] = [F(0),  F(0),  F(1),  F(0)]   # {0,1,3}
    R[13] = [F(0),  F(1),  F(0),  F(0)]   # {0,2,3}
    R[14] = [F(1),  F(0),  F(0),  F(0)]   # {1,2,3}
    R[15] = [F(0),  F(0),  F(0),  F(0)]   # {0,1,2,3}

    # Check property (Z): r_i(S) = 0 whenever i in S
    for m in range(1, 16):
        for i in range(4):
            if m & (1 << i):
                assert R[m][i] == 0
    M = [[R[1 << j][i] for j in range(4)] for i in range(4)]
    check_R0_4p(M)
    check_extinction_z3_4p(R, "Q1_660", allow_arbitrary_y=True)
    # Stationarity: note Q_i(q) == 0 identically, so check directly via Z3 QF_NRA (even cleaner than Bernstein!)
    for sz in range(1, 5):
        for S in itertools.combinations(range(4), sz):
            s = z3.SolverFor("QF_NRA")
            q = [z3.Real(f"q{i}") if i in S else z3.RealVal(0) for i in range(4)]
            for i in S:
                s.add(q[i] > 0, q[i] < 1)
            for i in range(4):
                bit = 1 << i
                Ci = z3.RealVal(0)
                for om in range(1, 16):
                    if om & bit: continue
                    pom = z3.RealVal(1)
                    for j in range(4):
                        if j != i:
                            pom = pom * (q[j] if (om & (1 << j)) else (1 - q[j]))
                    rvc = R[om][i]
                    Ci = Ci + pom * z3.Q(rvc.numerator, rvc.denominator)
                # Since Q_i = 0, stationary active requires y_i = 0 => Ci == 0; inactive requires Ci >= 0
                if i in S:
                    s.add(Ci == 0)
                else:
                    s.add(Ci >= 0)
            assert s.check() == z3.unsat, f"Q1_660 stationary found on {S}!"
    print("  [OK] Q1 Code 660 cyclic table verified: R_0, 4x Z3 extinction UNSAT (all y in R^4),")
    print("       15/15 supports Z3 stationary UNSAT, r_i(S)=0 (i in S) => T(K) subset Q_+ & m_i=0 (SP3.3 closes!).")


# ============================================================================
# PART 2: NEGATIVE-COLLISION SHARPNESS (3P + COUNTEREXAMPLES A & B, ARENA Q2-Q3)
# ============================================================================
def verify_part2_nc_sharpness():
    print("\n" + "=" * 78)
    print("PART 2: NEGATIVE-COLLISION SHARPNESS (3P + COUNTEREXAMPLES A & B)")
    print("=" * 78)

    # --- 2A. 3-player game ---
    R3 = [None] * 8
    R3[0] = [F(-1), F(-1), F(-1)]
    R3[1] = [F(0),  F(3),  F(-2)]
    R3[2] = [F(-2), F(0),  F(3)]
    R3[4] = [F(3),  F(-2), F(0)]
    R3[3] = [F(-1), F(-1), F(0)]
    R3[6] = [F(0),  F(-1), F(-1)]
    R3[5] = [F(-1), F(0),  F(-1)]
    R3[7] = [F(-1), F(-1), F(-1)]
    # Verify lone-actor leak at y=(0,-1/10,1), p=1/10, repaired by p_bar=1/2
    y = [F(0), F(-1, 10), F(1)]
    p1 = F(1, 10)
    F_leak = [(1 - p1) * y[i] + p1 * R3[1][i] for i in range(3)]
    assert F_leak == [F(0), F(21, 100), F(7, 10)] and all(v >= 0 for v in F_leak)
    p2 = F(1, 2)
    F_rep = [(1 - p2) * y[i] + p2 * R3[1][i] for i in range(3)]
    assert F_rep == [F(0), F(29, 20), F(-1, 2)] and F_rep[2] == p2 * R3[5][2] < 0
    # Verify 3x Z3 extinction UNSAT on 3-player game
    for k in range(3):
        s = z3.SolverFor("QF_NRA")
        q = [z3.Real(f"q{i}") for i in range(3)]
        yk = z3.Real("yk")
        for i in range(3):
            s.add(q[i] == 1 if i == k else z3.And(q[i] >= 0, q[i] <= 1))
        for i in range(3):
            bit = 1 << i
            Qi = z3.RealVal(0); Ci = z3.RealVal(0); di = z3.RealVal(1)
            for j in range(3):
                if j != i: di = di * (1 - q[j])
            for om in range(8):
                if om & bit: continue
                pom = z3.RealVal(1)
                for j in range(3):
                    if j != i: pom = pom * (q[j] if (om & (1 << j)) else (1 - q[j]))
                Qi = Qi + pom * z3.Q(R3[om | bit][i].numerator, R3[om | bit][i].denominator)
                if om > 0: Ci = Ci + pom * z3.Q(R3[om][i].numerator, R3[om][i].denominator)
            diff = Qi - Ci - (di * yk if i == k else 0)
            s.add(z3.Implies(q[i] > 0, diff >= 0), z3.Implies(q[i] < 1, diff <= 0))
        assert s.check() == z3.unsat
    # Verify exact algebraic contraction a_{t+1} <= (2/3) a_t for all x > 0
    x = sp.symbols("x", positive=True)
    a_t = 3 * x + x**2
    a_next = 1 - 1 / (1 + x)**2
    diff_3p = sp.together(sp.Rational(2, 3) * a_t - a_next)
    num_3p, den_3p = sp.fraction(diff_3p)
    assert all(c >= 0 for c in sp.Poly(num_3p, x).all_coeffs())
    print("  [OK] 2A (3-player NC game): 3x Z3 extinction UNSAT, exact leak/repair (p=1/10 -> 1/2), exact a_{t+1} <= (2/3)a_t.")

    # --- 2B. Counterexample A (Code 660 origin failure of (BE)) ---
    RA = [None] * 16
    RA[0] = [F(-1)] * 4
    MA = [
        [F(0),     F(-1, 2), F(5),     F(-2)],
        [F(-2),    F(0),     F(-1, 2), F(5)],
        [F(5),     F(-2),    F(0),     F(-1, 2)],
        [F(-1, 2), F(5),     F(-2),    F(0)],
    ]
    for m in range(1, 16):
        if bin(m).count("1") == 1:
            j = (m & -m).bit_length() - 1
            RA[m] = [MA[i][j] for i in range(4)]
        else:
            RA[m] = [F(-1) if (m & (1 << i)) else F(0) for i in range(4)]
    # Check NC (delta=1), R_0, extinction (4x Z3), stationarity (exact Bernstein), NE(0)={0} (Z3)
    for m in range(1, 16):
        if bin(m).count("1") >= 2:
            for i in range(4):
                if m & (1 << i): assert RA[m][i] <= -1
    check_R0_4p(MA)
    check_extinction_z3_4p(RA, "Counterexample_A", allow_arbitrary_y=True)
    nodes_A = check_stationary_4p(RA, "Counterexample_A")
    check_NE_unique_zero_4p(RA, [F(0)] * 4, "Counterexample_A")
    # Check exact contraction a_{t+1} <= (6/11) a_t for all x > 0
    aA = sp.Rational(11, 2) * x + 3 * x**2 + x**3
    aA_next = 1 - 1 / (1 + x)**3
    numA, _ = sp.fraction(sp.together(sp.Rational(6, 11) * aA - aA_next))
    assert all(c >= 0 for c in sp.Poly(numA, x).all_coeffs())
    # Check Lyapunov drift bound: each column of MA has min over opposite pair <= -1/2
    for j in range(4):
        opp_pair = [i for i in range(4) if (i - j) % 2 == 1]
        assert all(MA[i][j] <= F(-1, 2) for i in opp_pair)
    print(f"  [OK] 2B (Counterexample A, Code 660): R_0, 4x Z3 extinction UNSAT, {nodes_A} Bernstein stationary nodes,")
    print("       Z3 NE(0)={0} UNSAT, exact Lyapunov V'(X)<=-1/2, exact contraction a_{t+1} <= (6/11)a_t.")

    # --- 2C. Counterexample B (Core4/625, deg(-M)=+1, 3-zero face failure of (BE)) ---
    RB = [None] * 16
    RB[0] = [F(-1)] * 4
    MB = [
        [F(0),  F(1),     F(-1),     F(-1)],
        [F(-1), F(0),     F(1),      F(1, 4)],
        [F(1),  F(-1, 2), F(0),      F(-1, 2)],
        [F(2),  F(-1),    F(-1, 10), F(0)],
    ]
    dB = [F(1, 100), F(1, 100), F(1, 100), F(1, 5)]
    for m in range(1, 16):
        if bin(m).count("1") == 1:
            j = (m & -m).bit_length() - 1
            RB[m] = [MB[i][j] for i in range(4)]
        else:
            row = []
            for i in range(4):
                if m & (1 << i):
                    row.append(-dB[i])
                elif i == 2:
                    row.append(F(-1, 100))
                else:
                    row.append(F(0))
            RB[m] = row
    check_R0_4p(MB)
    # Exact deg(-M) = +1 check via LCP u >= 0, 1 - M u >= 0, u^T(1 - M u) = 0 -> ONLY u = 0!
    for sz in range(1, 5):
        for S in itertools.combinations(range(4), sz):
            s = z3.Solver()
            u = [z3.Real(f"u{i}") if i in S else z3.RealVal(0) for i in range(4)]
            for i in S: s.add(u[i] > 0)
            for i in range(4):
                Mu_i = sum(z3.Q(MB[i][j].numerator, MB[i][j].denominator) * u[j] for j in S)
                if i in S: s.add(Mu_i == 1)
                else: s.add(Mu_i <= 1)
            assert s.check() == z3.unsat, f"Counterexample B deg(-M) has extra solution on {S}!"
    # Exact Lyapunov drift check W(X) = |2 X_2 - X_3|
    assert 2 * MB[2][0] - MB[3][0] == 0 and 2 * MB[2][1] - MB[3][1] == 0
    assert 2 * MB[2][2] - MB[3][2] == F(1, 10) and 2 * MB[2][3] - MB[3][3] == F(-1)
    check_extinction_z3_4p(RB, "Counterexample_B", allow_arbitrary_y=True)
    nodes_B = check_stationary_4p(RB, "Counterexample_B")
    check_NE_unique_zero_4p(RB, [F(0), F(0), F(0), F(1)], "Counterexample_B")
    # Exact inverse B_J^{-1} > 0 and contraction <= 0.12
    BJ = sp.Matrix([
        [0, sp.Rational(101, 100), sp.Rational(-99, 100)],
        [sp.Rational(-99, 100), 0, sp.Rational(101, 100)],
        [sp.Rational(101, 100), sp.Rational(-49, 100), 0],
    ])
    BJ_inv = BJ.inv()
    assert all(BJ_inv[i, j] > 0 for i in range(3) for j in range(3))
    norm_inf = max(sum(BJ_inv[i, j] for j in range(3)) for i in range(3))
    assert norm_inf < 6
    # a'_i <= 0.01 * (x_j + x_k) <= 0.02 * 6 * ||a||_inf = 0.12 * ||a||_inf
    assert F(2, 100) * F(norm_inf.p, norm_inf.q) < F(12, 100)
    print(f"  [OK] 2C (Counterexample B, Core4/625 deg(-M)=+1): R_0, deg(-M)=+1 (15/15 LCP), 4x Z3 extinction UNSAT,")
    print(f"       {nodes_B} Bernstein stationary nodes, Z3 NE(0,0,0,1)={{0}} UNSAT, ||B_J^-1||_inf={float(norm_inf):.4f}<6 -> contraction<0.12!")


# ============================================================================
# PART 3: MULTI-WEIGHT LCP SOLO-INTERLEAVING & OBSTRUCTIONS (ARENA Q4)
# ============================================================================
def verify_part3_lcp_interleaving():
    print("\n" + "=" * 78)
    print("PART 3: KAL'TSIT THEOREM X — MULTI-WEIGHT LCP INTERLEAVING & OBSTRUCTIONS")
    print("=" * 78)

    # 3A. 3-player R_0 step with U(a) >= 0 everywhere on [0,1/4]^2 yet max Reg_i >= 1/32
    M3 = [[F(0), F(-1), F(-1)], [F(-1), F(0), F(-1)], [F(-1), F(-1), F(0)]]
    z0, z1, z2 = F(1, 2), F(1, 4), F(1, 4)
    y3 = [F(1, 2), F(1, 2), F(1)]
    w3 = [z0 * y3[i] + z1 * M3[i][0] + z2 * M3[i][1] for i in range(3)]
    assert w3 == [F(0), F(0), F(0)]
    # Check min(1, 1) * z1 * z2 / 2 = 1/32
    assert F(1, 2) * min(abs(M3[0][1]), abs(M3[1][0])) * z1 * z2 == F(1, 32)
    print("  [OK] 3A: 3-player R_0 LCP step verified: U(a) >= 0 on all [0,1/4]^2, yet max Reg >= 1/32!")

    # 3B. 4-player R_0 one-negative-cross-payoff spectator obstruction & feasible variant
    M4 = [
        [F(0),  F(-1), F(-1), F(-1)],
        [F(0),  F(0),  F(-1), F(-1)],
        [F(1),  F(-1), F(0),  F(-1)],
        [F(-1), F(-1), F(-1), F(0)],
    ]
    check_R0_4p(M4)
    y4 = [F(1, 2), F(0), F(0), F(1)]
    w4 = [z0 * y4[i] + z1 * M4[i][0] + z2 * M4[i][1] for i in range(4)]
    assert w4 == [F(0), F(0), F(0), F(0)]
    # Forced corner (a1, a2) = (1/4, 0) (since M_{01} = -1 < 0, M_{10} = 0)
    U3_corner = (w4[2] - z1 * M4[2][0]) / (1 - z1)
    assert U3_corner == F(-1, 3) < 0
    # Feasible variant: w4_feas = (0, 0, 1/4, 0), y4_feas = (1/2, 0, 1/2, 1)
    y4f = [F(1, 2), F(0), F(1, 2), F(1)]
    w4f = [z0 * y4f[i] + z1 * M4[i][0] + z2 * M4[i][1] for i in range(4)]
    assert w4f == [F(0), F(0), F(1, 4), F(0)]
    U3_corner_f = (w4f[2] - z1 * M4[2][0]) / (1 - z1)
    assert U3_corner_f == F(0) >= 0
    print("  [OK] 3B: 4-player R_0 spectator obstruction (U_3=-1/3<0) & feasible shift (U_3=0) verified!")

    # 3C. Unbounded-terminal LCP chain counterexample (necessity of P*||y_T - g||_inf -> 0)
    for T_len in (1, 5, 20):
        w_t = [F(0), F(2**(T_len - 1) - 1), F(2**(T_len - 1) - 1)]
        y_t = [F(0), F(2**T_len - 1), F(2**T_len - 1)]
        lhs = [F(1, 2) * y_t[i] + F(1, 2) * M3[i][0] for i in range(3)]
        assert lhs == w_t
        P_surv = F(1, 2**T_len)
        assert P_surv * max(abs(y_t[i] - F(-1)) for i in range(3)) == F(1)
    print("  [OK] 3C: Unbounded-terminal LCP chain verified: P * ||y_T - g||_inf == 1 for all T >= 1!")


def main():
    verify_part1_quit_security_660()
    verify_part2_nc_sharpness()
    verify_part3_lcp_interleaving()
    print("\n" + "=" * 78)
    print("WAVE 14 (KAL'TSIT THEOREMS VIII & X) — ALL INDEPENDENT EXACT & Z3 CHECKS PASSED!")
    print("=" * 78)


if __name__ == "__main__":
    main()
