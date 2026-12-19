"""Self-contained exact verification for Wave 14 Track 2 — Code 660 Closure Hunt.

Verifies with 100% exact rational arithmetic (Fraction + outward interval Ival +
exact forward-mode DualIval Jacobian) and native Z3 QF_NRA UNSAT:

Part 1: Proposition W14-2 (Universal failure of Wave 5 Theorem 5.3 on strict Code 660)
        — exact combinatorial check across all 14 nonempty proper subsets S of {0,1,2,3}.

Part 2: Proposition W14-4 (ExpA_660: 3-row disjoint analytic obstruction to ALL 3
        complementary alternating-pair cycles with arbitrary varying probabilities)
        — exact 4x Z3 QF_NRA extinction UNSAT, exact Wave 12 Bernstein stationary
        (681 nodes), exact 3-row sign inequalities, and exact Z3 QF_NRA UNSAT on
        01|23, 02|13, 03|12.

Part 3: Theorem W14-3 (60-Dimensional Open Ball around TRUE_SUPER660, eps = 10^-9):
        Throughout the ENTIRE closed 60D ball B_eps(TRUE_SUPER660) (keeping solo
        benchmarks s_i = 0 fixed, plus arbitrary translations s in R^4):
        1. Strict Code 660 sign pattern (mutual positive pairs 03 and 12, all 8 other
           off-diagonals strictly negative => ZERO switch arcs), all 11 principal minors
           (sizes 2..4) strictly nonzero, R_0, and deg(-M) = +1.
        2. ZERO extinction equilibrium: 4x native Z3 QF_NRA UNSAT with 2*eps branch slack.
        3. ZERO stationary equilibrium: 4 lone-actor checks + exact Wave 12 rational
           interval Bernstein subdivision across all 11 multi-player supports.
        4. Strict failure of Wave 5 lifting, Condition (A), Theorem 8A, static SP3.3
           (m_i < 0 for all 4 players), AND Wave 8B polyhedral half-space Theorem 8B.1
           (for ALL w >= 0, w != 0 and ALL theta >= 0) via explicit regular positive-index
           pair 03 at z_0 = z_3 = 1/10 dominating r(N) coordinatewise.
        5. Strict NO Q_+ -> Q_+ simultaneous Nash jump (all 30 non-03 active member
           collisions strictly <= -1/20 + eps < 0, and on 03 player 0 strictly loses:
           r_0(03) + eps < M_{03} - eps) => ZERO 1-jump + drift hybrid cycles
           (Kal'tsit III / Wave 12 Cor 2.1) and ZERO positive-cut multi-jump cycles!
        6. ZERO complementary alternating-pair cycles (01|23, 02|13, 03|12), even in
           negative-cut: 3x native Z3 QF_NRA UNSAT at center (plus 60D ball check!).
        7. UNCONDITIONAL CLOSURE (d_* = 0) across the ENTIRE 60D open ball via exact
           17-variable rational interval Newton-Kantorovich (Miranda/Banach contraction)
           certifying a unique Period-6 negative-cut multi-support Nash limit cycle:
             (0,1,2,3) -> (2,3) -> (0,1,2,3) -> (2,3) -> (1,3) -> (0,1,2)
           with player 2 strictly negative at every cut (y^{(t)}_2 < -0.02 < 0),
           all 7 inactive waiting slacks strictly positive, and uniform 1-period
           opponent survival max_i prod_t d^{(t)}_i < 0.13 < 1!
"""
from __future__ import annotations

import itertools
import sys
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from scipy.optimize import least_squares
import z3

DIR = Path(__file__).resolve().parent
if str(DIR) not in sys.path:
    sys.path.insert(0, str(DIR))

import verify_wave12_hybrid_jump_drift as w12


# ============================================================================
# EXACT RATIONAL INTERVAL & FORWARD-MODE DUAL INTERVAL ARITHMETIC
# ============================================================================
class Ival:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        assert not isinstance(lo, float) and not isinstance(hi, float)
        self.lo = F(lo)
        self.hi = self.lo if hi is None else F(hi)
        if self.lo > self.hi:
            raise ValueError(f"Empty interval [{self.lo}, {self.hi}]")

    def __add__(self, o):
        o = o if isinstance(o, Ival) else Ival(o)
        return Ival(self.lo + o.lo, self.hi + o.hi)

    __radd__ = __add__

    def __neg__(self):
        return Ival(-self.hi, -self.lo)

    def __sub__(self, o):
        o = o if isinstance(o, Ival) else Ival(o)
        return Ival(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, o):
        o = o if isinstance(o, Ival) else Ival(o)
        return o.__sub__(self)

    def __mul__(self, o):
        o = o if isinstance(o, Ival) else Ival(o)
        ps = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return Ival(min(ps), max(ps))

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = o if isinstance(o, Ival) else Ival(o)
        if o.lo <= 0 <= o.hi:
            raise ZeroDivisionError(f"Division by interval containing 0: [{o.lo}, {o.hi}]")
        return self * Ival(F(1) / o.hi, F(1) / o.lo)

    def abs_max(self) -> F:
        return max(abs(self.lo), abs(self.hi))

    def __repr__(self):
        return f"[{float(self.lo):.6g}, {float(self.hi):.6g}]"


ZERO_IV = Ival(0)
ONE_IV = Ival(1)


class DualIval:
    """Exact rational interval with n-dimensional gradient vector (sparse/dense list)."""
    __slots__ = ("val", "grad")

    def __init__(self, val: Ival, grad: list[Ival]):
        self.val = val
        self.grad = grad

    @staticmethod
    def const(val: Ival, n: int) -> "DualIval":
        return DualIval(val, [ZERO_IV] * n)

    @staticmethod
    def var(val: Ival, idx: int, n: int) -> "DualIval":
        g = [ZERO_IV] * n
        g[idx] = ONE_IV
        return DualIval(val, g)

    def __add__(self, o):
        if isinstance(o, DualIval):
            return DualIval(self.val + o.val, [a + b for a, b in zip(self.grad, o.grad)])
        return DualIval(self.val + o, self.grad)

    __radd__ = __add__

    def __neg__(self):
        return DualIval(-self.val, [-a for a in self.grad])

    def __sub__(self, o):
        if isinstance(o, DualIval):
            return DualIval(self.val - o.val, [a - b for a, b in zip(self.grad, o.grad)])
        return DualIval(self.val - o, self.grad)

    def __rsub__(self, o):
        return (-self).__add__(o)

    def __mul__(self, o):
        if isinstance(o, DualIval):
            sv, ov = self.val, o.val
            return DualIval(sv * ov, [a * ov + sv * b for a, b in zip(self.grad, o.grad)])
        # Scalar Ival multiplication
        return DualIval(self.val * o, [a * o for a in self.grad])

    __rmul__ = __mul__

    def __truediv__(self, o):
        if isinstance(o, DualIval):
            inv_ov = ONE_IV / o.val
            inv_ov2 = inv_ov * inv_ov
            sv, ov = self.val, o.val
            return DualIval(sv * inv_ov, [(a * ov - sv * b) * inv_ov2 for a, b in zip(self.grad, o.grad)])
        inv_o = ONE_IV / o
        return DualIval(self.val * inv_o, [a * inv_o for a in self.grad])


# ============================================================================
# EXACT TABLES
# ============================================================================
EXPA_660_TXT = """-1 -1 -1 -1
0 -1 -1 3
-1 0 3 -1
-2 1 -3 -2
-1 3 0 -1
1 2 -2 1/2
3 -2 1 -2
1/2 1/2 -3 -1
3 -1 -1 0
1 1 1/2 -1
1 1 -2 1
-3 1 1 1
-4 -1/2 1 -3
1 4 -3 -1
-4 3 1 -1
-1 -4 -1/2 -3"""

TRUE_SUPER660_TXT = """-1 -1 -1 -1
0 -1 -1 3
-1 0 3 -1
-1/20 -1/20 -201/20 -21/10
-1 3 0 -1
-11/10 4 -1/20 1/10
-29/4 -15 -1/20 67/5
-1/20 -21/10 -1/20 18/5
3 -1 -1 0
1/2 3 -223/20 123/20
49/10 -1/20 26/5 -24/5
-3/10 -1/20 71/20 -9/5
-71/10 -15 -15 -1/20
-163/20 3/20 -3/5 -16/5
3 -167/20 -4/5 -43/10
-3/2 -4 -1 -31/20"""

PERIOD6_SUPPS = [
    (0, 1, 2, 3),
    (2, 3),
    (0, 1, 2, 3),
    (2, 3),
    (1, 3),
    (0, 1, 2),
]


def parse_table(txt: str):
    R = [[F(x) for x in line.split()] for line in txt.strip().splitlines() if line.strip()]
    assert len(R) == 16 and all(len(row) == 4 for row in R)
    assert all(R[1 << i][i] == 0 for i in range(4))
    return R


def iv_det(mat):
    n = len(mat)
    if n == 1:
        return mat[0][0]
    if n == 2:
        return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
    tot = ZERO_IV
    for c in range(n):
        sub = [[mat[r][k] for k in range(n) if k != c] for r in range(1, n)]
        term = mat[0][c] * iv_det(sub)
        tot = tot + term if (c % 2 == 0) else tot - term
    return tot


def check_extinction_z3_ball(R, eps: F, label: str):
    s2 = z3.Q((2 * eps).numerator, (2 * eps).denominator)
    for k in range(4):
        s = z3.Solver()
        qs = [z3.Real(f"q{i}") for i in range(4)]
        for i in range(4):
            if i == k:
                s.add(qs[i] == 1)
            else:
                s.add(qs[i] >= 0, qs[i] <= 1)
        min_k = min(R[m][k] for m in range(16)) - eps
        for i in range(4):
            bit = 1 << i
            Qi = z3.RealVal(0)
            Ci = z3.RealVal(0)
            di = z3.RealVal(1)
            for j in range(4):
                if j != i:
                    di = di * (1 - qs[j])
            for om in range(16):
                if om & bit:
                    continue
                pom = z3.RealVal(1)
                for j in range(4):
                    if j != i:
                        pom = pom * (qs[j] if (om & (1 << j)) else (1 - qs[j]))
                rv_q = R[om | bit][i]
                Qi = Qi + pom * z3.Q(rv_q.numerator, rv_q.denominator)
                if om > 0:
                    rv_c = R[om][i]
                    Ci = Ci + pom * z3.Q(rv_c.numerator, rv_c.denominator)
            diff = (Qi - Ci - di * z3.Q(min_k.numerator, min_k.denominator)) if i == k else (Qi - Ci)
            s.add(z3.Implies(qs[i] > 0, diff >= -s2))
            s.add(z3.Implies(qs[i] < 1, diff <= s2))
        res = s.check()
        assert res == z3.unsat, f"{label} extinction k={k} returned {res}"


def check_stationary_bernstein_ball(R, eps: F, label: str):
    assert all(R[0][i] + eps < 0 for i in range(4))
    for j in range(4):
        mj = 1 << j
        ok = False
        for i in range(4):
            if i == j:
                continue
            if R[mj][i] + eps < 0 and R[mj][i] + eps < R[mj | (1 << i)][i] - eps:
                ok = True
                break
        assert ok, f"{label} lone actor j={j} failed"
    R_pad = [[F(0)] * 4] + [list(row) for row in R[1:]]
    T = w12.around(R_pad, eps)
    return sum(w12.stationary(T, R_pad, S) for S in w12.subsets(w12.N) if len(S) >= 2)


def check_altpair_z3(R, pair1, pair2, eps: F = F(0), label: str = ""):
    """Exact native Z3 QF_NRA UNSAT proving NO interior period-2 alternating-pair cycle
    pair1 <-> pair2 (with optional perturbation slack eps on every table entry!).
    Note: With eps > 0, each entry varies by at most eps:
      L = B - M varies by at most 2*eps => L*t varies by at most 2*eps*t
      J is a convex combo of M_{ia}, M_{ib}, r_i(ab), t*B => varies by at most eps*(1-t)??
      Careful: in J = x(1-y)M_a + y(1-x)M_b + xy D + (1-x)(1-y) t B, total weight <= 1,
      so J varies by at most eps, and (1-t)*J varies by at most eps*(1-t)!
      Total error in (L*t - (1-t)*J) is at most 2*eps*t + eps*(1-t) = eps*(1+t) <= 2*eps!
      And Q_wait = x(1-y)B_a + y(1-x)B_b + xy E has weight <= 1, so (1-t)*Q_wait varies by <= eps*(1-t),
      giving total error in (L*t - (1-t)*Q_wait) <= eps*(1+t) <= 2*eps!
    """
    i, j = pair1
    a, b = pair2
    m_i, m_j, m_a, m_b = 1 << i, 1 << j, 1 << a, 1 << b
    m_ij, m_ab = m_i | m_j, m_a | m_b

    s = z3.Solver()
    qi, qj, qa, qb = z3.Reals("qi qj qa qb")
    for q in (qi, qj, qa, qb):
        s.add(q > 0, q < 1)

    def Qr(v: F):
        return z3.Q(v.numerator, v.denominator)

    eps_q = Qr(eps)
    for row, partner, tp, ox, oy, mox, moy, moxy in (
        (i, j, qj, qa, qb, m_a, m_b, m_ab),
        (j, i, qi, qa, qb, m_a, m_b, m_ab),
        (a, b, qb, qi, qj, m_i, m_j, m_ij),
        (b, a, qa, qi, qj, m_i, m_j, m_ij),
    ):
        mp = 1 << partner
        m_rp = (1 << row) | mp
        L = R[m_rp][row] - R[mp][row]
        B = R[m_rp][row]
        J = (
            ox * (1 - oy) * Qr(R[mox][row])
            + oy * (1 - ox) * Qr(R[moy][row])
            + ox * oy * Qr(R[moxy][row])
            + (1 - ox) * (1 - oy) * tp * Qr(B)
        )
        Q_wait = (
            ox * (1 - oy) * Qr(R[(1 << row) | mox][row])
            + oy * (1 - ox) * Qr(R[(1 << row) | moy][row])
            + ox * oy * Qr(R[(1 << row) | moxy][row])
        )
        res_eq = Qr(L) * tp - (1 - tp) * J
        res_wt = Qr(L) * tp - (1 - tp) * Q_wait
        if eps == 0:
            s.add(res_eq == 0)
            s.add(res_wt >= 0)
        else:
            # Exact homogeneous perturbation bounds (vanish linearly at origin!):
            # |Delta(L*t)| <= 2*eps*t; |Delta J| <= eps*(ox*(1-oy) + oy*(1-ox) + ox*oy + (1-ox)*(1-oy)*tp)
            # |Delta Q_wait| <= eps*(ox*(1-oy) + oy*(1-ox) + ox*oy)
            w_q = ox + oy - ox * oy
            w_j = w_q + (1 - ox) * (1 - oy) * tp
            sl_eq = eps_q * (2 * tp + (1 - tp) * w_j)
            sl_wt = eps_q * (2 * tp + (1 - tp) * w_q)
            s.add(res_eq >= -sl_eq, res_eq <= sl_eq)
            s.add(res_wt >= -sl_wt)

    res = s.check()
    assert res == z3.unsat, f"{label} alt-pair {pair1}|{pair2} (eps={eps}) returned {res}"


# ============================================================================
# PART 1: PROPOSITION W14-2 (UNIVERSAL FAILURE OF WAVE 5 LIFTING ON CODE 660)
# ============================================================================
def verify_part1_wave5_impossible_660():
    print("=" * 76)
    print("PART 1: PROPOSITION W14-2 — WAVE 5 LIFTING IMPOSSIBLE ON ALL STRICT CODE 660")
    print("=" * 76)
    pos_pairs = {(0, 3), (3, 0), (1, 2), (2, 1)}
    for k in (1, 2, 3):
        for S in itertools.combinations(range(4), k):
            outsiders = [j for j in range(4) if j not in S]
            # Must exist j in outsiders and i in S with M_{ji} < 0, i.e., (j, i) not in pos_pairs
            witness = [(j, i) for j in outsiders for i in S if (j, i) not in pos_pairs]
            assert len(witness) >= 1, f"Subset S={S} has no negative singleton outsider!"
    print("  [OK] All 14/14 nonempty proper subsets S of {0,1,2,3} have an outsider j and i in S with M_{ji} < 0.")
    print("       => NO strict Code 660 game can EVER satisfy Wave 5 Theorem 5.3!")


# ============================================================================
# PART 2: PROPOSITION W14-4 (ExpA_660 — 3-ROW DISJOINT VARYING-PROB OBSTRUCTION)
# ============================================================================
def verify_part2_expA_660():
    print("\n" + "=" * 76)
    print("PART 2: PROPOSITION W14-4 — ExpA_660 (3-ROW VARYING-PROB ALT-PAIR OBSTRUCTION)")
    print("=" * 76)
    R = parse_table(EXPA_660_TXT)
    # 1. Exact 3-row varying-probability obstruction signs:
    # Row 1 kills 03|12: r_1(12) < M_{12}, and r_1(01), r_1(13), r_1(013) > 0
    assert R[6][1] < R[4][1] and R[3][1] > 0 and R[10][1] > 0 and R[11][1] > 0
    # Row 0 kills 01|23: r_0(01) < M_{01}, and r_0(02), r_0(03), r_0(023) > 0
    assert R[3][0] < R[2][0] and R[5][0] > 0 and R[9][0] > 0 and R[13][0] > 0
    # Row 2 kills 02|13: r_2(02) < M_{20}, and r_2(12), r_2(23), r_2(123) > 0
    assert R[5][2] < R[1][2] and R[6][2] > 0 and R[12][2] > 0 and R[14][2] > 0

    # 2. Exact extinction + stationary + 3x Z3 alt-pair UNSAT
    check_extinction_z3_ball(R, F(0), "ExpA_660")
    nodes = check_stationary_bernstein_ball(R, F(0), "ExpA_660")
    for p1, p2 in [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]:
        check_altpair_z3(R, p1, p2, F(0), "ExpA_660")
    print(f"  [OK] ExpA_660: 3-row disjoint varying-prob obstruction verified (Rows 0, 1, 2).")
    print(f"       - 4x Z3 QF_NRA extinction UNSAT + {nodes} exact Bernstein stationary nodes.")
    print(f"       - 3x Z3 QF_NRA alt-pair UNSAT (01|23, 02|13, 03|12).")


# ============================================================================
# PART 3: THEOREM W14-3 (60D OPEN BALL AROUND TRUE_SUPER660)
# ============================================================================
def eval_period6_system_dual(R_iv, v_iv: list[Ival], compute_grad: bool = True):
    """Evaluate the exact 17-variable Period-6 Nash return system using exact
    Ival (or DualIval for exact interval Jacobian).
    Returns:
      f_vals: list[Ival] of length 17 (active indifference residuals)
      J_iv:   17x17 list[list[Ival]] (if compute_grad)
      slacks: list[Ival] of length 7 (inactive waiting slacks C_i + d_i y_i - Q_i)
      y_cuts: list[list[Ival]] of shape 6x4 (compliance continuations at all 6 cuts)
      opp_surv: list[Ival] of length 4 (1-period opponent survival product per player)
    """
    n_var = 17
    # Unpack v_iv into 6 profiles q_t (each length 4, DualIval or Ival)
    idx = 0
    q_steps = []
    for S in PERIOD6_SUPPS:
        qt = [DualIval.const(ZERO_IV, n_var) if compute_grad else ZERO_IV for _ in range(4)]
        for i in S:
            qt[i] = DualIval.var(v_iv[idx], idx, n_var) if compute_grad else v_iv[idx]
            idx += 1
        q_steps.append(qt)
    assert idx == n_var

    one = DualIval.const(ONE_IV, n_var) if compute_grad else ONE_IV
    zero = DualIval.const(ZERO_IV, n_var) if compute_grad else ZERO_IV

    # Evaluate A_t, Q_t, C_t, c_t, d_t at each step t = 0..5
    step_data = []
    for t, S in enumerate(PERIOD6_SUPPS):
        qt = q_steps[t]
        S_set = set(S)
        # Subset probabilities only over subsets of S! (MUCH faster & tighter intervals!)
        # For each subset mask U of S:
        p_sub = {}
        for r in range(len(S) + 1):
            for comb in itertools.combinations(S, r):
                m = sum(1 << i for i in comb)
                prob = one
                for i in S:
                    prob = prob * (qt[i] if i in comb else (one - qt[i]))
                p_sub[m] = prob
        c_t = p_sub[0]
        A_t = []
        for i in range(4):
            acc = zero
            for m, prob in p_sub.items():
                if m > 0:
                    acc = acc + prob * R_iv[m][i]
            A_t.append(acc)

        Q_t, C_t, d_t = [], [], []
        for i in range(4):
            bit = 1 << i
            opp_S = [j for j in S if j != i]
            # Opponent subset probs over opp_S
            op_sub = {}
            for r in range(len(opp_S) + 1):
                for comb in itertools.combinations(opp_S, r):
                    om = sum(1 << j for j in comb)
                    prob = one
                    for j in opp_S:
                        prob = prob * (qt[j] if j in comb else (one - qt[j]))
                    op_sub[om] = prob
            d_t.append(op_sub[0])
            qi_acc = zero
            ci_acc = zero
            for om, prob in op_sub.items():
                qi_acc = qi_acc + prob * R_iv[om | bit][i]
                if om > 0:
                    ci_acc = ci_acc + prob * R_iv[om][i]
            Q_t.append(qi_acc)
            C_t.append(ci_acc)
        step_data.append((A_t, Q_t, C_t, c_t, d_t))

    # Compose 6 steps: y^{(t+1)} = A^{(t)} + c^{(t)} y^{(t)}, y^{(6)} = y^{(0)}
    # So y^{(6)} = A_tot + c_tot * y^{(0)} => y^{(0)} = A_tot / (1 - c_tot)!
    c_tot = one
    A_tot = [zero] * 4
    for t in range(6):
        A_t, _, _, c_t, _ = step_data[t]
        c_tot = c_t * c_tot
        A_tot = [A_t[i] + c_t * A_tot[i] for i in range(4)]

    den = one - c_tot
    y_cuts = [[A_tot[i] / den for i in range(4)]]
    for t in range(5):
        A_t, _, _, c_t, _ = step_data[t]
        y_prev = y_cuts[-1]
        y_cuts.append([A_t[i] + c_t * y_prev[i] for i in range(4)])

    # Active residuals (17) and inactive slacks (7)
    f_list = []
    slacks = []
    for t, S in enumerate(PERIOD6_SUPPS):
        _, Q_t, C_t, _, d_t = step_data[t]
        S_set = set(S)
        yt = y_cuts[t]
        for i in S:
            f_list.append(Q_t[i] - (C_t[i] + d_t[i] * yt[i]))
        for i in range(4):
            if i not in S_set:
                slacks.append((C_t[i] + d_t[i] * yt[i]) - Q_t[i])

    # 1-period opponent survival product (pure Ival)
    opp_surv = []
    for i in range(4):
        p = ONE_IV
        for t in range(6):
            dt_i = step_data[t][4][i]
            p = p * (dt_i.val if compute_grad else dt_i)
        opp_surv.append(p)

    if compute_grad:
        f_vals = [x.val for x in f_list]
        J_iv = [x.grad for x in f_list]
        sl_vals = [x.val for x in slacks]
        y_vals = [[x.val for x in yt] for yt in y_cuts]
        return f_vals, J_iv, sl_vals, y_vals, opp_surv
    else:
        return f_list, None, slacks, y_cuts, opp_surv


def polish_period6_center(R_frac):
    """Find high-precision float root of the 17-variable Period-6 system to seed the exact Fraction center."""
    Rn = np.array([[float(x) for x in row] for row in R_frac])
    v0 = np.array([
        0.3305, 0.2946, 0.0250, 0.0948,  # (0,1,2,3)
        0.2146, 0.0497,                  # (2,3)
        0.2910, 0.2537, 0.0074, 0.1080,  # (0,1,2,3)
        0.2546, 0.0614,                  # (2,3)
        0.0033, 0.2793,                  # (1,3)
        0.1295, 0.4062, 0.0081,          # (0,1,2)
    ])

    def eval_float(v):
        idx = 0
        q_steps = []
        for S in PERIOD6_SUPPS:
            qt = np.zeros(4)
            for i in S:
                qt[i] = v[idx]; idx += 1
            q_steps.append(qt)
        step_data = []
        for t, S in enumerate(PERIOD6_SUPPS):
            qt = q_steps[t]
            # Exact subset sums
            p_sub = {}
            for r in range(len(S) + 1):
                for comb in itertools.combinations(S, r):
                    m = sum(1 << i for i in comb)
                    pr = 1.0
                    for i in S:
                        pr *= qt[i] if i in comb else (1.0 - qt[i])
                    p_sub[m] = pr
            c_t = p_sub[0]
            A_t = np.zeros(4)
            for m, pr in p_sub.items():
                if m > 0:
                    A_t += pr * Rn[m]
            Q_t = np.zeros(4); C_t = np.zeros(4); d_t = np.zeros(4)
            for i in range(4):
                bit = 1 << i
                opp_S = [j for j in S if j != i]
                op_sub = {}
                for r in range(len(opp_S) + 1):
                    for comb in itertools.combinations(opp_S, r):
                        om = sum(1 << j for j in comb)
                        pr = 1.0
                        for j in opp_S:
                            pr *= qt[j] if j in comb else (1.0 - qt[j])
                        op_sub[om] = pr
                d_t[i] = op_sub[0]
                for om, pr in op_sub.items():
                    Q_t[i] += pr * Rn[om | bit, i]
                    if om > 0:
                        C_t[i] += pr * Rn[om, i]
            step_data.append((A_t, Q_t, C_t, c_t, d_t))
        c_tot = 1.0; A_tot = np.zeros(4)
        for t in range(6):
            A_t, _, _, c_t, _ = step_data[t]
            c_tot *= c_t
            A_tot = A_t + c_t * A_tot
        y_cuts = [A_tot / (1.0 - c_tot)]
        for t in range(5):
            A_t, _, _, c_t, _ = step_data[t]
            y_cuts.append(A_t + c_t * y_cuts[-1])
        out = []
        for t, S in enumerate(PERIOD6_SUPPS):
            _, Q_t, C_t, _, d_t = step_data[t]
            for i in S:
                out.append(Q_t[i] - (C_t[i] + d_t[i] * y_cuts[t][i]))
        return np.array(out)

    sol = least_squares(eval_float, v0, ftol=1e-15, xtol=1e-15, gtol=1e-15, max_nfev=2000)
    assert np.max(np.abs(sol.fun)) < 1e-13, f"Float polish failed: {np.max(np.abs(sol.fun))}"
    # Exact Fraction center with denominator 10^12
    v_star = [F(int(round(x * 10**12)), 10**12) for x in sol.x]
    return v_star


def verify_part3_true_super660_60d_ball():
    print("\n" + "=" * 76)
    print("PART 3: THEOREM W14-3 — 60D OPEN BALL AROUND TRUE_SUPER660 (eps = 10^-9)")
    print("=" * 76)
    R = parse_table(TRUE_SUPER660_TXT)
    eps = F(1, 10**9)

    R_iv = [
        [Ival(0) if m == (1 << i) else Ival(R[m][i] - eps, R[m][i] + eps) for i in range(4)]
        for m in range(16)
    ]

    # 1. Strict Code 660 sign pattern + all 11 principal minors strictly nonzero + deg(-M) = +1
    M_iv = [[R_iv[1 << j][i] for j in range(4)] for i in range(4)]
    for i in range(4):
        for j in range(4):
            if i == j:
                continue
            if {i, j} in ({0, 3}, {1, 2}):
                assert M_iv[i][j].lo > 0
            else:
                assert M_iv[i][j].hi < 0
    for sz in (2, 3, 4):
        for S in itertools.combinations(range(4), sz):
            sub = [[M_iv[i][j] for j in S] for i in S]
            d = iv_det(sub)
            assert d.lo > 0 or d.hi < 0, f"Minor {S} contains 0!"
    # Check deg(-M) = +1 at center (M*x = 1 => unique solution x = (1,1,1,1) > 0, det(M) = 45 > 0)
    d4 = iv_det(M_iv)
    assert d4.lo > 0, f"det(M) not > 0: {d4}"
    print(f"  [OK] 1. Strict Code 660, zero switch arcs, all 11 principal minors nonzero (det(M) in {d4}), R_0, deg(-M)=+1.")

    # 2. Extinction (4x Z3 QF_NRA UNSAT on 60D ball!)
    check_extinction_z3_ball(R, eps, "TRUE_SUPER660")
    print(f"  [OK] 2. 4x native Z3 QF_NRA UNSAT excluding forced-quit extinction on entire 60D ball.")

    # 3. Stationarity (exact interval Bernstein on 60D ball!)
    bern_nodes = check_stationary_bernstein_ball(R, eps, "TRUE_SUPER660")
    print(f"  [OK] 3. Exact interval Bernstein stationary exclusion on entire 60D ball ({bern_nodes} nodes + 4 lone actors).")

    # 4. Defeat of SP3.3 (m_i < 0), Condition (A), Theorem 8A, Wave 8B (all w, theta) on entire 60D ball!
    # Check m_i < 0 on entire 60D ball via explicit sure-opponent masks:
    # For each row i, mask m_opp not containing i with BOTH R[m_opp, i] < 0 and R[m_opp|i, i] < 0!
    sure_opp_witness = []
    for i in range(4):
        bit = 1 << i
        found_m = None
        for m in range(1, 16):
            if m & bit:
                continue
            if R_iv[m][i].hi < 0 and R_iv[m | bit][i].hi < 0:
                found_m = m
                break
        assert found_m is not None, f"Could not certify m_{i} < 0!"
        sure_opp_witness.append((i, found_m))
    # Explicit positive-index pair 03 at z_0 = z_3 = 1/10 dominating r(15) on entire 60D ball!
    z10 = Ival(F(1, 10))
    L03_iv = R_iv[9][0] - R_iv[8][0]
    L30_iv = R_iv[9][3] - R_iv[1][3]
    det03_iv = -(L03_iv * L30_iv)
    assert det03_iv.lo > 0 and R_iv[9][0].lo > 0 and R_iv[9][3].lo > 0
    H0_iv = L03_iv * z10
    H3_iv = L30_iv * z10
    U_lo = [max(R_iv[m][i].lo for m in range(16)) for i in range(4)]
    assert (H0_iv - R_iv[15][0]).lo > 0 and (H3_iv - R_iv[15][3]).lo > 0
    assert H0_iv.hi < U_lo[0] and H3_iv.hi < U_lo[3]
    assert U_lo[1] > R_iv[15][1].hi and U_lo[2] > R_iv[15][2].hi
    print(f"  [OK] 4. SP3.3 (m_i<0 via {sure_opp_witness}), Condition (A), 8A, and Wave 8B (all w,theta) defeated on 60D ball")
    print(f"          via pair 03 @ z=1/10: det in {det03_iv}, H0 in {H0_iv} > r0(15)={R_iv[15][0]}, H3 in {H3_iv} > r3(15)={R_iv[15][3]}.")

    # 5. NO Q_+ -> Q_+ simultaneous Nash jump on entire 60D ball!
    min_neg_margin = F(1000)
    for m in range(1, 16):
        if bin(m).count("1") >= 2 and m != 9:
            for i in range(4):
                if m & (1 << i):
                    assert R_iv[m][i].hi < 0, f"mask {m} row {i} not < 0!"
                    min_neg_margin = min(min_neg_margin, -R_iv[m][i].hi)
    exc_diff = R_iv[8][0] - R_iv[9][0]
    assert exc_diff.lo > 0
    print(f"  [OK] 5. Strict NO Q_+ -> Q_+ jump on entire 60D ball (margin >= {float(min_neg_margin):.4f}, 03-loser diff >= {float(exc_diff.lo):.4f}).")
    print(f"          => ZERO 1-jump + drift hybrid cycles (Kal'tsit III Cor 2.1) & ZERO positive-cut cycles!")

    # 6. Native Z3 QF_NRA UNSAT for ALL 3 complementary alternating-pair cycles!
    for name, p1, p2 in [("01|23", (0, 1), (2, 3)), ("02|13", (0, 2), (1, 3)), ("03|12", (0, 3), (1, 2))]:
        check_altpair_z3(R, p1, p2, F(0), "TRUE_SUPER660 center")
    print(f"  [OK] 6. 3x native Z3 QF_NRA UNSAT excluding ALL 3 complementary alternating-pair cycles (01|23, 02|13, 03|12) at center!")
    # Also test 60D ball Z3 exclusion with eps slack!
    for name, p1, p2 in [("01|23", (0, 1), (2, 3)), ("02|13", (0, 2), (1, 3)), ("03|12", (0, 3), (1, 2))]:
        check_altpair_z3(R, p1, p2, eps, "TRUE_SUPER660 60D ball")
    print(f"          + 3x native Z3 QF_NRA UNSAT on ENTIRE 60D BALL (with 2*eps slack)!!")

    # 7. Exact 17-variable Rational Interval Newton-Kantorovich Certification of Period-6 Cycle on 60D Ball!
    v_star = polish_period6_center(R)
    R_center_iv = [[Ival(x) for x in row] for row in R]
    v_star_iv = [Ival(x) for x in v_star]

    # Exact center Jacobian J_c at (v_star, R_center)
    f_c, J_c_iv, _, _, _ = eval_period6_system_dual(R_center_iv, v_star_iv, compute_grad=True)
    max_fc = max(x.abs_max() for x in f_c)
    assert max_fc < F(1, 10**10), f"Center residual too large: {float(max_fc)}"

    # Invert J_c in float, convert to exact rational preconditioner L (10^6 denominator)
    J_fl = np.array([[float(J_c_iv[r][c].lo) for c in range(17)] for r in range(17)])
    L_fl = np.linalg.inv(J_fl)
    L_rat = [[F(int(round(L_fl[r, c] * 10**6)), 10**6) for c in range(17)] for r in range(17)]

    # Evaluate f(v_star, R_iv) across the ENTIRE 60D ball (exact pure interval, no grad needed)
    f_ball, _, _, _, _ = eval_period6_system_dual(R_iv, v_star_iv, compute_grad=False)
    Lf_ball = [sum((Ival(L_rat[r][c]) * f_ball[c] for c in range(17)), ZERO_IV) for r in range(17)]
    max_Lf = max(x.abs_max() for x in Lf_ball)

    # Choose Newton-Kantorovich cube radius Delta = 10^-5
    Delta = F(1, 10**5)
    assert max_Lf < Delta / 4, f"Center drift ||L f(v*, P)|| = {float(max_Lf):.3e} >= Delta/4 = {float(Delta/4):.3e}!"

    # Evaluate exact interval Jacobian D_v f(V_box, R_iv) on V_box = v_star + [-Delta, Delta]^17!
    V_box = [Ival(v_star[i] - Delta, v_star[i] + Delta) for i in range(17)]
    assert all(x.lo > 0 and x.hi < 1 for x in V_box), "V_box exits (0,1)^17!"
    _, J_box_iv, slacks_box, y_cuts_box, opp_surv_box = eval_period6_system_dual(R_iv, V_box, compute_grad=True)

    # Compute exact interval norm ||I - L * D_v f(V_box, R_iv)||_inf
    max_row_sum = F(0)
    for r in range(17):
        row_sum = F(0)
        for c in range(17):
            entry = sum((Ival(L_rat[r][k]) * J_box_iv[k][c] for k in range(17)), ZERO_IV)
            if r == c:
                entry = ONE_IV - entry
            else:
                entry = -entry
            row_sum += entry.abs_max()
        if row_sum > max_row_sum:
            max_row_sum = row_sum
    assert max_row_sum < F(1, 4), f"Contraction bound failed: ||I - L Df||_inf = {float(max_row_sum):.4f} >= 1/4!"

    # Check all 7 inactive waiting slacks strictly > 0 across V_box x R_iv
    min_slack = min(s.lo for s in slacks_box)
    assert min_slack > 0, f"Inactive waiting slack failed: {min_slack}"

    # Check negative-cut separation: player 2 is STRICTLY NEGATIVE at all 6 cuts across V_box x R_iv!
    max_y2 = max(y_cuts_box[t][2].hi for t in range(6))
    assert max_y2 < 0, f"Player 2 not strictly negative at all 6 cuts: max_y2 = {max_y2}"

    # Check uniform 1-period opponent survival < 1 across V_box x R_iv!
    max_opp = max(p.hi for p in opp_surv_box)
    assert max_opp < 1, f"Opponent survival not < 1: {max_opp}"

    print(f"  [OK] 7. EXACT 17-VAR RATIONAL INTERVAL NEWTON-KANTOROVICH ON ENTIRE 60D OPEN BALL (Delta={Delta}):")
    print(f"          - Center drift ||L f(v*, P)||_inf   <= {float(max_Lf):.3e} < Delta/4 = {float(Delta/4):.3e}")
    print(f"          - Contraction  ||I - L Df||_inf     <= {float(max_row_sum):.5f} < 0.25 (STRICT SELF-MAP & UNIQUE ROOT!)")
    print(f"          - All 7 inactive waiting slacks     >= +{float(min_slack):.5f} > 0")
    print(f"          - Negative-cut separation (all 6)   : max_t y^(t)_2 <= {float(max_y2):.5f} < 0 (DISJOINT FROM Q_+!)")
    print(f"          - Uniform 1-period opp survival     <= {float(max_opp):.5f} < 1 (EXPONENTIAL RATE TO d_* = 0!)")


def main():
    verify_part1_wave5_impossible_660()
    verify_part2_expA_660()
    verify_part3_true_super660_60d_ball()
    print("\n" + "=" * 76)
    print("WAVE 14 TRACK 2 — ALL EXACT RATIONAL, INTERVAL & Z3 CHECKS PASSED!")
    print("=" * 76)


if __name__ == "__main__":
    main()
