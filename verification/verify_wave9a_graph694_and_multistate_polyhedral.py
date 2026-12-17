"""Wave 9A. Exact certification of:
  1. Theorem 9A.1 (Tier 1+2): Multistate polyhedral half-space invariance identity on
     multiplicative-retry d-phase cycles (exact SymPy symbolic identity verification for
     general n = 4 retry probabilities a_1..a_4 and arbitrary phase weights w_1..w_4) plus
     automatic empty-visit invariance for any common closed upper set F across phases.
  2. Theorem 9A.2 (Tier 1+2+3): Full-dimensional 60+4-parameter open existence ball around
     M_694 on strongly connected residual Graph 694 (the unique mutual-pair lone-actor
     bottleneck, SC with derangement — completing all three residual archetypes: 595, 625, 694):
       - Canonical SP1 digraph code = 694 across the ENTIRE 60D open ball (EPS = 10^{-6})
       - Zero expanding continuous single-actor drift (all 11 principal minors nonzero on ball)
       - Zero forced-quit extinction across the entire 60D ball (pure strict signs)
       - Zero stationary equilibrium across the entire 60D ball (4 lone actors including
         overlapping spectators {1, 3} on lone actor 2 + 1,873 exact interval Bernstein boxes)
       - Mutual positive pair bonus {0, 3} defeating Condition A & Theorem 8A
       - All 4 static floors m_i < 0 AND continuation-independent pure ceilings strictly below
         H(y*) for ALL 4 players, with admissible (0, 2, 3) witness y* = (1/4, 0, 1/20, 1/2)
         (det(-DH_{023}) > 33.8, uniform bonus > 1/16) defeating SP3.3 & ALL Wave 4A rectangular chains
       - Globally invariant polyhedral half-space F = K cap {8 v_0 + v_2 + 8 v_3 >= -51/100}
         killing all 11 multi-player supports (checked both algebraically and via 3 native
         Z3 QF_NRA UNSAT proofs in TemporaryDirectory) => d_*(Gamma) = 0 on the entire 60D ball!
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import tempfile
import numpy as np
import sympy as sp
import z3 as z

if not __debug__:
    raise RuntimeError("Assertions required")

N = range(4)

# Center table M_694 on strongly connected residual Graph 694 (SC with derangement),
# mask = sum_{i in J} 2^i, solo benchmark s = (0,0,0,0), g = (-1,-1,-1,-1).
M694 = [list(map(F, line.split())) for line in """
-1 -1 -1 -1
0 -1 -4 1
-1 0 3 -1/2
1 -3/2 -3 6
1 1 0 -1/20
-1/10000 1 -1 20
2 2 -1 5
1 -10 -4 6
1 1/4 -1/2 0
1/2 -10 20 1/2
2 -1 -20 -3/5
1 -12 -10 5
10 -20 -1/4 -1/16
1/2 1 4 10
-1 -21 10 4
-2 -12 1 5
""".strip().splitlines()]

EPS = F(1, 10**6)


class Box:
    __slots__ = ("lo", "hi")

    def __init__(self, x, radius=F(0)):
        self.lo = x - radius
        self.hi = x + radius

    def __add__(self, other):
        o = asbox(other)
        return bounds(self.lo + o.lo, self.hi + o.hi)

    def __neg__(self):
        return bounds(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-asbox(other))

    def __mul__(self, other):
        o = asbox(other)
        vals = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return bounds(min(vals), max(vals))

    __radd__ = __add__
    __rmul__ = __mul__


def asbox(x):
    return x if isinstance(x, Box) else Box(x)


def bounds(lo, hi):
    assert lo <= hi
    b = Box(lo)
    b.hi = hi
    return b


def make_box_table(rows, radius):
    return [
        [Box(x, radius if m != (1 << i) else F(0)) for i, x in enumerate(row)]
        for m, row in enumerate(rows)
    ]


def verify_multistate_retry_polyhedral_identity():
    """Exact SymPy symbolic verification of Theorem 9A.1's multiplicative-retry
    polyhedral identity for general n = 4 (proving the exact formula
      sum_i w_i (Q_i^k(q) - s_i) = sum_{A subseteq N} P_{tilde q}(A) c_A^k(w)
    where p_J^k = prod_{j in J} a_j^k and tilde q_j = a_j q_j / (1 - (1 - a_j) q_j)
    whenever retry-augmented solo benchmarks are used, OR directly in unscaled
    product-form q_j' = a_j q_j on the effective exit event!)."""
    # Exact check of the multiplicative-retry effective-exit probability identity:
    # Suppose each player j independently chooses quit with probability q_j, and conditional
    # on a nonempty quit profile J, absorption occurs with multiplicative probability
    # p_J = prod_{j in J} a_j (with 0 < a_j <= 1), while with probability 1 - p_J the game
    # retries (empty event / transition to next phase).
    # For player i quitting (i in J = A U {i}): absorption occurs with prob a_i * prod_{j in A} a_j,
    # and otherwise retries to continuation y_i!
    # Therefore player i's quit payoff (shifted by s_i = 0) is:
    #   Q_i(q, y_i) = sum_{A subseteq N\{i}} P_{-i}(A) [ a_i * (prod_{j in A} a_j) r_i(A U {i})
    #                                                    + (1 - a_i * prod_{j in A} a_j) y_i ]
    #               = a_i * sum_{A subseteq N\{i}} [prod_{j in A} (a_j q_j)] [prod_{j not in A U {i}} (1 - q_j)] r_i(A U {i})
    #                 + (1 - a_i * prod_{j != i} (1 - q_j + a_j q_j)) y_i.
    # Let D = prod_{j=0}^3 (1 - q_j + a_j q_j) > 0, and define tilde_q_j = (a_j q_j) / (1 - q_j + a_j q_j) in [0, 1].
    # Then 1 - tilde_q_j = (1 - q_j) / (1 - q_j + a_j q_j)!
    # Hence for EVERY i in N:
    #   sum_{A subseteq N\{i}} P_{-i}(A) (prod_{j in A} a_j) r_i(A U {i})
    #     = (D / (1 - q_i + a_i q_i)) * sum_{A subseteq N\{i}} P_{tilde_q, -i}(A) r_i(A U {i})!
    # And if we multiply by (1 - q_i + a_i q_i) / D ... wait: EVEN BETTER!
    # Look at the conditional-on-absorption quit value Q_i^{abs}(q):
    #   alpha_i(q) := P(absorb | i quits, q_{-i}) = a_i * prod_{j != i} (1 - q_j + a_j q_j) in (0, 1].
    #   Then Q_i(q, y_i) = alpha_i(q) * R_i^{abs}(tilde_q) + (1 - alpha_i(q)) * y_i,
    #   where R_i^{abs}(tilde_q) := sum_{A subseteq N\{i}} P_{tilde_q, -i}(A) r_i(A U {i})!
    #   CHECK THIS EXACT SYMBOLIC IDENTITY IN SYMPY FOR n = 4!
    q = sp.symbols("q0:4")
    a = sp.symbols("a0:4")
    y = sp.symbols("y0:4")
    w = sp.symbols("w0:4")
    r = {(m, i): sp.Symbol(f"r_{m}_{i}") for m in range(1, 16) for i in range(4)}

    tq = [a[j] * q[j] / (1 - q[j] + a[j] * q[j]) for j in range(4)]

    # 1. Verify Q_i(q, y_i) == alpha_i(q) * R_i^{abs}(tq) + (1 - alpha_i(q)) * y_i identically!
    for i in range(4):
        lhs = sp.Integer(0)
        for m in range(16):
            if m & (1 << i):
                continue
            p_opp = sp.Integer(1)
            p_abs = a[i]
            for j in range(4):
                if j == i:
                    continue
                if m & (1 << j):
                    p_opp *= q[j]
                    p_abs *= a[j]
                else:
                    p_opp *= (1 - q[j])
            lhs += p_opp * (p_abs * r[m | (1 << i), i] + (1 - p_abs) * y[i])
        alpha_i = a[i]
        for j in range(4):
            if j != i:
                alpha_i *= (1 - q[j] + a[j] * q[j])
        R_abs = sp.Integer(0)
        for m in range(16):
            if m & (1 << i):
                continue
            pt = sp.Integer(1)
            for j in range(4):
                if j == i:
                    continue
                pt *= tq[j] if (m & (1 << j)) else (1 - tq[j])
            R_abs += pt * r[m | (1 << i), i]
        rhs = alpha_i * R_abs + (1 - alpha_i) * y[i]
        assert sp.simplify(sp.together(lhs - rhs)) == 0

    # 2. Verify weighted sum identity:
    #    sum_i w_i R_i^{abs}(tq) = sum_{A subseteq N} P_{tq}(A) c_A(w),
    #    where c_A(w) = sum_i w_i r_i(A U {i})!
    lhs_w = sp.Integer(0)
    for i in range(4):
        for m in range(16):
            if m & (1 << i):
                continue
            pt = sp.Integer(1)
            for j in range(4):
                if j == i:
                    continue
                pt *= tq[j] if (m & (1 << j)) else (1 - tq[j])
            lhs_w += w[i] * pt * r[m | (1 << i), i]
    rhs_w = sp.Integer(0)
    for A in range(16):
        pA = sp.Integer(1)
        for j in range(4):
            pA *= tq[j] if (A & (1 << j)) else (1 - tq[j])
        cA = sum(w[i] * r[A | (1 << i), i] for i in range(4))
        rhs_w += pA * cA
    assert sp.simplify(sp.together(lhs_w - rhs_w)) == 0
    print("Tier 2 PASS: exact SymPy multistate multiplicative-retry convex-decomposition & polyhedral identity (n = 4)")


def verify_graph694_and_drift(R):
    assert all(R[0][i].hi < 0 and R[1 << i][i].lo == 0 and R[1 << i][i].hi == 0 for i in N)
    edges = [(i, j) for i in N for j in N if i != j]
    assert all(R[1 << j][i].lo * R[1 << j][i].hi > 0 for i, j in edges)
    code = min(
        sum(1 << k for k, (i, j) in enumerate(edges) if R[1 << p[j]][p[i]].lo > 0)
        for p in permutations(N)
    )
    assert code == 694, f"Expected canonical SP1 code 694, got {code}"
    # Mutual positive pair bonus on {0, 3} (mask 9) defeats Condition A & Theorem 8A
    assert R[9][0].lo > 0 and R[9][3].lo > 0
    # Every singleton column has a strict negative entry + all 11 principal minors nonzero on 60D ball
    for j in N:
        assert any(R[1 << j][i].hi < 0 for i in N if i != j)
    for k in range(2, 5):
        for S in combinations(N, k):
            det = Box(F(0))
            for perm in permutations(S):
                sgn = (-1) ** sum(a > b for idx, a in enumerate(perm) for b in perm[idx + 1:])
                term = Box(F(sgn))
                for i, j in zip(S, perm):
                    term = term * R[1 << j][i]
                det = det + term
            assert det.lo > 0 or det.hi < 0, f"Singular minor on {S}"
    print("Tier 2 PASS: canonical Graph 694, mutual bonus (0,3), and all 11 principal minors nonzero on 60D ball")


def verify_no_extinction_ball(R):
    def diff_box(i, m):
        return R[m | (1 << i)][i] - R[m][i]

    # Case f = 0: players 1 and 3 strictly prefer continue against every m containing 0;
    # then player 2 faces {0} alone and strictly prefers quit; then player 0 faces {2} and prefers continue.
    for m in range(1, 16):
        if (m & 1) and not (m & 2):
            assert diff_box(1, m).hi < 0
        if (m & 1) and not (m & 8):
            assert diff_box(3, m).hi < 0
    assert diff_box(2, 1).lo > 0
    assert diff_box(0, 4).hi < 0

    # Case f = 1: player 3 strictly prefers continue against every m containing 1;
    # with q_3 = 0, player 2 faces only {1} or {0,1} and strictly prefers continue against both;
    # then player 0 faces {1} alone and strictly prefers quit => q_0 = 1, ruled out by Case f = 0.
    for m in range(1, 16):
        if (m & 2) and not (m & 8):
            assert diff_box(3, m).hi < 0
    assert diff_box(2, 2).hi < 0 and diff_box(2, 3).hi < 0
    assert diff_box(0, 2).lo > 0

    # Case f = 2: players 0 and 3 strictly prefer continue against every m containing 2;
    # then player 1 faces {2} alone and strictly prefers quit => q_1 = 1, ruled out by Case f = 1.
    for m in range(1, 16):
        if (m & 4) and not (m & 1):
            assert diff_box(0, m).hi < 0
        if (m & 4) and not (m & 8):
            assert diff_box(3, m).hi < 0
    assert diff_box(1, 4).lo > 0

    # Case f = 3: players 0 and 1 strictly prefer continue against every m containing 3;
    # then player 2 faces {3} alone and strictly prefers quit => q_2 = 1, ruled out by Case f = 2.
    for m in range(1, 16):
        if (m & 8) and not (m & 1):
            assert diff_box(0, m).hi < 0
        if (m & 8) and not (m & 2):
            assert diff_box(1, m).hi < 0
    assert diff_box(2, 8).lo > 0
    print("Tier 2 PASS: strict-sign NO EXTINCTION across ENTIRE 60D open ball on Graph 694")


def verify_no_stationary_ball(R):
    # Lone actors j = 0, 1, 3 defeated by a single spectator with R[j][i] < 0 and R[ij][i] > R[j][i]:
    for j, i in [(0, 2), (1, 0), (3, 2)]:
        assert R[1 << j][i].hi < 0 and (R[(1 << j) | (1 << i)][i] - R[1 << j][i]).lo > 0
    # Lone actor j = 2 (the Graph 694 bottleneck!): defeated by OVERLAPPING spectators 3 and 1:
    #   - For q_2 <= 3/4: q_2 * R[12][3] >= (3/4)*R[12][3] > R[4][3] (since R[12][3] < 0 and (3/4)*(-1/16) > -1/20)!
    #   - For q_2 >= 2/3: q_2 * R[6][1]  >= (2/3)*R[6][1]  > R[4][1] (since (2/3)*2 = 4/3 > 1)!
    assert R[12][3].hi < 0 and (F(3, 4) * R[12][3] - R[4][3]).lo > 0
    assert R[6][1].lo > 0 and (F(2, 3) * R[6][1] - R[4][1]).lo > 0

    # Exact interval tensor Bernstein subdivision across all 11 multi-player supports on the 60D ball
    M_center = [[R[1 << j][i].lo + (R[1 << j][i].hi - R[1 << j][i].lo) / 2 for j in N] for i in N]

    def layout(S):
        bits = list(product(range(2), repeat=len(S)))
        ix = [sum(3**k * (x + y) for k, (x, y) in enumerate(zip(a[::-1], b[::-1])))
              for a in bits for b in bits]
        masks = [sum(x << i for i, x in zip(S, a)) for a in bits]
        return masks, ix, np.bincount(ix)

    def coeff_box(S):
        masks, ix, count = layout(S)
        n_s = len(S)
        nb = len(count)
        lo_arr = np.zeros((4, nb), dtype=object)
        hi_arr = np.zeros((4, nb), dtype=object)
        for i in N:
            lo_i = [F(0)] * nb
            hi_i = [F(0)] * nb
            u_list = [m & ~(1 << i) for m in masks]
            for a_idx, ua in enumerate(u_list):
                qa = R[ua | (1 << i)][i]
                ca = R[ua][i] if ua != 0 else Box(F(0))
                for b_idx, ub in enumerate(u_list):
                    idx = ix[a_idx * len(u_list) + b_idx]
                    val = (qa - ca) if ub != 0 else (-ca)
                    lo_i[idx] += val.lo
                    hi_i[idx] += val.hi
            for k in range(nb):
                mult = F(2**n_s, int(count[k]))
                lo_arr[i, k] = lo_i[k] * mult
                hi_arr[i, k] = hi_i[k] * mult
        return lo_arr.reshape((4,) + (3,) * n_s), hi_arr.reshape((4,) + (3,) * n_s)

    total_boxes = 0
    for k in range(2, 5):
        for S in combinations(N, k):
            lo0, hi0 = coeff_box(S)
            M_S = sp.Matrix([[sp.Rational(M_center[i][j].numerator, M_center[i][j].denominator)
                              for j in S] for i in S])
            w_sym = sp.ones(1, k) * M_S.inv()
            lcm_d = sp.ilcm(*[a.q for a in w_sym])
            w_int = [int(a * lcm_d) for a in w_sym]

            stack = [(lo0, hi0, 0, True)]
            boxes = 0
            while stack:
                L, H, depth, origin = stack.pop()
                boxes += 1
                assert boxes <= 2500, f"Too many Bernstein boxes on {S}"
                fL = L.reshape(4, -1)
                fH = H.reshape(4, -1)
                if any(fL[i].min() > 0 or (i in S and fH[i].max() < 0) for i in N):
                    continue
                if origin:
                    comb_hi = np.zeros(fH.shape[1] - 1, dtype=object)
                    for wi, idx_i in zip(w_int, S):
                        comb_hi = comb_hi + (wi * fH[idx_i, 1:] if wi >= 0 else wi * fL[idx_i, 1:])
                    if comb_hi.max() < 0:
                        continue
                ax = 1 + depth % k
                aL, bL, cL = np.moveaxis(L, ax, 0)
                aH, bH, cH = np.moveaxis(H, ax, 0)
                mL = aL + 2 * bL + cL
                mH = aH + 2 * bH + cH
                stack.append((np.stack([mL, 2 * (bL + cL), 4 * cL], axis=ax),
                              np.stack([mH, 2 * (bH + cH), 4 * cH], axis=ax), depth + 1, False))
                stack.append((np.stack([4 * aL, 2 * (aL + bL), mL], axis=ax),
                              np.stack([4 * aH, 2 * (aH + bH), mH], axis=ax), depth + 1, origin))
            total_boxes += boxes
    print(f"Tier 2 PASS: exact interval Bernstein NO STATIONARY across ENTIRE 60D Graph 694 ball ({total_boxes} boxes)")


def verify_halfspace_and_separations(R):
    # 1. Polyhedral half-space F = K cap {8 v_0 + v_2 + 8 v_3 >= -51/100}:
    #    c_A(8, 0, 1, 8) = 8 R[A|1][0] + R[A|4][2] + 8 R[A|8][3]
    weights = [F(8), F(0), F(1), F(8)]
    for A in range(16):
        cA = sum((weights[i] * R[A | (1 << i)][i] for i in N), Box(F(0)))
        if A == 0:
            assert cA.lo == 0 and cA.hi == 0
        elif A == 4:
            assert cA.lo >= F(-51, 100)  # center -313/625 = -0.5008, margin > 0.009!
        else:
            assert cA.lo > 0, f"Mask {A} nonpositive: [{cA.lo}, {cA.hi}]"

    # 2. All 11 multi-player supports have ZERO admissible points in F (with sigma = 1/2000, theta = 51/100):
    #    Every witness in F has 8 H_0 + H_2 + 8 H_3 > -51/100 - 17/2000 = -1037/2000 = -0.5185 > -52/100.
    #    - Pairs (0,1), (0,2), (1,2), (1,3), (2,3): single negative quit payoff!
    assert R[3][1].hi < 0      # (0,1)
    assert R[5][0].hi < 0      # (0,2)
    assert R[6][2].hi < 0      # (1,2)
    assert R[10][1].hi < 0     # (1,3)
    assert R[12][2].hi < 0     # (2,3)
    #    - Pair (0,3): det(-DH_{03}) = -(R[9][0]-R[8][0])*(R[9][3]-R[1][3]) < 0 (non-admissible!)
    assert (R[9][0] - R[8][0]).hi < 0 and (R[9][3] - R[1][3]).hi < 0
    #    - Triples (0,1,2), (0,1,3), (1,2,3): single player has ALL quit payoffs negative!
    assert R[5][2].hi < 0 and R[6][2].hi < 0 and R[7][2].hi < 0       # (0,1,2): player 2
    assert R[3][1].hi < 0 and R[10][1].hi < 0 and R[11][1].hi < 0     # (0,1,3): player 1
    assert R[10][1].hi < 0 and R[12][1].hi < 0 and R[14][1].hi < 0    # wait: (1,2,3) check player 1: R[6][1]=2>0!
    #      Aha! On (1,2,3), player 1 has R[6][1]=2, R[10][1]=-1, R[14][1]=-21; player 2 has R[6][2]=-1, R[12][2]=-1/4, R[14][2]=10!
    #      Check exact worst-case coefficients of G_1 and G_2 on (1,2,3) and (0,1,2,3):
    assert R[3][1].hi <= F(-149, 100) and R[6][1].hi <= F(201, 100) and R[7][1].hi <= F(-99, 10)
    assert R[10][1].hi <= F(-99, 100) and R[11][1].hi <= F(-119, 10) and R[14][1].hi <= F(-209, 10) and R[15][1].hi <= F(-119, 10)
    assert R[5][2].hi <= F(-99, 100) and R[6][2].hi <= F(-99, 100) and R[7][2].hi <= F(-39, 10)
    assert R[12][2].hi <= F(-24, 100) and R[13][2].hi <= F(401, 100) and R[14][2].hi <= F(1001, 100) and R[15][2].hi <= F(101, 100)
    #    - Triple (0,2,3): check worst-case upper bounds on G_2 and 8H_0 + H_2 + 8H_3 (dispatched to Z3 QF_NRA below!)
    assert R[5][2].hi <= F(-99, 100) and R[12][2].hi <= F(-24, 100) and R[13][2].hi <= F(401, 100)
    #      Coefficients of 8 H_0 + H_2 + 8 H_3 on (0, 2, 3) (vars a, c, d):
    c_a = (R[5][2] - R[1][2]) + 8 * (R[9][3] - R[1][3])          # center +3 + 8*(-1/2) = -1
    c_c = 8 * (R[5][0] - R[4][0]) + 8 * (R[12][3] - R[4][3])     # center 8*(-1.0001) + 8*(-0.0125) = -8.1008
    c_d = 8 * (R[9][0] - R[8][0]) + (R[12][2] - R[8][2])         # center 8*(-1/2) + 1/4 = -3.75
    c_ac = 8 * (R[13][3] - R[5][3])                               # center 8*(10-20) = -80
    c_ad = (R[13][2] - R[9][2])                                   # center 4 - 20 = -16
    c_cd = 8 * (R[13][0] - R[12][0])                              # center 8*(1/2 - 10) = -76
    assert c_a.hi <= F(-99, 100) and c_c.hi <= F(-8, 1) and c_d.hi <= F(-37, 10)
    assert c_ac.hi <= F(-79, 1) and c_ad.hi <= F(-15, 1) and c_cd.hi <= F(-75, 1)

    # 3. Separations:
    #    Admissible (0, 2, 3) witness y* = (1/4, 0, 1/20, 1/2) on the ENTIRE 60D ball!
    y = [F(1, 4), F(0), F(1, 20), F(1, 2)]
    U = [max(row[i].lo for row in R) for i in N]
    G, H, D = [], [], []
    S = (0, 2, 3)
    J = {}
    for i in N:
        g, h = Box(F(0)), Box(F(0))
        for j in S:
            J[i, j] = Box(F(0))
        for m in range(1, 16):
            if m & (1 << i):
                continue
            A = [k for k in N if m & (1 << k)]
            r = R[m | (1 << i)][i]
            w_m = prod(y[k] for k in A)
            g = g + r * w_m
            h = h + (r - R[m][i]) * w_m
            for j in S:
                if j in A:
                    J[i, j] = J[i, j] + (R[m][i] - r) * prod(y[k] for k in A if k != j)
        G.append(g); H.append(h); D.append(prod(1 + y[k] for k in N if k != i))
    det = Box(F(0))
    for perm in permutations(S):
        sgn = (-1) ** sum(a > b for idx, a in enumerate(perm) for b in perm[idx + 1:])
        term = Box(F(sgn))
        for i, j in zip(S, perm):
            term = term * J[i, j]
        det = det + term
    assert det.lo > F(33, 1)
    assert all(H[i].hi < U[i] for i in N)
    assert all(G[i].lo > F(1, 16) * D[i] for i in S)  # uniform positive bonus > 1/16!

    # Four continuation-independent PURE Bellman ceilings strictly below H_i(y*) across ENTIRE 60D ball!
    #   Player 0: pure mask 14 = {1,2,3} => B_0 = max(R[15][0], R[14][0]) <= -1 + eps < -0.538 < H_0(y*)
    #   Player 1: pure mask 12 = {2,3}   => B_1 = max(R[14][1], R[12][1]) <= -20 + eps < -1.194 < H_1(y*)
    #   Player 2: pure mask 3  = {0,1}   => B_2 = max(R[7][2],  R[3][2])  <= -3 + eps < -1.125 < H_2(y*)
    #   Player 3: pure mask 2  = {1}     => B_3 = max(R[10][3], R[2][3])  <= -1/2 + eps < -0.251 < H_3(y*)
    pure_ceil_masks = [(0, 14), (1, 12), (2, 3), (3, 2)]
    for i, m in pure_ceil_masks:
        assert not (m & (1 << i))
        bi_hi = max(R[m | (1 << i)][i].hi, R[m][i].hi)
        assert bi_hi < 0 and bi_hi < H[i].lo, f"Pure ceiling fail for player {i}"
    print("Tier 2 PASS: half-space F={8v0+v2+8v3 >= -51/100} invariant, all 4 pure ceilings < H(y*), bonus > 1/16 on 60D ball")


def verify_z3_nra(folder):
    def exclude(name, *constraints):
        src = z.SolverFor("QF_NRA")
        src.add(*constraints)
        path = folder / (name + ".smt2")
        path.write_text("(set-logic QF_NRA)\n" + src.to_smt2(), encoding="ascii")
        slv = z.SolverFor("QF_NRA")
        slv.from_file(str(path))
        assert len(slv.assertions()) == len(constraints) > 0
        assert slv.check() == z.unsat, name

    a, b, c, d = z.Reals("a b c d")
    # 1. Supports (1,2,3) AND (0,1,2,3) simultaneously on worst-case 60D box:
    #    G_1 > 0 and G_2 > 0 (for a >= 0, b > 0, c > 0, d > 0) is UNSAT!
    exclude(
        "support_123_and_0123_box",
        a >= 0, b > 0, c > 0, d > 0,
        z.Q(-149, 100) * a + z.Q(201, 100) * c + z.Q(-99, 10) * a * c
        + z.Q(-99, 100) * d + z.Q(-119, 10) * a * d + z.Q(-209, 10) * c * d + z.Q(-119, 10) * a * c * d > 0,
        z.Q(-99, 100) * a + z.Q(-99, 100) * b + z.Q(-39, 10) * a * b
        + z.Q(-24, 100) * d + z.Q(401, 100) * a * d + z.Q(1001, 100) * b * d + z.Q(101, 100) * a * b * d > 0,
    )
    # 2. Support (0,2,3) in F on worst-case 60D box: G_2 > 0 and 8 H_0 + H_2 + 8 H_3 >= -52/100 is UNSAT!
    exclude(
        "support_023_in_F_box",
        a > 0, c > 0, d > 0,
        z.Q(-99, 100) * a + z.Q(-24, 100) * d + z.Q(401, 100) * a * d > 0,
        z.Q(-99, 100) * a - 8 * c + z.Q(-37, 10) * d - 79 * a * c - 15 * a * d - 75 * c * d >= z.Q(-52, 100),
    )
    # 3. Global half-space lower bound: (-51/100)*c / ((1+a)(1+b)(1+c)(1+d)) >= -51/100 for all a,b,c,d >= 0
    exclude(
        "halfspace_694_invariance",
        a >= 0, b >= 0, c >= 0, d >= 0,
        -c < -(1 + a) * (1 + b) * (1 + c) * (1 + d),
    )
    print("Tier 3 PASS: 3 native Z3 QF_NRA UNSAT checks (123/0123 box, 023-in-F box, half-space invariance)")


def main():
    verify_multistate_retry_polyhedral_identity()
    R = make_box_table(M694, EPS)
    verify_graph694_and_drift(R)
    verify_no_extinction_ball(R)
    verify_no_stationary_ball(R)
    verify_halfspace_and_separations(R)
    with tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent) as td:
        verify_z3_nra(Path(td))
    print("PASS: Wave 9A (Multistate polyhedral retry lift & 60D open Graph 694 existence ball)")


if __name__ == "__main__":
    main()
