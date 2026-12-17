"""Wave 8B. Exact rational interval certification of the 60D open Graph 625 (Core4)
polyhedral half-space family (zero extinction, zero stationary, zero continuous drift,
strict separation from SP3.3, Condition A, Theorem 8A, all Wave 4A rectangular chains,
and all invariant pairwise disjunctive upper sets) plus native Z3 QF_NRA replay.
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
# Center table M_625 on strongly connected residual Core4 (Graph 625),
# mask = sum_{i in J} 2^i, solo benchmark s = (0,0,0,0), g = (-1,-1,-1,-1).
M625 = [list(map(F, line.split())) for line in """
-1 -1 -1 -1
0 -1/2 1 1
3 0 -1/2 -1
1/2 -1/4 -1/5 1
-1/2 1 0 -1/2
-1/1000 20 1/2 1
10 -1/1000 1/2 1
1/100 10 -6/25 1
-1 1 -1/2 0
-1/5 6 -3 -1
2 -1/10 3 -2
-1 5 2 -2
-1 1 1 1/1000
-1/2 6 -4 -2
-4/5 -1/10 2 -100
-1 5 1 -2
""".strip().splitlines()]

EPS = F(1, 10**6)
CAPS = [F(-1, 10), F(-1, 8), F(-1, 16), F(-5, 7)]  # exact rectangular Wave 4A ceilings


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


def verify_graph_and_drift(R):
    # 1. Exact solo benchmarks s = 0, g < 0, strict singleton signs, canonical SP1 code = 625
    assert all(R[0][i].hi < 0 and R[1 << i][i].lo == 0 and R[1 << i][i].hi == 0 for i in N)
    edges = [(i, j) for i in N for j in N if i != j]
    assert all(R[1 << j][i].lo * R[1 << j][i].hi > 0 for i, j in edges)
    code = min(
        sum(1 << k for k, (i, j) in enumerate(edges) if R[1 << p[j]][p[i]].lo > 0)
        for p in permutations(N)
    )
    assert code == 625, f"Expected canonical SP1 code 625, got {code}"
    # Mutual positive pair bonus on {2, 3} (mask 12) defeats Condition A & Theorem 8A
    assert R[12][2].lo > 0 and R[12][3].lo > 0

    # 2. No expanding continuous single-actor drift on the ENTIRE 60D open ball:
    #    Every nonempty support S subseteq N must fail to admit a homogeneous complementary
    #    solution M_S x = 0, x > 0 (and M x >= 0). Using exact interval determinants/Cramer
    #    for every |S| >= 2, either det(M_SS) != 0 (so M_SS x = 0 forces x = 0!)
    #    and no singleton column has all nonnegative entries (every column has a strict negative!).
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
            assert det.lo > 0 or det.hi < 0, f"Singular principal minor on {S}"
    print("Tier 2 PASS: canonical Graph 625, mutual bonus (2,3), and all 11 principal minors nonzero on 60D ball")


def verify_no_extinction_ball(R):
    # Pure strict-sign elimination of every forced-quit equilibrium q_f = 1 across the ENTIRE 60D ball!
    def diff_box(i, m):
        return R[m | (1 << i)][i] - R[m][i]

    # Case f = 0: players 2 and 3 strictly prefer continue against every m containing 0;
    # then player 1 faces {0} alone and strictly prefers quit; then player 0 faces {1} and strictly prefers continue.
    for m in range(1, 16):
        if (m & 1) and not (m & 4):
            assert diff_box(2, m).hi < 0
        if (m & 1) and not (m & 8):
            assert diff_box(3, m).hi < 0
    assert diff_box(1, 1).lo > 0
    assert diff_box(0, 2).hi < 0

    # Case f = 1: players 0 and 3 strictly prefer continue against every m containing 1;
    # then player 2 faces {1} alone and strictly prefers quit; then player 1 faces {2} and strictly prefers continue.
    for m in range(1, 16):
        if (m & 2) and not (m & 1):
            assert diff_box(0, m).hi < 0
        if (m & 2) and not (m & 8):
            assert diff_box(3, m).hi < 0
    assert diff_box(2, 2).lo > 0
    assert diff_box(1, 4).hi < 0

    # Case f = 2 (with q_0 < 1, q_1 < 1 already known, or directly!):
    # Player 1 strictly prefers continue against EVERY m containing 2!
    for m in range(1, 16):
        if (m & 4) and not (m & 2):
            assert diff_box(1, m).hi < 0
    # So q_1 = 0! Now only players 0 and 3 can mix against 2.
    # Check player 0 against {2} (mask 4) and {2,3} (mask 12):
    # diff(0, 4) > 0 AND diff(0, 12) > 0! So player 0 STRICTLY prefers QUIT regardless of q_3!!
    assert diff_box(0, 4).lo > 0 and diff_box(0, 12).lo > 0
    # Hence q_0 = 1, already ruled out by Case f = 0!!

    # Case f = 3: player 1 strictly prefers continue against EVERY m containing 3!
    for m in range(1, 16):
        if (m & 8) and not (m & 2):
            assert diff_box(1, m).hi < 0
    # So q_1 = 0! Against {3} (mask 8) and {2,3} (mask 12), player 0 has diff(0, 8) > 0 AND diff(0, 12) > 0!
    assert diff_box(0, 8).lo > 0 and diff_box(0, 12).lo > 0
    # Hence q_0 = 1, already ruled out by Case f = 0!!
    print("Tier 2 PASS: strict-sign NO EXTINCTION across the ENTIRE 60D open ball (all 4 forced players)")


def verify_no_stationary_ball(R):
    # Exact interval tensor Bernstein subdivision across ALL 11 multi-player supports on the ENTIRE 60D ball!
    # Also check lone actors (|S| = 1): against lone actor j (0 < q_j < 1), spectator i's
    # stationary continuation payoff is R[{j}][i], while immediate quitting pays
    # (1-q_j)*0 + q_j*R[{i,j}][i] > R[{j}][i] whenever R[{j}][i] < 0 and R[{i,j}][i] > R[{j}][i]!
    for j, i in [(0, 1), (1, 2), (2, 0), (3, 0)]:
        assert R[1 << j][i].hi < 0 and (R[(1 << j) | (1 << i)][i] - R[1 << j][i]).lo > 0

    # Center table inverse weights w = 1^T M_{SS}^{-1} (exact integers) used for origin-anchored combination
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
                assert boxes <= 200, f"Too many Bernstein boxes on {S}"
                fL = L.reshape(4, -1)
                fH = H.reshape(4, -1)
                # Exclude if some row is strictly positive everywhere or some active row strictly negative everywhere
                if any(fL[i].min() > 0 or (i in S and fH[i].max() < 0) for i in N):
                    continue
                # Origin-anchored combination: sum_{i in S} w_i * row_i < 0 on all non-origin controls
                if origin:
                    comb_hi = np.zeros(fH.shape[1] - 1, dtype=object)
                    for wi, idx_i in zip(w_int, S):
                        if wi >= 0:
                            comb_hi = comb_hi + wi * fH[idx_i, 1:]
                        else:
                            comb_hi = comb_hi + wi * fL[idx_i, 1:]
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
    print(f"Tier 2 PASS: exact interval Bernstein NO STATIONARY across ENTIRE 60D ball (4 lone actors + 11 supports in {total_boxes} boxes)")


def verify_halfspace_invariance_and_exclusion(R):
    # 1. Exact polyhedral half-space invariance: Q_0 + Q_1 + Q_2 >= -1/400 across ALL q in [0, 1]^4 on ENTIRE 60D ball!
    #    Numerator of (Q_0+Q_1+Q_2)*prod_{k=0}^3 (1+z_k) = sum_{i=0}^2 (1+z_i)*G_i(z).
    #    Its coefficient on monomial z_A (bitmask A in 0..15) is:
    #      c_A = sum_{i in {0,1,2}} r_i(A | {i})!
    #    Indeed (1+z_i) * sum_{m: i not in m} r_i(m|{i}) z_m = sum_{A in 0..15} r_i(A|{i}) z_A!
    for A in range(16):
        cA = sum((R[A | (1 << i)][i] for i in range(3)), Box(F(0)))
        if A == 0:
            assert cA.lo == 0 and cA.hi == 0
        elif A == 4:  # z_2 alone
            assert cA.lo >= F(-1, 400)  # >= -0.0025 > -1/400! Wait: -1/500 - 3e-6 > -1/400!
        else:
            assert cA.lo > 0, f"Unexpected nonpositive coeff at mask {A}: [{cA.lo}, {cA.hi}]"
    # Hence for EVERY z >= 0, (Q_0+Q_1+Q_2) >= (-1/400)*z_2 / prod(1+z_k) >= -1/400!
    # So F = K cap {v_0 + v_1 + v_2 >= -1/400} is GLOBALLY INVARIANT (B(q, y) in F for all q, y)!

    # 2. All 11 multi-player supports have ZERO admissible points in F (with sigma = 1/500, theta = 1/400):
    #    Every witness in F has w_0 + w_1 + w_2 > -1/400 - 3*(1/500) = -17/2000 = -0.0085.
    #    - Supports (0,1), (0,2), (1,2): single negative quit payoff
    assert R[3][1].hi < 0 and R[5][0].hi < 0 and R[6][1].hi < 0
    #    - Supports (0,3), (1,3), (0,1,3): player 3 quit payoffs all strictly negative
    assert R[9][3].hi < 0 and R[10][3].hi < 0 and R[11][3].hi < 0
    #    - Support (2,3): det(-DH_{23}) = - (R[12][2]-R[8][2]) * (R[12][3]-R[4][3]) < 0
    assert (R[12][2] - R[8][2]).lo > 0 and (R[12][3] - R[4][3]).lo > 0
    #    - Support (0,2,3): player 0 quit payoffs R[5][0], R[9][0], R[13][0] all strictly negative
    assert R[5][0].hi < 0 and R[9][0].hi < 0 and R[13][0].hi < 0
    #    - Support (1,2,3): player 1 quit payoffs R[6][1], R[10][1], R[14][1] all strictly negative
    assert R[6][1].hi < 0 and R[10][1].hi < 0 and R[14][1].hi < 0
    #    - Support (0,1,2,3): G_3 > 0 forces b < 0.0006*c and b < 0.00002, which forces G_0 < 0!
    #      Verify exact interval coefficient bounds on G_3 and G_0:
    assert R[9][3].hi < 0 and R[10][3].hi <= F(-199, 100) and R[11][3].hi < 0
    assert R[12][3].hi <= F(1001, 10**6) and R[13][3].hi < 0 and R[14][3].hi <= F(-99, 1) and R[15][3].hi < 0
    assert R[3][0].hi <= F(501, 1000) and R[5][0].hi <= F(-999, 10**6) and R[7][0].hi <= F(11, 1000)
    assert R[9][0].hi <= F(-199, 1000) and R[11][0].hi <= F(2001, 1000) and R[13][0].hi < 0 and R[15][0].hi < 0
    #    - Support (0,1,2): G_1 > 0 forces c > 0.0249, and H_0 + H_1 + H_2 < -0.5*c < -0.01245 < -0.0085!
    assert R[3][1].hi <= F(-249, 1000) and R[6][1].hi <= F(-999, 10**6) and R[7][1].hi <= F(10001, 1000)
    #      Check EVERY coefficient of H_0 + H_1 + H_2 on (0,1,2) is strictly negative (with c coeff < -1/2):
    c_a = (R[3][1] - R[1][1]) + (R[5][2] - R[1][2])
    c_b = (R[3][0] - R[2][0]) + (R[6][2] - R[2][2])
    c_c = (R[5][0] - R[4][0]) + (R[6][1] - R[4][1])
    c_ab = R[7][2] - R[3][2]
    c_ac = R[7][1] - R[5][1]
    c_bc = R[7][0] - R[6][0]
    assert c_a.hi < 0 and c_b.hi < 0 and c_c.hi < F(-1, 2) and c_ab.hi < 0 and c_ac.hi < 0 and c_bc.hi < 0
    print("Tier 2 PASS: polyhedral half-space F = {v0+v1+v2 >= -1/400} globally invariant & kills all 11 supports on 60D ball")


def verify_separations(R):
    # Exact interval evaluation of G, H, D, det(-DH_S), B_i(q,0) across the ENTIRE 60D open ball!
    U = [max(row[i].lo for row in R) for i in N]

    def eval_box(S, y):
        G, H, D, J = [], [], [], {}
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
        for p in permutations(S):
            sgn = (-1) ** sum(a > b for idx, a in enumerate(p) for b in p[idx + 1:])
            term = Box(F(sgn))
            for i, j in zip(S, p):
                term = term * J[i, j]
            det = det + term
        return G, H, D, det

    # 1. Four regular pair tests establishing rectangular Wave 4A ceilings f <= CAPS = (-1/10, -1/8, -1/16, -5/7)
    #    AND proving m_i < 0 for ALL 4 players (defeating static SP3.3)!
    pair_tests = [
        (1, (0, 1), [F(1), F(0), F(0), F(0)], False),
        (0, (0, 3), [F(0), F(0), F(0), F(1)], False),
        (3, (1, 2), [F(0), F(5, 2), F(0), F(0)], False),
        (2, (0, 3), [F(1, 3), F(0), F(0), F(1)], True),
    ]
    for target, S, y, use_caps in pair_tests:
        G, H, D, det = eval_box(S, y)
        assert det.lo > 0, f"det fail on {S}"
        assert all(H[i].hi < U[i] for i in N), f"upper fail on {S}"
        for j in S:
            floor_j = CAPS[j] if use_caps else F(0)
            if use_caps:
                assert H[j].lo > floor_j, f"active floor fail on {S}, j={j}"
            else:
                assert H[j].lo >= 0, f"limit active floor fail on {S}, j={j}"
        # Both branches Q_target and L_target(0) strictly below CAPS[target] (with strict safety margin for t->0+!)
        if target == 1:
            assert max(G[1].hi, (G[1] - H[1]).hi) < F(-124, 1000) * D[1]  # center -0.125
        elif target == 0:
            assert max(G[0].hi, (G[0] - H[0]).hi) < F(-99, 1000) * D[0]   # center -0.100
        elif target == 3:
            assert max(G[3].hi, (G[3] - H[3]).hi) < F(-714, 1000) * D[3]  # center -5/7 = -0.71428
        elif target == 2:
            assert max(G[2].hi, (G[2] - H[2]).hi) < F(-62, 1000) * D[2]   # center -1/16 = -0.0625
    # Verify exact conservative caps (-0.099, -0.124, -0.062, -0.714) hold uniformly on the 60D ball:
    # Check pair (0,3) at (1/3, 0, 0, 1) against conservative f_3 <= -0.714:
    G2, H2, D2, det2 = eval_box((0, 3), [F(1, 3), F(0), F(0), F(1)])
    assert H2[3].lo > F(-714, 1000) and H2[0].lo > F(-99, 1000)
    cons_caps = [F(-99, 1000), F(-124, 1000), F(-62, 1000), F(-714, 1000)]

    # 2. Admissible (0, 1, 2) triple witness y* = (1/20, 1/50, 1/20, 0) clearing ALL rectangular caps
    #    with uniform positive bonus > 9/1000 across the ENTIRE 60D open ball!
    G, H, D, det = eval_box((0, 1, 2), [F(1, 20), F(1, 50), F(1, 20), F(0)])
    assert det.lo > F(2, 1)
    assert all(H[i].hi < U[i] for i in N)
    assert all(H[i].lo > cons_caps[i] for i in range(3))
    assert all(G[i].lo > F(9, 1000) * D[i] for i in range(3))

    # 3. Strict separation from ALL 6 pairwise disjunctive upper sets F_{ij,theta} = K cap {max(v_i, v_j) >= -theta}!
    #    For any Bellman-invariant closed upper set F containing 0:
    #    - For any q with p0_i = prod_{k != i}(1 - q_k) < 1, iterating y -> B(q, y) from y = 0 drives
    #      coordinate i to b*_i(q) = max(Q_i(q), C_i(q, 0) / (1 - p0_i)), so any invariant F_{ij,theta}
    #      with -theta > max(b*_i(q), b*_j(q)) fails invariance.
    #    - For pair (0, 1), any F_{01,theta} (theta >= 0) contains y = (-theta, -1, 0, 0) (since -theta >= -theta
    #      and -1 = g_1 in K_1), and at q = (0, 0, 0, 9/20) both b*_0(q) and B_1(q, -1) are strictly below
    #      max(H_0(y*), H_1(y*)) across the ENTIRE 60D open ball, contradicting invariance for all theta < -wmax!
    def bstar_hi(q, i):
        p0 = prod(1 - q[k] for k in N if k != i)
        assert p0 < 1
        qi, ci = Box(F(0)), Box(F(0))
        for m in range(1, 16):
            if m & (1 << i):
                continue
            p = prod(q[k] if (m & (1 << k)) else (1 - q[k]) for k in N if k != i)
            qi = qi + R[m | (1 << i)][i] * p
            ci = ci + R[m][i] * p
        return max(qi.hi, ci.hi / (1 - p0))

    def by_hi(q, i, yi_val):
        qi, ci = Box(F(0)), Box(F(0))
        for m in range(16):
            if m & (1 << i):
                continue
            p = prod(q[k] if (m & (1 << k)) else (1 - q[k]) for k in N if k != i)
            qi = qi + R[m | (1 << i)][i] * p
            ci = ci + (R[m][i] if m > 0 else Box(yi_val)) * p
        return max(qi.hi, ci.hi)

    pair_killers = [
        ((0, 2), [F(1), F(0), F(1), F(1)], None),
        ((1, 2), [F(1), F(1), F(0), F(0)], None),
        ((0, 3), [F(0), F(1, 4), F(0), F(1)], None),
        ((1, 3), [F(3, 10), F(1, 2), F(0), F(0)], None),
        ((2, 3), [F(3, 10), F(0), F(1), F(1, 2)], None),
        ((0, 1), [F(0), F(0), F(0), F(9, 20)], (1, F(-1))),
    ]
    for (i, j), q, yfix in pair_killers:
        bi_hi = bstar_hi(q, i)
        bj_hi = bstar_hi(q, j) if yfix is None else by_hi(q, j, yfix[1])
        ceil_ij = max(bi_hi, bj_hi)
        witness_max_ij = max(H[i].lo, H[j].lo)
        assert ceil_ij < witness_max_ij, f"Pair ({i},{j}) disjunction separation failed!"
    print("Tier 2 PASS: all 4 m_i < 0, rectangular Wave 4A bonus > 9/1000, AND all 6 pairwise disjunctions defeated on 60D ball")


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
    # 1. Support (0, 1, 2, 3) worst-case box exclusion: G_3 > 0 and G_0 > 0 impossible simultaneously!
    exclude(
        "support_0123_box",
        a > 0, b > 0, c > 0, d > 0,
        z.Q(1001, 10**6) * c - z.Q(199, 100) * b - z.Q(99, 1) * b * c > 0,
        z.Q(501, 1000) * b - z.Q(999, 10**6) * c + z.Q(11, 1000) * b * c
        - z.Q(199, 1000) * d + z.Q(2001, 1000) * b * d > 0,
    )
    # 2. Support (0, 1, 2) worst-case box exclusion in F (theta=1/400, sigma=1/500 => H0+H1+H2 > -17/2000)
    exclude(
        "support_012_in_F_box",
        a > 0, b > 0, c > 0,
        -z.Q(249, 1000) * a - z.Q(999, 10**6) * c + z.Q(10001, 1000) * a * c > 0,
        -z.Q(1, 2) * c >= z.Q(-17, 2000),
    )
    # 3. Half-space lower bound: for all a,b,c,d >= 0, (-1/400)*c / ((1+a)(1+b)(1+c)(1+d)) >= -1/400
    exclude(
        "halfspace_global_invariance",
        a >= 0, b >= 0, c >= 0, d >= 0,
        -c < -(1 + a) * (1 + b) * (1 + c) * (1 + d),
    )
    print("Tier 3 PASS: 3 native Z3 QF_NRA UNSAT checks (0123 box, 012-in-F box, half-space invariance)")


def main():
    R = make_box_table(M625, EPS)
    verify_graph_and_drift(R)
    verify_no_extinction_ball(R)
    verify_no_stationary_ball(R)
    verify_halfspace_invariance_and_exclusion(R)
    verify_separations(R)
    with tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent) as td:
        verify_z3_nra(Path(td))
    print("PASS: Wave 8B (60D open Graph 625 polyhedral half-space family & three-way separation)")


if __name__ == "__main__":
    main()
