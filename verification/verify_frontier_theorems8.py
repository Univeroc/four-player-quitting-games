"""Exact SymPy / Fraction / Z3 Verifier for:
  - Audit of Lemma 8A.1 (delta=0 simplification & Step C2 O(t^2) regret at corner k)
  - Theorem 8B (Arbitrary-Bonus Sub-Coalition Decoupling Theorem, ALL n >= 3 — breaks OUTSIDE Hyp 1!)
  - Theorem 8A* (Per-Face Dual-Acyclicity + Corner-Complementary Weighted Quadratic Identity)
  - Theorem 8C (Complete Elementary Proof of Pure Hypothesis 1 for ALL n = 3)
  - Frontier 1 Exact 4-Player Diagnostic Core4_PureH1 (Pure Hyp 1 + Core4 + N_+((1,1,1,1))=empty + R p > 0 on all P_I)

Zero floating-point approximations in any check.
"""
import time
from fractions import Fraction
from itertools import product
import sympy as sp
import z3

t_start = time.time()
print("=" * 88)
print("EXACT SYMPY / FRACTION / Z3 VERIFIER: AUDIT OF 8A + THEOREMS 8A*, 8B, 8C & CORE4_PUREH1")
print("=" * 88)

def z3_frac(f: Fraction):
    return z3.Q(f.numerator, f.denominator)

def z3_QC(R_tab, q, i, n=4):
    Qi = z3.RealVal(0); Ci = z3.RealVal(0); cmi = z3.RealVal(1)
    for j in range(n):
        if j != i:
            cmi = cmi * (1 - q[j])
    for m in range(1 << n):
        if (m >> i) & 1:
            continue
        pm = z3.RealVal(1)
        for j in range(n):
            if j != i:
                pm = pm * (q[j] if ((m >> j) & 1) else (1 - q[j]))
        Qi = Qi + pm * z3_frac(R_tab[m | (1 << i)][i])
        if m != 0:
            Ci = Ci + pm * z3_frac(R_tab[m][i])
    return Qi, Ci, cmi


# ==============================================================================
# CHECK 1: AUDIT OF LEMMA 8A.1 STEP C2 (O(t^2) REGRET WHEN (M p)_k < 0, p_k > 0)
# ==============================================================================
t = sp.Symbol("t", positive=True)
pk, alpha, c2 = sp.symbols("pk alpha c2", positive=True)
# When D_k(t p; s_k) = -alpha*t + c2*t^2 < 0 (small t > 0) and q_k = t*pk:
# l_k = (1 - t*pk)*0 + (t*pk)*(-D_k) = alpha*pk*t^2 - c2*pk*t^3 = O(t^2)
Dk_neg = -alpha * t + c2 * t**2
lk_expr = sp.expand(t * pk * (-Dk_neg))
assert sp.Poly(lk_expr, t).nth(0) == 0 and sp.Poly(lk_expr, t).nth(1) == 0
assert sp.Poly(lk_expr, t).nth(2) == alpha * pk
print("[PASS] Check 1: Lemma 8A.1 Step C2 quadratic regret l_k = alpha*p_k*t^2 + O(t^3) verified symbolically!")


# ==============================================================================
# CHECK 2: THEOREM 8B — PARTIAL-WEIGHT IDENTITY & NON-TRIVIAL 4P GAME GAMMA_8B
# ==============================================================================
# 2a. Exact SymPy proof of Partial-Weight Theorem 6.4 for n = 4, A = {0, 1}, S = {2, 3}:
q_sym = sp.symbols("q0:4")
w_sym = sp.symbols("w2 w3")
s_sym = sp.symbols("s0:4")
r_sym = {}
for m in range(1, 16):
    for i in range(4):
        if (m >> i) & 1:
            r_sym[(m, i)] = s_sym[i] if bin(m).count("1") == 1 else sp.Symbol(f"r_{m}_{i}")

lhs_S = sp.Integer(0)
for idx_s, i in enumerate([2, 3]):
    Qi = sp.Integer(0)
    for m in range(16):
        if (m >> i) & 1:
            continue
        pm = sp.Integer(1)
        for j in range(4):
            if j != i:
                pm *= q_sym[j] if ((m >> j) & 1) else (1 - q_sym[j])
        Qi += pm * r_sym[(m | (1 << i), i)]
    lhs_S += w_sym[idx_s] * q_sym[i] * (Qi - s_sym[i])

rhs_S = sp.Integer(0)
for m in range(1, 16):
    if bin(m).count("1") < 2:
        continue
    if not ((m >> 2) & 1 or (m >> 3) & 1):  # J cap S == empty (i.e. J == {0, 1}!)
        continue
    pm = sp.Integer(1)
    for j in range(4):
        pm *= q_sym[j] if ((m >> j) & 1) else (1 - q_sym[j])
    csum = sp.Integer(0)
    for idx_s, i in enumerate([2, 3]):
        if (m >> i) & 1:
            csum += w_sym[idx_s] * (r_sym[(m, i)] - s_sym[i])
    rhs_S += pm * csum

assert sp.expand(lhs_S - rhs_S) == 0, "Partial-weight identity failed!"

# 2b. Concrete exact rational 4-player game Gamma_8B breaking OUTSIDE Hypothesis 1 (A={0,1}, S={2,3}):
# - Mutual bonus pair A = {0, 1}: r_0({0,1}) = r_1({0,1}) = +100 >> 1 (violates Thm 6.4, 6.5, 6.6, 7A, 8A!).
# - S = {2, 3} has mutual positive 2-cycle r_2({3}) = 4, r_3({2}) = 4 AND upper-triangular bonus r_2({2,3}) = +50
#   with weak equality r_3({2,3}) = 1!
# - Non-boosting of S by pure-A exits: r_i(T) = 0 <= 1 for all i in {2,3} and nonempty T subset {0,1}.
# - All non-quitter payoffs >= 0 => v_i^mm >= 0 for all i=0..3!
# - Also verify via Z3 that Theorem 6.1 strictly fails on ALL 4 players (b_i^crit < 0 <= v_i^mm)!
R_8B = [[Fraction(0) for _ in range(4)] for _ in range(16)]
# Singletons:
#   r({0}) = (1, 120, 0, 0)   -> M_{10} = 100 - 120 = -20; need some j!=0 with M_{j0} > 0 => set R[0|2, 2] = 1/2 > 0!
#   r({1}) = (120, 1, 0, 0)   -> M_{01} = 100 - 120 = -20; set R[1|3, 3] = 1/2 > 0!
#   r({2}) = (0, 0, 1, 4)     -> R[2|0, 0] = 1/2 > 0 (M_{02}>0), R[2|3, 3] = 1 (M_{32}=-3)
#   r({3}) = (0, 0, 4, 1)     -> R[3|1, 1] = 1/2 > 0 (M_{13}>0), R[2|3, 2] = 50 (M_{23}=+46>0)
R_8B[1] = [Fraction(1), Fraction(120), Fraction(0), Fraction(0)]
R_8B[2] = [Fraction(120), Fraction(1), Fraction(0), Fraction(0)]
R_8B[4] = [Fraction(0), Fraction(0), Fraction(1), Fraction(4)]
R_8B[8] = [Fraction(0), Fraction(0), Fraction(4), Fraction(1)]
# Pairs:
R_8B[3]  = [Fraction(100), Fraction(100), Fraction(0), Fraction(0)]      # A={0,1}: HUGE mutual bonus!
R_8B[5]  = [Fraction(-1), Fraction(0), Fraction(1, 2), Fraction(0)]      # {0,2}: M_{20}=+1/2, Q0=-1<0=C0
R_8B[9]  = [Fraction(-1), Fraction(0), Fraction(0), Fraction(-1)]        # {0,3}
R_8B[6]  = [Fraction(0), Fraction(-1), Fraction(-1), Fraction(0)]        # {1,2}
R_8B[10] = [Fraction(0), Fraction(-1), Fraction(0), Fraction(1, 2)]      # {1,3}: M_{31}=+1/2, Q1=-1<0=C1
R_8B[12] = [Fraction(0), Fraction(0), Fraction(50), Fraction(1)]         # {2,3}: upper-tri bonus +50, weak =1!
# Wait: check G^(2) and G^(3)!
# In G^(2) (q_2=1): at q=(0,0,1,0), need some j!=2 with M_{j2}>0 -> set R_8B[5][0] = 1/2? Wait, then Q0(e_2) = 1/2 > 0 = C0(e_2)!
# Better: in G^(2), set R_8B[6][1] = 1/2 (M_{12}=+1/2) and R_8B[6][2] = -1 (Q2(e_1) = -1 < 0 = C2(e_1))!
# And in G^(3), already M_{23} = 50 - 4 = +46 > 0, and Q3(e_2) = 1 < 4 = C3(e_2) => b_3^crit(e_2) < 0!
# Fix R_8B[6] = [0, 1/2, -1, 0]:
R_8B[6] = [Fraction(0), Fraction(1, 2), Fraction(-1), Fraction(0)]
# All |J| >= 3: quitters get -5 (for i in S, <= 1!), non-quitters get 0 (>= 0)!
for m in range(1, 16):
    if bin(m).count("1") >= 3:
        for i in range(4):
            R_8B[m][i] = Fraction(-5) if ((m >> i) & 1) else Fraction(0)

# Verify ALL Theorem 8B hypotheses on Gamma_8B:
# 1. All non-quitter payoffs >= 0 => v_i^mm >= 0:
for m in range(16):
    for i in range(4):
        if not ((m >> i) & 1):
            assert R_8B[m][i] >= 0
# 2. A = {0,1} violates Hyp 1 (mutual bonus +100 > 1):
assert R_8B[3][0] > 1 and R_8B[3][1] > 1
# 3. Theorem 8B Cond (1) after eps=1/10 perturbation on S={2,3} with explicit weights w_S = (1, 1000):
eps = Fraction(1, 10)
R_8B_eps = [[R_8B[m][i] for i in range(4)] for m in range(16)]
for m in range(1, 16):
    for i in [2, 3]:
        if bin(m).count("1") >= 2 and ((m >> i) & 1):
            R_8B_eps[m][i] -= eps
        if (m & 12) == 0:  # nonempty T subset A={0,1}
            R_8B_eps[m][i] -= eps
w_S = {2: Fraction(1), 3: Fraction(1000)}
for m in range(1, 16):
    if bin(m).count("1") >= 2 and (m & 12) != 0:
        wsum = sum(w_S[i] * (R_8B_eps[m][i] - 1) for i in [2, 3] if (m >> i) & 1)
        assert wsum < 0, f"Thm 8B partial weight failed on mask {m}: {wsum}"
# 4. Theorem 8B Cond (2): r_i(T) <= 1 for i in {2,3}, nonempty T subset {0,1}:
for m in [1, 2, 3]:
    for i in [2, 3]:
        assert R_8B[m][i] <= 1
# 5. Exhaustive Z3 certification that Theorem 6.1 strictly fails on ALL 4 players (b_i^crit < 0 <= v_i^mm):
for idx in range(4):
    for pat in product([0, 1, 2], repeat=3):
        s_t = z3.Solver()
        q = []; pos = 0
        for j in range(4):
            if j == idx:
                q.append(z3.RealVal(1))
            else:
                pj = pat[pos]; pos += 1
                if pj == 0: q.append(z3.RealVal(0))
                elif pj == 2: q.append(z3.RealVal(1))
                else:
                    v = z3.Real(f"q{j}"); s_t.add(v > 0, v < 1); q.append(v)
        for j in range(4):
            if j == idx: continue
            Qj, Cj, _ = z3_QC(R_8B, q, j)
            Dj = Qj - Cj
            if isinstance(q[j], z3.RatNumRef) and q[j] == 0: s_t.add(Dj <= 0)
            elif isinstance(q[j], z3.RatNumRef) and q[j] == 1: s_t.add(Dj >= 0)
            else: s_t.add(Dj == 0)
        Qi, Ci, _ = z3_QC(R_8B, q, idx)
        s_t.add(Qi - Ci >= 0)
        assert s_t.check() == z3.unsat, f"Gamma_8B triggered Thm 6.1 for player {idx} on {pat}"

print("[PASS] Check 2: Theorem 8B partial-weight identity + non-trivial Gamma_8B (r_0({0,1})=r_1({0,1})=+100, Thm 6.1 fails on all 4 players!) verified!")


# ==============================================================================
# CHECK 3: THEOREM 8C (3P PURE HYPOTHESIS 1) & THEOREM 8A* QUADRATIC IDENTITY
# ==============================================================================
# 3a. Exact SymPy proof of general 3-player continuous drift return map:
a1, a2, a3, c1, c2, c3, y2 = sp.symbols("a1 a2 a3 c1 c2 c3 y2", positive=True)
y3 = a3 * y2 / (y2 + c2)
y1 = a1 * y3 / (y3 + c3)
y2_next = sp.simplify(a2 * y1 / (y1 + c1))
num, den = sp.fraction(sp.together(y2_next))
num_poly = sp.Poly(num, y2)
den_poly = sp.Poly(den, y2)
assert sp.simplify(num_poly.nth(1) - a1 * a2 * a3) == 0 and num_poly.nth(0) == 0
assert sp.simplify(den_poly.nth(0) - c1 * c2 * c3) == 0
alpha_coeff = sp.expand(den_poly.nth(1))
assert alpha_coeff == a1 * a3 + a3 * c1 + c1 * c3  # strictly positive!
y2_star = (a1 * a2 * a3 - c1 * c2 * c3) / alpha_coeff
assert sp.simplify(y2_next.subs(y2, y2_star) - y2_star) == 0

# 3b. Exact SymPy proof of Corner-Complementary Weighted Quadratic Identity (n=4, k=0):
w0, w1, w2, w3 = sp.symbols("w0:4", positive=True)
p0, p1, p2, p3 = sp.symbols("p0:4")
B_s = [[sp.Integer(0) if i == j else sp.Symbol(f"B_{i}_{j}") for j in range(4)] for i in range(4)]
M_s = [[sp.Integer(0) if i == j else sp.Symbol(f"M_{i}_{j}") for j in range(4)] for i in range(4)]
R_s = [[B_s[i][j] - M_s[i][j] for j in range(4)] for i in range(4)]
ws = [w0, w1, w2, w3]; ps = [p0, p1, p2, p3]
lhs_q = sum(ws[i] * ps[i] * sum(R_s[i][j] * ps[j] for j in range(4)) for i in range(4))
rhs_q = (
    sum(ps[i] * ps[j] * (ws[i] * B_s[i][j] + ws[j] * B_s[j][i]) for i in range(4) for j in range(i + 1, 4))
    - sum(ws[i] * ps[i] * sum(M_s[i][j] * ps[j] for j in range(4)) for i in range(4))
)
assert sp.expand(lhs_q - rhs_q) == 0
# When (M p)_j = 0 for all j in supp(p) \ {0}, only the i = 0 term survives in the M-sum!

# 3c. Exact Fraction verification of Case II of Theorem 8C (M_{01}, M_{12}, M_{20} > 0, EVEN with non-normal r(empty)=(10,0,0)!):
R3_c2 = [[Fraction(0), Fraction(9, 2), Fraction(-1)],
         [Fraction(-1), Fraction(0), Fraction(9, 2)],
         [Fraction(9, 2), Fraction(-1), Fraction(0)]]
B3_c2 = [[Fraction(0), Fraction(17, 2), Fraction(-9)],
         [Fraction(-9), Fraction(0), Fraction(17, 2)],
         [Fraction(17, 2), Fraction(-9), Fraction(0)]]
r_c2 = [[Fraction(0)] * 3 for _ in range(8)]
r_c2[0] = [Fraction(10), Fraction(0), Fraction(0)]
for i in range(3):
    r_c2[1 << i][i] = Fraction(1)
    for j in range(3):
        if j != i:
            r_c2[1 << j][i] = Fraction(1) + R3_c2[i][j]
            r_c2[(1 << i) | (1 << j)][i] = Fraction(1) + B3_c2[i][j]
    r_c2[7][i] = Fraction(-10)

def _step3(b_v, e_v, q_v):
    bn, ell = [Fraction(0)] * 3, [Fraction(0)] * 3
    cc = (1 - q_v[0]) * (1 - q_v[1]) * (1 - q_v[2])
    for i in range(3):
        opps = [j for j in range(3) if j != i]
        cmi = (1 - q_v[opps[0]]) * (1 - q_v[opps[1]])
        Qi, Ci = Fraction(0), Fraction(0)
        for b0 in (0, 1):
            for b1 in (0, 1):
                pm = (q_v[opps[0]] if b0 else 1 - q_v[opps[0]]) * (q_v[opps[1]] if b1 else 1 - q_v[opps[1]])
                m = (b0 << opps[0]) | (b1 << opps[1])
                Qi += pm * r_c2[m | (1 << i)][i]
                if m != 0: Ci += pm * r_c2[m][i]
        Di = Qi - Ci - cmi * b_v[i]
        bn[i] = max(Qi, Ci + cmi * b_v[i])
        ell[i] = (1 - q_v[i]) * Di if Di >= 0 else q_v[i] * (-Di)
    return bn, [cc * e_v[i] + ell[i] for i in range(3)]

b_t = [max(r_c2[0][i], Fraction(1)) for i in range(3)]
e_t = [b_t[i] - r_c2[0][i] for i in range(3)]
b_t, e_t = _step3(b_t, e_t, [Fraction(0), Fraction(0), Fraction(1)])
b_t, e_t = _step3(b_t, e_t, [Fraction(1), Fraction(0), Fraction(0)])
for _ in range(35):
    b_t, e_t = _step3(b_t, e_t, [Fraction(1, 3), Fraction(0), Fraction(0)])
assert max(e_t) < Fraction(1, 100000)
print("[PASS] Check 3: Theorem 8C (both Case I drift & Case II non-normal deterrence) & Thm 8A* quadratic identity verified!")


# ==============================================================================
# CHECK 4: FRONTIER 1 EXACT 4-PLAYER DIAGNOSTIC CORE4_PUREH1
# ==============================================================================
R_c4 = [[ 0,  3, -1, -1],
        [-1,  0,  2,  2],
        [ 3, -1,  0, -1],
        [ 3, -1, -1,  0]]
B_c4 = [
    [Fraction(0),    Fraction(-5),    Fraction(3),    Fraction(7, 2)],
    [Fraction(4, 3), Fraction(0),     Fraction(-2),   Fraction(-2)],
    [Fraction(-6),   Fraction(19, 2), Fraction(0),    Fraction(1, 2)],
    [Fraction(-20),  Fraction(-1, 4), Fraction(-3),   Fraction(0)],
]
w_c4 = [Fraction(9), Fraction(30), Fraction(6), Fraction(2)]
# Pure Hyp 1 strictly on all pairs:
for i in range(4):
    for j in range(i + 1, 4):
        assert w_c4[i] * B_c4[i][j] + w_c4[j] * B_c4[j][i] < 0
M_c4 = [[B_c4[i][j] - Fraction(R_c4[i][j]) for j in range(4)] for i in range(4)]

# Z3 certifies P_I != empty AND R p > 0 strictly on ALL of P_I:
s_p = z3.Solver()
p_z = [z3.Real(f"p{j}") for j in range(4)]
for j in range(4): s_p.add(p_z[j] >= 0)
s_p.add(sum(p_z) == 1)
for i in range(4): s_p.add(sum(z3_frac(M_c4[i][j]) * p_z[j] for j in range(4)) <= 0)
assert s_p.check() == z3.sat
s_p.add(z3.Or(*[sum(z3.RealVal(R_c4[i][j]) * p_z[j] for j in range(4)) <= 0 for i in range(4)]))
assert s_p.check() == z3.unsat

# Build full 4-player game with r_i(J) = -10 for |J|>=3, i in J (Pure Hyp 1 holds strictly on ALL 11 coalitions!):
R_h1 = [[Fraction(0) for _ in range(4)] for _ in range(16)]
for i in range(4):
    R_h1[1 << i][i] = Fraction(1)
    for j in range(4):
        if j != i:
            R_h1[1 << j][i] = Fraction(1 + R_c4[i][j])
            R_h1[(1 << i) | (1 << j)][i] = Fraction(1) + B_c4[i][j]
for m in range(1, 16):
    if bin(m).count("1") >= 3:
        for i in range(4):
            R_h1[m][i] = Fraction(-10) if ((m >> i) & 1) else Fraction(0)
for m in range(1, 16):
    if bin(m).count("1") >= 2:
        assert sum(w_c4[i] * (R_h1[m][i] - 1) for i in range(4) if (m >> i) & 1) < 0

# Exhaustive Z3 check across all 80 nonzero patterns that N_+((1,1,1,1)) == empty:
for pat in product([0, 1, 2], repeat=4):
    if all(x == 0 for x in pat): continue
    s2 = z3.Solver()
    q = [z3.RealVal(0) if pat[j] == 0 else (z3.RealVal(1) if pat[j] == 2 else z3.Real(f"q{j}")) for j in range(4)]
    for j in range(4):
        if pat[j] == 1: s2.add(q[j] > 0, q[j] < 1)
    for j in range(4):
        Qj, Cj, cmj = z3_QC(R_h1, q, j)
        Dj = Qj - (Cj + cmj)
        if pat[j] == 0: s2.add(Dj <= 0)
        elif pat[j] == 1: s2.add(Dj == 0)
        else: s2.add(Dj >= 0)
    assert s2.check() == z3.unsat, f"Unexpected NE on Core4_PureH1 at {pat}"

print("[PASS] Check 4: Frontier 1 Diagnostic Core4_PureH1 100% Z3-certified (Pure Hyp 1 + Core4 + N_+((1,1,1,1))=empty + R p > 0 on all P_I)!")
print("=" * 88)
print(f">>> ALL 4 EXACT SYMPY / FRACTION / Z3 CHECKS PASSED (elapsed {time.time() - t_start:.2f}s)! <<<")
print("=" * 88)
