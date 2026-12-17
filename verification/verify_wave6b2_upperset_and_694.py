"""Wave 6B-2. Run from the project venv with -B, never -O.
No numerical search or tolerance. Table row 0 is the perpetual payoff.
"""
from fractions import Fraction as F
from itertools import combinations, product, permutations
from math import lcm, prod
from pathlib import Path
from tempfile import TemporaryDirectory

import sympy as sy
import z3 as z

import verify_sp1_full_graph_reduction as sp1
import verify_sp33_down_player_and_nonsc as sp33
from verify_wave5_sc8_and_694_dichotomy import SC8_SPECS

if not __debug__:
    raise RuntimeError("Assertions are required")

N = range(4)
SUPPORTS = [S for k in (2, 3, 4) for S in combinations(N, k)]


def table(data):
    rows = [tuple(map(F, line.split())) for line in data.strip().splitlines()]
    assert len(rows) == 16 and all(len(r) == 4 for r in rows)
    return rows


SEP = table("""
-1 -1 -1 -1
0 -1 5/19 1
1 0 -1 -2/9
1/2 -1/2 10 0
1 1 0 -5/6
1/2 20 0 0
1 0 1 0
0 10 0 0
-1 -1/9 -7/38 0
0 1 0 -1
1 0 1 -1
-1 1 1 -1
0 1 -1/4 -2/3
-1 1 -1 -1
1 0 0 -1
0 0 0 -1
""")

LAST = table("""
-1 -1 -1 -1
0 -13 -260 65
-5 0 195 -35
-25 39 780 195
5 13 0 -13
45 -39 -520 -195
-15 -39 455 195
-25 -52 728 0
5 3 -40 0
4 39 0 -65
0 39 -780 -48
-1 -26 780 130
0 39 -50 -26
-10 13 -520 -520
5 26 -1040 -130
-5 -13 -520 -13
""")


def unsat(folder, name, constraints):
    # Replay each exact polynomial formula as an SMT-LIB file.
    source = z.SolverFor("QF_NRA")
    source.add(*constraints)
    path = folder / (name + ".smt2")
    path.write_text("(set-logic QF_NRA)\n" + source.to_smt2(), encoding="ascii")
    s = z.SolverFor("QF_NRA")
    s.from_file(str(path))
    assert len(s.assertions()) == len(source.assertions()) > 0
    answer = s.check()
    assert answer == z.unsat, (name, answer, s.model() if answer == z.sat else s.reason_unknown())


def integer_rows(rows):
    scale = [lcm(*(r[i].denominator for r in rows)) for i in N]
    return [tuple(int(v*scale[i]) for i, v in enumerate(r)) for r in rows]


def exclusions(folder, label, R):
    # R has integer payoffs after positive rescaling of each player's utilities.
    q = z.Reals("q0 q1 q2 q3")
    w = z.Reals("w0 w1 w2 w3")
    assert all(R[0][i] < R[1 << i][i] == 0 for i in N)
    ne = []
    for i in N:
        ne.extend([q[i] >= 0, q[i] <= 1])
        D = -w[i]*prod(1-q[j] for j in N if j != i)
        for m in range(1, 16):
            if m >> i & 1:
                continue
            mass = prod(q[j] if m >> j & 1 else 1-q[j] for j in N if j != i)
            D += (R[m | 1 << i][i] - R[m][i])*mass
        ne.extend([z.Or(q[i] == 0, D >= 0), z.Or(q[i] == 1, D <= 0)])
    x = z.Real("x")
    for j in N:
        # All real continuations, including the entire payoff box.
        unsat(folder, f"{label}_ext{j}", ne + [q[j] == 1])
        unsat(folder, f"{label}_lone{j}", [x > 0, x <= 1] +
              [x*R[(1 << i) | (1 << j)][i] <= R[1 << j][i] for i in N if i != j])


def bernstein(R, S):
    """Exact tensor subdivision of Q_i (1-c_{-i}) - C_i. Python integers throughout."""
    k = len(S)
    vertices = list(product((0, 1), repeat=k))
    size = 3**k
    masks = [sum(b << j for j, b in zip(S, u)) for u in vertices]
    net = [[0]*size for _ in N]
    for a, u in enumerate(vertices):
        for b, v in enumerate(vertices):
            t = tuple(x+y for x, y in zip(u, v))
            ix = sum(y*3**j for j, y in enumerate(t))
            weight = 2**(k-t.count(1))
            for i in N:
                m, h = masks[a] & ~(1 << i), masks[b] & ~(1 << i)
                Q = R[m | 1 << i][i]
                C = R[m][i] if m else 0
                net[i][ix] += weight*(Q*int(h != 0)-C)
    assert all(row[0] == 0 for row in net)
    M = sy.Matrix([[R[1 << j][i] for j in S] for i in S])
    w = sy.ones(1, k)*M.inv()
    den = lcm(*(int(a.q) for a in w))
    w = [int(a*den) for a in w]
    assert sy.Matrix([w])*M == den*sy.ones(1, k)

    def split(net, axis):
        step = 3**axis
        left, right = [], []
        for row in net:
            L, H = row.copy(), row.copy()
            for a in range(size):
                if (a//step) % 3:
                    continue
                b, c = a+step, a+2*step
                x, y, u = row[a], row[b], row[c]
                L[a], L[b], L[c] = 4*x, 2*(x+y), x+2*y+u
                H[a], H[b], H[c] = L[c], 2*(y+u), 4*u
            left.append(L)
            right.append(H)
        return left, right

    stack = [(net, 0, True)]
    boxes = 0
    while stack:
        B, depth, origin = stack.pop()
        boxes += 1
        assert depth <= 100 and boxes <= 20000, (S, depth, boxes)
        if any(min(B[i]) > 0 or (i in S and max(B[i]) < 0) for i in N):
            continue
        if origin and all(sum(v*B[i][j] for v, i in zip(w, S)) < 0
                          for j in range(1, size)):
            continue
        L, H = split(B, depth % k)
        stack.extend([(H, depth+1, False), (L, depth+1, origin)])
    return boxes


def graph(R, code):
    M = [[R[1 << j][i] for j in N] for i in N]
    edges = {(i, j) for i, j in sp1.E if M[i][j] > 0}
    assert edges == sp1.adj(code) and all(M[i][j] != 0 for i, j in sp1.E)
    assert all(any(M[i][j] < 0 for i in N) for j in N)
    assert min(sum(1 << sp1.E.index((p[i], p[j])) for i, j in edges)
               for p in permutations(N)) == code
    assert sp1.deg(M) == 1
    if code in (593, 737, 739):
        edge = (0, 1) if code == 593 else (3, 0)
        A = {(i, j) for i, j in edges if (j, i) not in edges} - {edge}
        assert not any(all((p[i-1], p[i]) in A for i in range(k))
                       for k in (3, 4) for p in permutations(N, k))
        assert sp1.escape(M, *edge)
    else:
        assert sp1.obstruct(M, 20)
    if code == 694:
        assert {(i, j) for i, j in edges if (j, i) not in edges} == {(0, 2), (1, 3)}
        p = (1, 2, 0, 1)
        for i in N:
            assert p[i] != i and p[p[i]] != i
            for m in range(1, 16):
                if not m >> i & 1:
                    L = R[m | 1 << i][i] - R[m][i]
                    assert L > 0 if m in [1 << j for j in N if p[j] == i] else L < 0
        A = sy.Matrix(M)
        assert [A.extract(S, S).det() for S in SUPPORTS] == [
            -65, 1300, -325, -2535, 105, -520, 4225, 1300, 3900, 10595, 20475]
        feasible = []
        for S in SUPPORTS:
            x = A.extract(S, S).inv()*sy.ones(len(S), 1)
            if min(x) < 0:
                continue
            assert min(x) > 0
            y = A.extract(N, S)*x
            if min(y) >= 1:
                assert all(y[j] > 1 for j in N if j not in S)
                feasible.append((S, tuple(x)))
        assert feasible == [(tuple(N), (F(895,819), F(517,315), F(61,63), F(55,63)))]

def floors(folder):
    a, b, c, d = odds = sy.symbols("a b c d")
    H, G = [], []
    for i in N:
        h = g = 0
        for m in range(1, 16):
            if m >> i & 1:
                continue
            p = prod(odds[j] for j in N if m >> j & 1)
            r = SEP[m | 1 << i][i]
            g += r*p
            h += (r-SEP[m][i])*p
        H.append(h)
        G.append(g)
    assert sy.expand(G[0]-(b+c)*(F(1,2)-d)) == 0
    assert sy.expand(G[1]-a*(10*c+d-F(1,2))) == 0
    assert G[2] == b-a*d-d/4
    assert all(k < 0 for k in sy.Poly(G[3], *odds).coeffs())
    assert [h.subs(d, 0) for h in H[:3]] == [
        -b/2-c/2-b*c, a/2-c-10*a*c, -5*a/19+2*b-10*a*b]
    A, B, C, D = z.Reals("a b c d")
    unsat(folder, "disjunction", [A >= 0, B >= 0, C >= 0, D >= 0,
                                   (B+C)*(1-2*D) < 0, A*(20*C+2*D-1) < 0])
    unsat(folder, "triple", [A > 0, B > 0, C > 0, A*(20*C-1) > 0,
                               z.Or(40*(-B/2-C/2-B*C) >= -1,
                                    40*(A/2-C-10*A*C) >= -1)])
    U = [max(row[i] for row in SEP) for i in N]
    assert U == [1, 20, 10, 1]
    t = sy.Symbol("t")
    def evaluate(x):
        S = [i for i in N if x[i] != 0]
        sub = dict(zip(odds, x))
        J = sy.Matrix([H[i] for i in S]).jacobian([odds[i] for i in S])
        return (S, [v.subs(sub) for v in H], [v.subs(sub) for v in G],
                [prod(1+x[j] for j in N if j != i) for i in N], (-J).subs(sub).det())

    # At 0 < t <= 1/100 all active H >= -2t and both branches are negative
    # in the targeted row. Affine endpoint tests are exact.
    def affine_nonnegative(p):
        p = sy.Poly(p, t)
        assert p.degree() <= 1 and p.eval(0) >= 0 and p.eval(F(1,100)) >= 0

    for i, x in enumerate([(0,t,0,1), (1,t,0,0), (t,0,0,1), (0,F(1,10),t,0)]):
        S, h, g, den, det = evaluate(x)
        assert det == [F(7,81), F(1,4), 2, 2][i]
        for j in N:
            affine_nonnegative(U[j]-h[j])
            if j in S:
                affine_nonnegative(h[j]+2*t)
        for p in (-g[i], h[i]-g[i]):
            affine_nonnegative(p)
            assert p.subs(t, F(1,100)) > 0
        if i in (1, 2):
            cap = {1: -F(1,2), 2: -F(7,38)}[i]
            assert max(g[i].subs(t, 0), (g[i]-h[i]).subs(t, 0)) == cap
            assert sy.sympify(den[i]).subs(t, 0) == 2
    caps = [-F(1,6), -F(1,2), -F(7,38), 0]
    S, h, g, den, det = evaluate((0,0,1,2))
    assert det == F(5,456) and h == [-F(1,2), -F(25,9), -F(5,38), F(1,6)]
    assert all(caps[i] <= h[i] <= U[i] for i in S)
    assert (g[0], g[0]-h[0], den[0]) == (-F(3,2), -1, 6)
    assert max(g[0], g[0]-h[0])/den[0] == caps[0]
    for i, m in [(1, 1), (2, 8), (3, 2)]:
        assert max(SEP[m][i], SEP[m | 1 << i][i]) <= caps[i]
    S, h, g, den, det = evaluate((F(1,4), F(1,100), F(1,10), 0))
    assert det == F(1353,1520)
    assert h == [-F(7,125), -F(9,40), -F(269,3800), -F(3743,7200)]
    assert all(caps[i] < h[i] < U[i] for i in S)
    assert [g[i]/den[i] for i in S] == [F(5,101), F(1,11), F(4,505)]
    print("595 floors: symbolic identities, four drops, caps, triple and 2 UNSAT PASS")


def verify(folder, label, rows, code):
    R = integer_rows(rows)
    graph(R, code)
    exclusions(folder, label, R)
    counts = [bernstein(R, S) for S in SUPPORTS]
    if label == "separation":
        assert counts == [1,1,1,1,11,7,19,23,309,73,231]
    if code == 694:
        assert counts == [19,31,1,21,27,43,205,31,149,163,3193]
    print(label, "degree +1, drift obstruction, 8 UNSAT, boxes", sum(counts), flush=True)
    return sum(counts)


def main(folder):
    floors(folder)
    verify(folder, "separation", SEP, 595)
    verify(folder, "694", LAST, 694)
    # Recheck the other twenty tables. SP3.3 uses a placeholder 0 at mask 0.
    old = list(zip(sp33.codes, [list(map(int, word)) for word in
               "1200 1230 1230 1302 1230 1302 1302 2010 2031 1230 1302 1302".split()]))
    seen = {694}
    totals = [0, 0]
    for k, specs in enumerate((old, SC8_SPECS)):
        for code, p in specs:
            assert code not in seen
            seen.add(code)
            R = sp33.game(code, p, 1, 10 if code == 596 else 1, 0, 1)
            R[0, :] = -1
            totals[k] += verify(folder, str(code), [tuple(map(F, r)) for r in R], code)
    expected = {int(line.split()[0]) for line in sp1.W.splitlines()} - sp1.closed
    assert seen == expected and len(seen) == 21
    print("Old non-SC and SC totals", totals)
    assert len(list(folder.glob("*.smt2"))) == 178
    print("PASS: 21/21 shortcut obstructions + separate 595 floor example, 178 UNSAT")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="wave6b2_") as tmp:
        main(Path(tmp))
