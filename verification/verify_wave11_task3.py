"""Wave 11 Task 3. Exact checks. Run with python -B verify_wave11_task3.py."""
from fractions import Fraction as F
from itertools import product, permutations, combinations
from math import prod
from pathlib import Path

import sympy as sp
import z3 as z


def proved(expr):
    solver = z.SolverFor("QF_NRA")
    solver.add(z.Not(expr))
    assert solver.check() == z.unsat, solver


def branches(i, q, payoff, v):
    # Quit, continue. Enumerate all opponent actions including all-continue.
    out = []
    for f in (1, 0):
        s = 0
        for a in product((0, 1), repeat=4):
            if a[i] == f:
                p = prod((x if bit else 1-x) for j, (x, bit) in
                         enumerate(zip(q, a)) if j != i)
                s += p * (payoff(i, a) if any(a) else v)
        out.append(s)
    return out


def selector(i, a):
    return 2*a[(1, 0, 0, 1)[i]] + int(all(a))


def additive(i, a):
    j = next(k for k in (0, 2) if k != i)
    k = next(k for k in (1, 3) if k != i)
    return a[j]-a[k]


def symbolic():
    x, y, h, v = sp.symbols("x y h v")
    half = F(1, 2)
    for i in range(4):
        w = 1 + (y, x, x, y)[i]
        q = [(1+x)/2, (1+y)/2, 0, 0]
        assert all(sp.expand(r-w) == 0 for r in branches(i, q, selector, 0))
        Q, C = branches(i, [half]*4, selector, v)
        assert Q == F(9, 8) and sp.expand(C-1-v/8) == 0
        for sign in (-1, 1):
            q = [2*h if (-1)**j == sign else h for j in range(4)]
            Q, C = branches(i, q, additive, v)
            d = prod(1-t for j, t in enumerate(q) if j != i)
            assert sp.expand(Q-sign*h) == sp.expand(C-sign*h-d*v) == 0
    a, b, r = sp.symbols("a b r")
    assert sp.expand(((a+b)**4+(a-b)**4)/2-a**4-6*a*a*b*b-b**4) == 0
    assert sp.expand((a-r*b)**2+(b+r*a)**2-(1+r*r)*(a*a+b*b)) == 0
    print("Tier 2: full selector and cyclic Bellman identities, moments, rotation")


def scalar_checks():
    x, y, d, e, p, c, u, v = z.Reals("x y d e p c u v")
    ab = lambda w: z.If(w >= 0, w, -w)
    mx = lambda a, b: z.If(a > b, a, b)
    # A max of a constant and an affine branch has the asserted secant.
    dy = mx(c, y+d*v) - mx(c, y+d*u)
    proved(z.Implies(z.And(d >= 0, d <= 1, v >= u), z.And(dy >= 0, dy <= d*(v-u))))
    # Abel summation one step, including signed inputs.
    proved(z.Implies(z.And(p >= 0, p <= 1, e >= 0, ab(x) <= e, ab(y) <= e),
                     ab(p*x + (1-p)*y) <= e))
    proved(z.Implies(z.And(e >= 0, ab(x) <= e, ab(y) <= e, x*y <= 0),
                     ab(x+y) <= e))
    # Every terminal displacement on the unit circle causes a large gap.
    gap = lambda w: mx(9, 9+w)/8 - (18+w)/16
    proved(z.Implies(x*x+y*y == 1, mx(gap(x), gap(y))**2 >= z.RealVal("1/512")))
    # Contraction after an independent word and one-step minimum hazard estimate.
    proved(z.Implies(z.And(d >= 0, d <= 1, p >= 0, p <= 1),
                     p*p*(1-d) <= p*p-(p*d)**2))
    print("Tier 3: five scalar QF_NRA negations UNSAT")


def round_law(rows):
    # Each row lists (point, probability). Exact distribution on rounded words.
    d = len(rows[0][0][0])
    points = [[sp.Matrix(a) for a, _ in row] for row in rows]
    def vec(t, w):
        return sum((x*a for x, a in zip(w, points[t])), sp.zeros(d, 1))
    def visit(ws, mass, final):
        active = []
        for t, w in enumerate(ws):
            support = [j for j, x in enumerate(w) if x]
            active += [(t, support[0], j) for j in support[1:]]
        if not active:
            yield tuple(w.index(1) for w in ws), mass
            return
        if not final and len(active) <= d:
            yield ws, mass
            return
        if final:
            step = [1]+[0]*(len(active)-1)
        else:
            mat = sp.Matrix.hstack(*(points[t][j]-points[t][k] for t,k,j in active))
            step = mat.nullspace()[0]
            assert mat*step == sp.zeros(d, 1)
        change = [[F(0)]*len(w) for w in ws]
        for (t,k,j), r in zip(active, step):
            change[t][k] -= F(r)
            change[t][j] += F(r)
        def dist(s):
            return min(-x/(s*y) for w, dw in zip(ws, change)
                       for x,y in zip(w,dw) if s*y < 0)
        a, b = dist(1), dist(-1)
        for h, prob in ((a, b/(a+b)), (-b, a/(a+b))):
            nxt = [[x+h*y for x,y in zip(w,dw)] for w,dw in zip(ws, change)]
            assert all(min(w) >= 0 and sum(w) == 1 for w in nxt)
            if not final:
                assert sum((vec(t,w)-vec(t,z0) for t,(w,z0) in enumerate(zip(nxt,ws))),
                           sp.zeros(d,1)) == sp.zeros(d,1)
            yield from visit(nxt, mass*prob, final)
    states = [([], F(1))]
    for row in rows:
        states = [a for ws, p in states for a in
                  visit(ws+[[F(x) for _,x in row]], p, False)]
    return [a for ws,p in states for a in visit(ws, p, True)]


def rounding_check():
    A = [((1,0), F(1,3)), ((0,1), F(1,3)), ((-1,-1), F(1,3))]
    B = [((1,-1), F(1,4)), ((F(-1,3),F(1,3)), F(3,4))]
    C = [((1,1), F(1,2)), ((-1,-1), F(1,2))]
    rows = [A,B,C,B,A,C,B]
    law = round_law(rows)
    assert sum(p for _,p in law) == 1
    for t, row in enumerate(rows):
        for j, (_, q) in enumerate(row):
            assert sum(p for word,p in law if word[t] == j) == q
    for word,p in law:
        assert p > 0
        for i in range(2):
            s = F(0)
            for t,j in enumerate(word):
                s += rows[t][j][0][i]
                assert abs(s) <= 4
    print("Tier 2: dependent rounding,", len(law), "leaves, all marginals and prefixes")


def track(qs, payoff):
    b = [F(0)]*4
    u = b[:]
    for q in reversed(qs):
        for i in range(4):
            b[i] = max(branches(i,q,payoff,b[i]))
            Q, C = branches(i,q,payoff,u[i])
            u[i] = q[i]*Q+(1-q[i])*C
    return b,u


def games():
    m = 8
    h = F(1,8*m)
    q = [[h*(1+int(j%2 == s)) for j in range(4)] for s in range(2)]
    mean = [F(0)]*4
    for word in product(range(2), repeat=m):
        b,u = track([q[j] for j in word], additive)
        for i in range(4):
            mean[i] += (b[i]-u[i])/2**m
            if all(a != c for a,c in zip(word,word[1:])):
                assert 0 <= b[i]-u[i] <= 2*h
    assert min(mean) > 0
    for w in (F(-1), F(-1,2), F(0), F(1,2), F(1)):
        b,u = track([[F(1,2)]*4, [0]*4, [(1+w)/2]*2+[0,0]], selector)
        assert all(bi-ui == abs(w)/16 for bi,ui in zip(b,u))
    print("Tier 2: 256 frozen cyclic words, mean gap row 0 =",mean[0])


def scheduling():
    # A family of exact one-step LCP data with a macroscopic first actor,
    # two small actors, arbitrary joining incentives and a nonzero seam input.
    # This tests the local comparison, not existence of divergent chains.
    def payoff(i, a):
        if sum(a) == 1:
            return a[i]-1
        return 1 if a[i] else -1
    tests = 0
    for m in (12, 24, 96, 192):
        for order in ((0, 1, 2), (0, 2, 1)):
            weights = [F(1,3), F(1,m), F(1,2*m), F(0)]
            z0 = 1-sum(weights)
            beta = F(1,m)
            assert z0 >= F(1,2)
            y = [(1-z0-w)/z0 for w in weights]
            assert max(y) <= 1
            W = []
            left = F(1)
            for i in order:
                pieces = 11 if i == 0 else 3
                for _ in range(pieces):
                    amount = weights[i]/pieces
                    q = [F(0)]*4
                    q[i] = amount/left
                    W.append(q)
                    left -= amount
            assert left == z0
            eps = max(max(q) for q in W)
            B = 6*beta/z0
            b = B+2*eps
            K = 2*beta/z0**2
            for i in range(4):
                for extra in (F(0), F(1,19), F(1,2)):
                    U, V, P, loss = y[i], y[i]+b+extra, F(1), F(0)
                    for q in reversed(W):
                        if q[i]:
                            loss += q[i]*max(0,U)
                        Q,C = branches(i,q,payoff,U)
                        U = q[i]*Q+(1-q[i])*C
                        V = max(branches(i,q,payoff,V))
                        P *= prod(1-q[j] for j in range(4) if j != i)
                        assert U >= -B
                    assert U == 0 and loss <= K*(1-P)
                    assert V-U <= b+P*extra+K*(1-P)
                    tests += 1
    print("Tier 2: ordered LCP local comparisons", tests)


def graphs():
    codes = (593,594,595,596,626,660,661,666,667,737,741,756,
             670,694,739,755,757,597,625,627,753)
    N = range(4)
    acyclic = []
    for code in codes:
        pos = {ij for k,ij in enumerate(permutations(N,2)) if (code>>k)&1}
        assert all(any(i!=j and (i,j) not in pos for i in N) for j in N)
        arcs = {(i,j) for i,j in pos if (j,i) not in pos}
        if not any(all((i,j) in arcs for i,j in zip(w,w[1:])) for w in product(N,repeat=5)):
            acyclic.append(code)
        if code == 660:
            assert not arcs and pos == {(0,3),(3,0),(1,2),(2,1)}
            for T in combinations(N,3):
                assert any(all((i,j) not in pos for j in T if j != i) for i in T)
    assert acyclic == [594,595,596,626,660,661,666,667,741,756,670,694,757]
    print("Tier 2: acyclic switch graphs",acyclic)


if __name__ == "__main__":
    assert __debug__ and Path(__file__).read_bytes().isascii()
    symbolic()
    scalar_checks()
    rounding_check()
    games()
    scheduling()
    graphs()
