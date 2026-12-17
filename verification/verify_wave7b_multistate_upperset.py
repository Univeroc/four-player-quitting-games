"""Wave 7B. Exact interval arithmetic on normalized payoff boxes and native NRA."""
from fractions import Fraction as F
from itertools import permutations
from math import prod
from pathlib import Path
import tempfile
import sympy as sp
import z3 as z

if not __debug__:
    raise RuntimeError("Assertions required")
N = range(4)
M = [list(map(F, line.split())) for line in """
-1 -1 -1 -1
0 -99/100 5/19 1
1 0 -1 -2/9
1/2 -1/2 10 0
1 1 0 -5/6
1/2 20 1/10000 0
1 -1/10000 1 0
0 10 0 0
-1 -1/9 -7/38 0
0 1 0 -1
1 0 1 -1
-1 1 1 -1
0 1 -1/4 -2/3
-1 1 -1 -1
2 0 0 -1
0 0 0 -1
""".strip().splitlines()]
eps = F(1, 10**6)
X = sp.symbols("a b c d")
caps = [F('-0.09'), F('-0.24'), F('-0.108'), 0]


class Box:
    def __init__(self, x, radius=0):
        self.lo, self.hi = x-radius, x+radius

    def __add__(self, other):
        other = asbox(other)
        return bounds(self.lo+other.lo, self.hi+other.hi)

    def __neg__(self):
        return bounds(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + -other

    def __mul__(self, other):
        other = asbox(other)
        v = [x*y for x in (self.lo,self.hi) for y in (other.lo,other.hi)]
        return bounds(min(v),max(v))

    __radd__ = __add__
    __rmul__ = __mul__


def asbox(x):
    return x if isinstance(x, Box) else Box(x)


def bounds(l,h):
    assert l <= h
    b = Box(l)
    b.hi = h
    return b


def audit(rows, radius, factor=1):
    R = [[Box(x, radius if m != 1 << i else 0) for i,x in enumerate(row)]
         for m,row in enumerate(rows)]
    U = [max(row[i].lo for row in R) for i in N]
    assert all(R[0][i].hi < 0 and R[1<<i][i].lo == R[1<<i][i].hi == 0 for i in N)
    edges = [(i,j) for i in N for j in N if i != j]
    assert all(R[1<<j][i].lo*R[1<<j][i].hi > 0 for i,j in edges)
    assert min(sum(1<<k for k,(i,j) in enumerate(edges) if R[1<<p[j]][p[i]].lo>0)
               for p in permutations(N)) == 595
    assert R[5][0].lo > 0 and R[5][2].lo > 0
    assert R[3][1].hi < 0 and R[6][1].hi < 0
    assert all(R[m][3].hi < 0 for m in range(9,16))
    assert max(R[2][3].hi,R[10][3].hi) < 0
    # Row-wise quit expectations differ from the unmodified polynomials by <= .000101.
    coefficient = F(10) - 2*(factor-1)
    for i in (0,1):
        for m in range(16):
            if m >> i & 1:

                # Coefficient for this opponent monomial
                poly = [(X[1]+X[2])*(F(1,2)-X[3]), X[0]*(coefficient*X[2]+X[3]-F(1,2))][i]
                val = F(sp.Poly(poly,*X).coeff_monomial(tuple(int(j!=i and m>>j&1) for j in N)))
                assert val-101*eps <= R[m][i].lo <= R[m][i].hi <= val+101*eps
    for i, masks, limits in [(0,[2,4,6],['-.49','-.49','-.99']),
                             (1,[1,4,5],['.491','-.99','-9.99'])]:
        for m,u in zip(masks,limits):
            assert (R[m|1<<i][i]-R[m][i]).hi < F(u)
    assert R[7][1].hi <= 10+eps and R[3][1].hi <= -F(".499999") and R[7][1].lo > 0 and R[3][1].hi < -F('.0495')*R[7][1].hi

    def point(S, x, sign=1):
        x = list(map(F,x))
        G,H,D,J = [],[],[],{}
        for i in N:
            g,h = Box(0),Box(0)
            for j in S:
                J[i,j] = Box(0)
            for m in range(1,16):
                if m>>i&1:
                    continue
                A = [j for j in N if m>>j&1]
                r = R[m|1<<i][i]
                g += r*prod(x[j] for j in A)
                h += (r-R[m][i])*prod(x[j] for j in A)
                for j in S:
                    if j in A:
                        J[i,j] += (R[m][i]-r)*prod(x[k] for k in A if k!=j)
            G.append(g)
            H.append(h)
            D.append(prod(1+x[j] for j in N if j!=i))
        det = sum((-1)**sum(a>b for k,a in enumerate(p) for b in p[k+1:]) *
                  prod(J[i,j] for i,j in zip(S,p)) for p in permutations(S))
        assert (det*sign).lo>0
        if sign>0:
            assert all(H[i].hi < U[i] for i in N)
        if len(S)==3:
            limits = map(F,(".599",".509",".509","3.499",".363",".499"))
            assert all(J[i,j].lo>next(limits) for i in S for j in S if i!=j)
        return G,H,D,det

    point((0,2),(1,0,1,0),-1)
    centers = {1:[0,F(".49"),F(".0001")-F(5,19),-2],
               2:[F("1.5"),F(1,6),-F(15,152),0],
               0:[-F(1,2),-F(7,3)-F(".0001"),-F(15,152),F(1,6)]}
    for i,S,x in [(1,(0,1),(1,0,0,0)),(2,(0,3),(0,0,0,'1.5')),
                  (0,(2,3),(0,0,1,'1.5'))]:
        g,h,d,det = point(S,x)
        assert all(h[j].lo <= centers[i][j] <= h[j].hi for j in N)
        assert det.lo > F([".010",".244","1.99"][i])
        assert factor*max(g[i].hi,(g[i]-h[i]).hi) < F(["-.099","-.249","-.110"][i])*d[i]
        assert all(factor*h[j].lo>=F(u) for j,u in zip(S,[("-.103",".166"),("0",".489"),("1.49","0")][i]))
        assert all(factor*h[j].lo >= (caps[j] if i==0 else 0) for j in S)
        assert factor*max(g[i].hi,(g[i]-h[i]).hi) < caps[i]*d[i]
    g,h,d,det = point((0,1,2),('.25','.01','.1',0))
    middle = [F("-.056"),F("-.22751")-F(factor-1,20),-F(269,3800)+F(".000025"),-F(3743,7200)]
    assert all(h[j].lo<=middle[j]<=h[j].hi for j in N)
    assert all(factor*h[j].lo>F(v) for j,v in enumerate(["-.059","-.239","-.074"]))
    assert all(factor*g[j].lo>F(v)*d[j] for j,v in enumerate([".049",".089",".0079"]))
    assert det.lo > F('.88')
    assert all(factor*h[i].lo>caps[i] and factor*g[i].lo>F('.0079')*d[i] for i in range(3))
    print("Tier 2 PASS: graph, signs, rectangular ceilings, triple")


def retry(rows, scale):
    weights = [scale**m.bit_count() for m in range(16)]
    assert min(weights)==scale**4 and max(weights[1:])<1
    y = [scale*x for x in X]
    def mass(m, odds):
        return prod(odds[j] for j in N if m>>j&1)
    assert sp.expand(sum(weights[m]*mass(m,X) for m in range(16))-prod(1+t for t in y))==0
    for i in N:
        A = [m for m in range(16) if not m>>i&1]
        D = prod(1+y[j] for j in N if j!=i)
        den = sum(weights[m|1<<i]*mass(m,X) for m in A)
        num = sum(weights[m|1<<i]*mass(m,X)*rows[m|1<<i][i] for m in A)
        g = sum(mass(m,y)*rows[m|1<<i][i] for m in A)
        C = sum(weights[m]*mass(m,X)*rows[m][i] for m in A if m)
        assert sp.expand(den-scale*D)==sp.expand(num-scale*g)==0
        assert sp.expand(D-sum(weights[m]*mass(m,X) for m in A))==0
        assert sp.expand(g-C-sum(mass(m,y)*(rows[m|1<<i][i]-rows[m][i]) for m in A if m))==0
    print("Tier 2 PASS: retry cancellation", scale)


def nra(folder):
    def exclude(name,*constraints):
        src = z.SolverFor("QF_NRA")
        src.add(*constraints)
        path = folder/(name+".smt2")
        path.write_text("(set-logic QF_NRA)\n"+src.to_smt2(),encoding="ascii")
        solver = z.SolverFor("QF_NRA")
        solver.from_file(str(path))
        assert len(solver.assertions())==len(constraints)>0
        assert solver.check()==z.unsat,name
    a,b,c,d = z.Reals("a b c d")
    exclude("arms",a>=0,b>=0,c>=0,d>=0,(b+c)*(1-2*d)<0,a*(496*c+50*d-25)<0)
    exclude("support",a>0,b>0,c>0, -499999*a+10000001*a*c>0,
            z.Or(2000*c<=99, -49*(b+c)-99*b*c>=-2,491*a-990*c-9990*a*c>=-20))
    k,r,p,h,e = z.Reals("k r p h e")
    exclude("hazard", k>0,r>0,p>0,p<=1,h>=0,h<1,e*(1-h)*p*p==r*h,
            k<=3*r*h+2*e,h*(k*p*p+r*(3*p*p+2))<k*p*p)
    print("Tier 3 PASS: 3 QF_NRA UNSAT")


if __name__ == "__main__":
    audit(M,eps)
    for scale,factor in [(F(1,2),1),(F(1,3),F(26,25))]:
        rows = [r[:] for r in M]
        rows[7][1] -= (factor-1)*2
        audit(rows,0,factor)
        retry([[factor*x for x in row] for row in rows],scale)
    with tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent) as tmp:
        nra(Path(tmp))
