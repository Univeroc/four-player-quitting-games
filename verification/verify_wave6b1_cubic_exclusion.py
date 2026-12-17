"""Wave 6B-1. Exact identities and finite certificates. Run with Python -B."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, prod
from pathlib import Path
from tempfile import TemporaryDirectory

import sympy as S
import z3

I = range(4)
X = a, b, c, d = S.symbols("a b c d")
M = S.Matrix([[0, 2, -1, -1], [-1, 0, 2, 2],
              [2, -1, 0, -1], [2, -1, -1, 0]]) / 2
T, U = c + d, c*c + d*d
G = (909 - 3660*a - 4858*b - 2069*T + 3099*a*a + 6916*b*b
     + 5414*U - 6190*c*d + 9940*a*b + (3910*a + 5795*b)*T
     + 1331*a**3 + 264*(c**3 + d**3) + 1201*a*a*b + 2712*a*b*b
     + (1469*a*a + 13809*a*b)*T + (1050*a + 318*b)*U)
L = 10**6


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def net(f, degrees=None):
    """Tensor Bernstein controls on the unit box, scaled by a positive integer."""
    p = S.Poly(S.expand(f), *X)
    deg = degrees or p.degree_list()
    require(all(k<=n for k,n in zip(p.degree_list(),deg)), "degree limits")
    basis = list(product(*(range(n+1) for n in deg)))
    terms = [(e, Q(int(v.p), int(v.q)) / prod(comb(n,k) for n,k in zip(deg,e)))
             for e,v in p.terms()]
    from math import lcm
    den = lcm(*(v.denominator for _,v in terms))
    terms = [(e,int(v*den)) for e,v in terms]
    controls = {i:sum(v*prod(comb(j,k) for j,k in zip(i,e)) for e,v in terms)
                for i in basis}
    return deg, controls


def positive(f, name, alternative=None):
    deg, init = net(f)
    axes = [i for i,n in enumerate(deg) if n]
    # Left and right de Casteljau controls at 1/2, both multiplied by 2**n.
    rules = {}
    for i in axes:
        n = deg[i]
        for side in range(2):
            rows = {}
            for e in init:
                start, length = (e[i], n-e[i]) if side else (0,e[i])
                rows[e] = [(e[:i]+(start+k,)+e[i+1:], comb(length,k) << (n-length))
                           for k in range(length+1)]
            rules[i,side] = rows

    alt = None
    if alternative is not None:
        alt_deg, alt = net(alternative, deg)
        require(alt_deg==deg, "alternative degrees")

    def visit(ctrl, level, other):
        if min(ctrl.values()) > 0 or (other is not None and min(other.values())>0):
            return 1, level
        require(level < 80, (name, "unresolved box"))
        require(other is not None or all(v > 0 for e,v in ctrl.items()
                    if all(j in (0,n) for j,n in zip(e,deg))), (name, "corner",level))
        i = axes[level % len(axes)]
        children = []
        for side in range(2):
            sub = {e:sum(ctrl[j]*w for j,w in row) for e,row in rules[i,side].items()}
            nxt = None if other is None else {
                e:sum(other[j]*w for j,w in row) for e,row in rules[i,side].items()}
            children.append(visit(sub, level+1, nxt))
        return sum(t[0] for t in children), max(t[1] for t in children)

    leaves, depth = visit(init, 0, alt)
    print(f"  {name} > 0: {leaves} boxes, maximum depth {depth}")


def witness():
    print("Tier 2: exact Bernstein certificates")
    positive(G-1, "floor")
    x0 = [S.Rational(435,1000), S.Rational(19,1000),0,0]
    require(G.subs(dict(zip(X,x0)))==S.Rational(497964591,50000000)<10, "face value")
    positive(G-10, "max(G-10, G_c+G_d)", G.diff(c)+G.diff(d))
    full = dict(zip(X, [(3*x-1)/2 for x in X]))
    require(G.subs(dict.fromkeys(X,0))+1 < S.Rational(L,3), "seed")
    for j,x in enumerate(X):
        derivative = S.diff(G,x)
        positive(derivative.subs(x,1).subs(full), f"upper {j+1}")
        positive(L-6*derivative.subs(full), f"monotonicity {j+1}")
        h = L*x/6-G-1-sum(G.diff(X[i])*(M[i,j]-X[i]) for i in I if i!=j)
        positive(h, f"PDE {j+1}")


# For a row of type i, 0 evaluates H, 1..4 evaluate the active PDE
# residual, and 5..8 evaluate the upper partial in coordinate i-4.
DATA = [
    (0, "0100", 289809936), (0, "1100", 12130956), (0, "2000", 20171886),
    (1, "0000", 4739223), (1, "0011", 30651768), (1, "0022", 4926177),
    (1, "0100", 43084224), (5, "3000", 5494004), (2, "0011", 48167064),
    (2, "1000", 2473740), (2, "2000", 44253378), (6, "0300", 1469544),
    (3, "0100", 100145916), (3, "1000", 43671288)
]


def linear_tests():
    from sympy.polys.matrices import DomainMatrix
    t, u = S.symbols("t u")
    mt = M.subs(-S.Rational(1,2), -t)

    def row(f, i, digits):
        y = [S.Rational(k,3) for k in map(int,digits)]
        if 1 <= i <= 4:
            require(y[i-1]==0, "active")
            f = -f-sum((mt[k,i-1]-x)*f.diff(x) for k,x in enumerate(X))
        elif i > 4:
            require(y[i-5]==1, "upper")
            y = [(1+t)*v-t for v in y]
            f = f.diff(X[i-5])
        return f.subs(dict(zip(X,y)))

    exps = [e for e in product(range(4), repeat=4) if sum(e)<=3]
    sym = lambda f: (f+f.xreplace({c:d, d:c}))/2
    monos = [prod(x**k for x,k in zip(X,e)) for e in exps]
    table = S.Matrix([[row(sym(f),i,h) for i,h,_ in DATA] for f in monos])
    weights = S.Matrix([w for _,_,w in DATA])
    require(min(weights)>0 and sum(w for i,_,w in DATA if i==0)==322112778, "weights")
    defect = sum(f*k for f,k in zip(monos, table.subs(t,S.Rational(1,2))*weights))
    expected = (3164968*b*(U+c*d)-3474849*b*b*T-3978395*a*(U+c*d)
                +1740887*a*b*T+(17750741*a*b*b+17071804*a*a*T-28589066*a*a*b)/3)
    require(S.expand(defect-expected)==0 and len(monos)==35, "mixed defect")
    diag = [i for i,e in enumerate(exps) if sum(e)<3 or max(e)==3]
    chosen = [i for i in diag if exps[i][2]<=exps[i][3] and monos[i]!=c*d]
    B = 2*table[chosen,:]
    require(B.shape==(13,14), "basis")
    # A polynomial kernel, checked directly on all 19 columns.
    Z = DomainMatrix.from_Matrix(B,fmt="dense").nullspace().to_Matrix()
    require(Z.shape==(1,14), "kernel")
    z = Z.T
    z = z * (weights[0]/z[0].subs(t,S.Rational(1,2)))
    require(z.subs(t,S.Rational(1,2))==weights, "central normalization")
    require(all(S.expand(v)==0 for v in table[diag,:]*z), "parametric kernel")
    for v in z:
        p = S.Poly(v.subs(t,(497+15*u)/1000),u)
        require(p.degree()<=9, "kernel degree")
        for i in range(10):
            require(sum(p.nth(k)*comb(i,k)/comb(9,k) for k in range(i+1))>0,
                    "interval weight")
    print("Tier 2: 35 monomial defects, 19 identities, 140 positive controls")


def algebra():
    t, m, r, v, s, f, g, k = S.symbols("t m r v s f g k")
    p = sum(z*t**i for i,z in enumerate((f,g,k,m)))
    require(S.expand(p.subs(t,1)-p.subs(t,0)-g-p.diff(t,2).subs(t,S.Rational(1,3))/2)==0,
            "cubic tangent identity")
    require(S.expand(s-((1-t)*v+t*r)
                     +(1-t)*(v-r)-(s-r))==0, "clipped drift")
    delta, slope = S.symbols("delta slope")
    hermite = slope*t-(3*delta+2*slope)*t**2+(2*delta+slope)*t**3
    require([S.expand(z) for z in (hermite.subs(t,1)+delta,
             hermite.diff(t).subs(t,1),hermite.diff(t,2).subs(t,0)+6*delta+4*slope,
             hermite.diff(t,3)-12*delta-6*slope)]==[0]*4, "contact interpolation")
    # Basis conversion and both de Casteljau orientations.
    for n in (0,1,2,3,9):
        basis = [comb(n,i)*t**i*(1-t)**(n-i) for i in range(n+1)]
        for k in range(n+1):
            require(S.expand(sum(S.Rational(comb(i,k),comb(n,k))*b0
                                 for i,b0 in enumerate(basis))-t**k)==0, "basis")
            if n<=3:
                for side in (0,1):
                    ctrl = [comb(n-i,k-i) if i<=k else 0 for i in range(n+1)] if side else [
                        comb(i,k) for i in range(n+1)]
                    sub = sum(b0*ctrl[i]/2**(n-i if side else i) for i,b0 in enumerate(basis))
                    require(S.expand(sub-basis[k].subs(t,(t+side)/2))==0, "subdivision")
    # Generic Core4 chord in homogeneous coordinates.
    A,B,C,D,E,J,H,K,R,Lm,W,Y = S.symbols("A B C D E J H K R Lm W Y")
    t0,u0,v0,P = S.symbols("t0 u0 v0 P")
    mat = S.Matrix([[0,A,-B,-C],[-D,0,E,J],[H,-K,0,-R],[W,-Y,-Lm,0]])
    sub = {H:K*t0+R*v0, W:Y*t0+Lm*u0, A:(B*u0+C*v0)/t0,
           J:(D*(1+P*(1+t0+u0+v0))-E*u0)/v0}
    w = S.Matrix([0,D*P,0,0])
    den = 1+P*(1+t0)
    y = (w+P*(mat[:,0]+t0*mat[:,1]))/den
    cycle = den*y+P*(u0*mat[:,2]+v0*mat[:,3])-(den+P*(u0+v0))*w
    require(all(S.cancel(z.subs(sub))==0 for z in cycle), "core return")
    require(all(S.cancel(z.subs(sub))==0 for z in
                den*y-P*S.Matrix([A*t0,0,R*v0,Lm*u0])), "core y")
    w = sum((M[:,j] for j in I),S.zeros(4,1))/4
    y = (4*w+3*(M[:,0]+M[:,1]))/10
    h = y-w
    ev = lambda p,z: p.subs(dict(zip(X,z)))
    grad = S.Matrix([G.diff(x) for x in X])
    q = ev((h.T*S.hessian(G,X)*h)[0],w+h/3)
    require((ev(G,w),ev(G,y),ev(grad.dot(h),w),q,4*h.dot(h)/9)==
            tuple(map(S.Rational, ["957/16","8511/500","1701/40","-170631/1000","49/400"])),
            "witness chord")
    require(q==2*(ev(G,y)-ev(G,w)-ev(grad.dot(h),w)), "chord equality")
    require(ev(G,S.zeros(4,1))==909 and 909+1<L//3, "pure collision")
    require(S.Rational(12,5)/(4*h.dot(h)/9)==S.Rational(960,49), "unit bound")
    # Against forced 3 and 4, each quitting action leads to a collision.
    for i in I:
        opp = {2,3}-{i}
        for quit_now in (False,True):
            group = opp | ({i} if quit_now else set())
            # A sole opponent is possible on continuing. Its payoff is below s_i.
            value = 0 if len(group)>=2 else M[i,next(iter(group))]
            require(value<=0 and (not quit_now or value==0), "collision branches")
    edges = [(i,j) for i in I for j in I if i!=j]
    require(min(sum(1<<k for k,(i,j) in enumerate(edges) if M[p[i],p[j]]>0)
                for p in permutations(I))==625, "canonical graph")
    print("Tier 2: scalar and Core4 identities, graph 625, chord and collision")


def smt():
    # SolverFor with serialized SMT-LIB replay, no tolerance or 'unknown' pass.
    def unsat(label, *conditions):
        solver = z3.SolverFor("QF_NRA")
        solver.add(*conditions)
        with TemporaryDirectory() as td:
            file = Path(td)/"case.smt2"
            file.write_text("(set-logic QF_NRA)\n"+solver.sexpr(),encoding="ascii")
            check = z3.SolverFor("QF_NRA")
            check.from_file(str(file))
            require(check.check()==z3.unsat,label)
        print("Tier 3: UNSAT",label)

    t,diam,dist,alpha,gap,curv = z3.Reals("t diam dist alpha gap curv")
    unsat("diameter bound",t>0,t<1,alpha*(1-t)==t,dist>0,diam>0,
          dist<t*t*diam,gap>0,curv*dist>=2*alpha*gap,curv*diam<=8*gap)
    x = z3.Reals("x0 x1 x2 x3")
    def mv(A,v):
        return [sum(z3.RealVal(str(r))*q for r,q in zip(line,v)) for line in A.tolist()]
    y = mv(M,x)
    unsat("R0",sum(x)==1,*[z>=0 for z in [*x,*y]],*[x[i]*y[i]==0 for i in I])
    # x is now an arbitrary right-hand side. Each listed support gives
    # an explicit solution when the two sets of weak inequalities hold.
    covered = []
    for n in (0,2,3,4):
        for support in combinations(I,n):
            z = [z3.RealVal(0)]*4
            if support:
                block = M.extract(support,support)
                for i,q in zip(support,mv(block.inv(),[x[j] for j in support])):
                    z[i] = q
            output = mv(M,z)
            covered.append(z3.And(*[q>=0 for q in z],*[output[i]>=x[i] for i in I]))
    unsat("Q via 12 complementary cones",z3.Not(z3.Or(covered)))


if __name__ == "__main__":
    algebra()
    linear_tests()
    witness()
    smt()
    print("PASS: Wave 6B-1")

