"""Wave 12. Standalone rational certificates. Run with Python -B, without -O."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod
import os
from tempfile import TemporaryDirectory

import sympy as sp
import z3

N = range(4)
EPS = F(1, 10**12)
DELTA = F(1, 10**7)
# Mask zero is padding for absorption polynomials. Actual perpetual vector is -1.
GOOD = """0 0 0 0
0 -1 1 1
1 0 -1/4 -1/9
4/5 23/10 22699/10280 45412621/4533480
-1 1 0 -4/7
7/10 -1069/514 -4/5 7/5
237/200 -8/5 1 13/10
207/200 -33/20 -57/40 2/5
-1 2/3 -2/7 0
-1/9 9/10 3/2 -13/10
-3/2 23/10 -12/5 2/5
-17/10 1/10 19/10 -13/10
12/5 13/5 7/10 -6/5
9/5 9/10 -3/10 3/10
-29/10 11/5 -8/5 -1/2
-1/5 -13/10 8/5 -13/5"""
B625 = """0 0 0 0
0 -1 1 1
1 0 -1/4 -1/9
-2 -1/2 -185/28 -89/252
-1 1 0 -4/7
-4 0 -1/2 0
-1 1/2 2 -1
-1/2 -1/20 -131/14 0
-1 2/3 -2/7 0
-1/2 1 3 -1/20
3 -2 3 -4
-1/2 -1 -3 -1
-9 7/12 -2 -1/2
-17/2 3 -1 -1/2
3 -1 -4 -4
-4 -2 -2 -1/20"""
B660 = """0 0 0 0
0 -1 -1 3
-1 0 3 -1
-1/20 -2 -12 1/4
-1 3 0 -1
-4 3 -1/20 -3
-3 -1/2 -1/20 -1
-1/2 -4 -129/10 1
3 -1 -1 0
1 3 -3 4
-1 -1/2 1 -4
-1 -1 -1 -1
73/40 -5 -4 -1/2
-1 0 -2 -2
3 -4 -1/2 -1
-1/2 -1 -1 -1/20"""

def bit(i):
    return 1 << i


def subsets(S):
    for k in range(len(S)+1):
        yield from combinations(S, k)


def mask(S):
    return sum(map(bit, S))


def mass(p, S, A):
    return prod(p[j] if j in A else 1-p[j] for j in S)


class I:
    def __init__(self, a, b=None):
        assert not isinstance(a,float) and not isinstance(b,float)
        self.lo = F(a)
        self.hi = F(a if b is None else b)
        assert self.lo <= self.hi

    def __add__(self, b):
        b = box(b)
        return I(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return b + (-self)

    def __mul__(self, b):
        b = box(b)
        a = [x*y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return I(min(a), max(a))

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = box(b)
        assert b.lo*b.hi > 0
        return self * I(1/b.hi, 1/b.lo)

    def __rtruediv__(self, b):
        return box(b)/self

    def __pow__(self, n):
        assert isinstance(n, int)
        return prod([self]*n) if n >= 0 else I(1)/(self**(-n))

    def norm(self):
        return max(abs(self.lo), abs(self.hi))


def box(a):
    return a if isinstance(a, I) else I(a)


def table(src):
    R = [list(map(F, r.split())) for r in src.splitlines()]
    assert len(R) == 16 and all(len(r) == 4 for r in R)
    assert not any(R[0]) and all(not R[bit(i)][i] for i in N)
    return R


def around(R, e):
    return [[I(v-e, v+e) if m and m != bit(i) else I(v)
             for i, v in enumerate(row)] for m, row in enumerate(R)]


def singleton(R):
    return [[R[bit(j)][i] for j in N] for i in N]


def det(A, S):
    return sum((-1)**sum(a>b for a,b in combinations(p, 2)) *
               prod(A[i][j] for i,j in zip(S,p)) for p in permutations(S))


# SP1 section 6 independent rerun, adapted from verify_sp1_full_graph_reduction.py.
def obstruct(A,L):
    E = list(permutations(N,2))
    # unnormalized path with initial two free coordinates t,1-t
    def walk(i,U,V,den,lo,hi,left):
        if not left:
            return all(sum(U)*t+sum(V)*(1-t)<=den for t in (lo,hi))
        for j in N:
            if A[i][j]<=0 or A[j][i]>=0:continue
            h=-A[j][i]
            def step(X):return [h*X[k]+A[k][i]*X[j] for k in N]
            R,T=step(U),step(V)
            p,q=lo,hi
            for r,t in zip(R,T):
                if r<0 and t<0:p,q=1,0
                elif r<0:q=min(q,F(t,t-r))
                elif t<0:p=max(p,F(-t,r-t))
            if p<=q and max(U[j]*x+V[j]*(1-x) for x in (p,q))>0:
                if not walk(j,R,T,den*h,p,q,left-1):return False
        return True
    for h,i in E:
        if A[h][i]>0>A[i][h]:
            j,k=sorted(set(N)-{h,i})
            lo,hi=F(0),F(1)
            for b in N:
                def num(col):
                    return det([r[:b]+[int(x==col)]+r[b+1:] for x,r in enumerate(A)], N)*det(A, N)
                r,t=num(j),num(k)
                if r<0 and t<0:lo,hi=1,0
                elif r<0:hi=min(hi,F(t,t-r))
                elif t<0:lo=max(lo,F(-t,r-t))
            if lo<=hi and not walk(i,[int(x==j) for x in N],[int(x==k) for x in N],1,lo,hi,L):return False
    return True


def graph(R, T, code):
    A, B = singleton(R), singleton(T)
    edges = list(permutations(N, 2))
    assert all(B[i][j].lo*B[i][j].hi > 0 for i,j in edges)
    assert min(sum(1 << k for k,(i,j) in enumerate(edges) if A[p[i]][p[j]] > 0)
               for p in permutations(N)) == code
    assert all(any(B[i][j].hi < 0 for i in N) for j in N)
    if code == 625:
        for S in list(subsets(N))[1:-1]:
            assert any(B[i][j].lo > 0 for i in S for j in N if j not in S)
            assert any(B[i][j].hi < 0 for i in N if i not in S for j in S)
        assert {(i,j) for i,j in edges if A[i][j] > 0 > A[j][i]} == {
            (0,1), (1,2), (1,3), (2,0), (3,0)}
        for w in [(4,13,14,0),(1,4,0,5)]:
            assert all(sum(w[i]*B[i][j] for i in N).lo>0 for j in N)
        # At a 01 cut, branch j consumes the j resource, leaving
        # the other resource >= its original value + gain * first length.
        for j,k in [(2,3),(3,2)]:
            r = -B[0][1]/B[0][j]
            u = -B[1][j]*r/B[1][0]
            threshold = -(B[k][1]+r*B[k][j])
            gain = u*B[k][0]-threshold
            assert (threshold+2*B[j][1]).lo > 0 and gain.lo > 0
            assert (u*B[j][0]+B[j][1]).lo > 0
            assert (2*B[k][0]-B[j][0]).lo > 0 and (2*B[j][0]-B[k][0]).lo > 0
    else:
        assert all((A[i][j]>0) == (A[j][i]>0) for i,j in edges)
    contributions = []
    for S in subsets(N):
        if len(S)<2:
            continue
        d = det(B,S)
        assert d.lo*d.hi > 0
        x = sp.Matrix(A).extract(S,S).inv()*sp.ones(len(S),1)
        slack = [sum(A[i][j]*v for j,v in zip(S,x))-1 for i in N if i not in S]
        vals = list(x)+slack
        if min(vals) >= 0:
            assert min(vals)>0
            contributions.append((S, 1 if d.lo>0 else -1))
    assert contributions == [(tuple(N),1)]
    assert obstruct(A,20)
    print("Graph", code, "degree +1, R0 and drift obstruction PASS")


def no_jump(T, code):
    # Each candidate support has either a strictly losing member or
    # a member strictly preferring continuation for all nonnegative inputs.
    for S in subsets(N):
        if len(S)<2:
            continue
        def loses(i):
            masks = [mask(A) for A in subsets(set(S)-{i}) if A]
            return (all(T[m|bit(i)][i].hi < 0 for m in masks) or
                    all(T[m|bit(i)][i].hi < T[m][i].lo for m in masks))
        assert any(loses(i) for i in S), (code,S)
    print("No nonnegative simultaneous jump on all 11 supports PASS")


def two_jumps(R):
    for i in N:
        j,a,b = i^1,i^2,i^3
        B = R[bit(i)|bit(j)][i]
        assert B < 0
        H = B-R[bit(j)][i]
        assert H == (R[bit(a)][i]+R[bit(b)][i]+R[bit(a)|bit(b)][i]+B/2)/4
        assert H > (R[bit(a)|bit(i)][i]+R[bit(b)|bit(i)][i]+R[15-bit(j)][i])/4
    print("Exact adjacent two-jump cycle PASS")


def unsat(*conditions):
    solver = z3.SolverFor("QF_NRA")
    solver.add(*conditions)
    result = solver.check()
    assert result == z3.unsat, (result, solver.model() if result==z3.sat else "")


def extinction(R, e):
    p = z3.Reals("p0 p1 p2 p3")
    ds = []
    for i in N:
        S = set(N)-{i}
        d = sum((R[mask(A)|bit(i)][i]-R[mask(A)][i])*mass(p,S,A)
                for A in subsets(S) if A)
        ds.append((d, mass(p,S,())))
    for k in N:
        lower = min([F(-1)]+[r[k] for r in R])
        D = [d-lower*v if i==k else d for i,(d,v) in enumerate(ds)]
        unsat(p[k]==1, *[z3.And(x>=0, x<=1, z3.Or(x==0,d>=-2*e),
                                z3.Or(x==1,d<=2*e)) for x,d in zip(p,D)])
        assert any(R[bit(k)][i]+e < min(0,R[bit(k)|bit(i)][i]-e)
                   for i in N if i!=k)
    print("Forced quit 4 x UNSAT and lone actor exclusions PASS", flush=True)


def stationary(T, R, S):
    # Tensor controls of Q_i*(1-d_i)-C_i via two independent copies.
    w = sp.ones(1,len(S))*sp.Matrix(singleton(R)).extract(S,S).inv()
    w = [F(v) for v in w]
    grid = list(product(range(3),repeat=len(S)))
    ids = {u:k for k,u in enumerate(grid)}
    rows = [[I(0) for u in grid] for i in N]
    for A,B in product(subsets(S),repeat=2):
        u = tuple(int(j in A)+int(j in B) for j in S)
        for i in N:
            value = T[mask(A)|bit(i)][i]*int(bool(set(B)-{i}))-T[mask(A)&~bit(i)][i]
            rows[i][ids[u]] += value / (2**u.count(1))
    lines = [[[ids[u[:j]+(k,)+u[j+1:]] for k in range(3)]
              for u in grid if u[j]==0] for j in range(len(S))]

    def walk(V,d,origin):
        assert d<90, S
        if any(all(a.lo>0 for a in V[i]) or
               (i in S and all(a.hi<0 for a in V[i])) for i in N):
            return 1
        if origin and all(sum(w[k]*V[i][j] for k,i in enumerate(S)).hi < 0
                          for j in range(1,len(grid))):
            assert all(r[0].norm()==0 for r in V)
            return 1
        L,U = ([r[:] for r in V] for _ in range(2))
        for i in N:
            for a,b,c in lines[d%len(S)]:
                x,y,z = V[i][a],V[i][b],V[i][c]
                L[i][b],U[i][b] = (x+y)/2,(y+z)/2
                L[i][c] = U[i][a] = (L[i][b]+U[i][b])/2
        return 1+walk(L,d+1,origin)+walk(U,d+1,False)

    return walk(rows,0,True)


def jump():
    # Symbolic differentiation, then interval evaluation with exact rationals.
    params = sp.symbols("a0:64")
    A = [[params[4*m+i] if m and m!=bit(i) else 0 for i in N] for m in range(16)]
    M = singleton(A)
    u = sp.symbols("p0 p1 p2 t")
    p = list(u[:3])+[0]
    Q,C,d = [],[],[]
    for i in N:
        S = set(N)-{i}
        Q.append(sum(A[mask(J)|bit(i)][i]*mass(p,S,J) for J in subsets(S)))
        C.append(sum(A[mask(J)][i]*mass(p,S,J) for J in subsets(S)))
        d.append(mass(p,S,()))
    h = -Q[2]/M[2][1]
    k = -(Q[0]+h*M[0][1])/M[0][2]
    t = u[3]
    D = 1+h+k+t
    v = [h*M[i][1]+k*M[i][2]+t*M[i][0] for i in N]
    x = [Q[0],0,Q[2],(D*C[3]+d[3]*v[3])/(D-d[3])]
    y = [(x[i]+v[i])/D for i in N]
    f = sp.Matrix([Q[1]]+[C[i]+d[i]*y[i]-x[i] for i in range(3)])
    J = f.jacobian(u)
    center = [F(1,5),F(2,3),F(2,9),F(6,5)]
    R = table(GOOD)
    vals = dict(zip(params,sum(R,[])))
    vals.update(zip(u,center))
    assert f.subs(vals)==sp.zeros(4,1)
    assert [sp.sympify(z).subs(vals) for z in x+y+[h,k]]==list(map(F,
        "31/50 0 29/100 5/4 0 29/257 60/257 8215/32382 29/25 89/50".split()))
    inv = J.subs(vals).inv()
    L = [[F(inv[i,j]) for j in N] for i in N]
    args = list(params)+list(u)
    data = sum(around(R,EPS),[])
    axes = [I(a-DELTA,a+DELTA) for a in center]
    def evaluate(expr,variables):
        fn = sp.lambdify(args, list(expr), modules="math", cse=True)
        return list(map(box,fn(*(data+variables))))
    f0 = evaluate(f, list(map(I,center)))
    jac = evaluate(J, axes)
    for i in N:
        b = sum(L[i][j]*f0[j] for j in N).norm()
        lip = sum((int(i==k)-sum(L[i][j]*jac[4*j+k] for j in N)).norm() for k in N)
        assert b < DELTA/4 and lip < F(1,4)
    checks = [h,k,t,D-d[3],x[3]-Q[3]]
    # Structural zero sets along the polygon. Remaining coordinates strict.
    states = [x, [x[i]+h*M[i][1] for i in N],
              [x[i]+h*M[i][1]+k*M[i][2] for i in N], y]
    for vec,zeros in zip(states,[(1,),(1,2),(0,2),(0,)]):
        for i in N:
            if i in zeros:
                assert sp.cancel(vec[i]) == 0
            else:
                checks.append(vec[i])
    assert all(a.lo>0 for a in evaluate(checks,axes))
    assert all(0<a.lo<a.hi<1 for a in axes[:3])
    assert prod(1-a for a in center[:3])==F(28,135)
    print("Rational return and strict preconditioned box PASS", flush=True)


def floors(T):
    for i,m in enumerate((10,5,10,4)):
        assert not m & bit(i)
        assert max(T[m][i].hi,T[m|bit(i)][i].hi) < F(-1,10)
    for i,j in [(0,1),(1,3)]:
        assert min(T[bit(i)|bit(j)][k].lo for k in (i,j))>0
    U = [max(row[i].lo for row in T) for i in N]
    def pair(a,b,s,t):
        M = singleton(T)
        m = bit(a)|bit(b)
        assert (-(T[m][a]-M[a][b])*(T[m][b]-M[b][a])).lo>0
        p = [F(0)]*4
        p[a],p[b] = s/(1+s),t/(1+t)
        result = []
        for i in N:
            S = set((a,b))-{i}
            Q = sum(T[mask(A)|bit(i)][i]*mass(p,S,A) for A in subsets(S))
            C = sum(T[mask(A)][i]*mass(p,S,A) for A in subsets(S))
            d = mass(p,S,())
            H = (Q-C)/d
            assert H.hi < U[i]
            result.append((Q,C/(1-d),H))
        return result
    for a,b,s,t,i,cap,limits in [
            (2,3,F(1,20),F(1,1000),3,F(-1,25),(0,F(-1,25))),
            (0,3,F(1,1000),F(1,5),0,F(-1,100),(0,F(-1,25)))]:
        rows = pair(a,b,s,t)
        assert all(rows[j][2].lo>limit for j,limit in zip((a,b),limits))
        assert max(v.hi for v in rows[i][:2])<cap
    rows = pair(0,1,F(1,100),F(1,100))
    assert rows[0][2].lo>F(-1,100) and rows[1][2].lo>0
    assert min(rows[j][0].lo for j in (0,1))>F(7,1000)
    assert all((rows[i][2].lo if i<2 else U[i])>T[15][i].hi for i in N)
    print("Static, rectangular, and weighted quit tests defeated PASS", flush=True)


def compatible(T):
    # Wave 6B-2: a compatible image forced into every stable upper set.
    S = (1,2,3)
    U = [max(row[i].lo for row in T) for i in N]
    a = F(4,25)
    slope = T[12][3]-T[4][3]+a*(T[14][3]-T[6][3])
    assert slope.hi<0
    root = -(T[10][3]-T[2][3])*a/slope
    assert 0<root.lo<root.hi<F(1,10)
    z = [I(0),I(a),root,I(F(6,5))]
    J = [[I(0) for j in N] for i in N]
    Q,H = [],[]
    for i in N:
        G,h = I(0),I(0)
        for A in subsets(set(S)-{i}):
            if not A:
                continue
            m = mask(A)
            L = T[m|bit(i)][i]-T[m][i]
            G += T[m|bit(i)][i]*prod(z[j] for j in A)
            h += L*prod(z[j] for j in A)
            for j in A:
                J[i][j] -= L*prod(z[k] for k in A if k!=j)
        Q.append(G/prod(1+z[j] for j in S if j!=i))
        H.append(h)
    assert det(J,S).lo>4
    assert all(H[i].lo>0 and H[i].hi<U[i] for i in (0,1,2))
    assert all(Q[i].hi<U[i] for i in N)
    assert Q[0].hi<F(-1,50) and Q[1].hi<F(5,4) and Q[3].hi<0
    # The second, admissible point, on support 01.
    h0 = (T[3][0]-T[2][0])/100
    h1 = (T[3][1]-T[1][1])/2
    assert Q[0].hi<h0.lo and h0.hi<0 and Q[1].hi<h1.lo and h1.hi<U[1]
    assert (T[3][0]/101).lo>F(7,1000) and (T[3][1]/3).lo>F(7,1000)
    for i in (2,3):
        h = ((T[1|bit(i)][i]-T[1][i])/2+(T[2|bit(i)][i]-T[2][i])/100
             +(T[3|bit(i)][i]-T[3][i])/200)
        assert h.hi<U[i]
    print("Wave 6B-2 exact compatibility obstruction PASS")


def alternating_box(T):
    # 03|12, then 02|13.
    assert T[6][1].hi < T[4][1].lo
    assert all(T[m|2][1].lo>0 for m in (1,8,9))
    assert T[5][2].hi<0
    assert all(T[m|4][2].lo>T[m][2].hi for m in (2,8,10))
    # 01|23. Let b be player 1's probability and v player 3's.
    assert T[3][0].hi < F(81,100)
    assert (T[2][0]-T[3][0]).lo>F(19,100)
    assert T[5][0].lo>F(69,100) and T[9][0].lo>F(-12,100)
    assert T[13][0].lo>F(69,100)
    assert (T[5][0]-T[4][0]).lo>0
    assert (T[9][0]-T[8][0]).lo>F(87,100)
    assert (T[13][0]-T[12][0]).lo>F(-61,100)
    assert F(87,100)-F(148,100)*F(12,69) > F(81,100)*F(7,10)
    assert F(12,19)<F(7,10)
    print("All complementary alternations excluded on box PASS")


def alternating(R):
    # A finite portion of any indefinitely alternating sequence, no periodicity.
    for j in (1,2,3):
        pairs = [(0,j),tuple(sorted(set(N)-{0,j}))]
        count = 2 if j==1 else 1
        ps = [z3.Reals(" ".join("p%d_%d"%(h,i) for i in N)) for h in range(count+1)]
        conditions = [z3.And(t>0,t<1) for p in ps for t in p]
        for h in range(count):
            for w,S in enumerate(pairs):
                a,b = pairs[1-w]
                for i,k in permutations(S):
                    t,u,v = ps[h][k],ps[h+w][a],ps[h+w][b]
                    B = R[mask(S)][i]
                    L = B-R[bit(k)][i]
                    C = (u*(1-v)*R[bit(a)][i]+v*(1-u)*R[bit(b)][i]+u*v*R[bit(a)|bit(b)][i])
                    Q = (u*(1-v)*R[bit(i)|bit(a)][i]+v*(1-u)*R[bit(i)|bit(b)][i]
                         +u*v*R[15-bit(k)][i])
                    conditions += [L*t==(1-t)*(C+(1-u)*(1-v)*ps[h+1][k]*B),
                                   L*t>=(1-t)*Q]
        unsat(*conditions)
        print("Alternating",pairs,"UNSAT",flush=True)


def main():
    jump()
    for src,code in [(GOOD,625),(B625,625),(B660,660)]:
        R = table(src)
        e = EPS if src==GOOD else F(0)
        T = around(R,e)
        graph(R,T,code)
        if src==GOOD:
            floors(T)
            compatible(T)
            alternating_box(T)
        else:
            no_jump(T,code)
            two_jumps(R)
        extinction(R,e)
        nodes = [stationary(T,R,S) for S in subsets(N) if len(S)>=2]
        assert len(nodes)==11
        print("Stationary exclusions", nodes, sum(nodes), flush=True)
    alternating(table(GOOD))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    with TemporaryDirectory() as tmp:
        old = os.getcwd()
        try:
            os.chdir(tmp)
            main()
        finally:
            os.chdir(old)
    print("Wave 12 PASS")

