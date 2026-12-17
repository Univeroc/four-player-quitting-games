"""Wave 4A. Exact checks only. Run with project python -B, without -O."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
import sympy as sy
import z3

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
N = range(4)
# Bit mask, least significant bit = player 0. Row zero is the perpetual tail.
R = [tuple(map(F, line.split())) for line in """
-1 -1 -1 -1
0 -1 5/19 1
1 0 -1 -2/9
1/2 1/2 0 0
1 1 0 -5/6
1/2 0 0 0
0 0 0 0
0 -1 -1 0
-1 -1/9 -7/38 0
0 0 0 -1
0 -2 -4 -1
0 -1 0 -1
-1/4 0 -2 -7/10
-1/4 0 -1 -1
-1/2 -1 -5 -1
0 -1 -1 -1
""".strip().splitlines()]
supports = [S for k in (2, 3, 4) for S in combinations(N, k)]
z = sy.symbols('z:4')


def odds(i, S, x):
    h, g, a, den = 0, 0, 0, 1
    for m in range(1, 16):
        if m & (1 << i) or any(m >> j & 1 and j not in S for j in N):
            continue
        p = prod(x[j] for j in N if m >> j & 1)
        u, v = R[m | (1 << i)][i], R[m][i]
        h += (u-v)*p
        g += u*p
        a += v*p
        den += p
    return h, g, a, den


def exact_game():
    assert all(R[1 << i][i] == 0 and R[0][i] < 0 for i in N)
    assert sum(1 << k for k, (i, j) in enumerate((i, j) for i in N for j in N if i != j)
               if R[1 << j][i] > 0) == 595
    assert min(R[m][0] for m in range(16) if m & 1) == -F(1,4)
    assert R[12][0] == R[13][0] == -F(1,4)
    assert min(R[m][2] for m in range(1,16) if not m & 4) == R[10][2] == -4
    assert R[14][2] == -5
    assert min(R[m][2] for m in range(1,16) if not m & 4 and m != 10) == -1
    assert min(r[1] for r in R) == -2
    assert all(R[m][i] <= 0 for m in range(1,16) for i in (2,3) if m >> i & 1)
    a,b,c,d = z
    assert odds(0,N,z)[1] == (b+c)/2-c*d/4
    assert odds(1,N,z)[0] == 3*a/2-17*d/9-c-a*c-a*d-c*d-a*c*d
    assert odds(2,N,z)[0] == -5*a/19+b-69*d/38-a*b-a*d-b*d-a*b*d
    passing = []
    for S in supports:
        rows = [odds(i,S,z) for i in S]
        J = sy.Matrix([row[0] for row in rows]).jacobian([z[i] for i in S])
        det = sy.expand((-J).det())
        if any(all(t <= 0 for t in sy.Poly(row[1], *z).coeffs()) for row in rows):
            continue
        assert S == (0,1) and det == F(3,4)
        assert [r[1] for r in rows] == [b/2,a/2]
        passing.append(S)
    assert passing == [(0,1)]
    # Force j and eliminate strict continuers. Only 0 may be a weak extra joiner.
    for j in N:
        remaining = set(N) - {j}
        while True:
            drop = {i for i in remaining if all(
                R[m | (1<<i)][i] < R[m][i] for m in range(1,16)
                if m >> j & 1 and not m >> i & 1 and
                all(k in remaining or k == j for k in N if m >> k & 1))}
            if not drop:
                break
            remaining -= drop
        i = (j+1)%4
        assert remaining == ({i,0} if j in (1,2) else {i})
        m = (1<<j) | (1<<i)
        assert R[m][i] > R[1<<j][i] and R[m][j] < R[1<<i][j]
        if j in (1,2):
            assert R[(1<<j)|1][0] < R[1<<j][0] and R[m|1][0] == R[m][0]
            assert R[m|1][j] < R[(1<<i)|1][j]
    # Rectangular countertest, including inactive comparisons and both branches.
    x = [0,0,F(43,10),F(21,10)]
    rows = [odds(i,(2,3),x) for i in N]
    v = [0,0,-F(1449,380),F(43,75)]
    assert -4 < v[2] < -F(14,5) and 0 < v[3] < 1
    assert all(rows[i][0] == v[i] for i in (2,3))
    assert all(rows[i][0] < v[i] for i in (0,1))
    h,g,a,den = rows[0]
    assert (g,a) == (-F(43,400),-F(23,400)) and max(g,a+v[0])/den < 0
    assert -sy.diff(odds(2,(2,3),z)[0],z[3])*sy.diff(odds(3,(2,3),z)[0],z[2]) == F(23,95)
    print("Tier 2: table, 11 supports, 4 forced exits, rectangular failure PASS")


def stationary(S):
    # Exact tensor Bernstein product and bisection, cf. Wave 3 section 4.
    k = len(S)
    bits = list(product((0,1), repeat=k))
    idx = list(product(range(3), repeat=k))
    mat = sy.Matrix([[R[1<<j][i] for j in S] for i in S])
    weights = list(sy.ones(1,k)*mat.inv())
    zero = (0,)*k
    data = {t:[F(0)]*4 for t in idx}
    masks = {t:sum(b<<j for j,b in zip(S,t)) for t in bits}
    for x,y in product(bits,repeat=2):
        t = tuple(a+b for a,b in zip(x,y))
        for i in N:
            u = masks[x] & ~(1<<i)
            w = masks[y] & ~(1<<i)
            data[t][i] += (R[u | (1<<i)][i]*int(bool(w)) -
                           (R[u][i] if u else 0)) / 2**t.count(1)
    # Clear a common positive denominator.
    from math import lcm
    D = lcm(*(v.denominator for row in data.values() for v in row))
    W = lcm(*(int(v.q) for v in weights))
    weights = [int(W*v) for v in weights]
    data = {t:tuple(int(D*v) for v in row) for t,row in data.items()}
    assert not any(data[zero])
    stack = [(data,0,True)]
    count = 0
    while stack:
        A,depth,origin = stack.pop()
        count += 1
        assert count <= 10000 and depth < 100
        if any(all(r[i]>0 for r in A.values()) or
               (i in S and all(r[i]<0 for r in A.values())) for i in N):
            continue
        if origin and all(sum(w*A[t][i] for w,i in zip(weights,S)) < 0 for t in idx if t != zero):
            continue
        j = depth % k
        left,right = {},{}
        for t in idx:
            if t[j]:
                continue
            p,q,r = [t[:j]+(u,)+t[j+1:] for u in range(3)]
            a,b,c = A[p],A[q],A[r]
            left[p] = tuple(4*x for x in a)
            left[q] = tuple(2*(x+y) for x,y in zip(a,b))
            left[r] = right[p] = tuple(x+2*y+w for x,y,w in zip(a,b,c))
            right[q] = tuple(2*(x+y) for x,y in zip(b,c))
            right[r] = tuple(4*x for x in c)
        stack.extend([(left,depth+1,origin),(right,depth+1,False)])
    return count


def dual_word():
    x,gamma,f = sy.symbols("x gamma f")
    theta = sy.symbols("w:4")
    b = sy.Matrix(sy.symbols("b:4"))
    v = sy.Matrix(sy.symbols("v:4"))
    r = sy.Matrix(sy.symbols("r:4"))
    H = sy.Matrix(4,4,lambda i,j:sy.Symbol("h%d%d"%(min(i,j),max(i,j))))
    F0 = f + ((b-v).T*H*(b-v))[0]/2
    grad = sy.Matrix([F0.diff(y) for y in b])
    sub = dict(zip(b,v))
    for j in N:
        d = r-b
        d[j] = 0
        res = theta[j]*(b[j]-r[j])-gamma-F0-grad.dot(d)
        assert sy.expand(res.subs(sub)-theta[j]*(v[j]-r[j])+gamma+f)==0
        assert (sy.Matrix([res.diff(y) for y in b]).subs(sub)
                -theta[j]*sy.eye(4)[:,j]+H*d.subs(sub)).applyfunc(sy.expand).is_zero_matrix
        assert sy.expand((d.subs(sub).dot(sy.eye(4)[:,j]))) == 0
    # One scalar projection of the public squared increment identity.
    p,y,u,w = sy.symbols("p y u w")
    drift = x-p*y-(1-p)*u
    assert sy.expand(p*(y-w)**2+(1-p)*(u-w)**2-(x-w)**2
                     -p*(y-x)**2-(1-p)*(u-x)**2+2*(x-w)*drift)==0
    assert sy.expand(p*y**2+(1-p)*u**2-(p*y+(1-p)*u)**2-p*(1-p)*(y-u)**2)==0
    assert sy.simplify(1-sy.Rational(1,2)-(1-1/sy.sqrt(2))**2-(sy.sqrt(2)-1))==0
    # Stopping premium from the two orderings, spectator can always quit for zero.
    def spectator(word):
        v = u = F(0)
        for prob,pay in reversed(word):
            v = max(F(0),prob*pay+(1-prob)*v)
            u = prob*pay+(1-prob)*u
        return v,u
    assert spectator([(F(1,2),1),(1,-1)]) == (F(1,2),0)
    assert spectator([(F(1,2),-1),(1,1)]) == (0,0)
    def best(tail):
        return max(F(1,3), F(2,3)*tail)
    public = best(F(1,2))
    frozen = (best(0)+best(1))/2
    assert (public,frozen,frozen-public) == (F(1,3),F(1,2),F(1,6))
    assert F(1,2)*F(1,4)/(F(1,2)+F(1,4)) == F(1,6)
    print("Tier 2: four PDE jets, energy, TV constant, ordering PASS")


def formal():
    count = 0
    def reject(*args):
        nonlocal count
        solver = z3.SolverFor("QF_NRA")
        solver.add(*args)
        assert solver.check() == z3.unsat
        count += 1
    a,b,c,d = z3.Reals("a b c d")
    nonneg = [v>=0 for v in (a,b,c,d)]
    reject(*nonneg,2*d>3,3*a/2-17*d/9-c-a*c-a*d-c*d-a*c*d >= -2-z3.Q(1,10))
    reject(*nonneg,2*d<=3,5*b*d>3*((1+a)*(1+b)*(1+d)-1))
    # Use the weaker bound valid on the entire parameter interval.
    assert 1+F(3,5)*(5-1)+F(1,10) == F(7,2)
    reject(*nonneg,d>2,-5*a/19+b-69*d/38-a*b-a*d-b*d-a*b*d >= -z3.Q(7,2))
    reject(*nonneg,z3.Or(c==0,d<=2),2*(b+c)<c*d)
    L,B,e,h = z3.Reals("L B e h")
    reject(a>=0,L>0,B>0,e>=0,h>=0,L*a<=e+h,
           B*a*(L+e+h)>B*(e+h)*(1+a))
    reject(a>=0,b>=0,a<=1,b<=1,c>=0,d>=0,c*c<=a*b,
           d*d<=(1-a)*(1-b),c+d>1)
    for j in N:
        p = z3.Real('p')
        reject(p>0,p<=1,*[p*R[(1<<i)|(1<<j)][i]<=R[1<<j][i] for i in N if i!=j])
    print("Tier 3:",count,"native Z3 UNSAT checks PASS")


if __name__ == '__main__':
    exact_game()
    counts = [stationary(S) for S in supports]
    print("Tier 2: stationary subdivision",counts,"total",sum(counts))
    dual_word()
    formal()
    print("Wave 4A PASS")

