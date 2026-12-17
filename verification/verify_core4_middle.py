"""Integer interval verification of the return in CORE4_MIDDLE.md.
SciPy only proposes boxes and dyadic approximate inverses.
"""
import os
os.environ['OPENBLAS_NUM_THREADS'] = '1'
from fractions import Fraction
import numpy as np
from scipy.optimize import root

Q = 1 << 88
N = 24


def require(test, msg):
    if not test:
        raise ArithmeticError(msg)


class I:
    """Closed endpoints in units of 1/Q."""
    __slots__ = 'l', 'h'

    def __init__(self, l, h):
        self.l, self.h = int(l), int(h)

    def __add__(self, b):
        if type(b) is int:
            return I(self.l+b*Q, self.h+b*Q)
        if type(b) is I:
            return I(self.l+b.l, self.h+b.h)
        return NotImplemented

    __radd__ = __add__

    def __neg__(self):
        return I(-self.h, -self.l)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        if type(b) is int:
            return I(self.l*b, self.h*b) if b >= 0 else I(self.h*b, self.l*b)
        if type(b) is not I:
            return NotImplemented
        p = (self.l*b.l, self.l*b.h, self.h*b.l, self.h*b.h)
        return I(min(p)//Q, -(-max(p)//Q))

    __rmul__ = __mul__

    def reciprocal(self):
        require(self.l > 0, 'denominator')
        return I(Q*Q//self.h, -(-Q*Q//self.l))

    def __truediv__(self, b):
        return self * const(b).reciprocal()

    def __rtruediv__(self, b):
        return self.reciprocal()*b

    def mag(self):
        return max(abs(self.l), abs(self.h))

    def mid(self):
        return (self.l+self.h)//2

    def rad(self):
        return (self.h-self.l+1)//2

    def within(self, l, h):
        return l*Q <= self.l and self.h <= h*Q


def const(k):
    return I(k*Q, k*Q) if type(k) is int else k


def addgrad(a, b):
    d = a.copy()
    for i, x in b.items():
        d[i] = d[i]+x if i in d else x
    return d


class Jet:
    def __init__(self, v, grad):
        self.v, self.g = v, grad

    def __add__(self, b):
        if isinstance(b, Jet):
            return Jet(self.v+b.v, addgrad(self.g, b.g))
        return Jet(self.v+b, self.g)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.v, {i: -a for i, a in self.g.items()})

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        if isinstance(b, Jet):
            return Jet(self.v*b.v, addgrad({i: a*b.v for i, a in self.g.items()},
                                           {i: a*self.v for i, a in b.g.items()}))
        return Jet(self.v*b, {i: a*b for i, a in self.g.items()})

    __rmul__ = __mul__

    def reciprocal(self):
        w = self.v.reciprocal()
        return Jet(w, {i: -a*w*w for i, a in self.g.items()})

    def __truediv__(self, b):
        return self * const(b).reciprocal()

    def __rtruediv__(self, b):
        return self.reciprocal()*b


def coeff(t):
    a, B, b, g = 3-2*t, (68-45*t)/23, 1-2*t, -(1+t)/2
    h, j, d = 1+b, 1+g, 3-B
    la, mu = a/(1+a), 1-2/(h+j)
    r = (1-(1-la)*h)/(2-(1-la)*(h+j))
    e = (la*j-g)*r/(B+la*d)
    f = (mu*j-g)/(B+mu*d)
    return a, B, b, g, h, j, d, la, mu, r, e, f


def system(y, t, basis):
    # Last two equations have independent external RHS X_tail and xi.
    P, z, u0, v0 = y[:4]
    a, B, b, g, h, j, d, la, mu, r, e, f = coeff(t)
    D, c = 2+2*t, (1+3*t)/4
    Wnum = 3*P*(1-z)-(1+P)*z
    F = [(1+P)*j*u0-Wnum, (1+P)*h*v0-Wnum]
    checks = [P, z, 1-z, u0, v0, 3*z-(1+a)*(u0+v0)-c*u0*v0]
    x, u, v, s = 0, u0, v0, 0
    n = N if basis is None else 31
    slack = 0
    for i in range(n):
        X, U, V, T = y[4+4*i:8+4*i]
        next_slack = 0
        pair = basis is not None and i+1 >= 7 and (i+1-7) % 3 == 0
        if pair:
            if i+1 == n:
                S, Z, W = X, U, V
                X, U, V = [dot(row, (S, Z, W)) for row in basis]
            next_slack = X
        L = s+2*(u+v)-x+5*t*x*(u+v)/4
        checks.extend([X, U, V, L-t*(x+u+v+x*(u+v))+D*x*u*v])
        if pair:
            X = 0
        F.extend([((1+a)*(U+V)+c*U*V+next_slack)*(1+u)*(1+v)
                  - (3*z-u-v if i == 0 else a*(u+v)+c*u*v+slack),
                  ((h-D*X)*V-d*X)*(1+x)*(1+v)-B*x-(b-D*x)*v,
                  ((j-D*X)*U-d*X)*(1+x)*(1+u)-B*x-(g-D*x)*u,
                  T*(1+x)*(1+u)*(1+v)-L])
        x, u, v, s = X, U, V, T
        slack = next_slack
    if basis is not None:
        return F+[W, P-s], checks, (S, Z, s)
    S, Z = u+v, u-r*(u+v)
    F.extend([x-e*S-f*Z, P-s])
    return F, checks, (S, Z, s)


def propose(t, basis):
    # No result of this floating point step is trusted.
    a, B, b, g, h, j, d, la, mu, r, e, f = coeff(t)
    D, c = 2+2*t, (1+3*t)/4

    n = N if basis is None else 31
    mask = np.zeros(n+1, dtype=bool)
    if basis is not None:
        mask[7::3] = True
        inv = np.linalg.inv(basis)
    def fun(Y, out=False):
        L = Y.reshape(-1, 3)
        x, u, v = L.T.copy()
        x[0] = 0
        x[mask] = 0
        H = np.array([(1+a)*(u+v)+c*u*v, (h-D*x)*v-d*x, (j-D*x)*u-d*x]).T
        H[mask, 0] += L[mask, 0]
        z = L[0, 0]
        G = np.array([(a*(u+v)+c*u*v)/((1+u)*(1+v)),
                      (B*x+(b-D*x)*v)/((1+x)*(1+v)),
                      (B*x+(g-D*x)*u)/((1+x)*(1+u))]).T
        G[mask, 0] += L[mask, 0]/((1+u[mask])*(1+v[mask]))
        G[0, 0] = (3*z-u[0]-v[0])/((1+u[0])*(1+v[0]))
        s = [0.]
        for i, m, n in zip(x[:-1], u[:-1], v[:-1]):
            s.append((s[-1]+2*(m+n)-i+5*t*i*(m+n)/4)/((1+i)*(1+m)*(1+n)))
        P = s[-1]
        w = 3*P/(1+P)*(1-z)-z
        if out:
            ret = np.r_[P, z, u[0], v[0], np.column_stack((L[1:], s[1:])).ravel()]
            if basis is not None:
                ret[-4:-1] = inv@L[-1]
            return ret
        S = u[-1]+v[-1]
        end = x[-1]-e*S-f*(u[-1]-r*S) if basis is None else inv[2]@L[-1]
        return np.r_[H[0, 1:]-w, (H[1:]-G[:-1]).ravel(), end]

    guess = np.outer(la**np.arange(n+1), [.04, .126, .16])
    guess[:3] = [[.59, .15, .05], [.12, .3, .1], [.006, .02, .17]]
    guess[mask, 0] *= 3
    sol = root(fun, guess, tol=1e-11)
    return [int(round(w*Q)) for w in fun(sol.x, True)]

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def block_basis(t):
    a, B, b, g, h, j, d, *_ = coeff(t)
    H = np.array([[0., a+1, a+1], [-d, 0, h], [-d, j, 0]])
    G = np.array([[0., a, a], [B, 0, b], [B, g, 0]])
    H2, G2 = H.copy(), G.copy()
    H2[:, 0] = G2[:, 0] = [1., 0., 0.]
    C = np.linalg.solve(H, G2)
    A = np.linalg.solve(H, G)
    eig, V = np.linalg.eig(np.linalg.solve(H2, G)@A@C)
    V = V.real[:, np.argsort(abs(eig))[[1, 0, 2]]]
    V[:, 0] /= V[0, 0]
    lam = sorted(abs(eig))[1]
    guess = np.r_[0, C@V[:, 0], A@C@V[:, 0], lam, 0]
    return V, guess


def block_system(V, y):
    # Local variables (w, A1, A2, ratio, z_next), inputs (z, w_next, m, t).
    w, x, u, v, X, U, R, q, Z, z, W, m, t = y
    slack, p, r = [dot(row, (1, z, w)) for row in V]
    S, P, L = [q*dot(row, (1, Z, W)) for row in V]
    a, B, b, g = 3-2*t, (68-45*t)/23, 1-2*t, -(1+t)/2
    D, c, h, j, d = 2+2*t, (1+3*t)/4, 1+b, 1+g, 3-B

    def H(x, u, v, l):
        return ((1+a)*(u+v)+c*m*u*v+l, (h-D*m*x)*v-d*x, (j-D*m*x)*u-d*x)

    def step(x, u, v, l, nxt):
        return [nxt[0]*(1+m*u)*(1+m*v)-a*(u+v)-c*m*u*v-l,
                nxt[1]*(1+m*x)*(1+m*v)-B*x-(b-D*m*x)*v,
                nxt[2]*(1+m*x)*(1+m*u)-B*x-(g-D*m*x)*u]

    return (step(0, p, r, slack, H(x, u, v, 0))
            + step(x, u, v, 0, H(X, U, R, 0))
            + step(X, U, R, 0, H(0, P, L, S))), [slack, p, r, x, u, v, X, U, R]


def verify_block(tl, th, verbose=False):
    tc, dt = (tl+th)//2, (th-tl+1)//2
    Vf, guess = block_basis(tc/Q)
    V = [[I(int(a*Q), int(a*Q)) for a in row] for row in Vf]
    center = [int(a*Q) for a in guess] + [0, 0, 0, tc]
    # half widths for the angular variables 1/128 and 1/512
    radius = [Q//512]+[Q//1000]*6+[Q//100, Q//128, Q//128, Q//512, Q//8192, dt]

    def ev(rad):
        return block_system(V, [Jet(I(a-b, a+b), {i: const(1)})
                                for i, (a, b) in enumerate(zip(center, rad))])

    F, _ = ev([0]*13)
    J = np.array([[row.g.get(k, const(0)).mid()/Q for k in range(9)] for row in F])
    A = [[I(int(a*Q), int(a*Q)) for a in row] for row in np.linalg.inv(J)]
    for it in range(8):
        box, check = ev(radius)
        need = []
        for i, row in enumerate(A):
            size = dot(row, [a.v for a in F]).mag()
            for k in range(13):
                v = int(i == k)-dot(row, [a.g.get(k, const(0)) for a in box])
                size += (v.mag()*radius[k]+Q-1)//Q
            need.append(size)
        if verbose:
            print(it, np.round(np.array([a/b for a, b in zip(need, radius)]), 4))
        if all(a < b for a, b in zip(need, radius)):
            require(all(w.v.l > 0 for w in check) and sum(w.v.h for w in check[1:]) < 2*Q
                    and 0 < center[7]-radius[7] and 2*(center[7]+radius[7]) < Q,
                    'block domain')
            return V, Vf
        for i in range(1, 8):
            radius[i] = max(radius[i], need[i]*6//5+1)
    raise ArithmeticError('block inclusion')

def evaluate(y, rad, tc, dt, V):
    jets = [Jet(I(w-rad[i], w+rad[i]), {i: const(1)}) for i, w in enumerate(y)]
    return system(jets, Jet(I(tc-dt, tc+dt), {len(y): const(1)}), V)


def certify(tl, th, verbose=False):
    tc, dt = (tl+th)//2, (th-tl+1)//2
    alt = tc*1000 >= 515*Q
    V, Vf = verify_block(tl, th) if alt else (None, None)
    y = propose(tc/Q, Vf)
    n = len(y)
    F, _, (S, _, _) = evaluate(y, [0]*n, tc, 0, V)
    M = S.v.mid()
    require(0 < M and M*(9000 if alt else 8000) < Q, 'scale')
    J = np.zeros((n, n+1))
    for i, row in enumerate(F):
        for k, a in row.g.items():
            J[i, k] = a.mid()/Q
    A = np.linalg.inv(J[:, :-1])
    slope = [int(round(a*Q)) for a in -A@J[:, -1]]
    A = [[int(round(a*Q)) for a in row] for row in A]
    # Bounds for |A F(center)|, including the two external inputs.
    values = [row.v.mag() for row in F]
    values[-2] += (105*M+51199)//51200 if alt else (30*M*M+Q-1)//Q
    values[-1] += (20 if alt else 6)*M
    base = [(sum(abs(a)*v for a, v in zip(row, values))+Q-1)//Q for row in A]
    drift = [(abs(a)*dt+Q-1)//Q for a in slope]
    R = [2*v+drift[i]//12+Q//10**15 for i, v in enumerate(base)]
    for it in range(9):
        rad = [a+b for a, b in zip(R, drift)]
        box, checks, (S, Z, s) = evaluate(y, rad, tc, dt, V)
        if not (all(w.v.l > 0 for w in checks)
                and 95*M <= 100*S.v.l and 100*S.v.h <= 105*M
                and (128*Z.v.mag() <= S.v.l if alt else 100*Z.v.mag() <= (20 if tl*2 >= Q else 7)*M)
                and Q <= s.v.l and 10*s.v.h <= 11*Q):
            if verbose:
                print('domain', it, min(w.v.l/Q for w in checks), S.v.l/M, S.v.h/M,
                      Z.v.mag()/M, s.v.l/Q, s.v.h/Q)
            return False
        # Jmid * [I slope; 0 1] with a common denominator Q^2 in last column.
        cols = [[] for _ in range(n)]
        jd, err = [], []
        for i, row in enumerate(box):
            w = b = 0
            for k, a in row.g.items():
                if k == n:
                    w += Q*a.mid()
                    b += a.rad()*dt
                else:
                    cols[k].append((i, a.mid()))
                    w += slope[k]*a.mid()
                    b += a.rad()*rad[k]
            jd.append(w)
            err.append(b)
        need = []
        for i, row in enumerate(A):
            mid = sum(abs((Q*Q if i == k else 0)-sum(row[j]*a for j, a in col))*R[k]
                      for k, col in enumerate(cols))
            # Units 1/Q^3. Round up the parameter contribution.
            mid += (abs(sum(a*w for a, w in zip(row, jd)))*dt+Q-1)//Q
            mid += sum(abs(a)*b for a, b in zip(row, err))
            need.append(base[i]+(mid+Q*Q-1)//(Q*Q))
        ratio = max(Fraction(a, b) for a, b in zip(need, R))
        if verbose:
            print(it, float(ratio), max(need)/Q)
        if ratio < 1:
            return True
        if ratio > 100:
            return False
        R = [max(b, 5*a//4+1) for a, b in zip(need, R)]
    return False

def tail_constants(tl, th):
    a, B, b, g, h, j, d, la, mu, r, e, f = coeff(I(tl, th))
    require(66*Q <= 100*la.l and 100*la.h <= 73*Q and mu.mag() <= la.l
            and 100*B.l >= 184*d.h and 100*d.l >= 43*Q
            and 100*r.l >= 38*Q and 100*r.h <= 43*Q
            and 100*e.l >= (14 if tl*2 >= Q else 11)*Q and 100*e.h <= 15*Q
            and 100*f.mag() <= 48*Q and 10*(h+j).l >= 12*Q
            and 100*j.h <= 41*Q and 10*a.h <= 27*Q and 10*B.h <= 26*Q
            and b.mag() <= Q and g.mag() <= Q and (2+2*I(tl, th)).h*10 <= 31*Q
            and (1+3*I(tl, th)).h <= 4*Q, 'tail constants')


def run():
    total = 0
    for start, stop in [(200, 500), (500, 515), (515, 570)]:
        for k in range(start, stop):
            left, right = k*Q//1000, -(-(k+1)*Q//1000)
            if k < 515:
                tail_constants(left, right)
            require(certify(left, right), ('failed', k))
            total += 1
        print('PASS', start, 'to', stop, 'in units 1/1000', flush=True)
    print('certified boxes:', total, 'N:', N, 'or 31', 'dyadic scale:', Q)


if __name__ == '__main__':
    run()
