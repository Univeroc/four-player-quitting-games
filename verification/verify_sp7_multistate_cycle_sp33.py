"""SP7.1 example. Exact support audit and selected real inequalities only."""
from itertools import combinations
from math import prod
import sympy as sp
import z3

N = tuple(range(4))
K = 10**6
z = sp.symbols("z0:4")


def subsets(T):
    for size in range(len(T)+1):
        yield from map(frozenset, combinations(T, size))


def reward(k, i, J):
    if i == 0:
        if not J - {0}:
            return 0
        return K if i in J and len(J) == 2 else K+1
    if J == {i}:
        return -int(k == 2)
    return K if J == {0, i} else -1


def check_unsat(formula):
    solver = z3.SolverFor("QF_NRA")
    solver.add(formula)
    status = solver.check()
    if status != z3.unsat:
        raise AssertionError((status, formula))


def audit(k, a):
    p = {J: a**len(J) for J in subsets(N)}
    assert min(p.values()) >= sp.Rational(1, 81)
    assert all(reward(k, 0, J) >= 0 for J in p if 0 in J)
    passing = []
    for U in subsets(N):
        T = sorted(U)
        if len(T) < 2:
            continue
        def odds(S):
            return prod(z[j] for j in S)
        survival = 1/sum(p[S]*odds(S) for S in subsets(T))
        assert sp.cancel(survival - prod(1/(1+a*z[j]) for j in T)) == 0
        H, Q = [], []
        for i in T:
            sets = list(subsets(U-{i}))
            den = sum(p[S|{i}]*odds(S) for S in sets)
            val = sp.cancel(sum(p[S|{i}]*odds(S)*reward(k,i,S|{i})
                                for S in sets)/den)
            Q.append(val)
            h = sp.cancel(val*sum(p[S]*odds(S) for S in sets)
                          - sum(p[S]*odds(S)*reward(k,i,S) for S in sets if S))
            expected = (-a*sum(z[j] for j in T if j) if not i else
                        -int(k == 2) + (a*(K+1)*z[0] if 0 in T else 0))
            assert sp.expand(h-expected) == 0
            H.append(h)
        det = (-sp.Matrix(H).jacobian([z[j] for j in T])).det()
        if len(T) == 2 and 0 in T:
            x = a*z[T[1]]
            assert sp.cancel(Q[0] - K*x/(1+x)) == 0
            assert det == a*a*(K+1)
            assert all(q.subs(dict.fromkeys(z,1)) > 0 for q in Q)
            passing.append(T)
        else:
            assert det == 0
    assert passing == [[0,i] for i in N[1:]]
    print(f"Tier 2 phase {k}: 11 supports, unit-odds C witnesses {passing}")


def inequalities():
    x, eps, q = z3.Reals("x eps q")
    check_unsat(z3.And(x > 0, eps > 0, K*x <= eps,
                       q*(1+x) == K*x, q > eps))
    m, t, d, alpha, eta, delta, w, s = z3.Reals("m t d alpha eta delta w s")
    kap, R, p, rho, err = z3.Reals("kap R p rho err")
    check_unsat(z3.And(m >= 0, kap > 0, alpha > 0, alpha < 1,
                       d == z3.If(m >= kap,m,kap), delta <= d+alpha+alpha**2,
                       w >= s+m-delta, eta >= kap+2*alpha,
                       z3.Or(w < s-eta, z3.And(m >= kap,w < s-2*alpha))))
    # err bounds the odds correction. Clear c and p^2 before querying.
    check_unsat(z3.And(0 < kap, kap < t, t < R, 0 < p, p <= 1,
                       rho >= 0, rho < 1, d >= kap, alpha > 0, alpha < 1,
                       delta >= d+alpha, err*(1-rho)*p*p == R*rho,
                       m-alpha**2 <= R*rho+err, delta-m <= 2*R*rho+err,
                       rho*(kap*p*p+R*(3*p*p+2)) < kap*p*p))
    print("Tier 3: U modulus, protected deficit and hazard implications UNSAT (negations)")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization")
    assert all(max(reward(k,i,{i}) for k in (1,2)) == 0 for i in N)
    audit(1, sp.Rational(1,2))
    audit(2, sp.Rational(1,3))
    inequalities()
