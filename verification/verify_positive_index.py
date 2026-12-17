"""Exact, read-only checks for POSITIVE_INDEX_TEST.md.

Players are numbered from 1. A satisfiable support is inconclusive about
existence. The script checks algebra and examples, not the general proof.
"""
from itertools import combinations
from math import prod

import sympy as sp
import z3


def groups(players, start=1):
    for k in range(start, len(players) + 1):
        for group in combinations(players, k):
            yield frozenset(group)


def check_elimination():
    x, y, z = sp.symbols("x y z")
    coeff = sp.symbols("a b c d e f g h i j k l")
    a, b, c, d, e, f, g, h, i, j, k, l = coeff
    A, B, C, D = a+c*z, b+d*z, e+g*z, f+h*z
    F = sp.Matrix([A+B*y, C+D*x, i+j*x+k*y+l*x*y])
    det = (-F).jacobian((x, y, z)).det()
    P = i*B*D-j*B*C-k*A*D+l*A*C
    sub = {x: -C/D, y: -A/B}
    assert sp.cancel(F[2].subs(sub)*B*D-P) == 0
    assert sp.cancel(det.subs(sub)-sp.diff(P, z)+P*sp.diff(B*D, z)/(B*D)) == 0
    case = dict(zip(coeff, (-1, 2, 1, -1, -2, 3, 2, -2, -1, 1, 2, 1)))
    assert sp.expand(P.subs(case)) == (6*z**2-13*z+6)
    root = {x: sp.Rational(2, 5), y: sp.Rational(1, 4), z: sp.Rational(2, 3)}
    assert F.subs(case).subs(root) == sp.zeros(3, 1)
    assert det.subs(case).subs(root) == -5
    assert F[1].subs(case).subs(z, sp.Rational(3, 2)) == 1
    print("Tier 2: elimination identity, root, determinant -5, extraneous root verified.")


def example():
    r = {frozenset(): (-1,)*4}
    for J in groups((1, 2, 3, 4)):
        if 4 in J:
            r[J] = tuple(0 if i in J else (-1 if i == 1 else 1) for i in range(1, 5))
        else:
            r[J] = tuple(int(len(J) > 1) if i in J else -1 for i in (1, 2, 3))
            r[J] += (1 if J == {1} else -1,)
    return r


def trap():
    half = sp.Rational(1, 2)
    r = {J: tuple(-3 if i in J else 0 for i in range(1, 5))
         for J in groups((1, 2, 3, 4), 0)}
    for J, row in [
        ((1,), (1, 0, 4, 4)), ((2,), (4, 1, 0, 0)),
        ((3,), (0, 3, 1, 0)), ((4,), (0, 3, 0, 1)),
        ((1, 2), (-1, half, 0, 0)), ((2, 3), (0, -1, half, 0)),
        ((1, 3), (half, 0, -1, 0)), ((2, 4), (0, -1, 0, -1)),
        ((3, 4), (0, 0, -1, -1)), ((1, 4), (2, 0, 0, 2)),
    ]:
        r[frozenset(J)] = row
    return r


def support_polynomials(r, T):
    ids = sorted(T)
    z = {j: sp.Symbol(f"z{j}") for j in ids}
    H, G = [], []
    for j in ids:
        s = r[frozenset({j})][j-1]
        hj, gj = sp.Integer(s) if isinstance(s, int) else sp.Rational(s), sp.S.Zero
        for S in groups(sorted(T - {j})):
            monomial = prod(z[k] for k in S)
            gain = r[S | {j}][j-1]
            hj += (sp.Rational(gain) - sp.Rational(r[S][j-1]))*monomial
            gj += (sp.Rational(gain) - sp.Rational(s))*monomial
        H.append(hj)
        G.append(gj)
    variables = tuple(z.values())
    det = (-sp.Matrix(H).jacobian(variables)).det(method="berkowitz")
    return variables, G, sp.expand(det)


def as_z3(expr, symbols, zz):
    terms = sp.Poly(expr, *symbols, domain=sp.QQ).terms()
    return sum(z3.RealVal(str(coef))*prod(v**power for v, power in zip(zz, powers) if power)
               for powers, coef in terms)


def scan(r):
    """Return supports with all bonuses positive, and those also of positive index."""
    n = len(r[frozenset()])
    positive, candidates = [], []
    for T in groups(range(1, n+1), 2):
        symbols, gains, det = support_polynomials(r, T)
        zz = [z3.Real(str(s)) for s in symbols]
        constraints = [v > 0 for v in zz] + [as_z3(g, symbols, zz) > 0 for g in gains]
        for result, extra in [(positive, []), (candidates, [as_z3(det, symbols, zz) > 0])]:
            solver = z3.SolverFor("QF_NRA")
            solver.set(timeout=15000)
            solver.add(*(constraints + extra))
            status = solver.check()
            if status == z3.unknown:
                raise RuntimeError((T, solver.reason_unknown()))
            if status == z3.sat:
                result.append(tuple(sorted(T)))
    return positive, candidates


def check_examples():
    r = example()
    for J in groups((1, 2, 3, 4)):
        # Against each nonempty pure exit profile some deviation still absorbs
        # immediately and improves the deviator's payoff.
        assert any(J ^ {i} and r[J ^ {i}][i-1] > r[J][i-1] for i in range(1, 5))
    positive, candidates = scan(r)
    assert positive == [(1, 2), (1, 3), (2, 3), (1, 2, 3)]
    assert not candidates
    print("Tier 3: example, 11 supports, 4 with positive bonuses, none pass (P).")
    positive, candidates = scan(trap())
    assert positive == candidates == [(1, 4)]
    assert support_polynomials(trap(), frozenset((1, 4)))[-1] == 4
    print("Tier 3: Gamma_trap, 11 supports, only (1,4) passes (P), det=4.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_elimination()
    check_examples()
