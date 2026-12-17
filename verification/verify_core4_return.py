"""Exact finite checks for CORE4_RETURN.md. No floating point search."""
from fractions import Fraction as F
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory

import sympy as sp
import z3


def identities():
    a, b, c, d, e, f, g, h, i, j, k, l = sp.symbols("a b c d e f g h i j k l")
    r, s, y, w, u, v = sp.symbols("r s y w u v")
    H = (b*(r-1)+c*(s-1)-u)/(r+s-1)
    J = (e*(r-1)+f*(s-1)+v)/(r+s-1)
    z3_, z4 = y/r, w/s
    D = (1+z3_)*(1+z4)
    Y, W = (r-1)*y/(r+y), (s-1)*w/(s+w)
    assert sp.cancel((1+Y)*(1+W)*D-(1+y)*(1+w)) == 0
    assert sp.cancel(D*(b*Y+c*W+H*Y*W)-(b*y+c*w+H*y*w-b*z3_-c*z4+u*z3_*z4)) == 0
    assert sp.cancel(D*(e*Y+f*W+J*Y*W)-(e*y+f*w+J*y*w-e*z3_-f*z4-v*z3_*z4)) == 0
    T = g/h
    U = a*T/b
    P = (e*U/d-1)/(1+T+U)
    Y0 = (j-k*T-l*U)/(1+T+U)
    M = sp.Matrix([[0, a, -b, -c], [-d, 0, e, f], [g, -h, 0, -i], [j, -k, -l, 0]])
    seed = sp.Matrix([0, d*P, 0, Y0])
    ret = seed+M*sp.Matrix([P, P*T, P*U, 0])-(1+P*(1+T+U))*seed
    assert all(sp.cancel(x) == 0 for x in ret)
    # Verify the Schur example directly in the original four equations.
    A = M.subs({a: 1, b: 1, c: 1, d: 1, e: 10, f: 3, g: 1, h: 1,
                i: sp.Rational(1, 10), j: 1, k: 2, l: sp.Rational(1, 10)})
    t = sp.Matrix([1, 1, 8, 4])
    roots = []
    for mask in range(16):
        S = [n for n in range(4) if mask & (1 << n)]
        AS, target = A.extract(S, S), t.extract(S, [0])
        if AS.det() == 0:
            assert AS.row_join(target).rank() > AS.rank()
            continue
        root = sp.zeros(4, 1)
        for n, x in zip(S, AS.inv()*target):
            root[n] = x
        slack = A*root-t
        if all(root[n] > 0 for n in S) and min(slack) >= 0:
            assert root.dot(slack) == 0
            roots.append(tuple(root[2:]))
    assert roots == [(F(10, 9), 0), (0, 7), (F(330, 601), F(1600, 601))]
    print("Tier 2: survival, both tail identities, single-leaf return and 3 LCP solutions verified.")


def check_9b():
    A, U, S, u, rho, x = sp.symbols("A U S u rho x", positive=True)
    closed = A*U/(1+A*S)
    assert sp.cancel(u*closed/(1+closed)-closed.subs({U: u*U, S: S+U}, simultaneous=True)) == 0
    ratio = rho*(1+x)/(1+rho*x)
    assert sp.cancel(sp.diff(ratio, x)-rho*(1-rho)/(1+rho*x)**2) == 0
    assert sp.cancel(ratio.subs(x, sp.Rational(1, 3))-4*rho/(3+rho)) == 0
    assert F(1, 2) < F(200, 399) < F(14, 27) < F(4, 7)
    assert 8-F(19, 2)/F(60, 49) == F(29, 120)
    print("Tier 2: 9B common-rate comparison, endpoint and return margin verified.")


def pay10(mask):
    """Rows of the unshifted example multiplied by 10."""
    if mask == 0:
        return (0,)*4
    q1, q2, q3, q4 = [int(bool(mask & (1 << i))) for i in range(4)]
    leaf = max(q3, q4)
    return (10*(1+leaf) if q1 else 40*q2,
            10 if q2 else 30*leaf-3*q3*q4,
            10*(1+q4) if q3 else 40*q1,
            10*(1+q3) if q4 else 40*q1)


def step_coefficients(q):
    # Integer payoff units of 1/10, including the tail. Precompute transition
    # numerators over a common probability denominator for all pure deviations.
    def mass(mask, fixed=None):
        return prod(p.denominator if i == fixed else
                    p.numerator if mask & (1 << i) else p.denominator-p.numerator
                    for i, p in enumerate(q))
    def outcome(i, mode):
        masks = [m for m in range(16) if mode is None or (m >> i) & 1 == mode]
        probs = {m: mass(m, None if mode is None else i) for m in masks}
        assert sum(probs.values()) == denominator
        return sum(pay10(m)[i]*weight for m, weight in probs.items()), probs.get(0, 0)
    denominator = prod(p.denominator for p in q)
    return denominator, [[outcome(i, mode) for mode in (None, 0, 1)] for i in range(4)]


def run_example(N=30, m=30):
    # Construction time runs backwards from the tail.
    qs = [(F(11, 21), 0, 0, 0), (0, F(5, 12), 0, 0)]
    qs.extend((0, 0, F(1, 6*2**k-1), F(1, 6*2**k-1)) for k in range(N))
    steps = [step_coefficients(q) for q in qs]

    def apply(step, U, B, den):
        size, coeffs = step
        u, b = [], []
        for i, ((A, c), (C, co), (Q, _)) in enumerate(coeffs):
            u.append(A*den+c*U[i])
            b.append(max(C*den+co*B[i], Q*den))
        return u, b, den*size

    target = [10, 21, 10, 10]
    U, B, den = target, target, 1
    for n, step in enumerate(steps):
        U, B, den = apply(step, U, B, den)
        assert U == B
        if n >= 1:
            y = F(1, 3*2**(n-1)-1)
            expected = [2*y+y*y, F(11, 10)-F(9, 5)*y-F(4, 5)*y*y, y, y]
            assert [F(x, 10*den)-1 for x in U] == expected
    U, B, den = [0]*4, [10]*4, 1
    for _ in range(m):
        for step in steps:
            U, B, den = apply(step, U, B, den)
    bound = F(12, 3*2**N-1)+8*F(7, 12)**m
    gap = max(F(b-u, 10*den) for b, u in zip(B, U))
    dist = max(abs(F(u-t*den, 10*den)) for t, u in zip(target, U))
    assert 0 <= gap <= bound < F(1, 10**6) and 2*dist <= bound
    assert gap <= F(130, 10**12)
    print(f"Tier 2: all {len(steps)} ideal transitions, {m*len(steps)} real-tail rounds, terminal gap < 1e-6.")
    print("Exact upward rounding, units 1e-12:", -(-gap.numerator*10**12//gap.denominator))


def stationary(path):
    # The table's unconditional one-step payoff formulas, by multilinearity.
    x, y, u, v = sp.symbols("q1 q2 q3 q4")
    leaf = u+v-u*v
    for idx, (Q, C) in enumerate([(1+leaf, 4*y), (1, 3*leaf-sp.Rational(3, 10)*u*v),
                                    (1+v, 4*x), (1+u, 4*x)]):
        for action in (0, 1):
            weights = []
            for mask in range(16):
                if ((mask >> idx) & 1) == action:
                    weights.append(sp.Rational(pay10(mask)[idx], 10) * prod(
                        p if mask & (1 << k) else 1-p
                        for k, p in enumerate((x, y, u, v)) if k != idx))
            assert sp.expand(sum(weights)-(Q if action else C)) == 0
    print("Tier 2: all 8 pure action payoff polynomials verified against the table.")

    def unsat(label, *rows):
        solver = z3.SolverFor("QF_NRA")
        solver.add(*rows)
        path.write_text(solver.to_smt2(), encoding="ascii")
        check = z3.SolverFor("QF_NRA")
        check.set(timeout=12000)
        check.from_file(str(path))
        if check.check() != z3.unsat:
            raise AssertionError(label)
        print("Tier 3: UNSAT", label)

    a, b, c, d, z = z3.Reals("z1 z2 z3 z4 z")
    base = [a >= 0, b >= 0, c >= 0, d >= 0, z >= c, z >= d, z <= c+d,
            1000*(1-a-4*b) <= 1, 1000*(1-b-3*z) <= 1,
            1000*(1-2*c-4*a) <= 1, 1000*b*(27*z-10) <= 10,
            1000*c*(4*a-2) <= 1, 1000*d*(4*a-2) <= 1]
    unsat("small first or second exit share", *base, z3.Or(25*a < 1, 25*b < 1))
    q1, q2, L = z3.Reals("q1 q2 L")
    unsat("large second exit", q2 >= 0, L >= 0, L <= 1,
          160*q2 <= (41+40*L)*(q2+(1-q2)*L), 25*q2 > 13*L)
    unsat("small first exit", 0 <= q1, L > 0,
          108*L <= 41*(q1+(1-q1)*L), 5*q1 <= 8*L)
    unsat("insufficient share for both leaves", *base, 25*b >= 1, 25*b <= 13*z,
          26*c < 1, 26*d < 1)
    unsat("larger leaf best response", q2 >= 0, L > 0, 5*q1 > 8*L,
          25*q2 <= 13*L, 80*q1 <= 41*(q1+q2+L))
    rho, x = z3.Reals("rho x")
    unsat("9B corrected cap", rho > 0, x >= 0, 3*x <= 1,
          rho*(1+x) > rho*(1+rho*x), (3+rho)*rho*(1+x) > 4*rho*(1+rho*x))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    identities()
    check_9b()
    run_example()
    temp = Path(__file__).resolve().parents[1]/".tmp"
    temp.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=temp) as directory:
        stationary(Path(directory)/"stationary.smt2")
