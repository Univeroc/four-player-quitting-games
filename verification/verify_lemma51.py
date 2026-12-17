"""Exact certificates for the three attacks in CODEX_ROUND4_LEMMA51.md."""

from fractions import Fraction as F
from itertools import combinations
import json
from math import prod
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
import sympy as sp


HERE = Path(__file__).resolve().parent
N = range(4)
ZERO = (F(0),) * 4
ONE = (F(1),) * 4


def load(name):
    return json.loads((HERE / name).read_text(encoding="utf-8"), parse_float=F, parse_int=F)


def stage(table, q, b):
    quit_values, continue_values = [], []
    for i in N:
        others = [j for j in N if j != i]
        quit_value = continue_value = 0
        for mask in range(16):
            if mask & (1 << i):
                continue
            weight = prod(q[j] if mask & (1 << j) else 1-q[j] for j in others)
            quit_value += weight * table[mask | (1 << i)][i]
            continue_value += weight * (table[mask][i] if mask else b[i])
        quit_values.append(quit_value)
        continue_values.append(continue_value)
    return tuple(quit_values), tuple(continue_values)


def step(table, q, b):
    quit_values, continue_values = stage(table, q, b)
    target = tuple(map(max, zip(quit_values, continue_values)))
    payoff = tuple(q[i]*quit_values[i] + (1-q[i])*continue_values[i] for i in N)
    c = prod(1-x for x in q)
    return target, c, tuple(x-y for x, y in zip(target, payoff))


def section72_game():
    singletons = [(1, 0, 4, 4), (4, 1, 0, 0), (0, 3, 1, 0), (0, 3, 0, 1)]
    table = [ZERO] * 16
    for i, row in enumerate(singletons):
        table[1 << i] = row
    for mask in range(16):
        if mask.bit_count() == 2:
            table[mask] = tuple(F(1, 2) if mask & (1 << i) else F(0) for i in N)
        if mask.bit_count() == 3:
            table[mask] = tuple(-1 if mask & (1 << i) else 0 for i in N)
    table[13] = (1, 0, -1, -1)
    table[15] = (-1,) * 4
    return table


def convexification_example():
    old = sp.symbols("x y z", nonnegative=True)
    p, q, u, v = sp.symbols("p q u v", nonnegative=True)
    table = [
        (int(bool(m & 12 or (m & 3) == 3)), int(bool(m & 12 or (m & 3) == 3)),
         int(bool(m & 4 and m & 1 and m & 2)), 0)
        for m in range(16)
    ]
    quits, continues = stage(table, (p, q, u, v), (*old, 0))
    no_dummy = (1-u)*(1-v)
    event = 1-no_dummy
    expected_quits = (event+no_dummy*q, event+no_dummy*p, p*q, 0)
    expected_continues = (event+no_dummy*(1-q)*old[0], event+no_dummy*(1-p)*old[1],
                          (1-p)*(1-q)*(1-v)*old[2], 0)
    assert all(sp.expand(a-b) == 0 for a, b in zip(quits, expected_quits))
    assert all(sp.expand(a-b) == 0 for a, b in zip(continues, expected_continues))
    assert all(table[1 << i][i] == table[0][i] == 0 for i in N)
    assert step(table, (1, 1, 0, 0), ZERO)[0] == (1, 1, 1, 0)
    midpoint = (F(1, 2), F(1, 2), F(1, 2), F(0))
    assert midpoint[2] > midpoint[0]*midpoint[1]
    # All three continuation coordinates use the same prior b. Averaging the branches
    # after taking a maximum can strictly exceed taking the maximum after averaging.
    action = (0, F(1, 3), 0, 0)
    at_zero = step(table, action, ZERO)[0][0]
    one = step(table, (0, 1, 0, 0), ZERO)[0]
    assert one == (1, 0, 0, 0)
    at_one = step(table, action, one)[0][0]
    at_mid = step(table, action, (F(1, 2), 0, 0, 0))[0][0]
    assert (at_zero+at_one)/2 - at_mid == F(1, 6)
    print("Nonconvex independent reachable set and strict Jensen defect 1/6 verified")


def ridge_and_first_order(table, certificates):
    singleton = sp.Matrix.hstack(*(sp.Matrix(table[1 << j]) for j in N))
    p = sp.Matrix([21, 19, 13, 13])/66
    assert singleton*p == sp.ones(4, 1)*sp.Rational(97, 66)
    assert (singleton-sp.ones(4, 4))*p == sp.ones(4, 1)*sp.Rational(31, 66)
    assert sum(p) == 1 and 1-sp.Rational(66, 97) == sp.Rational(31, 97)
    shifted = singleton-sp.ones(4, 4)
    assert all(shifted.extract(idx, idx).det() != 0
               for size in (2, 3, 4) for idx in combinations(N, size))
    h = sp.symbols("h")
    p_symbols = sp.symbols("p1:5")
    b = sp.symbols("b1:5")
    quit_values, continue_values = stage(table, tuple(h*p_i for p_i in p_symbols), b)
    m = sp.zeros(4)
    for i in N:
        d = quit_values[i]-continue_values[i]
        assert d.subs(h, 0) == 1-b[i]
        for j in N:
            if i != j:
                m[i, j] = table[(1 << i) | (1 << j)][i]-table[1 << j][i]
        assert sp.expand(sp.diff(d, h).subs({h: 0, b[i]: 1}) - (m*sp.Matrix(p_symbols))[i]) == 0

    exceptional = []
    for size in (1, 2, 3, 4):
        for active in combinations(N, size):
            drift_blocked = all(any(shifted[i, j] < 0 for i in active) for j in active)
            incentive_blocked = all(any(m[i, j] > 0 for i in active) for j in active)
            if not (drift_blocked and incentive_blocked):
                continue
            if active not in certificates:
                exceptional.append(tuple(i+1 for i in active))
                continue
            p_supported = sp.Matrix(certificates[active])
            assert all(x > 0 for x in p_supported)
            assert all(x < 0 for x in m.extract(active, active)*p_supported)
    return exceptional


def exterior_branch(table):
    t = sp.symbols("t")
    q = (t, 0, 0, t)
    m14 = table[9][0]-table[8][0]
    m41 = table[9][3]-table[1][3]
    assert m14 > 0 > m41
    b = (1+t*m14/(1-t), 2, 2, 1+t*m41/(1-t))
    assert all(min(row[i] for row in table) < (1, 2, 2, 1)[i] < max(row[i] for row in table) for i in N)
    quit_values, continue_values = stage(table, q, b)
    d = tuple(sp.factor(a-c) for a, c in zip(quit_values, continue_values))
    assert d[0] == d[3] == 0
    assert d[1].subs(t, 0) == d[2].subs(t, 0) == -1
    assert all(sp.factor(quit_values[i]-1) == t*(table[9][i]-1) for i in (0, 3))
    assert table[9][0] > 1 and table[9][3] > 1
    assert continue_values[1].subs(t, 0) == continue_values[2].subs(t, 0) == 2
    jac = sp.Matrix([[0, m14/(1-t)], [m41/(1-t), 0]])
    assert sp.factor(jac.det()*(1-t)**2) == -m14*m41 > 0
    assert sp.expand(1-prod(1-x for x in q)) == 2*t-t**2
    print("Monster_1 exact exterior-to-interior branch and index +1 verified")


def verify_concave_refutation(table):
    start = (1, 2, 2, 2)
    q = (F(1, 10), 0, 0, 0)
    target, survival, loss = step(table, q, start)
    reward = table[1]
    assert all(min(row[i] for row in table) <= start[i] <= max(row[i] for row in table) for i in N)
    assert loss == ZERO
    assert target == tuple(survival*start[i]+(1-survival)*reward[i] for i in N)
    intercept, *slopes = sp.symbols("a v1:5")
    f = lambda b: intercept + sum(slopes[i]*b[i] for i in N)
    assert sp.expand(f(target)-survival*f(start)-(1-survival)*f(reward)) == 0
    print("Monster_1 one-stage Jensen refutation of every global concave barrier verified")


def verify_no_universal_one_step_escape():
    table = [ZERO] + [tuple(1 if mask & (1 << i) else 2 for i in N) for mask in range(1, 16)]
    target, _, _ = step(table, (1, 1, 1, 1), ONE)
    assert target == (2, 2, 2, 2)
    q = sp.symbols("q1:5")
    quit_values, continue_values = stage(table, q, target)
    assert all(sp.expand(a-1) == sp.expand(b-2) == 0 for a, b in zip(quit_values, continue_values))
    # Sum of individual hazards minus their union probability.
    h = 1-prod(1-x for x in q)
    assert sp.expand(sum(q)-h-sum(q[i]*(1-prod(1-q[j] for j in range(i))) for i in N)) == 0
    print("Reachable continuation with universal normalized one-step floor 1/4 verified")


def sign_on_isolated_root(expr, x, polynomial, lo, hi):
    numerator, denominator = (sp.Poly(a, x) for a in sp.fraction(sp.cancel(expr)))
    numerator = numerator.rem(polynomial)
    assert denominator.count_roots(lo, hi) == 0
    if numerator.is_zero:
        return 0
    assert numerator.count_roots(lo, hi) == 0
    test = (lo+hi)/2
    return sp.sign(numerator.eval(test)*denominator.eval(test))


def verify_section72_cycle():
    x = sp.symbols("x")
    polynomial = sp.Poly(145*x**3-387*x**2+297*x-62, x)
    lo, hi = sp.Rational(3406, 10000), sp.Rational(3408, 10000)
    assert polynomial.count_roots(lo, hi) == polynomial.count_roots(0, sp.Rational(1, 2)) == 1
    d2 = 1+4*x-5*x*x
    p, q = 1-1/d2, ((1-x)**-2-1)/3
    b0 = ((1-x)**-2, 1, 1+x/(2*(1-x)), 1+x/(2*(1-x)))
    b1 = (1, d2, 1-x/2, 1-x/2)
    d3 = (1-p)*(1-x/2)+4*p
    b2 = (1, 1, d3, d3)
    phases = ((0, 0, x, x), (p, 0, 0, 0), (0, q, 0, 0))

    def sign(expr):
        return sign_on_isolated_root(expr, x, polynomial, lo, hi)

    for a in (p, q, x):
        assert sign(a) == sign(1-a) == 1
    for b, next_b, action in zip((b0, b1, b2), (b1, b2, b0), phases):
        quit_values, continue_values = stage(section72_game(), action, b)
        for i in N:
            assert sign(quit_values[i]-continue_values[i]) == (0 if action[i] != 0 else -1)
            assert sign(continue_values[i]-next_b[i]) == 0
    survival = prod(1-a for phase in phases for a in phase)
    assert sign(survival) == sign(1-survival) == 1
    assert all(sign(1-prod(1-a for phase in phases for j, a in enumerate(phase) if j != i)) == 1 for i in N)
    print("Section 7.2 exact zero-loss cycle, all signs, and opponent contraction verified")


def lp_chain(table, rational_schedule):
    b = tuple(max(table[0][i], table[1 << i][i]) for i in N)
    u = tuple(table[0])
    e = tuple(x-y for x, y in zip(b, u))
    exact_initial = sum(e)/4
    nodes, stages, trace = [b], [], [exact_initial]
    for q in reversed(rational_schedule):
        target, c, loss = step(table, q, b)
        e = tuple(c*e[i]+loss[i] for i in N)
        quit_values, continue_values = stage(table, q, u)
        u = tuple(q[i]*quit_values[i]+(1-q[i])*continue_values[i] for i in N)
        assert e == tuple(target[i]-u[i] for i in N)
        stages.append((c, sum(loss)/4))
        trace.append(sum(e)/4)
        nodes.append(target)
        b = target
    assert len(set(nodes)) == len(nodes)
    h = len(stages)
    # Equation trace[k+1] = c_k*trace[k]+L_k is a rational feasible primal
    # vector for the sampled LP. Reverse survival weights give a matching dual.
    upper = min(trace)
    k = trace.index(upper)
    dual = prod(c for c, _ in stages[:k])*exact_initial + sum(
        loss*prod(c for c, _ in stages[j+1:k]) for j, (_, loss) in enumerate(stages[:k])
    )
    assert upper == dual and upper > 0
    assert F("0.00001510773755") < max(e) < F("0.00001510773756")
    assert F("0.00001506518113") < upper < F("0.00001506518114")
    print(f"Monster_1 exact H={h} maximum gap {float(max(e)):.12g}; sampled LP optimum {float(upper):.12g} at DP step {k}")

    # Test global affine barriers with floors at box vertices. Feasibility of these
    # sampled rows is required for every global affine barrier.
    low = [min(r[i] for r in table) for i in N]
    high = [max(r[i] for r in table) for i in N]
    vertices = [[high[i] if mask & (1 << i) else low[i] for i in N] for mask in range(16)]
    inequalities = [[1, *nodes[0], 0]]
    rhs = [exact_initial]
    for k, (c, cost) in enumerate(stages):
        inequalities.append([1-c, *(nodes[k+1][i]-c*nodes[k][i] for i in N), 0])
        rhs.append(cost)
    for v in vertices:
        inequalities.append([-1, *(-x for x in v), 1])
        rhs.append(0)
    res = linprog([0, 0, 0, 0, 0, -1], A_ub=np.array(inequalities, dtype=float),
                  b_ub=np.array(rhs, dtype=float), bounds=[(None, None)]*6, method="highs",
                  options={"primal_feasibility_tolerance": 1e-10, "dual_feasibility_tolerance": 1e-10})
    assert res.success
    matrix = sp.Matrix(inequalities)
    rhs = sp.Matrix(rhs)
    support = [i for i, multiplier in enumerate(res.ineqlin.marginals) if multiplier < -1e-10]
    assert len(support) == 6
    objective = sp.Matrix([0, 0, 0, 0, 0, 1])
    for _ in range(10):
        basis = matrix[support, :]
        inverse = basis.inv()
        affine = inverse*rhs[support, :]
        dual = inverse.T*objective
        assert all(x >= 0 for x in dual)
        slack = rhs-matrix*affine
        if min(slack) >= 0:
            break
        violated = min(range(len(rhs)), key=lambda i: slack[i])
        ratios = matrix[violated, :]*inverse
        leaving = min((dual[i]/ratios[i], i) for i in range(6) if ratios[i] > 0)[1]
        support[leaving] = violated
    assert all(x >= 0 for x in rhs-matrix*affine)
    assert all(x >= 0 for x in dual) and basis.T*dual == objective
    assert (dual.T*rhs[support, :])[0] == affine[-1]
    print(f"Sampled affine LP exact primal and dual optimum {float(affine[-1]):.12g}")
    assert F("0.0000000002135") < affine[-1] < F("0.0000000002136")


def main():
    monsters = load("track_b/adversarial_monsters.json")
    table = monsters[0]["payoffs"]
    table_two = monsters[1]["payoffs"]
    convexification_example()
    basis = {(0, 1, 2): (1, 4, 1), (0, 1, 3): (3, 3, 1), (0, 1, 2, 3): (5, 6, 1, 1)}
    assert ridge_and_first_order(table, basis) == []
    basis_two = {(0, 1, 2): (1, 4, 1), (0, 1, 3): (1, 3, 1), (0, 1, 2, 3): (2, 6, 1, 1)}
    assert ridge_and_first_order(table_two, basis_two) == []
    basis_72 = {(0, 1, 2): (1, 2, 1), (0, 1, 3): (1, 2, 1), (0, 1, 2, 3): (21, 19, 13, 13)}
    game = section72_game()
    assert ridge_and_first_order(game, basis_72) == [(3, 4), (2, 3, 4)]
    assert game[12][2] == game[12][3] == game[6][2] == game[10][3] == F(1, 2)
    assert game[4][3] == game[8][2] == game[2][2] == game[2][3] == 0
    assert game[6][1] == game[10][1] == F(1, 2) < game[4][1] == game[8][1] == 3
    exterior_branch(table)
    verify_concave_refutation(table)
    verify_no_universal_one_step_escape()
    verify_section72_cycle()
    lp_chain(table, load("monster1_slsqp_discrete.json")["Q"])


if __name__ == "__main__":
    main()
