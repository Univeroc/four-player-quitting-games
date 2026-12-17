"""Exact checks for the 2026-12-12 research note. No file writes.

This tests identities and examples, not the universal existence proposition.
Players in this file are numbered 1,...,4. Payoff tuples follow this order.
"""
from fractions import Fraction as F
from itertools import combinations
from math import prod

import sympy as sp
import z3


N = (1, 2, 3, 4)


def subsets(players):
    for k in range(len(players) + 1):
        for group in combinations(players, k):
            yield frozenset(group)


def prob(players, group, q):
    return prod(q[i] if i in group else 1 - q[i] for i in players)


def check_identities():
    h, R, c_opp = sp.symbols("h R c_opp")
    assert sp.expand(h * (c_opp * h * R + (1 - c_opp) * R)
                     - h * R * (1 - (1 - h) * c_opp)) == 0
    q = dict(zip(N, sp.symbols("p1:5")))
    w = dict(zip(N, sp.symbols("w1:5")))
    left = right = 0
    for J in subsets(N):
        if len(J) < 2:
            continue
        for i in J:
            bonus = sp.Symbol("B_" + str(i) + "_" + "".join(map(str, sorted(J))))
            opp = tuple(j for j in N if j != i)
            left += w[i] * q[i] * prob(opp, J - {i}, q) * bonus
            right += prob(N, J, q) * w[i] * bonus
    assert sp.expand(left - right) == 0
    print("Tier 2: one-step cost and the four-player weighted identity verified.")


def check_core():
    # Core4_PureH1 from THEOREMS_8_AUDIT_AND_FRONTIERS.md.
    w = (9, 30, 6, 2)
    B = ((0, -5, 3, F(7, 2)), (F(4, 3), 0, -2, -2),
         (-6, F(19, 2), 0, F(1, 2)), (-20, F(-1, 4), -3, 0))
    margins = []
    for J in subsets(N):
        if len(J) < 2:
            continue
        if len(J) == 2:
            i, j = sorted(k - 1 for k in J)
            margins.append(w[i] * B[i][j] + w[j] * B[j][i])
        else:
            margins.append(sum(w[i - 1] * (-10 - 1) for i in J))
    assert len(margins) == 11 and max(margins) < 0
    print("Tier 2: Core4_PureH1, all 11 weighted sums negative. Maximum:", max(margins))


def bonus(i, J):
    if len(J) == 1:
        return 0
    if len(J) == 4:
        return -10
    if len(J) == 3 and (i % 4 + 1) not in J:
        return 3
    return -1


def check_strict_extension():
    # Encode the actual expected payoffs on the closed probability cube.
    # No division by survival and no assumption of interior probabilities.
    w = {i: z3.Real(f"w{i}") for i in N}
    s = z3.SolverFor("QF_LRA")
    s.add([v > 0 for v in w.values()])
    for J in subsets(N):
        if len(J) >= 2:
            s.add(sum(w[i] * bonus(i, J) for i in J) <= 0)
    assert s.check() == z3.unsat
    count = 0
    for T in subsets(N):
        if not T:
            continue
        p = {i: z3.Real(f"p{i}") if i in T else 0 for i in N}
        s = z3.SolverFor("QF_NRA")
        s.set(timeout=10000)
        for i in T:
            opp = tuple(j for j in N if j != i)
            qi = sum(prob(opp, J, p) * bonus(i, J | {i}) for J in subsets(opp))
            s.add(p[i] > 0, p[i] <= 1, qi > 0)
        result = s.check()
        assert result == z3.unsat, (T, result)
        count += 1
    assert count == 15
    print("Tier 3: (W) infeasible. Violations of (A) unsat on all 15 supports.")


def step(r, v, probabilities):
    q = dict(zip(N, map(F, probabilities)))
    out, differences, regrets = [], [], []
    for i in N:
        opp = tuple(j for j in N if j != i)
        Q = L = F(0)
        for J in subsets(opp):
            mass = prob(opp, J, q)
            Q += mass * r[J | {i}][i - 1]
            L += mass * (r[J][i - 1] if J else v[i - 1])
        out.append(max(Q, L))
        differences.append(Q - L)
        regrets.append(max(Q, L) - q[i] * Q - (1 - q[i]) * L)
    return out, differences, regrets


def check_trap():
    r = {J: tuple(-3 if i in J else 0 for i in N) for J in subsets(N)}
    for J, row in [
        ((1,), (1, 0, 4, 4)), ((2,), (4, 1, 0, 0)),
        ((3,), (0, 3, 1, 0)), ((4,), (0, 3, 0, 1)),
        ((1, 2), (-1, F(1, 2), 0, 0)), ((2, 3), (0, -1, F(1, 2), 0)),
        ((1, 3), (F(1, 2), 0, -1, 0)), ((2, 4), (0, -1, 0, -1)),
        ((3, 4), (0, 0, -1, -1)), ((1, 4), (2, 0, 0, 2)),
    ]:
        r[frozenset(J)] = row
    v = [F(1)] * 4
    for i in (1, 2, 3):
        v, _, _ = step(r, v, [F(int(i == j), 2) for j in N])
    assert v == [F(5, 4), F(2), F(5, 4), F(5, 8)]
    out, _, reg = step(r, v, [F(3, 19), 0, 0, F(1, 9)])
    assert max(reg) == 0 and min(out) - 1 == F(1, 9)
    values = [[1, 1, F(27, 10), F(12, 5)], [1, F(30, 13), 1, F(4, 13)],
              [F(26, 9), 1, 1, F(8, 9)]]
    cycle = [[F(17, 30), 0, 0, 0], [0, 0, F(17, 26), 0], [0, F(17, 27), 0, 0]]
    for k, q in enumerate(cycle):
        out, _, reg = step(r, values[(k + 1) % 3], q)
        assert max(reg) == 0 and out == values[k]
    assert all(prod(1 - q[j-1] for q in cycle for j in N if i != j) < 1 for i in N)
    print("Tier 2: Gamma_trap crosses all thresholds up to 1/9 and has a zero-gap cycle.")


def check_9b():
    # Counterexample to Block 4's implication, not to equilibrium existence.
    r = {J: (0, 0, 0, 0) for J in subsets(N)}
    for J, row in [
        ((1,), (1, 0, 4, 4)), ((2,), (4, 1, 0, 0)),
        ((3,), (0, 3, 1, 0)), ((4,), (0, 3, 0, 1)),
        ((1, 4), (2, 0, 1, -2)), ((1, 3), (F(7, 6), 0, -196, 0)),
        ((3, 4), (0, 0, 399, 0)), ((1, 3, 4), (0, 0, 1, 0)),
    ]:
        r[frozenset(J)] = row

    def M(i, j):
        return r[frozenset((i, j))][i - 1] - r[frozenset((j,))][i - 1]

    a, b = F(r[frozenset((1, 4))][0] - 1), F(1 - r[frozenset((1, 4))][3])
    assert b >= 3 * a > 0
    assert max(M(1, 2), M(2, 4), M(4, 3), M(2, 3)) <= 0
    for i in (2, 3):
        outsider = r[frozenset((1, 4))][i - 1]
        assert 0 <= outsider <= (3 if i == 2 else 4)
        assert r[frozenset((1, 4, i))][i - 1] <= outsider
    assert M(2, 1) <= b + 3 and M(3, 1) < 0 and M(1, 3) <= F(3, 2)
    rho = (M(1, 3) - 1) * (b + 3) / (a + 1)
    assert rho == F(1, 2) < min(F(-M(3, 1), M(3, 4)), 3)
    assert all(sum((1, 1, 1, 399)[i-1] * (r[J][i-1] - 1) for i in J) <= 0
               for J in subsets(N) if len(J) >= 2)

    b3, b4 = F(5, 2), F(2)
    assert F(5, 4) <= b4 < b3 <= 4 and 4*b4 - 3 >= F(5, 4)*b3
    v = [(4*b4 - 3)/b3, 3 - 2*b4/b3, F(1), F(1)]
    t = (v[0] - 1)/(v[0] - 1 + M(1, 3))
    assert t == F(6, 13)
    v, _, reg = step(r, v, [0, 0, t, 0])
    assert max(reg) == 0
    for m in range(2):
        z1, z4 = (1 - v[3])/(b + 3), (v[0] - 1)/(a + 1)
        ratio = z4/z1
        v, D, reg = step(r, v, [z1/(1 + z1), 0, 0, z4/(1 + z4)])
        print(f"Tier 2: 9B m={m}, z4/z1={ratio}, D3={D[2]}, regret3={reg[2]}")
        if m == 0:
            assert ratio == rho and max(reg) == 0 and D[2] == F(-13, 378)
        else:
            assert ratio == F(14, 27) > rho and reg[2] == D[2] == F(112, 1595) > 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require Python assertions.")
    check_identities()
    check_core()
    check_strict_extension()
    check_trap()
    check_9b()
