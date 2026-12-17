"""Finite exact checks for LEMMA51_POLYNOMIAL_DUAL and LEMMA51_CORE_AUDIT.

No numerical search. Tier 2 covers rational identities and finite graph
enumeration. Tier 3 covers the stated real inequalities via SMT-LIB replay.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory

import z3

from verify_forced_quit_review import N, subsets, prob


def check_prefix():
    """Compare the DP bound with explicit stopping dates in a finite example."""
    pay = {J: tuple(F((sum(2**(i-1) for i in J)*(j+2)+j*j) % 17, 16)
                    for j in N) for J in subsets(N)}
    g = pay[frozenset()]
    s = tuple(pay[frozenset([i])][i-1] for i in N)
    b0 = tuple(map(max, g, s))
    profiles = [dict(zip(N, row)) for row in [
        (0, 0, 0, 0), (1, 0, 0, 0), (1, 1, 0, 0),
        (F(1, 3), F(2, 5), F(4, 9), F(1, 7)), (0, F(1, 5), 0, 0),
    ]]

    def step(q, b, u):
        c = prob(N, set(), q)
        values, rewards = [], []
        for i in N:
            others = tuple(j for j in N if j != i)
            quit_value = sum(prob(others, J, q)*pay[J | {i}][i-1] for J in subsets(others))
            cont_value = sum(prob(others, J, q)*(pay[J][i-1] if J else b[i-1])
                             for J in subsets(others))
            A = sum(prob(N, J, q)*pay[J][i-1] for J in subsets(N) if J)
            values.append(max(quit_value, cont_value))
            rewards.append(A+c*u[i-1])
        return tuple(values), tuple(rewards)

    def payout(word, terminal, player, date):
        live, value = F(1), F(0)
        for k, q in enumerate(word):
            override = {**q, player: int(k == date)} if player else q
            for J in subsets(N):
                if J:
                    value += live*prob(N, J, override)*pay[J][player-1]
            live *= prob(N, set(), override)
        return value + live*terminal[player-1]

    for word in product(profiles, repeat=3):
        x, u = b0, g
        b = (F(2, 3), F(4, 5), F(1, 4), F(1, 9))
        v, w = b, b
        for q in reversed(word):
            x, u = step(q, x, u)
            v, w = step(q, v, w)
        t = [prod(1-q[i] for q in word) for i in N]
        c = prod(t)
        p = [prod(t[j] for j in range(4) if i != j) for i in range(4)]
        assert sorted(p)[-2]**2 <= c
        for i in range(4):
            assert x[i] == max(payout(word, b0, i+1, k) for k in range(4))
            assert x[i]-v[i] <= p[i]*max(0, b0[i]-b[i])
            assert w[i]-u[i] == c*(b[i]-g[i])
            assert v[i] >= w[i]
    print("Tier 2: 125 prefixes, all 4 stopping values, one-sided bounds and absorption identities.")


def check_real_bounds(path):
    def unsat(label, *rows):
        solver = z3.SolverFor("QF_NRA")
        solver.add(*rows)
        path.write_text(solver.to_smt2(), encoding="ascii")
        replay = z3.SolverFor("QF_NRA")
        replay.set(timeout=15000)
        replay.from_file(str(path))
        result = replay.check()
        if result != z3.unsat:
            raise AssertionError((label, result, replay.model() if result == z3.sat else replay.reason_unknown()))
        print("Tier 3: UNSAT", label)

    t = z3.Reals("t1 t2 t3 t4")
    p = [prod(t[j] for j in range(4) if i != j) for i in range(4)]
    unsat("two large opponent survival probabilities",
          *[z3.And(x >= 0, x <= 1) for x in t], p[0]*p[1] > prod(t))
    tau, root = z3.Reals("tau root")
    unsat("long prefix cutoff", tau > 0, tau <= 1, root >= 0, 8*root <= tau,
          tau/8+root+root*root > 3*tau/8)
    h, a, y, movement, err = z3.Reals("h a y movement err")
    unsat("Bellman margin after approximation", h >= 0, y >= 0, a > 0,
          movement <= y+h, err >= -a*(movement+h)/4,
          a*(h+y)+err < a*h/2+3*a*y/4)
    # T=sqrt(N). Check bounds after clearing positive denominators.
    n, L, r, T = z3.Reals("n L r T")
    unsat("Bernstein error constants", n >= 2, L >= 1, r > 0, r <= 1,
          a > 0, a <= 1, T >= 1, r*a*T >= 16*L*n*n,
          z3.Or(4*L*n > a*T, 8*n*L*(n*T+2) > r*a*T*T))
    b, z, low, Q, C, k = z3.Reals("b z low Q C k")
    maximum = lambda x, y: z3.If(x >= y, x, y)
    clip = lambda x: z3.If(x >= 1, 1, x)
    B = lambda x: maximum(Q, C+k*x)
    unsat("positive translation and clipping", low >= 0, b >= low, b <= 1, z >= 0,
          k >= 0, k <= 1, C >= 0, C+k <= 1, Q >= 0, Q <= 1,
          B(clip(b+z)) > clip(B(b)+z))


def graph_audit():
    vertices = range(4)
    edges = [(i, j) for i in vertices for j in vertices if i != j]
    perms = list(permutations(vertices))
    classes = {}
    for mask in range(1 << 12):
        arcs = {(i, j) for k, (i, j) in enumerate(edges) if mask & (1 << k)}
        if any(all((i, p[i]) in arcs for i in vertices) for p in perms):
            continue
        reach = arcs | {(i, i) for i in vertices}
        for k in vertices:
            reach |= {(i, j) for i in vertices for j in vertices if (i, k) in reach and (k, j) in reach}
        if len(reach) != 16:
            continue
        code = min(sum(1 << edges.index((p[i], p[j])) for i, j in arcs) for p in perms)
        if code in classes:
            continue
        hubs = [j for j in vertices if all(i == j or (i, j) in arcs for i in vertices)]
        full = {i for i in vertices if all(i == j or (i, j) in arcs for j in vertices)}
        # Z = players with m_i>s_i must be a subset of full.
        for Z in subsets(full):
            I = set(vertices)-Z
            if hubs and not I.intersection(hubs):
                assert not I or any(all((i, j) not in arcs for j in I) for i in I)
        excluded = any(k != h and all(j == h or (k, j) not in arcs for j in vertices)
                       for h in full for k in vertices)
        if hubs:
            classes[code] = "hub in I" if set(hubs)-full else "full hub"
        else:
            classes[code] = "opposite signs" if excluded else "remaining"
    assert Counter(classes.values()) == {"remaining": 4, "opposite signs": 2,
                                         "hub in I": 6, "full hub": 3}
    assert sorted(k for k, v in classes.items() if v == "full hub") == [591, 607, 639]
    assert sorted(k for k, v in classes.items() if v == "opposite signs") == [599, 631]
    assert sorted(k for k, v in classes.items() if v == "remaining") == [597, 625, 627, 753]
    print("Tier 2: 4096 labelled graphs, 15 SC without derangement up to isomorphism.")
    for label in ["hub in I", "full hub", "opposite signs", "remaining"]:
        print(label, sorted(k for k, v in classes.items() if v == label))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_prefix()
    temp = Path(__file__).resolve().parents[1]/".tmp"
    temp.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=temp) as d:
        check_real_bounds(Path(d)/"inequality.smt2")
    graph_audit()
