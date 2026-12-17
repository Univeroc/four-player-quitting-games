"""Exact stationary witnesses for the ten rows of deg0_true_hard_results.json.

Tier 2. Read source decimals as exact rationals. The discovery process is
irrelevant here; all strategies and payoff comparisons are rebuilt exactly.
"""
from fractions import Fraction as F
import json
from math import prod
from pathlib import Path

import z3


SOURCE = Path(__file__).with_name("deg0_true_hard_results.json")
I = range(4)
# Labels here use 1-based players. Each single attempt is rational and interior.
SINGLE = {
    "ND_HF1_3111_Hard2": (2, F(7, 10)),
    "ND_HF1_3111_Hard3": (4, F(3, 4)),
    "ND_HF1_3111_Hard5": (3, F(3, 4)),
    "ND_HF4_3211_Hard1": (2, F(3, 5)),
    "ND_HF4_3211_Hard3": (1, F(3, 5)),
    "ND_HF4_3211_Hard4": (3, F(3, 5)),
}
PAIR = {"ND_HF1_3111_Hard1": (1, 3), "ND_HF4_3211_Hard2": (1, 2)}
CERTAIN = {"ND_HF1_3111_Hard4", "ND_HF4_3211_Hard5"}


def strategy(name, r):
    q = [F(0)]*4
    if name in SINGLE:
        i, t = SINGLE[name]
        q[i-1] = t
    elif name in PAIR:
        i, j = (a-1 for a in PAIR[name])
        for k, other in [(i, j), (j, i)]:
            s = r[1 << k][k]
            q[other] = (r[1 << other][k]-s)/(r[(1 << k) | (1 << other)][k]-s)
    else:
        assert name in CERTAIN
        q[2] = F(1)
        for i, j in [(0, 3), (3, 0)]:
            def difference(mask):
                return r[mask | (1 << i)][i]-r[mask][i]
            d0 = difference(4)
            d1 = difference(4 | (1 << j))
            q[j] = d0/(d0-d1)
    assert all(F(0) <= x <= 1 for x in q) and any(q)
    return tuple(q)


def prob(mask, q, omit=None):
    return prod(q[j] if mask & (1 << j) else 1-q[j] for j in I if j != omit)


def verify(r, q):
    h = 1-prob(0, q)
    assert h > 0
    margins = []
    for i in I:
        V = sum(prob(J, q)*r[J][i] for J in range(1, 16))/h
        opp = [J for J in range(16) if not J & (1 << i)]
        c_opp = prob(0, q, i)
        Q = sum(prob(J, q, i)*r[J | (1 << i)][i] for J in opp)
        C = sum(prob(J, q, i)*r[J][i] for J in opp if J)
        forever = C/(1-c_opp) if c_opp < 1 else r[0][i]
        assert V == max(Q, forever)
        assert V == q[i]*Q + (1-q[i])*(C+c_opp*V)
        assert V >= Q and V >= C+c_opp*V
        if 0 < q[i] < 1 and c_opp < 1:
            assert Q == forever
        margins.append(abs(Q-forever))
    return margins


def verify_matrix(r, path):
    """Tier 3 R0 test and completeness of the regular perturbed solutions."""
    M = [[r[1 << j][i]-r[1 << i][i] for j in I] for i in I]
    assert M[2][3] == M[3][2] == -1
    # For y=Mx+1, the two roots have empty support and support {3,4}.
    for x0 in [(0, 0, 0, 0), (0, 0, 1, 1)]:
        y0 = [1+sum(M[i][j]*x0[j] for j in I) for i in I]
        assert all((x0[i] > 0 and y0[i] == 0) or (x0[i] == 0 and y0[i] > 0) for i in I)
    for rhs in (0, 1):
        x = z3.Reals("x1 x2 x3 x4")
        y = [rhs+sum(z3.RealVal(str(M[i][j]))*x[j] for j in I) for i in I]
        solver = z3.SolverFor("QF_LRA")
        for i in I:
            solver.add(x[i] >= 0, y[i] >= 0, z3.Or(x[i] == 0, y[i] == 0))
        if rhs == 0:
            solver.add(sum(x) == 1)
        else:
            for pt in [(0, 0, 0, 0), (0, 0, 1, 1)]:
                solver.add(z3.Or(*[x[i] != pt[i] for i in I]))
        path.write_text(solver.to_smt2(), encoding="ascii")
        replay = z3.SolverFor("QF_LRA")
        replay.from_file(str(path))
        assert replay.check() == z3.unsat


if __name__ == "__main__":
    from tempfile import TemporaryDirectory
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    games = json.loads(SOURCE.read_text(encoding="utf-8"), parse_float=F, parse_int=F)
    assert len(games) == 10 and {g["name"] for g in games} == set(SINGLE) | set(PAIR) | CERTAIN
    matrices = {}
    for game in games:
        name, r = game["name"], game["payoffs"]
        assert all(r[0][i] < r[1 << i][i] for i in I)
        key = tuple(tuple(r[1 << i]) for i in I)
        matrices[key] = r
        q = strategy(name, r)
        gaps = verify(r, q)
        assert min(t for t in gaps if t > 0) > F(1, 1000)
        print(name, "q=("+", ".join(map(str, q))+")", "max gain=0")
    assert len(matrices) == 2
    print("Tier 2: 10 stationary exact profiles, all 40 unrestricted optimal stopping checks passed.")
    temp = SOURCE.parents[1]/".tmp"
    temp.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=temp) as d:
        for r in matrices.values():
            verify_matrix(r, Path(d)/"lcp.smt2")
    print("Tier 3: 2 singleton matrices, R0 and exhaustive regular roots verified; degree 1-1=0.")
