"""Finite exact checks for CORE4_LOSS_RETURN.md. Run with assertions enabled."""
from fractions import Fraction as F
from math import prod
from pathlib import Path

import sympy as sp
import z3


def table(case):
    """Relative rewards. A digit string denotes the set of quitters."""
    data = {
        "": (-1,)*4, "1": (0, -1, 3, 3), "2": (3, 0, -1, -1),
        "3": (-1, 2, 0, -1), "4": (-1, 2, -1, 0),
        "12": (1, 0, 0, 0), "13": (-1, 0, 1, 0), "14": (0, 0, 0, 1),
        "23": (0, 1, 0, 0), "24": (0, 1, 0, 0),
        "34": (0, 0, -F(19, 20), -F(19, 20)) if case == "symmetric" else
              (0, 0, F(334, 111), -F(67, 252)),
        "123": (-2, -2, -2, 0), "124": (-2, -2, 0, -2),
        "134": (F(1, 4), 0, -2, -2), "234": (0, 0, -2, -2),
        "1234": (-2,)*4,
    }
    if case == "asymmetric":
        data.update({"1": (0, -1, 3, 4), "2": (1, 0, -1, -1),
                     "3": (-1, 1, 0, -F(17, 4)), "4": (-1, 1, -4, 0),
                     "12": (0,)*4, "23": (0,)*4, "24": (0,)*4,
                     "14": (0, 0, 0, F(1, 2)), "34": (0, 0, -1, -F(13, 4))})
    if case == "join":
        data.update({"13": (3, 0, F(68, 23), 0), "14": (3, 0, 0, F(68, 23)),
                     "23": (0, 0, -F(3, 4), 0), "24": (0, 0, 0, -F(3, 4)),
                     "34": (0, 0, F(1), -F(1, 2)),
                     "123": (-2, 0, -2, 0), "124": (-2, 0, 0, -2)})
    return [tuple(map(F, data["".join(str(i+1) for i in range(4) if m >> i & 1)]))
            for m in range(16)]


def action_value(R, tail, q, i, mode):
    # Enumerate all masks, suppressing i's own mixing for a forced action.
    ans = 0
    for m in range(16):
        if mode is not None and (m >> i & 1) != mode:
            continue
        mass = prod(p if m >> k & 1 else 1-p for k, p in enumerate(q)
                    if mode is None or i != k)
        ans += mass * (R[m][i] if m else tail[i])
    return ans


def periodic(case):
    R = table(case)
    pure = [m for m in range(16)
            if all(R[m][i] >= R[m ^ (1 << i)][i] for i in range(4))]
    assert not pure, pure
    if case == "symmetric":
        # Store a + b sqrt(67) as a field element. Compare by rational squares.
        K = sp.QQ.algebraic_field(sp.sqrt(67))
        def field(x):
            return K.convert(sp.Rational(x)) if isinstance(x, (int, F)) else x

        def nonneg(x):
            items = field(x).to_list()
            b, a = [0]*(2-len(items)) + items
            if a >= 0 and b >= 0:
                return True
            if a < 0 and b <= 0:
                return False
            return a*a >= 67*b*b if a >= 0 else a*a <= 67*b*b

        R = [tuple(map(field, row)) for row in R]
        t = (11-K.unit)/6
        assert 6*t*t-22*t+9 == K.zero and nonneg(t) and nonneg(field(F(19, 40))-t)
        L = 3-t
        P = (6*L-1)/(1+4*L)
        W = L*P
        D = 1+P+W
        phases = [(P/(1+P), 0, 0, 0), (0, W/D, 0, 0), (0, 0, 3*W/(D+3*W), 0)]
        phases += [phases[0], phases[1], (0, 0, 0, phases[2][2])]
        seed = (K.zero, P, -t*P, K.zero)
    elif case == "join":
        field = F
        nonneg = lambda x: x >= 0
        seed = (F(1), F(0), F(34, 23), F(21, 23))
        phases = [(0, F(1, 2), 0, 0), (F(1, 2), 0, 0, F(1, 3)),
                  (0, F(1, 2), 0, 0), (F(1, 2), 0, F(1, 3), 0)]
    elif case == "asymmetric":
        field = F
        nonneg = lambda x: x >= 0
        seed = (F(0), F(1, 20), -F(1, 20), F(0))
        phases = [(F(1, 21), 0, 0, 0), (0, F(2, 23), 0, 0),
                  (0, 0, F(2, 25), 0), (F(2, 27), 0, 0, 0),
                  (0, F(1, 19), 0, 0), (0, 0, 0, F(1, 20))]
    else:
        assert case == "mixed"
        field = F
        nonneg = lambda x: x >= 0
        seed = tuple(map(F, (0, F(25, 27), F(167, 333), -F(67, 567))))
        phases = [(F(25, 52), 0, 0, 0), (0, F(1, 3), 0, 0),
                  (0, 0, F(4, 9), F(1, 6))]
    phases = [tuple(map(field, phase)) for phase in phases]
    u = best = seed
    for step, q in enumerate(phases, 1):
        assert all(nonneg(p) and not nonneg(p-1) for p in q)
        u = tuple(action_value(R, u, q, i, None) for i in range(4))
        new = []
        for i, p in enumerate(q):
            c = action_value(R, best, q, i, 0)
            r = action_value(R, best, q, i, 1)
            assert nonneg(c-r) and (p == field(0) or c == r), (step, i, c, r)
            new.append(c if nonneg(c-r) else r)
        best = tuple(new)
        assert u == best
        if case == "symmetric" and step == 3:
            assert u == (seed[0], seed[1], seed[3], seed[2])
        if case == "asymmetric" and step == 3:
            assert u == (0, F(2, 25), 0, -F(13, 50))
        if case == "join" and step == 2:
            assert u == (seed[0], seed[1], seed[3], seed[2])
    assert u == best == seed
    for i in range(4):
        survival = prod(1-p for q in phases for j, p in enumerate(q) if j != i)
        assert not nonneg(survival-1)
    print(f"Tier 2: {case}, period {len(phases)}, {4*len(phases)} best responses, "
          "exact return, contraction and no pure stationary equilibrium.")


def identities():
    i, l, x, y, w, v, alpha, beta = sp.symbols("i l x y w v alpha beta")
    for loss, rate, odds, tail in [(i, beta, y, w), (l, alpha, x, v)]:
        C = (tail-loss*odds)/(1+odds)
        Q = loss*(rate-1)*odds/(1+odds)
        assert sp.cancel((C-Q)*(1+odds)-(tail-loss*rate*odds)) == 0
    a, b, c, z, X, H = sp.symbols("a b c z X H")
    Y = (a-b*X)/(c+H*z*X)
    assert sp.cancel(a*z-b*z*X-c*z*Y-H*z*z*X*Y) == 0
    P, m, A = sp.symbols("P m A")
    z0 = m*P/(1+(1+m)*P)
    assert sp.cancel(z0/(1+A*z0)-m*P/(1+(1+m+A*m)*P)) == 0
    L, T, c3, c4, r, s = sp.symbols("L T c3 c4 r s")
    P0 = (r*s*L*T-1)/(c3+r*L*c4)
    P1 = r*L*P0/(1+c3*P0)
    assert sp.cancel(s*T*P1/(1+c4*P1)-P0) == 0
    g, h, j, k, e, f, V = sp.symbols("g h j k e f V")
    U = (a*(g-i*V)/h-c*V)/b
    assert sp.cancel(sp.diff(j-k*(g-i*V)/h-l*U, V)-k*i/h-l*(a*i/h+c)/b) == 0
    assert sp.cancel((e*U+f*V).subs(V, 0)-a*e*g/(b*h)) == 0
    print("Tier 2: affine slack slope, intercept and two-block fixed point.")
    print("Tier 2: both indifference conditions, first payoff and growth identity.")


def join_identities():
    B, y, I = sp.symbols("B y I")
    x = 2*y
    z = y*(1+4*y)/3
    t = (z+(B-3)*x)/(1-z)
    leaf = B*x/(1+x)
    D = (1+x)*(1+y)
    inactive = (leaf*(1-z)-z+3*x-y+I*x*y)/D
    gap = t-inactive
    assert sp.cancel((1-z)*3*y/(1+y)+3*z-4*y) == 0
    assert sp.cancel((1-z)*t-z-(B-3)*x) == 0
    assert sp.cancel(gap.subs({y: F(1, 4), I: 0})-(61*B-294)/135) == 0
    assert sp.cancel(gap.subs({y: F(5, 8), I: 0})-5*(2890*B-7461)/3159) == 0
    worst = (D*inactive-B*x-y+2*x*y).subs({B: 3, I: 0})
    assert sp.cancel(worst-y*(2*(1-y)*(4*y+7)/(3*(2*y+1))-1)) == 0
    assert gap.subs({y: F(1, 2), B: F(68, 23), I: 0}) == 0
    print("Tier 2: four-stage indifference, endpoint signs and inactive deviation identity.")
    A, H, V = sp.symbols("A H V")
    X = 2*y/(1-H*y)
    Z = ((1+A)*y-V)/(3-V)
    assert sp.cancel(V*(1-Z)+3*Z-(1+A)*y) == 0
    assert sp.cancel(-X+2*y+H*X*y) == 0
    print("Tier 2: asymmetric four-stage odds and both observer balances.")


def triple():
    """Masks are in binary order, player 1 is the low bit."""
    R = [(-1,)*4, (0,-1,3,3), (3,0,-1,-1), (1,1,0,0),
         (-1,2,0,-1), (1,F(5,4),1,0), (1,1,0,0), (2,1,1,-F(3,2)),
         (-1,2,-1,0), (1,F(5,4),0,1), (1,1,0,0), (2,1,-F(3,2),1),
         (0,0,-1,-1), (1,0,-4,-4), (0,0,-4,-4), (-4,)*4]
    assert all(any(R[m][i] < R[m ^ (1 << i)][i] for i in range(4)) for m in range(16))
    V, P = sp.symbols("v:8"), sp.symbols("p:6")
    vals = (1,F(3,4),F(1,2),0,1,F(3,4),0,F(1,2))
    center = dict(zip(V+P, vals+(F(1,2),)*6))
    rows = []
    for phase in range(2):
        q = [*P[3*phase:3*phase+2], P[2] if not phase else 0, P[5] if phase else 0]
        tail = V[4*(1-phase):4*(1-phase)+4]
        for i in range(4):
            for move in (0, 1):
                gap = V[4*phase+i]-action_value(R, tail, q, i, move)
                if q[i] == 0 and move == 1:
                    assert gap.subs(center) == F(11,8)
                else:
                    rows.append(gap)
            assert (V[4*phase+i]-action_value(R, tail, q, i, None)).subs(center) == 0
    f = sp.Matrix(rows)
    assert f.subs(center) == sp.zeros(14, 1)
    J = f.jacobian(V+P).subs(center)
    assert J.det() == -F(84972537, 1048576)
    inv = J.inv()
    assert inv*J == sp.eye(14)
    K = max(sum(abs(x) for x in inv.row(i)) for i in range(14))
    print("Tier 2: triple mixes, 14 equations, 2 strict slacks, inverse norm", K)
    assert K == F(41965604,9441393)
    variables = V+P
    translated = {v: v+center[v] for v in variables}
    rem = f.xreplace(translated)-J*sp.Matrix(variables)
    polys = [sp.Poly(s, *variables) for s in inv*rem]
    weights = [max(sum(abs(c) for mon, c in poly.terms() if sum(mon) == degree)
                   for poly in polys) for degree in range(2, 5)]
    assert all(all(2 <= sum(mon) <= 4 for mon, c in poly.terms() if c)
               for poly in polys)
    print("Tier 2: degree 2-4 coefficient norms:", *weights, "ceilings:", *map(sp.ceiling, weights))
    assert weights == [F(25756,3117), F(14620,3117), F(3872,3117)]
    radius, perturb = F(1,20), F(3,500)
    assert sum(w*radius**j for j,w in enumerate(weights,2))+K*perturb < radius
    assert radius+3*7*radius+perturb < F(11,8)
    G = [(-1,)*4, (0,-1,3,3), (3,0,-1,-1), (2,1,1,1),
         (-1,2,0,-1), (2,2,2,2), (1,1,1,2), (0,2,1,1),
         (-1,2,-1,0), (2,2,2,2), (1,1,2,1), (0,2,1,1),
         (0,0,-2,-2), (1,0,0,0), (0,0,0,0), (0,0,0,0)]
    assert all(any(G[m][i] < G[m ^ (1 << i)][i] for i in range(4)) for m in range(16))
    for inactive in [2,3]:
        q = [F(0) if i == inactive else F(1,2) for i in range(4)]
        for i in range(4):
            assert action_value(G, (1,)*4, q, i, 0) == 1
            assert action_value(G, (1,)*4, q, i, None) == 1
            quit_value = action_value(G, (1,)*4, q, i, 1)
            assert (quit_value < 1 if i == inactive else quit_value == 1)
    print("Tier 2: perturbation bounds and Gemini's two stationary profiles verified.")


def smt():
    root = Path(__file__).resolve().parent / "core4_loss_smt"
    root.mkdir(exist_ok=True)

    def unsat(name, *conditions):
        path = root/(name+".smt2")
        s = z3.SolverFor("QF_NRA")
        s.add(*conditions)
        path.write_text(s.to_smt2(), encoding="ascii")
        replay = z3.SolverFor("QF_NRA")
        replay.set(timeout=12000)
        replay.from_file(str(path))
        assert replay.check() == z3.unsat, name
        print("Tier 3: UNSAT", name)

    t, P, K, C, p = z3.Reals("t P K C p")
    unsat("six_threshold", 6*t*t-22*t+9 == 0, t >= 0, t <= 1,
          z3.Or(40*t >= 19, 2*t <= 0))
    unsat("growth_floor", K > 1, C > 0, p > 0, C*p <= K-1, P >= p,
          K*P < p*(1+C*P))
    u, v, z, h, r4 = z3.Reals("u v z h r4")
    unsat("product_chord", u >= 0, v >= 0, h >= 0, r4 >= 0, z >= 0, z <= 1,
          (1+u*z)*(1+v*z)*(1+h*z)*(1+r4*z) >
          1+((1+u)*(1+v)*(1+h)*(1+r4)-1)*z)
    # u=bX/a, v=cY/a, h=|C|a/(bc).
    unsat("odds_floor", u >= 0, v >= 0, h >= 0, z >= 0,
          u+v+h*z*u*v == 1, (u+v)*(1+h*z) < 1)
    # u = B3/h, v = B4/k. Both singleton tests fail.
    r, s = z3.Reals("r s")
    unsat("endpoints", u > 0, v > 0, v < u*r, u < v*s,
          z3.Or(r <= 0, s <= 0, r*s <= 1))
    unsat("affine_contradiction", u > 0, v > u, C < 0, C+K*u > 0, C+K*v <= 0)
    y, B, I = z3.Reals("y B I")
    unsat("join_inactive", 4*y >= 1, 8*y <= 5,
          2*(1-y)*(4*y+7) <= 3*(2*y+1))
    unsat("join_active", 4*y >= 1, 8*y <= 5, 4*B >= 11, B <= 3,
          3*z == y*(1+4*y), z*3 < 8*(3-B)*y)
    unsat("join_endpoints", 4*B >= 11, B <= 3, 0 <= I, I <= 1,
          z3.Or(61*B >= 294, 5*(2890*B-7461)*117 <= 3159*25*I))
    unsat("join_second_observer", 4*y >= 1, 8*y <= 5, 4*B >= 11,
          3*z == y*(1+4*y), 8*B*y*(1-z) < z*(1+2*y))
    x, A, V = z3.Reals("x A V")
    box = [8*y >= 3, 8*y <= 5]
    unsat("box_z", *box, 20*A >= 59, 20*A <= 61,
          220*V >= 177, 52*V <= 61, (3-V)*z == (1+A)*y-V,
          z3.Or(20*z < 3, 5*z > 4, 3*z > 4*y,
                z3.And(8*y == 3, 3*z > 1), z3.And(8*y == 5, 10*z < 7)))
    unsat("box_x", *box, -1 <= 10*h, 10*h <= 1, x*(1-h*y) == 2*y,
          z3.Or(17*x < 32*y, 15*x > 32*y))
    unsat("box_payoffs", *box, 17*x >= 32*y, 15*x <= 32*y,
          z3.Or(2*(3*x-y-4*y/3) <= (1+x)*(1+y),
                60+105*x-35*y+7*x*y >= 70*(1+x)*(1+y),
                6-25*(4*y/3+2*y-4*x*y) <= 0))
    a, b, d, e = z3.Reals("a b d e")
    unsat("robust_z", *box, 298 <= 100*a, 100*a <= 302, 393 <= 100*b, 100*b <= 407,
          220*V >= 177, 52*V <= 61, (a-V)*z == b*y-V,
          z3.Or(5*z < 2*y, 100*z > 81, 20*z > 38*y-7,
                z3.And(8*y == 3, 1000*z > 335), z3.And(8*y == 5, 1000*z < 694)))
    unsat("robust_x", *box, 98 <= 100*d, 100*d <= 102, 198 <= 100*e, 100*e <= 202,
          -1 <= 10*h, 10*h <= 1, x*(d-h*y) == e*y,
          z3.Or(100*x < 182*y, 100*x > 221*y))
    common = [*box, 100*x >= 182*y, 100*x <= 221*y,
              5*z >= 2*y, 100*z <= 81, 20*z <= 38*y-7]
    D = (1+x)*(1+y)
    unsat("robust_U", *common,
          z3.Or(22-102*z+298*x-102*y <= 55*D,
                175-98*z+302*x-98*y+20*x*y >= 180*D,
                22-102*z-2*x-202*y+400*x*y <= 0))
    unsat("robust_L", *common,
          z3.Or(293*x*(1-z) <= 22*(1+x), 300*x >= 175*(1+x),
                27*z >= 22, 9*x >= 75*z,
                z3.And(8*y == 3, 1000*z <= 335, 102*z+2*x >= 55*(1-z)),
                z3.And(8*y == 5, 1000*z >= 694, 98*z-9*x <= 180*(1-z))))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    for case in ["mixed", "symmetric", "asymmetric", "join"]:
        periodic(case)
    identities()
    join_identities()
    triple()
    smt()
