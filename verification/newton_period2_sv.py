"""Exact 4x4 Newton solver for the Period-2 Alternating Mechanism ({1,3}/{2,4} and {1,4}/{2,3})
on Solan-Vieille Fig. 2 and its perturbations (including SV4_pert_0 and SV4_pert_7)!

Directly solves the 4 exact indifference equations F(x1, x2, x3, x4) = 0 on (0, 1)^4
and checks BOTH on-phase indifference AND off-phase incentive compatibility!
"""
import math
import random

from scan_4p_hard_games import has_pure_eq, has_single_quitter_deterrence_eq, period_K_gap_fast
from scan_4p_sinkfree import sv_base


def alternating_residuals(payoffs, x, pairing="13_24"):
    """Compute the 4 indifference residuals F(x) = 0 for period-2 alternating pairing.
    pairing == '13_24': phase 0 = {0, 2}, phase 1 = {1, 3}
    pairing == '14_23': phase 0 = {0, 3}, phase 1 = {1, 2}
    """
    if pairing == "13_24":
        p0_a, p0_b = 0, 2
        p1_a, p1_b = 1, 3
    else:
        p0_a, p0_b = 0, 3
        p1_a, p1_b = 1, 2

    xa0, xb0, xa1, xb1 = x[p0_a], x[p0_b], x[p1_a], x[p1_b]

    def r(mask, i):
        return payoffs[mask][i]

    ma0, mb0 = 1 << p0_a, 1 << p0_b
    ma1, mb1 = 1 << p1_a, 1 << p1_b

    # Phase 0 immediate quit payoffs for active players p0_a, p0_b
    u_a0 = xb0 * r(ma0, p0_a) + (1.0 - xb0) * r(ma0 | mb0, p0_a)
    u_b0 = xa0 * r(mb0, p0_b) + (1.0 - xa0) * r(ma0 | mb0, p0_b)

    # Phase 1 immediate quit payoffs for active players p1_a, p1_b
    u_a1 = xb1 * r(ma1, p1_a) + (1.0 - xb1) * r(ma1 | mb1, p1_a)
    u_b1 = xa1 * r(mb1, p1_b) + (1.0 - xa1) * r(ma1 | mb1, p1_b)

    # S_i^(1) for phase-0 players (absorption payoff in phase 1)
    def S1(i):
        return (
            (1.0 - xa1) * xb1 * r(ma1, i)
            + xa1 * (1.0 - xb1) * r(mb1, i)
            + (1.0 - xa1) * (1.0 - xb1) * r(ma1 | mb1, i)
        )

    # S_i^(0) for phase-1 players (absorption payoff in phase 0)
    def S0(i):
        return (
            (1.0 - xa0) * xb0 * r(ma0, i)
            + xa0 * (1.0 - xb0) * r(mb0, i)
            + (1.0 - xa0) * (1.0 - xb0) * r(ma0 | mb0, i)
        )

    res = [0.0] * 4
    res[p0_a] = (1.0 - xb0 * xa1 * xb1) * u_a0 - (1.0 - xb0) * r(mb0, p0_a) - xb0 * S1(p0_a)
    res[p0_b] = (1.0 - xa0 * xa1 * xb1) * u_b0 - (1.0 - xa0) * r(ma0, p0_b) - xa0 * S1(p0_b)
    res[p1_a] = (1.0 - xb1 * xa0 * xb0) * u_a1 - (1.0 - xb1) * r(mb1, p1_a) - xb1 * S0(p1_a)
    res[p1_b] = (1.0 - xa1 * xa0 * xb0) * u_b1 - (1.0 - xa1) * r(ma1, p1_b) - xa1 * S0(p1_b)
    return res


def solve_linear_4x4(A, b):
    M = [A[i][:] + [b[i]] for i in range(4)]
    for col in range(4):
        piv = max(range(col, 4), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-14:
            return None
        M[col], M[piv] = M[piv], M[col]
        d = M[col][col]
        for j in range(col, 5):
            M[col][j] /= d
        for r in range(4):
            if r != col:
                f = M[r][col]
                for j in range(col, 5):
                    M[r][j] -= f * M[col][j]
    return [M[i][4] for i in range(4)]


def newton_solve_p2(payoffs, pairing="13_24", n_starts=25, seed=0):
    rng = random.Random(seed)
    solutions = []
    for s in range(n_starts):
        if s == 0:
            x = [0.74, 0.74, 0.74, 0.74]
        else:
            x = [rng.uniform(0.15, 0.95) for _ in range(4)]
        for _ in range(40):
            f = alternating_residuals(payoffs, x, pairing)
            norm = max(abs(v) for v in f)
            if norm < 1e-13:
                break
            J = [[0.0] * 4 for _ in range(4)]
            eps = 1e-7
            for col in range(4):
                xp = x[:]
                xp[col] += eps
                fp = alternating_residuals(payoffs, xp, pairing)
                for row in range(4):
                    J[row][col] = (fp[row] - f[row]) / eps
            dx = solve_linear_4x4(J, [-v for v in f])
            if dx is None:
                break
            # Damped step
            alpha = 1.0
            while alpha > 1e-4:
                xn = [x[i] + alpha * dx[i] for i in range(4)]
                if all(1e-6 < v < 1.0 - 1e-6 for v in xn):
                    fn = alternating_residuals(payoffs, xn, pairing)
                    if max(abs(v) for v in fn) < norm or alpha < 0.05:
                        x = xn
                        break
                alpha *= 0.5
            else:
                break
        f = alternating_residuals(payoffs, x, pairing)
        if max(abs(v) for v in f) < 1e-10 and all(1e-5 < v < 1.0 - 1e-5 for v in x):
            # Build P and check full period-2 equilibrium gap (including off-phase deviations!)
            if pairing == "13_24":
                P = [[1.0 - x[0], 0.0], [0.0, 1.0 - x[1]], [1.0 - x[2], 0.0], [0.0, 1.0 - x[3]]]
            else:
                P = [[1.0 - x[0], 0.0], [0.0, 1.0 - x[1]], [0.0, 1.0 - x[2]], [1.0 - x[3], 0.0]]
            gap = period_K_gap_fast(payoffs, P, all_phases=True)
            solutions.append((gap, x, P))
    if not solutions:
        return None
    solutions.sort(key=lambda t: t[0])
    return solutions[0]


if __name__ == "__main__":
    # First check original Solan-Vieille Fig. 2
    sv4 = sv_base(a=4.0, b_pair=1.0, c_cross_nonq=1.0, c_triple=1.0)
    sol = newton_solve_p2(sv4, "13_24")
    print(f"SV Fig.2 exact Newton: gap={sol[0]:.2e}, x={[round(v,6) for v in sol[1]]}")

    # Now test 100 random sink-free, deterrence-free perturbations around SV Fig. 2!
    rng = random.Random(777)
    kept = 0
    solved_p2_exact = 0
    root_exists_offphase_fail = 0
    no_root_in_cube = 0
    hard_examples = []

    for tr in range(500):
        p = [list(row) for row in sv4]
        for mask in range(1, 16):
            if bin(mask).count("1") == 1:
                continue
            for i in range(4):
                p[mask][i] += rng.uniform(-0.8, 0.8)
        g = [tuple(row) for row in p]
        if has_pure_eq(g)[0] or has_single_quitter_deterrence_eq(g)[0]:
            continue
        kept += 1
        s13 = newton_solve_p2(g, "13_24", n_starts=20, seed=tr)
        s14 = newton_solve_p2(g, "14_23", n_starts=20, seed=tr + 1000)
        best = None
        for cand in (s13, s14):
            if cand is not None and (best is None or cand[0] < best[0]):
                best = cand
        if best is not None and best[0] < 1e-9:
            solved_p2_exact += 1
            if tr in (0, 7):
                print(f"  SV4_pert_{tr}: SOLVED EXACTLY by Period-2 Newton! gap={best[0]:.2e}, x={[round(v,4) for v in best[1]]}")
        elif best is not None:
            root_exists_offphase_fail += 1
            hard_examples.append((tr, "offphase_fail", best[0], g))
        else:
            no_root_in_cube += 1
            hard_examples.append((tr, "no_root", None, g))

    print(f"\n=== SUMMARY over {kept} sink-free, deterrence-free SV4 perturbations ===")
    print(f"  EXACT Period-2 0-equilibrium (gap < 1e-9): {solved_p2_exact} / {kept} ({100*solved_p2_exact/max(1,kept):.1f}%)")
    print(f"  Interior root exists, off-phase IC failed: {root_exists_offphase_fail} / {kept}")
    print(f"  No interior Period-2 alternating root:     {no_root_in_cube} / {kept}")
    if hard_examples:
        print(f"  First 5 non-P2 cases: {[(e[0], e[1], round(e[2], 4) if e[2] else None) for e in hard_examples[:5]]}")
