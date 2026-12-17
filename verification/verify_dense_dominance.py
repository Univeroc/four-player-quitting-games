"""Independent verification of the Dense Compression Dominance Theorem and theory.md audit.

Tests:
1. For ANY finite-support independent date profile nu, dense compression (mapping the union
   of finite supports {t_1 < ... < t_q} to {1, ..., q}, deleting ALL leading & interior gaps)
   satisfies:
     U_i(nu_dense) == U_i(nu)   and   B_i(nu_dense) <= B_i(nu)   and   G(nu_dense) <= G(nu).
   Hence d_m^{dense} (on {1..nm, inf}) == d_m^{gap} (on {1..2nm, inf}) identically!
2. Exhaustive verification of m=1 on Solan-Vieille Fig. 2:
   5^4 = 625 dense profiles vs 9^4 = 6561 gap-preserving profiles -> BOTH yield exact min = 1.
3. Exact finite-horizon evaluation of Lemma 5 sharpening:
   G^T(nu) <= G(nu) + (2 * Delta * (H - 1)) / T  where Delta = max_{i, J} |r_i(J) - r_i(empty)|.
4. Dense compression of the recovered historical 64-ticket Solan-Vieille strategy.
"""
import itertools
import json
import pathlib
import random
from fractions import Fraction as F

import four_player_64_signs as fp


def dense_compress(tickets):
    old = fp.support(tickets)
    mapping = {None: None}
    for idx, d in enumerate(old, start=1):
        mapping[d] = idx
    comp = tuple(tuple(mapping[d] for d in row) for row in tickets)
    return comp, mapping


def finite_horizon_eval(tickets, payoffs, T):
    """Exact T-stage expected average compliance payoff and best pure-date deviation gain."""
    n = len(tickets)
    payoffs = fp.normalize_payoffs(payoffs, n)
    # Count exact first-exit (date, mask) pairs
    def eval_profile(tks):
        supp = fp.support(tks)
        freq = [{} for _ in range(n)]
        totals = [len(r) for r in tks]
        den = 1
        for j in range(n):
            den *= totals[j]
            for d in tks[j]:
                freq[j][d] = freq[j].get(d, 0) + 1
        out = [F(0)] * n
        absorbed_count = 0
        for t in supp:
            if t > T:
                continue
            eq = [freq[j].get(t, 0) for j in range(n)]
            gt = [sum(c for d, c in freq[j].items() if d is None or d > t) for j in range(n)]
            for mask in range(1, 1 << n):
                w = 1
                for j in range(n):
                    w *= eq[j] if (mask & (1 << j)) else gt[j]
                    if w == 0:
                        break
                if w:
                    absorbed_count += w
                    # stages 1..t-1 get payoffs[0], stages t..T get payoffs[mask]
                    for i in range(n):
                        avg = ((t - 1) * payoffs[0][i] + (T - t + 1) * payoffs[mask][i]) / F(T)
                        out[i] += F(w, den) * avg
        rem = den - absorbed_count
        if rem:
            for i in range(n):
                out[i] += F(rem, den) * payoffs[0][i]
        return tuple(out)

    uT = eval_profile(tickets)
    gains = []
    for i in range(n):
        best = None
        for d in list(range(1, T + 1)) + [None]:
            mod = list(tickets)
            mod[i] = (d,)
            val = eval_profile(tuple(mod))[i]
            if best is None or val > best:
                best = val
        gains.append(best - uT[i])
    return max(gains), tuple(gains)


def test_dense_dominance():
    rng = random.Random(2026120901)
    strict_improvements = 0
    for trial in range(1500):
        n = rng.randint(1, 4)
        m = rng.randint(1, 5)
        universe = (1, 2, 4, 7, 11, 15, None)
        tickets = tuple(tuple(rng.choice(universe) for _ in range(m)) for _ in range(n))
        payoffs = tuple(
            tuple(F(rng.randint(-4, 4), rng.randint(1, 2)) for _ in range(n))
            for _ in range(1 << n)
        )
        res_orig = fp.evaluate(tickets, payoffs)
        dense_tks, _ = dense_compress(tickets)
        res_dense = fp.evaluate(dense_tks, payoffs)
        assert res_dense["payoff"] == res_orig["payoff"], "Compliance payoff changed!"
        for i in range(n):
            assert res_dense["best"][i] <= res_orig["best"][i], f"BR increased on trial {trial}!"
        assert res_dense["gap"] <= res_orig["gap"], f"Gap increased on trial {trial}!"
        if res_dense["gap"] < res_orig["gap"]:
            strict_improvements += 1
    print(f"PASS [1]: Dense dominance verified on 1500/1500 random games "
          f"(strictly improved gap on {strict_improvements} cases, 0 violations).")


def test_m1_625_vs_6561():
    hist = json.loads(
        (pathlib.Path(__file__).resolve().parent / "historical_input.json").read_text()
    )
    payoffs = fp.normalize_payoffs(hist["payoffs"], 4)

    def min_det_gap(date_choices):
        best = F(100)
        count_min = 0
        for prof in itertools.product(date_choices, repeat=4):
            # Fast exact det evaluation
            fin = [d for d in prof if d is not None]
            if not fin:
                mask = 0
            else:
                m0 = min(fin)
                mask = sum(1 << i for i, d in enumerate(prof) if d == m0)
            u = payoffs[mask]
            g_max = F(0)
            for i in range(4):
                opp_fin = [prof[j] for j in range(4) if j != i and prof[j] is not None]
                if not opp_fin:
                    br = max(payoffs[1 << i][i], payoffs[0][i])
                else:
                    om = min(opp_fin)
                    omask = sum(1 << j for j in range(4) if j != i and prof[j] == om)
                    cands = [payoffs[omask | (1 << i)][i], payoffs[omask][i]]
                    if om > 1:
                        cands.append(payoffs[1 << i][i])
                    br = max(cands)
                if br - u[i] > g_max:
                    g_max = br - u[i]
            if g_max < best:
                best = g_max
                count_min = 1
            elif g_max == best:
                count_min += 1
        return best, count_min

    b625, c625 = min_det_gap((1, 2, 3, 4, None))
    b6561, c6561 = min_det_gap((1, 2, 3, 4, 5, 6, 7, 8, None))
    assert b625 == F(1) and b6561 == F(1), (b625, b6561)
    print(f"PASS [2]: Solan-Vieille Fig. 2 m=1 exhaustive search: "
          f"625 dense profiles -> min={b625} ({c625} minimizers); "
          f"6561 gap profiles -> min={b6561} ({c6561} minimizers). IDENTICAL!")


def test_historical_dense_and_lemma5():
    hist = json.loads(
        (pathlib.Path(__file__).resolve().parent / "historical_input.json").read_text()
    )
    payoffs = fp.normalize_payoffs(hist["payoffs"], 4)
    tickets = fp.validate_tickets(hist["tickets"], 4, 64)
    res_orig = fp.evaluate(tickets, payoffs)
    dense_tks, mapping = dense_compress(tickets)
    res_dense = fp.evaluate(dense_tks, payoffs)
    assert res_orig["gap"] == F(124640, 16777216)
    assert res_dense["gap"] <= res_orig["gap"]
    max_d_dense = max(fp.support(dense_tks))
    assert max_d_dense == 30
    print(f"PASS [3]: Historical 64-ticket dense compression: max date 34 -> {max_d_dense}, "
          f"orig gap={res_orig['gap']} ({res_orig['gap']*16777216}/16777216), "
          f"dense gap={res_dense['gap']} ({res_dense['gap']*16777216}/16777216).")

    # Test sharper Lemma 5 bound: G^T(nu) <= G(nu) + 2*Delta*(H-1)/T on 50 random small games
    rng = random.Random(2026120902)
    for _ in range(50):
        n = rng.randint(2, 3)
        m = rng.randint(1, 3)
        tks = tuple(tuple(rng.choice((1, 2, 4, 5, None)) for _ in range(m)) for _ in range(n))
        pays = tuple(tuple(F(rng.randint(-3, 3)) for _ in range(n)) for _ in range(1 << n))
        supp = fp.support(tks)
        H = max(supp) if supp else 1
        Delta = max(abs(pays[mask][i] - pays[0][i]) for mask in range(1 << n) for i in range(n))
        G_inf = fp.evaluate(tks, pays)["gap"]
        for T in (H, H + 1, H + 5, 2 * H + 3):
            G_T, _ = finite_horizon_eval(tks, pays, T)
            bound = G_inf + F(2 * Delta * (H - 1), T)
            assert G_T <= bound, f"Sharper Lemma 5 violated: {G_T} > {bound}"
    print("PASS [4]: Sharper Lemma 5 bound G^T(nu) <= G(nu) + 2*Delta*(H-1)/T verified on 200 exact finite-horizon DP checks.")


if __name__ == "__main__":
    test_dense_dominance()
    test_m1_625_vs_6561()
    test_historical_dense_and_lemma5()
