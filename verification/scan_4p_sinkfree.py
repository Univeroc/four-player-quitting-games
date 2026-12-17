"""Sink-free 4-player Q-matrix structural scanner.

Starts from genuine sink-free 4-cube topologies (Solan-Vieille Fig. 2 and 4-cycle FTV-4)
and systematically explores perturbations that preserve:
  (1) NO pure Nash equilibrium on the 4-cube {0,1}^4;
  (2) NO 1-player stationary deterrence equilibrium;
then tests exact periodic gaps E_1^per, E_2^per, E_3^per, E_4^per!
"""
import json
import pathlib
import random
import time

from scan_4p_hard_games import (
    has_pure_eq,
    has_single_quitter_deterrence_eq,
    optimize_period_K,
)


def sv_base(a=4.0, b_pair=1.0, c_cross_nonq=1.0, c_triple=1.0, c_all=-1.0):
    """Parametric family around Solan-Vieille Fig. 2 (a=4, b_pair=1, c_cross_nonq=1, c_triple=1, c_all=-1)."""
    pay_map = {
        frozenset():             (0.0, 0.0, 0.0, 0.0),
        frozenset({1}):          (1.0, a, 0.0, 0.0),
        frozenset({2}):          (a, 1.0, 0.0, 0.0),
        frozenset({3}):          (0.0, 0.0, 1.0, a),
        frozenset({4}):          (0.0, 0.0, a, 1.0),
        frozenset({1, 2}):       (b_pair, b_pair, 1.0, 1.0),
        frozenset({3, 4}):       (1.0, 1.0, b_pair, b_pair),
        frozenset({1, 3}):       (1.0, c_cross_nonq, 1.0, 0.0),
        frozenset({1, 4}):       (1.0, 0.0, c_cross_nonq, 1.0),
        frozenset({2, 3}):       (0.0, 1.0, 1.0, c_cross_nonq),
        frozenset({2, 4}):       (c_cross_nonq, 1.0, 0.0, 1.0),
        frozenset({1, 2, 3}):    (c_triple, 0.0, 0.0, 0.0),
        frozenset({1, 2, 4}):    (0.0, c_triple, 0.0, 0.0),
        frozenset({1, 3, 4}):    (0.0, 0.0, 0.0, c_triple),
        frozenset({2, 3, 4}):    (0.0, 0.0, c_triple, 0.0),
        frozenset({1, 2, 3, 4}): (c_all, c_all, c_all, c_all),
    }
    payoffs = []
    for mask in range(16):
        s = frozenset(i + 1 for i in range(4) if mask & (1 << i))
        payoffs.append(pay_map[s])
    return payoffs


def ftv4_cyclic(a=3.0, pair_adj_q=1.0, pair_opp_q=1.0, triple_val=0.5):
    """4-player cyclic FTV generalization (1 -> 2 -> 3 -> 4 -> 1) engineered to be sink-free on {0,1}^4.
    Single quitters: {i} gives 1 to i, a to i+1, 0 to i+2, i+3.
    Adjacent pairs {i, i+1}: i+1 backs out to {i} (getting a > pair_adj_q), give (pair_adj_q, 0, 1, 1) so i+2,i+3 happy or jump.
    Opposite pairs {1,3}, {2,4}: make non-quitters want to jump into triple, triples want to back out!
    """
    pay_map = {frozenset(): (0.0, 0.0, 0.0, 0.0)}
    for i in range(4):
        v = [0.0, 0.0, 0.0, 0.0]
        v[i] = 1.0
        v[(i + 1) % 4] = a
        pay_map[frozenset({i + 1})] = tuple(v)
    # Adjacent pairs {i, i+1}: i+1 gets 0 (wants to back out to {i} for a!), i gets pair_adj_q, i+2 gets 1, i+3 gets 0
    for i in range(4):
        v = [0.0, 0.0, 0.0, 0.0]
        v[i] = pair_adj_q
        v[(i + 1) % 4] = 0.0
        v[(i + 2) % 4] = 1.0
        v[(i + 3) % 4] = 0.0
        pay_map[frozenset({i + 1, ((i + 1) % 4) + 1})] = tuple(v)
    # Opposite pairs {1,3} and {2,4}: quitters get pair_opp_q, non-quitters get 0 (jump into triple for triple_val > 0!)
    pay_map[frozenset({1, 3})] = (pair_opp_q, 0.0, pair_opp_q, 0.0)
    pay_map[frozenset({2, 4})] = (0.0, pair_opp_q, 0.0, pair_opp_q)
    # Triples N\{j}: player j+1 (who is in triple) gets 0 and backs out to {j+2, j+3} or {j+3}
    # Actually give all players in triple (triple_val, 0, 0) where the one right after missing gets triple_val
    for missing in range(4):
        S = frozenset(k + 1 for k in range(4) if k != missing)
        v = [0.0, 0.0, 0.0, 0.0]
        # Make player (missing+2)%4 (the opposite of missing) get triple_val so missing's opposite likes jumping from opp pair!
        # Wait: from {1,3}, missing=1 (P2) or missing=3 (P4). If P2 jumps in -> {1,2,3} (missing=3/P4): P2 needs > 0!
        # Player 2 is (missing + 2) % 4 when missing=3 -> (3+2)%4 = 1 (P2)!
        v[(missing + 2) % 4] = triple_val
        pay_map[S] = tuple(v)
    pay_map[frozenset({1, 2, 3, 4})] = (-1.0, -1.0, -1.0, -1.0)
    return [pay_map[frozenset(i + 1 for i in range(4) if mask & (1 << i))] for mask in range(16)]


def random_sinkfree_around_sv(rng, base_payoffs, noise_scale=0.6):
    """Perturb multi-player payoffs around a sink-free base game, keeping single-quitter core intact."""
    p = [list(row) for row in base_payoffs]
    for mask in range(1, 16):
        if bin(mask).count("1") == 1:
            continue
        for i in range(4):
            p[mask][i] += rng.uniform(-noise_scale, noise_scale)
    return [tuple(row) for row in p]


if __name__ == "__main__":
    t0 = time.time()
    rng = random.Random(20261209)
    candidates = []

    # 1. Parametric grid around Solan-Vieille Fig. 2
    print("=== PART 1: Parametric Solan-Vieille family ===")
    for a in (1.5, 2.0, 2.5, 3.0, 4.0):
        for c_cn in (0.0, 0.5, 1.0, 2.0):
            for c_tr in (0.5, 1.0):
                g = sv_base(a=a, b_pair=1.0, c_cross_nonq=c_cn, c_triple=c_tr)
                if has_pure_eq(g)[0] or has_single_quitter_deterrence_eq(g)[0]:
                    continue
                g1, _ = optimize_period_K(g, 1, n_restarts=20, seed=11)
                g2, _ = optimize_period_K(g, 2, n_restarts=25, seed=22)
                g3, _ = optimize_period_K(g, 3, n_restarts=25, seed=33)
                g4, _ = optimize_period_K(g, 4, n_restarts=25, seed=44)
                print(f"SV(a={a}, cn={c_cn}, tr={c_tr}): "
                      f"E1={g1:.4f}, E2={g2:.4f}, E3={g3:.4f}, E4={g4:.4f}")
                if min(g1, g2) > 0.005:
                    candidates.append({
                        "name": f"SV(a={a},cn={c_cn},tr={c_tr})",
                        "g1": g1, "g2": g2, "g3": g3, "g4": g4, "payoffs": g,
                    })

    # 2. Parametric 4-player cyclic FTV-4 family
    print("\n=== PART 2: 4-player cyclic FTV-4 family ===")
    for a in (1.5, 2.0, 2.5, 3.0, 4.0):
        for pq in (0.5, 1.0):
            g = ftv4_cyclic(a=a, pair_adj_q=pq, pair_opp_q=pq, triple_val=0.5)
            p_eq, pm = has_pure_eq(g)
            d_eq, dm = has_single_quitter_deterrence_eq(g)
            if p_eq or d_eq:
                print(f"FTV4(a={a}, pq={pq}): skipped (pure={p_eq}/{pm}, det={d_eq}/{dm})")
                continue
            g1, _ = optimize_period_K(g, 1, n_restarts=20, seed=11)
            g2, _ = optimize_period_K(g, 2, n_restarts=25, seed=22)
            g3, _ = optimize_period_K(g, 3, n_restarts=25, seed=33)
            g4, _ = optimize_period_K(g, 4, n_restarts=25, seed=44)
            print(f"FTV4(a={a}, pq={pq}): "
                  f"E1={g1:.4f}, E2={g2:.4f}, E3={g3:.4f}, E4={g4:.4f}")
            if min(g1, g2, g3) > 0.005:
                candidates.append({
                    "name": f"FTV4(a={a},pq={pq})",
                    "g1": g1, "g2": g2, "g3": g3, "g4": g4, "payoffs": g,
                })

    # 3. Random sink-free perturbations around SV(a=2.0) and FTV4(a=2.0)
    print("\n=== PART 3: Random sink-free perturbations ===")
    for base_name, base_g in [("SV_a2", sv_base(a=2.0)), ("SV_a4", sv_base(a=4.0)), ("FTV4_a2", ftv4_cyclic(a=2.0))]:
        kept = 0
        hard_all4 = 0
        for tr in range(80):
            g = random_sinkfree_around_sv(rng, base_g, noise_scale=0.45)
            if has_pure_eq(g)[0] or has_single_quitter_deterrence_eq(g)[0]:
                continue
            kept += 1
            if kept > 12:
                break
            g1, _ = optimize_period_K(g, 1, n_restarts=15, seed=tr * 10 + 1)
            if g1 < 0.01:
                continue
            g2, _ = optimize_period_K(g, 2, n_restarts=20, seed=tr * 10 + 2)
            if g2 < 0.01:
                continue
            g3, _ = optimize_period_K(g, 3, n_restarts=20, seed=tr * 10 + 3)
            g4, _ = optimize_period_K(g, 4, n_restarts=20, seed=tr * 10 + 4)
            if min(g1, g2, g3, g4) > 0.01:
                hard_all4 += 1
            print(f"  {base_name}_r{tr}: E1={g1:.4f}, E2={g2:.4f}, E3={g3:.4f}, E4={g4:.4f}")
            candidates.append({
                "name": f"{base_name}_r{tr}",
                "g1": g1, "g2": g2, "g3": g3, "g4": g4, "payoffs": g,
            })
        print(f"Summary {base_name}: tested_kept={kept}, all_K1..4>0.01: {hard_all4}")

    out = pathlib.Path(r"verification/")
    out.write_text(json.dumps(candidates, indent=2) + "\n", encoding="utf-8")
    print(f"\nDone in {time.time()-t0:.1f}s. Saved {len(candidates)} notable games to {out}.")
