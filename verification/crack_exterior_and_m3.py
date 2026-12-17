"""Surgical exterior-space (B \\ Q_+) hybrid viability explorer & exact KKT-LM refiner
for Monster_1, Monster_2, Monster_3, and Monster_4!

1. Extract Monster_3's exact length-9 hybrid cycle from Track A and refine with KKT-LM to ~1e-14.
2. Inspect the exact 4D payoff orbits of Monster_1's K=6 (0.0339) and Monster_2's K=6 (0.0294)
   best strategies from adversarial_monsters.json (check where they live relative to Q_+!).
3. Run a full exterior-box B \\ Q_+ backward Phi_hyb search (seeding across all 15 exterior
   octants + near the K=6 exterior clouds, chain length up to 35, exact 15-support 1-shot NEs!)
   on Monster_1, Monster_2, Monster_3, Monster_4, and polish every good return cycle with KKT-LM!
"""
import json
import math
import pathlib
import random
import sys
import time

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "track_a"))
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "track_b"))

import hybrid_aps_4d as hyb
import fast_solvers as fs


def compliance_orbit_K(payoffs, P):
    """Return exact K compliance payoff vectors V[k] in R^4 for period-K profile P."""
    K = len(P[0])
    c = [1.0] * K
    sp = [[0.0] * 4 for _ in range(K)]
    for k in range(K):
        ps = [P[i][k] for i in range(4)]
        qs = [1.0 - v for v in ps]
        c[k] = qs[0] * qs[1] * qs[2] * qs[3]
        for mask in range(1, 16):
            pr = 1.0
            for i in range(4):
                pr *= ps[i] if (mask & (1 << i)) else qs[i]
            r = payoffs[mask]
            for i in range(4):
                sp[k][i] += pr * r[i]
    c_tot = 1.0
    for ck in c:
        c_tot *= ck
    inv = 1.0 / max(1e-15, 1.0 - c_tot)
    V = []
    for k in range(K):
        vk = []
        for i in range(4):
            num = 0.0
            surv = 1.0
            for step in range(K):
                ph = (k + step) % K
                num += surv * sp[ph][i]
                surv *= c[ph]
            vk.append(num * inv)
        V.append(vk)
    return V


def backward_exterior_hybrid_search(payoffs, extra_seeds=None, n_chains=180, max_steps=35, seed=2026):
    """Run backward Phi_hyb chains seeded deeply across ALL 15 exterior octants of B \\ Q_+
    plus boundary of Q_+ plus any extra_seeds!
    At every step w -> v = A(q) + c(q)*w, picks a nonzero 1-shot NE q in N_+(w) (guaranteed
    NONEMPTY everywhere outside Q_+ by Nash's theorem!).
    Tracks closest return cycles (t1 < t2) with high opponent absorption progress and returns
    the best periodic candidate sequences P (in forward-time order!) for KKT-LM refinement.
    """
    rng = random.Random(seed)
    r_self = [payoffs[1 << i][i] for i in range(4)]
    lo_b = [min(payoffs[m][i] for m in range(16)) for i in range(4)]
    hi_b = [max(payoffs[m][i] for m in range(16)) for i in range(4)]

    # Build diverse seed bank covering ALL 15 exterior octants + Q_+ faces + extra_seeds
    seeds = []
    if extra_seeds:
        for s in extra_seeds:
            seeds.append(list(s))
            for _ in range(3):
                seeds.append([s[i] + rng.uniform(-0.25, 0.25) for i in range(4)])
    # 15 exterior octants (at least one coordinate < r_self[i])
    for oct_mask in range(1, 16):
        for rep in range(6):
            w = []
            for i in range(4):
                if oct_mask & (1 << i):
                    # strictly below r_self[i]
                    w.append(rng.uniform(max(lo_b[i], r_self[i] - 1.8), r_self[i] - 0.03))
                else:
                    # at or above r_self[i]
                    w.append(rng.uniform(r_self[i], min(hi_b[i], r_self[i] + 2.0)))
            seeds.append(w)
    # Random full box B
    while len(seeds) < n_chains:
        seeds.append([rng.uniform(lo_b[i], hi_b[i]) for i in range(4)])

    best_cycles = []  # list of (ratio, length, dist, min_opp_abs, P_forward, v_orbit)
    ne_cache_empty = 0
    total_steps = 0
    ext_steps = 0

    for ci, w0 in enumerate(seeds[:n_chains]):
        w = list(w0)
        traj_w = [w]
        traj_q = []  # traj_q[t] maps traj_w[t] -> traj_w[t+1] (backward in time!)
        # Choose a deterministic-style branch selector per chain (preferring high-support or random or nearest)
        mode = ci % 4
        for step in range(max_steps):
            nes = hyb.find_nonzero_1shot_NE(payoffs, w)
            # Filter out pure 100% absorption jumps that don't depend on w (wait: pure jumps CAN be part of a cycle if followed by mixed,
            # EXCEPT if c(q)==0 then w_{t+1} = r(J) is constant and ignores w_t, which is fine for 1-step check!)
            # Actually if c(q) == 0, every player absorbs immediately, so it can only form a cycle if v == w (pure NE, impossible!)
            # Filter to strictly positive survival c(q) > 1e-6 OR keep all and let opponent absorption check handle it
            valid = []
            for item in nes:
                # inspect tuple format of find_nonzero_1shot_NE
                q = item["q"]
                v = item["v"]
                kind = item.get("kind", "?")
                c_val = (1.0 - q[0]) * (1.0 - q[1]) * (1.0 - q[2]) * (1.0 - q[3])
                if c_val > 1e-6 and 1.0 - c_val > 1e-5:
                    valid.append((q, list(v), kind, c_val))
            if not valid:
                ne_cache_empty += 1
                break
            total_steps += 1
            if not all(w[i] >= r_self[i] - 1e-9 for i in range(4)):
                ext_steps += 1

            # Pick a branch
            if mode == 0:
                chosen = rng.choice(valid)
            elif mode == 1:
                # Prefer highest support (multi-player jumps)
                valid.sort(key=lambda t: (-sum(1 for x in t[0] if x > 1e-6), t[3]))
                chosen = valid[0]
            elif mode == 2:
                # Prefer closest to an earlier point in trajectory!
                if len(traj_w) >= 2:
                    chosen = min(valid, key=lambda t: min(max(abs(t[1][i] - prev[i]) for i in range(4)) for prev in traj_w))
                else:
                    chosen = rng.choice(valid)
            else:
                # Prefer moderate absorption (0.15 < 1 - c < 0.85)
                chosen = min(valid, key=lambda t: abs((1.0 - t[3]) - 0.5))

            q_ch, v_ch, kind_ch, _ = chosen
            traj_q.append((q_ch, kind_ch))
            traj_w.append(v_ch)
            w = v_ch

            # Check returns from v_ch (index t2 = step+1) to all earlier traj_w[t1] (t1 < t2)
            t2 = len(traj_w) - 1
            for t1 in range(max(0, t2 - 14), t2):
                dist = max(abs(traj_w[t2][i] - traj_w[t1][i]) for i in range(4))
                if dist > 0.35:
                    continue
                # Backward steps from t1 to t2 are traj_q[t1..t2-1].
                # Since traj_w[t+1] = U(q_t)(traj_w[t]), forward time order is REVERSED: q_{t2-1}, ..., q_{t1}!
                K = t2 - t1
                seq = [traj_q[idx] for idx in range(t2 - 1, t1 - 1, -1)]
                # Compute min opponent absorption across the cycle
                min_opp_abs = 1.0
                for i in range(4):
                    co = 1.0
                    for qk, _ in seq:
                        for j in range(4):
                            if j != i:
                                co *= (1.0 - qk[j])
                    min_opp_abs = min(min_opp_abs, 1.0 - co)
                if min_opp_abs < 0.05:
                    continue
                ratio = dist / min_opp_abs
                if ratio < 0.25:
                    P_fwd = [[seq[k][0][i] for k in range(K)] for i in range(4)]
                    kinds = [seq[k][1] for k in range(K)]
                    best_cycles.append((ratio, K, dist, min_opp_abs, P_fwd, kinds, [traj_w[idx] for idx in range(t2, t1, -1)]))

    best_cycles.sort(key=lambda t: (t[0], t[1]))
    # Deduplicate by (K, rounded dist)
    unique = []
    seen = set()
    for item in best_cycles:
        key = (item[1], round(item[2], 3), round(item[3], 3))
        if key not in seen:
            seen.add(key)
            unique.append(item)
            if len(unique) >= 12:
                break
    return unique, {"total_steps": total_steps, "ext_steps": ext_steps, "empty_stops": ne_cache_empty}


if __name__ == "__main__":
    t0 = time.time()
    data = json.loads(
        (pathlib.Path(__file__).resolve().parent / "track_b/adversarial_monsters.json").read_text(encoding="utf-8")
    )
    by_name = {m["name"]: m for m in data}

    # --- PART 1: Inspect Monster_1 & Monster_2 K=6 exterior orbits ---
    print("=" * 72, flush=True)
    print("PART 1: 4D Payoff Orbit Geometry of Monster_1..4 Best K=6 Strategies", flush=True)
    print("=" * 72, flush=True)
    extra_seeds_map = {}
    for name in ("Monster_1_Core4_SharedTwo3Cyc", "Monster_2_Core4_SharedTwo3Cyc",
                 "Monster_3_Core1_SV2x2_a4", "Monster_4_Core3_Prim3plus2"):
        m = by_name[name]
        payoffs = [tuple(r) for r in m["payoffs"]]
        r_self = [payoffs[1 << i][i] for i in range(4)]
        extra_seeds_map[name] = []
        # Find best periodic P stored in json
        per = m.get("periodic_K1_to_K6", {})
        for k_str in ("5", "6", "4"):
            if k_str in per and "P" in per[k_str]:
                P = per[k_str]["P"]
                V = compliance_orbit_K(payoffs, P)
                extra_seeds_map[name].extend(V)
                in_q = sum(1 for vk in V if all(vk[i] >= r_self[i] - 1e-6 for i in range(4)))
                min_m = min(vk[i] - r_self[i] for vk in V for i in range(4))
                if k_str == "6":
                    print(f"  {name} (K=6, gap={per[k_str]['gap']:.4f}): "
                          f"{in_q}/{len(V)} phases in Q_+, min_margin={min_m:+.4f}", flush=True)
                    print(f"    sample V[0]={[round(x,3) for x in V[0]]}, V[1]={[round(x,3) for x in V[1]]}", flush=True)

    # --- PART 2: Full Exterior B \ Q_+ Backward Phi_hyb Search + KKT-LM Polish on ALL 4 Monsters ---
    print("\n" + "=" * 72, flush=True)
    print("PART 2: Full Exterior (B \\ Q_+) Backward Phi_hyb Search + Exact KKT-LM Polish", flush=True)
    print("=" * 72, flush=True)

    final_cracks = {}
    for name in ("Monster_3_Core1_SV2x2_a4", "Monster_1_Core4_SharedTwo3Cyc",
                 "Monster_2_Core4_SharedTwo3Cyc", "Monster_4_Core3_Prim3plus2"):
        t1 = time.time()
        payoffs = [tuple(r) for r in by_name[name]["payoffs"]]
        R_packed = fs.pack_payoffs(payoffs)
        cycles, stats = backward_exterior_hybrid_search(
            payoffs, extra_seeds=extra_seeds_map[name], n_chains=80, max_steps=30, seed=2026
        )
        print(f"\n>>> {name} ({time.time()-t1:.1f}s): found {len(cycles)} close returns, stats={stats}", flush=True)
        best_polished = None
        for idx, (ratio, K, dist, min_abs, P_fwd, kinds, vorb) in enumerate(cycles[:8]):
            raw_gap = fs.period_K_gap(payoffs, P_fwd)
            # Polish with KKT-LM!
            pol_gap, P_pol = fs.kkt_lm_single(R_packed, K, P_fwd, max_iter=250)
            in_q = sum(1 for vk in compliance_orbit_K(payoffs, P_pol) if all(vk[i] >= payoffs[1 << i][i] - 1e-6 for i in range(4)))
            print(f"  cand #{idx+1}: K={K:2d}, raw_ratio={ratio:.4f}, raw_gap={raw_gap:.5f}  -->  "
                  f"LM_POLISHED_GAP={pol_gap:.2e}  (in_Q+={in_q}/{K}, kinds={kinds[:5]}{'...' if K>5 else ''})", flush=True)
            if best_polished is None or pol_gap < best_polished["gap"]:
                best_polished = {
                    "K": K, "raw_ratio": ratio, "raw_gap": raw_gap, "gap": pol_gap,
                    "in_Qplus": f"{in_q}/{K}", "kinds": kinds, "P": P_pol,
                    "V_orbit": compliance_orbit_K(payoffs, P_pol),
                }
            if pol_gap < 1e-11:
                print(f"  *** CRACKED {name} TO EXACT 0-EQUILIBRIUM AT K={K} (gap={pol_gap:.2e})!! ***", flush=True)
                break
        final_cracks[name] = best_polished

    out_path = pathlib.Path(__file__).resolve().parent / "exterior_crack_results.json"
    out_path.write_text(json.dumps(final_cracks, indent=2) + "\n", encoding="utf-8")
    print(f"\nTotal time: {time.time()-t0:.1f}s. Saved results to {out_path}", flush=True)
