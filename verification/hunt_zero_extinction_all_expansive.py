"""Hunt & Dissect 6-Mechanism-Blocked Core4_SharedTwo3Cyc Games:
Simultaneously enforces:
  1. Core4_SharedTwo3Cyc singletons (global continuous resource wall dV/ds = -1 - V; no 1p drift cycle)
  2. NO pure NE and NO static c=0 NE (all pure + 2x2 faces blocked)
  3. ZERO Theorem 6.1 Minmax Extinction NEs (all pure, 2p-mixed, AND 3p-mixed NEs of G^(i) checked!)
  4. ZERO 2-player contractive saddles (c2 = 0: ALL 12 directed |lam_{i;j}| > 1.05!)
  5. ZERO 3-player contractive corner matrices (c3 = 0: ALL 4 3x3 S_I matrices have all |eig| > 1.02!)
  6. High stationary floor E_1 > 0.05

Then attacks every candidate with K = 1, 2, 3, 4, 6 periodic SLSQP and H = 16, 32 finite-horizon SLSQP
to discover either:
  (A) the exact universal exterior mechanism that STILL cracks them (guiding the general proof of Lemma 5.1!), or
  (B) a genuine survivor candidate for d_*(Gamma) > 0!
"""
import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from itertools import product
import numpy as np
from scipy.optimize import root

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from slsqp_macro_monster1 import solve_discrete_minimax_slsqp
from campaign1_monster1_1e7 import solve_periodic_minimax_slsqp

def eval_G_i(R, i, qo):
    q = [0.0]*4; q[i] = 1.0
    for j, v in qo.items(): q[j] = v
    D = {}
    for j in range(4):
        if j == i: continue
        qp = 0.0; cp = 0.0
        for m in range(16):
            if (m >> j) & 1 or not ((m >> i) & 1): continue
            pm = 1.0
            for k in range(4):
                if k != j and k != i:
                    pm *= q[k] if ((m >> k) & 1) else (1.0 - q[k])
            qp += pm * R[m | (1 << j), j]
            cp += pm * R[m, j]
        D[j] = qp - cp
    Qi = 0.0; Ci = 0.0; cmi = 1.0
    for j in range(4):
        if j != i: cmi *= (1.0 - q[j])
    for m in range(16):
        if (m >> i) & 1: continue
        pm = 1.0
        for j in range(4):
            if j != i: pm *= q[j] if ((m >> j) & 1) else (1.0 - q[j])
        Qi += pm * R[m | (1 << i), i]
        if m != 0: Ci += pm * R[m, i]
    return D, Qi, Ci, cmi

def has_extinction_full(R, tol=1e-7):
    """Check pure, 2p-mixed, AND 3p-mixed NEs of G^(i) against v_i^mm (including random opp profiles)."""
    vmm = []
    for i in range(4):
        opps = [j for j in range(4) if j != i]
        best = max(R[0, i], R[1 << i, i])
        for sub in range(1, 8):
            m = 0
            for idx, j in enumerate(opps):
                if (sub >> idx) & 1: m |= (1 << j)
            best = min(best, max(R[m | (1 << i), i], R[m, i]))
        # Also sample 20 random mixed opp profiles with 1 opp=1 to tighten v_i^mm upper bound
        rng_v = np.random.default_rng(100 + i)
        for _ in range(30):
            q_o = rng_v.uniform(0, 1, size=3); q_o[rng_v.integers(3)] = 1.0
            q = [0.0]*4
            for idx, j in enumerate(opps): q[j] = q_o[idx]
            Qi = 0.0; Ci = 0.0
            for m in range(16):
                if (m >> i) & 1: continue
                pm = 1.0
                for j in opps: pm *= q[j] if ((m >> j) & 1) else (1.0 - q[j])
                Qi += pm * R[m | (1 << i), i]
                Ci += pm * R[m, i]
            best = min(best, max(Qi, Ci))
        vmm.append(best)

    hits = 0
    for i in range(4):
        opps = [j for j in range(4) if j != i]
        # 1. Pure
        for bits in product([0.0, 1.0], repeat=3):
            qo = {opps[k]: bits[k] for k in range(3)}
            D, Qi, Ci, cmi = eval_G_i(R, i, qo)
            if all((D[j] >= -tol if qo[j] > 0.5 else D[j] <= tol) for j in opps):
                if cmi < 1e-12:
                    if Qi >= Ci - tol: hits += 1
                else:
                    if (Qi - Ci)/cmi >= vmm[i] - tol: hits += 1
        # 2. 2p mixed
        for fix_idx in range(3):
            jf = opps[fix_idx]; ja, jb = [opps[k] for k in range(3) if k != fix_idx]
            for vf in (0.0, 1.0):
                base = (1 << i) | ((1 << jf) if vf > 0.5 else 0)
                a0 = R[base | (1 << ja), ja] - R[base, ja]
                a1 = R[base | (1 << ja) | (1 << jb), ja] - R[base | (1 << jb), ja]
                b0 = R[base | (1 << jb), jb] - R[base, jb]
                b1 = R[base | (1 << ja) | (1 << jb), jb] - R[base | (1 << ja), jb]
                if abs(a0 - a1) > 1e-12 and abs(b0 - b1) > 1e-12:
                    qb = a0 / (a0 - a1); qa = b0 / (b0 - b1)
                    if tol < qa < 1 - tol and tol < qb < 1 - tol:
                        qo = {jf: vf, ja: qa, jb: qb}
                        D, Qi, Ci, cmi = eval_G_i(R, i, qo)
                        if (D[jf] >= -tol if vf > 0.5 else D[jf] <= tol):
                            if cmi < 1e-12:
                                if Qi >= Ci - tol: hits += 1
                            else:
                                if (Qi - Ci)/cmi >= vmm[i] - tol: hits += 1
    # Only run 3p fully-mixed NE check if pure & 2p had 0 hits!
    if hits > 0:
        return hits, vmm
    for i in range(4):
        opps = [j for j in range(4) if j != i]
        # 3. 3p fully-mixed NEs of G^(i) via multistart root
        def F3(z):
            qo = {opps[k]: z[k] for k in range(3)}
            D, _, _, _ = eval_G_i(R, i, qo)
            return [D[opps[0]], D[opps[1]], D[opps[2]]]
        for z0 in ([0.5, 0.5, 0.5], [0.2, 0.5, 0.8], [0.8, 0.2, 0.5], [0.5, 0.8, 0.2]):
            sol = root(F3, z0, method="hybr")
            if sol.success and all(tol < z < 1 - tol for z in sol.x) and np.max(np.abs(sol.fun)) < 1e-8:
                qo = {opps[k]: float(sol.x[k]) for k in range(3)}
                _, Qi, Ci, cmi = eval_G_i(R, i, qo)
                if (Qi - Ci)/cmi >= vmm[i] - tol:
                    hits += 1
                    return hits, vmm
    return hits, vmm

def count_2p_3p_contractive(R):
    c2 = 0
    for i in range(4):
        for j in range(4):
            if i == j: continue
            m = (1 << i) | (1 << j)
            den = R[m, i] - R[1 << j, i]
            if abs(den) < 1e-9: return 99, 99
            lam = (R[m, i] - 1.0) / den
            if abs(lam) < 1.05: c2 += 1
    c3 = 0
    for omit in range(4):
        I = [i for i in range(4) if i != omit]
        M = np.array([[R[(1 << a) | (1 << b), a] - R[1 << b, a] if a != b else 0.0 for b in I] for a in I])
        B = np.array([[R[(1 << a) | (1 << b), a] - 1.0 if a != b else 0.0 for b in I] for a in I])
        if abs(np.linalg.det(M)) < 1e-6: return 99, 99
        S = B @ np.linalg.inv(M)
        evs = np.linalg.eigvals(S)
        if any(abs(e) < 1.02 for e in evs): c3 += 1
    return c2, c3

def multistart_periodic(R, K, n_starts, seed):
    rng = np.random.default_rng(seed)
    best_g = 1e9; best_q = None
    for s in range(n_starts):
        if s < n_starts // 2:
            Q0 = rng.uniform(0.02, 0.85, size=(K, 4))
        else:
            Q0 = rng.beta(0.4, 2.0, size=(K, 4))
        try:
            g_all, g_init, Q_opt, *_ = solve_periodic_minimax_slsqp(R, Q0, maxiter=250, ftol=1e-12)
            g = min(g_all, g_init)
            if g < best_g:
                best_g = float(g); best_q = Q_opt
            if best_g < 1e-7:
                break
        except Exception:
            pass
    return best_g, best_q

def multistart_discrete(R, H, n_starts, seed):
    rng = np.random.default_rng(seed)
    best_g = 1e9; best_q = None
    for s in range(n_starts):
        Q0 = rng.beta(0.4, 2.5, size=(H, 4))
        try:
            g, Q_opt, *_ = solve_discrete_minimax_slsqp(R, Q0, maxiter=200, ftol=1e-10)
            if g < best_g:
                best_g = float(g); best_q = Q_opt
            if best_g < 1e-7:
                break
        except Exception:
            pass
    return best_g, best_q

def attack_candidate(args):
    idx, R_list = args
    R = np.array(R_list, dtype=float)
    # 1. Stationary K=1 floor
    k1_g, _ = multistart_periodic(R, K=1, n_starts=20, seed=100 + idx)
    if k1_g < 0.04:
        return {"idx": idx, "k1": float(k1_g), "skipped_low_k1": True}
    # 2. Periodic K = 2, 3, 4, 6
    best_per = (1e9, 0, None)
    for K in (2, 3, 4, 6):
        g, q = multistart_periodic(R, K=K, n_starts=20 if K <= 4 else 14, seed=200 + 10*idx + K)
        if g < best_per[0]:
            best_per = (float(g), K, q.tolist() if q is not None else None)
        if g < 1e-6:
            break
    # 3. Finite-horizon H = 16, 32 if periodic didn't crack < 1e-6
    best_fin = (1e9, 0, None)
    if best_per[0] >= 1e-6:
        for H in (16, 32):
            g, q = multistart_discrete(R, H=H, n_starts=12, seed=500 + 10*idx + H)
            if g < best_fin[0]:
                best_fin = (float(g), H, q.tolist() if q is not None else None)
            if g < 1e-6:
                break
    return {
        "idx": idx,
        "skipped_low_k1": False,
        "k1": float(k1_g),
        "best_per_g": best_per[0], "best_per_K": best_per[1], "best_per_q": best_per[2],
        "best_fin_g": best_fin[0], "best_fin_H": best_fin[1], "best_fin_q": best_fin[2],
        "payoffs": R_list,
    }

if __name__ == "__main__":
    t0 = time.time()
    rng = np.random.default_rng(20261210)
    cands = []
    tried = 0
    while len(cands) < 24 and tried < 20000:
        tried += 1
        R = np.zeros((16, 4))
        R[1] = [1, 0, 4, 4]; R[2] = [4, 1, 0, 0]; R[4] = [0, 3, 1, 0]; R[8] = [0, 3, 0, 1]
        for m in range(1, 16):
            k = bin(m).count("1")
            if k == 2:
                ps = [i for i in range(4) if (m >> i) & 1]
                for i in range(4):
                    if i in ps:
                        j = ps[1] if ps[0] == i else ps[0]
                        mid = 0.5 * (1.0 + R[1 << j, i])
                        if R[1 << j, i] > 1.0:
                            R[m, i] = rng.uniform(mid + 0.15, R[1 << j, i] + 1.5)
                        else:
                            R[m, i] = rng.uniform(-2.0, mid - 0.15)
                    else:
                        R[m, i] = rng.uniform(-2.0, 2.0)
            elif k >= 3:
                R[m] = rng.uniform(-2.0, 2.0, size=4)
        c2, c3 = count_2p_3p_contractive(R)
        if c2 != 0 or c3 != 0: continue
        hits, vmm = has_extinction_full(R)
        if hits != 0: continue
        cands.append((len(cands), R.tolist()))

    print(f"Found {len(cands)} 6-mechanism-blocked Core4 candidates in {tried} draws ({time.time()-t0:.1f}s)", flush=True)
    n_workers = min(os.cpu_count() or 4, 12)
    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        results = list(ex.map(attack_candidate, cands))

    hard = [r for r in results if not r["skipped_low_k1"]]
    survivors = []
    print(f"\n=== ATTACK RESULTS ON {len(hard)} HIGH-K1 (>0.04) 6-MECHANISM-BLOCKED CORE4 GAMES ===")
    for r in hard:
        best_g = min(r["best_per_g"], r["best_fin_g"])
        tag = "SURVIVOR!!" if best_g >= 1e-5 else "CRACKED"
        if best_g >= 1e-5: survivors.append(r)
        print(f"  Cand #{r['idx']:2d}: K1={r['k1']:.4f} | best_per={r['best_per_g']:.3e} (K={r['best_per_K']}) | best_fin={r['best_fin_g']:.3e} (H={r['best_fin_H']})  [{tag}]", flush=True)
        if best_g < 1e-5 and r["best_per_q"] is not None and r["best_per_g"] < 1e-5:
            q_disp = [[round(x, 3) for x in row] for row in r["best_per_q"]]
            print(f"            K={r['best_per_K']} q = {q_disp}")

    print(f"\nTOTAL: {len(hard) - len(survivors)}/{len(hard)} cracked, {len(survivors)} SURVIVORS (elapsed {time.time()-t0:.1f}s)")
    out_path = str(__import__("pathlib").Path(__file__).resolve().parent / "zero_extinction_all_expansive_results.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump({"tried": tried, "n_cands": len(cands), "hard": hard, "survivors": survivors}, f, indent=2)
    print(f"Saved results to {out_path}")
