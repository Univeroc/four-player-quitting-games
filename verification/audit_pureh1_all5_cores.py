"""Complete Audit of Pure Hypothesis 1 Across ALL 5 Remaining Hub-Free 4-Player Cores:
  1. ND_HF1_3111      [[1, 2, 3], [2], [0], [0]]
  2. ND_HF4_3211      [[1, 2, 3], [2, 3], [0], [0]]
  3. ND_HF3_2211      [[1, 2], [2, 3], [0], [0]]
  4. Core3_Prim3plus2 [[1, 3], [2], [0], [0]]
  5. ND_HF5_1221      [[1], [2, 3], [0, 1], [0]]

For each core, we test 12,000 random games satisfying:
  - Singleton matrix R_sing on that core with strict SV ridge (exists p in Delta_4 : R p > 0),
  - STRICT Pure Hypothesis 1 (exists w > 0 with sum_{i in J} w_i (r_i(J) - 1) < 0 for ALL |J| >= 2),
  - EVADES Theorem 8A* on at least one drift-blocked face I (|I| in {3, 4}):
      G_B^+|_I has a cycle, P_I != empty with no vertex, AND R_II p > 0 strictly on ALL of P_I!
  - ZERO Theorem 6.1 Minmax Extinction hits!

For every single game that passes ALL filters, we attack it immediately with:
  (a) K = 1, 2, 3, 4 periodic SLSQP,
  (b) Pure 1-player Period-3 continuous drift lifting (Theorem 8C Case I on |I|=3 face!),
Only the first eight retained games per core are probed.
"""
import sys
import time
from itertools import combinations
import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from hunt_zero_extinction_all_expansive import has_extinction_full, multistart_periodic

CORES = {
    "ND_HF1_3111":      [[1, 2, 3], [2], [0], [0]],
    "ND_HF4_3211":      [[1, 2, 3], [2, 3], [0], [0]],
    "ND_HF3_2211":      [[1, 2], [2, 3], [0], [0]],
    "Core3_Prim3plus2": [[1, 3], [2], [0], [0]],
    "ND_HF5_1221":      [[1], [2, 3], [0, 1], [0]],
}


def has_strict_sv_ridge(R0):
    """R0 is centered 4x4 matrix R_{ij} = r_i({j}) - 1. Need p in Delta_4 with R0 p > 0."""
    m = 4
    A_ub = np.zeros((m, m + 1))
    A_ub[:, :m] = -R0
    A_ub[:, m] = 1.0
    res = linprog([0]*m + [-1], A_ub=A_ub, b_ub=np.zeros(m),
                  A_eq=[[1]*m + [0]], b_eq=[1.0], bounds=[(0, 1)]*m + [(0, None)], method="highs")
    return bool(res.success and res.x[m] > 0.05)


def face_evades_thm8a_star(R0, B, I):
    """Check if face I (|I| >= 3) evades Theorem 8A*:
      1. Drift-blocked: every col of R0_II has a < 0 entry;
      2. No G_M^+ sink: every col of M_II has a > 0 entry;
      3. P_I != empty AND min_{p in P_I} (R0_II p)_k > 0 for all k in 0..|I|-1!
    """
    m = len(I)
    R_II = R0[np.ix_(I, I)]
    B_II = B[np.ix_(I, I)]
    M_II = B_II - R_II
    # 1. Drift-blocked
    for col in range(m):
        if np.min([R_II[row, col] for row in range(m) if row != col]) >= -1e-6:
            return False
    # 2. No vertex in P_I
    for col in range(m):
        if np.max([M_II[row, col] for row in range(m) if row != col]) <= 1e-6:
            return False
    # 3. P_I != empty
    res = linprog([0]*m, A_ub=M_II, b_ub=np.zeros(m),
                  A_eq=[[1]*m], b_eq=[1.0], bounds=[(0, 1)]*m, method="highs")
    if not res.success:
        return False
    # 4. R_II p > 0 for all p in P_I
    for row in range(m):
        r = linprog(R_II[row], A_ub=M_II, b_ub=np.zeros(m),
                    A_eq=[[1]*m], b_eq=[1.0], bounds=[(0, 1)]*m, method="highs")
        if (not r.success) or r.fun <= 1e-4:
            return False
    return True


def check_3p_drift_lift(R0, B):
    """Check if ANY 3-player subset I has Case-I continuous Period-3 drift (M_pos <= 0 on the 3-cycle)
    whose unique fixed point keeps outsider k strictly > 1 throughout all 3 phases!"""
    M = B - R0
    for drop in range(4):
        I = [i for i in range(4) if i != drop]
        # Check both cyclic orientations of I: (i0 -> i1 -> i2 -> i0) where R0[i0,i1]>0, R0[i1,i2]>0, R0[i2,i0]>0
        for cyc in ([I[0], I[1], I[2]], [I[0], I[2], I[1]]):
            i0, i1, i2 = cyc
            a1, a2, a3 = R0[i0, i1], R0[i1, i2], R0[i2, i0]
            c1, c2, c3 = -R0[i0, i2], -R0[i1, i0], -R0[i2, i1]
            if min(a1, a2, a3, c1, c2, c3) <= 1e-6:
                continue
            if a1 * a2 * a3 <= c1 * c2 * c3 + 1e-6:
                continue
            # Check Case I zero-regret drift condition: M[i0, i1] <= 0, M[i1, i2] <= 0, M[i2, i0] <= 0
            if max(M[i0, i1], M[i1, i2], M[i2, i0]) > 1e-8:
                continue
            # Active order i0, i1, i2. The falling coordinates are i1, i2, i0.
            # Their loss coefficients are c2, c3, c1 respectively.
            y1 = (a1*a2*a3-c1*c2*c3)/(a1*a3+c1*(a3+c3))
            y2 = a3*y1/(y1+c2)
            y0 = a1*y2/(y2+c3)
            s0 = c2/(y1+c2)
            s1 = c3/(y2+c3)
            s2 = c1/(y0+c1)
            a_0, a_1, a_2 = 1-s0, 1-s1, 1-s2
            # Floating screen, not an exact certificate.
            # x' = s_t * x + a_t * R0[drop, quitter_t]
            r_q0, r_q1, r_q2 = R0[drop, i0], R0[drop, i1], R0[drop, i2]
            s_cyc = s0 * s1 * s2
            # Fixed point x_start before i0 drift:
            # after i0: s0*x + a_0*r_q0
            # after i1: s1*(s0*x + a_0*r_q0) + a_1*r_q1
            # after i2: s2*(s1*(s0*x + a_0*r_q0) + a_1*r_q1) + a_2*r_q2 == x
            x_A = (s2 * s1 * a_0 * r_q0 + s2 * a_1 * r_q1 + a_2 * r_q2) / (1.0 - s_cyc)
            x_B = s0 * x_A + a_0 * r_q0
            x_C = s1 * x_B + a_1 * r_q1
            # Since drift is convex combination along each segment, min along entire cycle is min(x_A, x_B, x_C)!
            if min(x_A, x_B, x_C) > 1e-6:
                return True, f"3P_DRIFT_LIFT(drop=P{drop+1}, min_excess={min(x_A,x_B,x_C):.4f})"
    return False, ""


def main():
    rng = np.random.default_rng(20261211)
    all_faces = [list(c) for c in combinations(range(4), 3)] + [[0, 1, 2, 3]]

    for core_name, adj in CORES.items():
        t0 = time.time()
        evaded_3 = 0
        evaded_4 = 0
        hard_cands = []
        for _ in range(12000):
            # Sample R0 on core
            R0 = np.zeros((4, 4))
            for i in range(4):
                for j in range(4):
                    if i == j: continue
                    R0[i, j] = rng.uniform(1.0, 4.0) if (j in adj[i]) else -rng.uniform(0.5, 1.5)
            if not has_strict_sv_ridge(R0):
                continue
            # Sample w and B satisfying strict Pure Hyp 1 (biased toward negative R-edges having B > 0!)
            w = np.exp(rng.uniform(-2.0, 2.0, 4))
            B = np.zeros((4, 4))
            for i in range(4):
                for j in range(i + 1, 4):
                    # Bias positive B toward negative R0 entries to maximize chance of evading Thm 8A*!
                    if R0[i, j] < 0 and R0[j, i] > 0 and rng.uniform() < 0.8:
                        B[i, j] = rng.uniform(0.5, 10.0)
                        B[j, i] = -(w[i]/w[j])*B[i, j] - rng.uniform(0.5, 6.0)
                    elif R0[j, i] < 0 and R0[i, j] > 0 and rng.uniform() < 0.8:
                        B[j, i] = rng.uniform(0.5, 10.0)
                        B[i, j] = -(w[j]/w[i])*B[j, i] - rng.uniform(0.5, 6.0)
                    elif rng.uniform() < 0.5:
                        B[i, j] = rng.uniform(0.5, 8.0)
                        B[j, i] = -(w[i]/w[j])*B[i, j] - rng.uniform(0.5, 6.0)
                    else:
                        B[j, i] = rng.uniform(0.5, 8.0)
                        B[i, j] = -(w[j]/w[i])*B[j, i] - rng.uniform(0.5, 6.0)
            ev3 = any(face_evades_thm8a_star(R0, B, f) for f in all_faces[:4])
            ev4 = face_evades_thm8a_star(R0, B, [0, 1, 2, 3])
            if not (ev3 or ev4):
                continue
            # Build full 4p game with triples = -10, nonq = 0
            R = np.zeros((16, 4))
            for i in range(4):
                R[1 << i, i] = 1.0
                for j in range(4):
                    if j != i:
                        R[1 << j, i] = 1.0 + R0[i, j]
                        R[(1 << i) | (1 << j), i] = 1.0 + B[i, j]
            for m in range(1, 16):
                if bin(m).count("1") >= 3:
                    for i in range(4):
                        if (m >> i) & 1:
                            R[m, i] = -10.0
            if has_extinction_full(R)[0] != 0:
                continue
            if ev3: evaded_3 += 1
            if ev4: evaded_4 += 1
            if len(hard_cands) < 8:
                hard_cands.append((R0.copy(), B.copy(), R.copy(), ev3, ev4))

        print(f"\n=== {core_name} ({time.time()-t0:.1f}s, 12000 biased Pure-H1 draws) ===", flush=True)
        print(f"  Evaded Thm 8A* + 0 extinction: |I|=3 hits = {evaded_3}, |I|=4 hits = {evaded_4}, tested = {len(hard_cands)}", flush=True)
        for idx, (R0, B, R, ev3, ev4) in enumerate(hard_cands):
            ok_lift, lift_msg = check_3p_drift_lift(R0, B)
            if ok_lift:
                print(f"    #{idx} (ev3={ev3}, ev4={ev4}): floating lift candidate via {lift_msg}!", flush=True)
                continue
            best = (1e9, 0)
            for K in (1, 2, 3, 4):
                g, _ = multistart_periodic(R, K=K, n_starts=14, seed=300 + 10*idx + K)
                if g < best[0]: best = (g, K)
                if g < 1e-6: break
            print(f"    #{idx} (ev3={ev3}, ev4={ev4}): periodic best = {best[0]:.3e} (K={best[1]})", flush=True)


if __name__ == "__main__":
    main()
