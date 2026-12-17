"""Fast unrolled evaluators, cached-phase Jacobian KKT-LM solver, coordinate polish,
and dense finite-date (non-periodic) evaluators for 4-player single-state quitting games.

Strictly resides inside verification/
"""
import math
import random


# ---------------- Feasibility Checks (strict margin) ----------------

def has_pure_eq(payoffs, margin=1e-9):
    """True if any subset J in {0..15} is a pure Nash equilibrium (within margin)."""
    # J = empty
    r0 = payoffs[0]
    if all(payoffs[1 << i][i] <= r0[i] + margin for i in range(4)):
        return True, 0
    for mask in range(1, 16):
        rm = payoffs[mask]
        ok = True
        for i in range(4):
            if payoffs[mask ^ (1 << i)][i] > rm[i] + margin:
                ok = False
                break
        if ok:
            return True, mask
    return False, -1


def has_single_quitter_deterrence_eq(payoffs, margin=1e-9):
    """True if some single player k quitting at p_k in (0, 1] is a stationary 0-equilibrium."""
    r0 = payoffs[0]
    for k in range(4):
        rk = payoffs[1 << k]
        if rk[k] < r0[k] - margin:
            continue
        lo, hi = 0.0, 1.0
        feasible = True
        bk = 1 << k
        for i in range(4):
            if i == k:
                continue
            a = payoffs[1 << i][i]
            b = payoffs[(1 << i) | bk][i]
            t = rk[i] + margin
            diff = b - a
            rhs = t - a
            if abs(diff) < 1e-12:
                if rhs < 0.0:
                    feasible = False
                    break
            elif diff > 0.0:
                hi = min(hi, rhs / diff)
            else:
                lo = max(lo, rhs / diff)
        if feasible and lo <= hi + 1e-12 and hi > 1e-9:
            return True, (k, hi)
    return False, None


def is_valid_hard_game(payoffs, margin=1e-6):
    """Strictly no pure Nash eq (with margin) AND strictly no 1-player deterrence eq (with margin)."""
    if has_pure_eq(payoffs, margin=margin)[0]:
        return False
    if has_single_quitter_deterrence_eq(payoffs, margin=margin)[0]:
        return False
    return True


# ---------------- Fast Unrolled Phase Evaluation ----------------

def pack_payoffs(payoffs):
    """Pack payoffs[0..15][0..3] into 4 flat tuples R0, R1, R2, R3 of length 16."""
    R0 = tuple(payoffs[m][0] for m in range(16))
    R1 = tuple(payoffs[m][1] for m in range(16))
    R2 = tuple(payoffs[m][2] for m in range(16))
    R3 = tuple(payoffs[m][3] for m in range(16))
    return (R0, R1, R2, R3)


def eval_single_phase(R, p0, p1, p2, p3):
    """Evaluate one phase k for 4 players.
    Returns (ck, sp0, sp1, sp2, sp3, co0, co1, co2, co3, rc0, rc1, rc2, rc3, rq0, rq1, rq2, rq3).
    """
    R0, R1, R2, R3 = R
    q0 = 1.0 - p0
    q1 = 1.0 - p1
    q2 = 1.0 - p2
    q3 = 1.0 - p3

    a00 = q0 * q1
    a10 = p0 * q1
    a01 = q0 * p1
    a11 = p0 * p1

    b00 = q2 * q3
    b10 = p2 * q3
    b01 = q2 * p3
    b11 = p2 * p3

    ck = a00 * b00

    # 15 nonempty mask weights
    w1 = a10 * b00
    w2 = a01 * b00
    w3 = a11 * b00
    w4 = a00 * b10
    w5 = a10 * b10
    w6 = a01 * b10
    w7 = a11 * b10
    w8 = a00 * b01
    w9 = a10 * b01
    w10 = a01 * b01
    w11 = a11 * b01
    w12 = a00 * b11
    w13 = a10 * b11
    w14 = a01 * b11
    w15 = a11 * b11

    sp0 = (w1*R0[1] + w2*R0[2] + w3*R0[3] + w4*R0[4] + w5*R0[5] + w6*R0[6] + w7*R0[7] +
           w8*R0[8] + w9*R0[9] + w10*R0[10] + w11*R0[11] + w12*R0[12] + w13*R0[13] + w14*R0[14] + w15*R0[15])
    sp1 = (w1*R1[1] + w2*R1[2] + w3*R1[3] + w4*R1[4] + w5*R1[5] + w6*R1[6] + w7*R1[7] +
           w8*R1[8] + w9*R1[9] + w10*R1[10] + w11*R1[11] + w12*R1[12] + w13*R1[13] + w14*R1[14] + w15*R1[15])
    sp2 = (w1*R2[1] + w2*R2[2] + w3*R2[3] + w4*R2[4] + w5*R2[5] + w6*R2[6] + w7*R2[7] +
           w8*R2[8] + w9*R2[9] + w10*R2[10] + w11*R2[11] + w12*R2[12] + w13*R2[13] + w14*R2[14] + w15*R2[15])
    sp3 = (w1*R3[1] + w2*R3[2] + w3*R3[3] + w4*R3[4] + w5*R3[5] + w6*R3[6] + w7*R3[7] +
           w8*R3[8] + w9*R3[9] + w10*R3[10] + w11*R3[11] + w12*R3[12] + w13*R3[13] + w14*R3[14] + w15*R3[15])

    # Player 0 opponents: {1, 2, 3} -> masks 0,2,4,6,8,10,12,14 (even)
    o0_0 = q1 * b00; o0_2 = p1 * b00
    o0_4 = q1 * b10; o0_6 = p1 * b10
    o0_8 = q1 * b01; o0_10 = p1 * b01
    o0_12 = q1 * b11; o0_14 = p1 * b11
    co0 = o0_0
    rc0 = o0_2*R0[2] + o0_4*R0[4] + o0_6*R0[6] + o0_8*R0[8] + o0_10*R0[10] + o0_12*R0[12] + o0_14*R0[14]
    rq0 = o0_0*R0[1] + o0_2*R0[3] + o0_4*R0[5] + o0_6*R0[7] + o0_8*R0[9] + o0_10*R0[11] + o0_12*R0[13] + o0_14*R0[15]

    # Player 1 opponents: {0, 2, 3} -> masks 0,1,4,5,8,9,12,13
    o1_0 = q0 * b00; o1_1 = p0 * b00
    o1_4 = q0 * b10; o1_5 = p0 * b10
    o1_8 = q0 * b01; o1_9 = p0 * b01
    o1_12 = q0 * b11; o1_13 = p0 * b11
    co1 = o1_0
    rc1 = o1_1*R1[1] + o1_4*R1[4] + o1_5*R1[5] + o1_8*R1[8] + o1_9*R1[9] + o1_12*R1[12] + o1_13*R1[13]
    rq1 = o1_0*R1[2] + o1_1*R1[3] + o1_4*R1[6] + o1_5*R1[7] + o1_8*R1[10] + o1_9*R1[11] + o1_12*R1[14] + o1_13*R1[15]

    # Player 2 opponents: {0, 1, 3} -> masks 0,1,2,3,8,9,10,11
    o2_0 = a00 * q3; o2_1 = a10 * q3; o2_2 = a01 * q3; o2_3 = a11 * q3
    o2_8 = a00 * p3; o2_9 = a10 * p3; o2_10 = a01 * p3; o2_11 = a11 * p3
    co2 = o2_0
    rc2 = o2_1*R2[1] + o2_2*R2[2] + o2_3*R2[3] + o2_8*R2[8] + o2_9*R2[9] + o2_10*R2[10] + o2_11*R2[11]
    rq2 = o2_0*R2[4] + o2_1*R2[5] + o2_2*R2[6] + o2_3*R2[7] + o2_8*R2[12] + o2_9*R2[13] + o2_10*R2[14] + o2_11*R2[15]

    # Player 3 opponents: {0, 1, 2} -> masks 0,1,2,3,4,5,6,7
    o3_0 = a00 * q2; o3_1 = a10 * q2; o3_2 = a01 * q2; o3_3 = a11 * q2
    o3_4 = a00 * p2; o3_5 = a10 * p2; o3_6 = a01 * p2; o3_7 = a11 * p2
    co3 = o3_0
    rc3 = o3_1*R3[1] + o3_2*R3[2] + o3_3*R3[3] + o3_4*R3[4] + o3_5*R3[5] + o3_6*R3[6] + o3_7*R3[7]
    rq3 = o3_0*R3[8] + o3_1*R3[9] + o3_2*R3[10] + o3_3*R3[11] + o3_4*R3[12] + o3_5*R3[13] + o3_6*R3[14] + o3_7*R3[15]

    return (ck, sp0, sp1, sp2, sp3, co0, co1, co2, co3, rc0, rc1, rc2, rc3, rq0, rq1, rq2, rq3)


def period_K_gap_packed(R, P, all_phases=True):
    """Exact max unilateral deviation gain for period-K profile P (4 x K) using packed payoffs R."""
    K = len(P[0])
    ph_data = [eval_single_phase(R, P[0][k], P[1][k], P[2][k], P[3][k]) for k in range(K)]

    c_tot = 1.0
    for d in ph_data:
        c_tot *= d[0]

    V = [[0.0, 0.0, 0.0, 0.0] for _ in range(K)]
    if 1.0 - c_tot < 1e-14:
        r00, r01, r02, r03 = R[0][0], R[1][0], R[2][0], R[3][0]
        for k in range(K):
            V[k] = [r00, r01, r02, r03]
    else:
        inv = 1.0 / (1.0 - c_tot)
        # Compute V[0] first, then roll backwards V[k] = sp[k] + c[k] * V[k+1] in O(K)!
        n0 = n1 = n2 = n3 = 0.0
        surv = 1.0
        for k in range(K):
            d = ph_data[k]
            n0 += surv * d[1]
            n1 += surv * d[2]
            n2 += surv * d[3]
            n3 += surv * d[4]
            surv *= d[0]
        V[0][0] = n0 * inv
        V[0][1] = n1 * inv
        V[0][2] = n2 * inv
        V[0][3] = n3 * inv
        for k in range(K - 1, 0, -1):
            d = ph_data[k]
            ck = d[0]
            vn = V[(k + 1) % K]
            V[k][0] = d[1] + ck * vn[0]
            V[k][1] = d[2] + ck * vn[1]
            V[k][2] = d[3] + ck * vn[2]
            V[k][3] = d[4] + ck * vn[3]

    max_gap = 0.0
    phases_to_check = range(K) if all_phases else (0,)
    for i in range(4):
        co_idx = 5 + i
        rc_idx = 9 + i
        rq_idx = 13 + i
        co_tot = 1.0
        for d in ph_data:
            co_tot *= d[co_idx]
        if 1.0 - co_tot < 1e-14:
            r0i = R[i][0]
            val_inf = [r0i] * K
        else:
            inv_o = 1.0 / (1.0 - co_tot)
            num = 0.0
            surv = 1.0
            for k in range(K):
                d = ph_data[k]
                num += surv * d[rc_idx]
                surv *= d[co_idx]
            val_inf = [0.0] * K
            val_inf[0] = num * inv_o
            for k in range(K - 1, 0, -1):
                d = ph_data[k]
                val_inf[k] = d[rc_idx] + d[co_idx] * val_inf[(k + 1) % K]

        v = [ph_data[k][rq_idx] if ph_data[k][rq_idx] > val_inf[k] else val_inf[k] for k in range(K)]
        for _ in range(K):
            changed = False
            for k in range(K):
                d = ph_data[k]
                cand = d[rc_idx] + d[co_idx] * v[(k + 1) % K]
                if cand > v[k]:
                    v[k] = cand
                    changed = True
            if not changed:
                break

        for k in phases_to_check:
            g = v[k] - V[k][i]
            if g > max_gap:
                max_gap = g
    return max_gap


def period_K_gap(payoffs, P, all_phases=True):
    return period_K_gap_packed(pack_payoffs(payoffs), P, all_phases=all_phases)


# ---------------- Cached-Phase KKT-LM Solver ----------------

def _kkt_from_ph_data(ph_data, y, K, scale=0.5):
    """Compute flat 4K projected Bellman KKT residual from cached per-phase tuples."""
    c_tot = 1.0
    for d in ph_data:
        c_tot *= d[0]
    if 1.0 - c_tot < 1e-14:
        return [1.0] * (4 * K)
    inv = 1.0 / (1.0 - c_tot)

    # Compute V[k][i] in O(K) by rolling backward from V[0]
    n0 = n1 = n2 = n3 = 0.0
    surv = 1.0
    for k in range(K):
        d = ph_data[k]
        n0 += surv * d[1]
        n1 += surv * d[2]
        n2 += surv * d[3]
        n3 += surv * d[4]
        surv *= d[0]
    V0 = [0.0] * K; V1 = [0.0] * K; V2 = [0.0] * K; V3 = [0.0] * K
    V0[0] = n0 * inv; V1[0] = n1 * inv; V2[0] = n2 * inv; V3[0] = n3 * inv
    for k in range(K - 1, 0, -1):
        d = ph_data[k]
        ck = d[0]
        kn = (k + 1) % K
        V0[k] = d[1] + ck * V0[kn]
        V1[k] = d[2] + ck * V1[kn]
        V2[k] = d[3] + ck * V2[kn]
        V3[k] = d[4] + ck * V3[kn]

    Vs = (V0, V1, V2, V3)
    res = [0.0] * (4 * K)
    for i in range(4):
        Vi = Vs[i]
        co_idx = 5 + i
        rc_idx = 9 + i
        rq_idx = 13 + i
        base = i * K
        for k in range(K):
            d = ph_data[k]
            kn = (k + 1) % K
            delta = d[rq_idx] - (d[rc_idx] + d[co_idx] * Vi[kn])
            pik = y[base + k]
            cl = pik + scale * delta
            if cl < 0.0:
                cl = 0.0
            elif cl > 1.0:
                cl = 1.0
            res[base + k] = pik - cl
    return res


def _cholesky_solve(A, b):
    """Solve SPD system A x = b via Cholesky factorization. Returns None if not SPD."""
    n = len(b)
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        Li = L[i]
        Ai = A[i]
        for j in range(i):
            Lj = L[j]
            s = Ai[j]
            for k in range(j):
                s -= Li[k] * Lj[k]
            Li[j] = s / Lj[j]
        s = Ai[i]
        for k in range(i):
            s -= Li[k] * Li[k]
        if s <= 1e-18:
            return None
        Li[i] = math.sqrt(s)
    # Forward solve L y = b
    y = [0.0] * n
    for i in range(n):
        Li = L[i]
        s = b[i]
        for k in range(i):
            s -= Li[k] * y[k]
        y[i] = s / Li[i]
    # Back solve L^T x = y
    x = [0.0] * n
    for i in range(n - 1, -1, -1):
        s = y[i]
        for k in range(i + 1, n):
            s -= L[k][i] * x[k]
        x[i] = s / L[i][i]
    return x


def kkt_lm_single(R, K, P_init, max_iter=120, tol_cost=1e-24):
    """Cached-phase Levenberg-Marquardt on the 4K projected Bellman KKT residual."""
    dim = 4 * K
    y = [P_init[i][k] for i in range(4) for k in range(K)]
    ph_data = [eval_single_phase(R, y[k], y[K + k], y[2 * K + k], y[3 * K + k]) for k in range(K)]
    r = _kkt_from_ph_data(ph_data, y, K)
    cost = sum(v * v for v in r)
    lam = 1e-2
    eps = 1e-7

    for _ in range(max_iter):
        if cost < tol_cost:
            break
        # Build Jacobian columns reusing cached ph_data (only 1 phase recomputed per column!)
        J_cols = [None] * dim
        for i_p in range(4):
            base = i_p * K
            for k_p in range(K):
                col = base + k_p
                old = y[col]
                if old + eps <= 1.0:
                    nv = old + eps
                else:
                    nv = old - eps
                h = nv - old
                y[col] = nv
                saved_ph = ph_data[k_p]
                ph_data[k_p] = eval_single_phase(R, y[k_p], y[K + k_p], y[2 * K + k_p], y[3 * K + k_p])
                rp = _kkt_from_ph_data(ph_data, y, K)
                y[col] = old
                ph_data[k_p] = saved_ph
                inv_h = 1.0 / h
                J_cols[col] = [(rp[m] - r[m]) * inv_h for m in range(dim)]

        # Assemble symmetric JTJ + lam*I and -JTr using column dot products
        JTJ = [[0.0] * dim for _ in range(dim)]
        JTr = [0.0] * dim
        for a in range(dim):
            ca = J_cols[a]
            s_r = 0.0
            for m in range(dim):
                s_r += ca[m] * r[m]
            JTr[a] = -s_r
            # Diagonal
            s_aa = 0.0
            for m in range(dim):
                s_aa += ca[m] * ca[m]
            JTJ[a][a] = s_aa + lam
            for b in range(a + 1, dim):
                cb = J_cols[b]
                s_ab = 0.0
                for m in range(dim):
                    s_ab += ca[m] * cb[m]
                JTJ[a][b] = s_ab
                JTJ[b][a] = s_ab

        dy = _cholesky_solve(JTJ, JTr)
        if dy is None:
            lam *= 10.0
            if lam > 1e8:
                break
            continue

        # Try full step, and if rejected try half step (helps cross boundary kinks cleanly)
        accepted = False
        for alpha in (1.0, 0.5):
            yn = [0.0] * dim
            s_yn = 0.0
            for idx in range(dim):
                v = y[idx] + alpha * dy[idx]
                if v < 0.0:
                    v = 0.0
                elif v > 1.0:
                    v = 1.0
                yn[idx] = v
                s_yn += v
            if s_yn < 1e-6:
                continue
            ph_n = [eval_single_phase(R, yn[k], yn[K + k], yn[2 * K + k], yn[3 * K + k]) for k in range(K)]
            rn = _kkt_from_ph_data(ph_n, yn, K)
            cost_n = sum(v * v for v in rn)
            if cost_n < cost:
                y = yn
                ph_data = ph_n
                r = rn
                cost = cost_n
                lam = max(1e-8, lam * (0.3 if alpha == 1.0 else 0.7))
                accepted = True
                break
        if not accepted:
            lam *= 5.0
            if lam > 1e8:
                break

    Pcur = [[y[i * K + k] for k in range(K)] for i in range(4)]
    gap = period_K_gap_packed(R, Pcur, all_phases=True)
    return gap, Pcur


def coordinate_polish_K(R, P, steps=25):
    """Quick coordinate pattern polish on the exact period-K gap."""
    K = len(P[0])
    Pcur = [row[:] for row in P]
    cur = period_K_gap_packed(R, Pcur, all_phases=True)
    step = 0.12
    for _ in range(steps):
        if cur < 1e-10:
            break
        improved = False
        for i in range(4):
            for k in range(K):
                old = Pcur[i][k]
                for nv in (min(1.0, old + step), max(0.0, old - step), 0.0):
                    if nv == old:
                        continue
                    Pcur[i][k] = nv
                    val = period_K_gap_packed(R, Pcur, all_phases=True)
                    if val < cur - 1e-11:
                        cur = val
                        old = nv
                        improved = True
                    else:
                        Pcur[i][k] = old
        if not improved:
            step *= 0.45
            if step < 1e-6:
                break
    return cur, Pcur


def _generate_starts(K, n_restarts, rng, core_hint=None):
    """Generate diverse, structurally informed initial profiles P (4 x K).
    Prioritizes dense interior starts (so all 4K Jacobian columns stay alive) plus
    gently perturbed canonical phase-separated starts!
    """
    starts = []

    # 1. Perturbed structured starts (0.03 on off-phases keeps Jacobian alive!)
    if K == 1:
        starts.append([[0.25], [0.25], [0.25], [0.25]])
        starts.append([[0.05], [0.05], [0.05], [0.05]])
    elif K == 2:
        starts.append([[0.32, 0.0], [0.0, 0.32], [0.32, 0.0], [0.0, 0.32]])
        starts.append([[0.32, 0.03], [0.03, 0.32], [0.03, 0.32], [0.32, 0.03]])
        starts.append([[0.32, 0.03], [0.32, 0.03], [0.03, 0.32], [0.03, 0.32]])
    elif K == 3:
        starts.append([[0.35, 0.02, 0.02], [0.02, 0.02, 0.35], [0.02, 0.35, 0.02], [0.02, 0.35, 0.02]])
        starts.append([[0.35, 0.02, 0.02], [0.02, 0.35, 0.02], [0.02, 0.02, 0.35], [0.02, 0.02, 0.35]])
    elif K == 4:
        starts.append([[0.35, 0.0, 0.0, 0.0], [0.0, 0.0, 0.0, 0.35], [0.0, 0.0, 0.35, 0.0], [0.0, 0.35, 0.0, 0.0]])
        starts.append([[0.35, 0.02, 0.02, 0.02], [0.02, 0.35, 0.02, 0.02], [0.02, 0.02, 0.35, 0.02], [0.02, 0.02, 0.02, 0.35]])
    else:
        P_cyc = [[0.02] * K for _ in range(4)]
        for i in range(4):
            P_cyc[i][i % K] = 0.35
        starts.append(P_cyc)
        P_rev = [[0.02] * K for _ in range(4)]
        for i in range(4):
            P_rev[i][(-i) % K] = 0.35
        starts.append(P_rev)

    while len(starts) < n_restarts:
        idx = len(starts)
        mode = idx % 5
        if mode in (0, 1, 2):
            # 60% dense interior uniform starts (proven best for finding mixed-face roots like tr=409 K=3!)
            starts.append([[rng.uniform(0.05, 0.72) for _ in range(K)] for _ in range(4)])
        elif mode == 3:
            # Soft-sparse random (active phase high, inactive 0.02)
            P = [[0.02] * K for _ in range(4)]
            for i in range(4):
                k1 = rng.randrange(K)
                P[i][k1] = rng.uniform(0.15, 0.85)
                if K >= 2 and rng.random() < 0.45:
                    P[i][rng.randrange(K)] = rng.uniform(0.10, 0.65)
            starts.append(P)
        else:
            # Small-scale / near-stationary
            sc = 10.0 ** (-rng.uniform(0.6, 2.2))
            starts.append([[rng.uniform(0.1, 1.0) * sc for _ in range(K)] for _ in range(4)])

    return starts[:n_restarts]


def solve_period_K_lm(payoffs, K, n_restarts=8, seed=0, max_iter=100, polish=False,
                      stop_tol=1e-8, packed_R=None):
    """Multi-restart KKT-LM (+ optional coordinate polish) for period K."""
    R = packed_R if packed_R is not None else pack_payoffs(payoffs)
    rng = random.Random(seed)
    starts = _generate_starts(K, n_restarts, rng)
    best_g = 1e9
    best_P = None
    for P0 in starts:
        g, P = kkt_lm_single(R, K, P0, max_iter=max_iter)
        if g < best_g:
            best_g = g
            best_P = P
            if best_g < stop_tol:
                return best_g, best_P
    if polish and best_P is not None and best_g > stop_tol:
        gp, Pp = coordinate_polish_K(R, best_P, steps=30)
        if gp < best_g:
            best_g, best_P = gp, Pp
            # One more LM polish from improved point
            g2, P2 = kkt_lm_single(R, K, best_P, max_iter=max_iter)
            if g2 < best_g:
                best_g, best_P = g2, P2
    return best_g, best_P


# ---------------- Non-Periodic Dense Finite-Date Profile Evaluator & Solver ----------------

def finite_date_gap_packed(R, P):
    """Exact time-0 uniform Nash gap G(nu) for a non-periodic dense finite-date profile P (4 x m).
    P[i][t] = conditional quit probability of player i at date t in {0, ..., m-1}.
    After date m-1, all players continue forever (getting r(empty)) unless deviating at date m (quit alone) or inf.
    """
    m = len(P[0])
    ph_data = [eval_single_phase(R, P[0][t], P[1][t], P[2][t], P[3][t]) for t in range(m)]

    # Compliance value V[0][i] via backward recursion from V[m][i] = R[i][0]
    v0, v1, v2, v3 = R[0][0], R[1][0], R[2][0], R[3][0]
    for t in range(m - 1, -1, -1):
        d = ph_data[t]
        ck = d[0]
        v0 = d[1] + ck * v0
        v1 = d[2] + ck * v1
        v2 = d[3] + ck * v2
        v3 = d[4] + ck * v3
    U = (v0, v1, v2, v3)

    # Best pure stopping date d in {0, ..., m-1, m (quit alone after m-1), inf (never quit)}
    max_gap = 0.0
    for i in range(4):
        co_idx = 5 + i
        rc_idx = 9 + i
        rq_idx = 13 + i
        # Value from date m onward if player i deviates after opponents finish: max(r_i({i}), r_i(empty))
        br = R[i][1 << i] if R[i][1 << i] > R[i][0] else R[i][0]
        for t in range(m - 1, -1, -1):
            d = ph_data[t]
            cont = d[rc_idx] + d[co_idx] * br
            quit_now = d[rq_idx]
            br = quit_now if quit_now > cont else cont
        g = br - U[i]
        if g > max_gap:
            max_gap = g
    return max_gap


def solve_finite_date(payoffs, m, n_restarts=40, seed=0, packed_R=None):
    """Search non-periodic dense finite-date profiles P (4 x m) via random + coordinate search."""
    R = packed_R if packed_R is not None else pack_payoffs(payoffs)
    rng = random.Random(seed)
    best_g = 1e9
    best_P = None

    for r in range(n_restarts):
        mode = r % 4
        if mode == 0:
            # High-absorption near-1 last stage
            P = [[rng.uniform(0.0, 0.7) for _ in range(m - 1)] + [rng.uniform(0.5, 1.0)] for _ in range(4)]
        elif mode == 1:
            # Sparse alternating finite sequence
            P = [[0.0] * m for _ in range(4)]
            for t in range(m):
                for i in range(4):
                    if rng.random() < 0.45:
                        P[i][t] = rng.uniform(0.1, 0.95)
            # Ensure some absorption
            P[rng.randrange(4)][m - 1] = rng.uniform(0.5, 1.0)
        elif mode == 2:
            # Pure/near-pure ticket-style (like 64-ticket dense profile!)
            P = [[rng.choice((0.0, 0.25, 0.5, 0.75, 1.0)) for _ in range(m)] for _ in range(4)]
        else:
            P = [[rng.uniform(0.0, 1.0) for _ in range(m)] for _ in range(4)]

        cur = finite_date_gap_packed(R, P)
        step = 0.25
        for _ in range(45):
            if cur < 1e-8:
                break
            improved = False
            for i in range(4):
                for t in range(m):
                    old = P[i][t]
                    for nv in (min(1.0, old + step), max(0.0, old - step), 0.0, 1.0):
                        if nv == old:
                            continue
                        P[i][t] = nv
                        val = finite_date_gap_packed(R, P)
                        if val < cur - 1e-10:
                            cur = val
                            old = nv
                            improved = True
                        else:
                            P[i][t] = old
            if not improved:
                step *= 0.45
                if step < 1e-5:
                    break
        if cur < best_g:
            best_g = cur
            best_P = [row[:] for row in P]
            if best_g < 1e-8:
                break
    return best_g, best_P


if __name__ == "__main__":
    # Self-test: verify exact match with scan_4p_hard_games and benchmark speed on tr=409
    import sys
    import time
    sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent.parent))
    from scan_4p_hard_games import period_K_gap_fast as ref_gap
    from scan_4p_sinkfree import sv_base

    sv4 = sv_base(a=4.0)
    rng = random.Random(777)
    g409 = None
    for tr in range(410):
        p = [list(row) for row in sv4]
        for mask in range(1, 16):
            if bin(mask).count("1") == 1:
                continue
            for i in range(4):
                p[mask][i] += rng.uniform(-0.8, 0.8)
        g = [tuple(row) for row in p]
        if has_pure_eq(g, 1e-12)[0] or has_single_quitter_deterrence_eq(g, 1e-12)[0]:
            continue
        if tr == 409:
            g409 = g
            break

    # 1. Exact numerical match test
    rng_t = random.Random(42)
    max_diff = 0.0
    for K in (1, 2, 3, 4):
        for _ in range(20):
            P = [[rng_t.random() for _ in range(K)] for _ in range(4)]
            d = abs(period_K_gap(g409, P) - ref_gap(g409, P))
            if d > max_diff:
                max_diff = d
    print(f"Exact match vs reference period_K_gap_fast (80 tests): max_diff = {max_diff:.2e}")
    assert max_diff < 1e-13

    # 2. Speed benchmark on tr=409 across K=1..4
    t0 = time.time()
    for K in (1, 2, 3, 4):
        t1 = time.time()
        g_val, P_val = solve_period_K_lm(g409, K, n_restarts=8, seed=100 + K, polish=True)
        print(f"  tr=409 K={K}: gap={g_val:.2e}  ({time.time()-t1:.3f}s)")
    print(f"Total benchmark time: {time.time()-t0:.3f}s")
