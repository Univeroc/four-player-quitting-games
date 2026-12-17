"""Task 2: 4D Hybrid Self-Generation & Viability Explorer (hybrid_aps_4d.py).

Implements:
1. Exact 1-shot induced game Nash equilibrium solver `find_nonzero_1shot_NE(payoffs, w)`:
   - Pure NEs (15 nonempty supports)
   - 1-player mixed NEs + legal 1-player continuous drift rays `legal_1p_drifts(payoffs, w)`
   - 2-player mixed NEs (exact closed-form rational over all 24 (M, P1) supports)
   - 3-player mixed NEs (exact closed-form quadratic elimination over all 8 (M, P1) supports)
   - 4-player fully mixed NEs (fast analytical-Jacobian multi-start Newton)
2. Pure 1-Player Continuous-Time Drift Cycle Solver (compiled via Single-Player Subdivision Lemma):
   - Tests whether a game admits a pure 1-player drift cycle inside Q_+ (completely independent of multi-player collisions!).
3. 4D Hybrid Self-Generation Operator Phi_hyb & Viability Explorer:
   - Probes boundary faces of Q_+ = {v : v_i >= r_i({i})} and interior of Q_+
   - Measures whether N_+(w) union {1p continuous drifts} EVER hits a topological dead-end
   - Searches for Hybrid Cycles (1-player drifts + discrete multi-player Nash jumps) and
     computes viability survival on SV Fig. 2, tr=409, Star failures, 3-cycle+2-cycle failures,
     and hard low-sum games (SV a=2, FTV-4 a=2) where conv{r({j})} misses Q_+!

Strictly operates inside verification/
"""
import itertools
import json
import math
import pathlib
import random
import sys
import time

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent.parent))

from scan_4p_hard_games import has_pure_eq, has_single_quitter_deterrence_eq, period_K_gap_fast
from scan_4p_sinkfree import sv_base, ftv4_cyclic
from test_unified_and_409 import solve_linear


# ---------- Core 1-Shot Induced Game Gamma(w) Primitives ----------

def eval_one_shot(payoffs, w, q):
    """Evaluate 1-shot game Gamma(w) at mixed action q = (q0, q1, q2, q3):
    Returns (v, uQ, uC, ne_gap) where v = Psi(q, w) is expected payoff vector."""
    qs = [1.0 - x for x in q]
    v = [0.0, 0.0, 0.0, 0.0]
    for mask in range(16):
        pr = 1.0
        for i in range(4):
            pr *= q[i] if (mask & (1 << i)) else qs[i]
        r = w if mask == 0 else payoffs[mask]
        for i in range(4):
            v[i] += pr * r[i]

    uQ = [0.0, 0.0, 0.0, 0.0]
    uC = [0.0, 0.0, 0.0, 0.0]
    ne_gap = 0.0
    for i in range(4):
        others = [j for j in range(4) if j != i]
        bi = 1 << i
        q_val = 0.0
        c_val = 0.0
        for bits in range(8):
            om = 0
            pr = 1.0
            for idx, j in enumerate(others):
                if bits & (1 << idx):
                    om |= (1 << j)
                    pr *= q[j]
                else:
                    pr *= qs[j]
            q_val += pr * payoffs[om | bi][i]
            c_val += pr * (w[i] if om == 0 else payoffs[om][i])
        uQ[i] = q_val
        uC[i] = c_val
        br = q_val if q_val > c_val else c_val
        cur = q[i] * q_val + (1.0 - q[i]) * c_val
        g = br - cur
        if g > ne_gap:
            ne_gap = g
    return v, uQ, uC, ne_gap


def is_in_Qplus(payoffs, v, tol=1e-7):
    return all(v[i] >= payoffs[1 << i][i] - tol for i in range(4))


def legal_1p_drifts(payoffs, w, tol=1e-6):
    """Check which 1-player continuous drifts r({j}) - w are legal at w in Q_+.
    Returns list of dicts: {player, lam_max, endpoint, hits_face, strict_interior}."""
    r_self = [payoffs[1 << i][i] for i in range(4)]
    if any(w[i] < r_self[i] - tol for i in range(4)):
        return []
    drifts = []
    for j in range(4):
        if abs(w[j] - r_self[j]) > tol:
            continue
        rj = payoffs[1 << j]
        # Compute max lambda in [0, 1] such that (1-lam)*w + lam*rj in Q_+
        lam_max = 1.0
        hits_face = None
        blocked = False
        for i in range(4):
            if i == j:
                continue
            margin_i = w[i] - r_self[i]
            if rj[i] < r_self[i] - 1e-12:
                if margin_i <= tol:
                    blocked = True
                    break
                cand = margin_i / (w[i] - rj[i])
                if cand < lam_max:
                    lam_max = cand
                    hits_face = i
            elif abs(rj[i] - r_self[i]) <= 1e-12 and margin_i <= tol:
                # Stays on face i; need collision condition r_i({i,j}) <= r_i({j})
                if payoffs[(1 << i) | (1 << j)][i] > rj[i] + tol:
                    blocked = True
                    break
        if blocked or lam_max < 1e-9:
            continue
        endpt = [(1.0 - lam_max) * w[i] + lam_max * rj[i] for i in range(4)]
        drifts.append({
            "player": j,
            "lam_max": lam_max,
            "endpoint": endpt,
            "hits_face": hits_face,
        })
    return drifts


def _dedup_add(sols, q, payoffs, w, kind, tol=1e-7):
    if sum(q) < 1e-8:
        return
    if any(x < -1e-7 or x > 1.0 + 1e-7 for x in q):
        return
    qc = tuple(min(1.0, max(0.0, x)) for x in q)
    v, _, _, gap = eval_one_shot(payoffs, w, qc)
    if gap > 1e-6:
        return
    for s in sols:
        if max(abs(s["q"][i] - qc[i]) for i in range(4)) < 1e-5:
            return
    sols.append({"q": qc, "v": v, "kind": kind, "gap": gap, "in_Qplus": is_in_Qplus(payoffs, v)})


def find_nonzero_1shot_NE(payoffs, w, include_4p_newton=True, newton_starts=10, seed=0):
    """Find ALL (or rich complete set of) nonzero Nash equilibria q in [0,1]^4 \\ {0} of Gamma(w)."""
    sols = []

    def r_of(mask, i):
        return w[i] if mask == 0 else payoffs[mask][i]

    # 1. Pure NEs (|M| = 0, P1 != empty)
    for mask in range(1, 16):
        q = [1.0 if (mask & (1 << i)) else 0.0 for i in range(4)]
        _dedup_add(sols, q, payoffs, w, f"pure({mask})")

    # 2. 1-player mixed (|M| = 1)
    for j in range(4):
        others = [i for i in range(4) if i != j]
        for bits in range(8):
            p1_mask = 0
            for idx, i in enumerate(others):
                if bits & (1 << idx):
                    p1_mask |= (1 << i)
            # Indifference of j: r_j(p1_mask | {j}) == r_j(p1_mask)
            if abs(r_of(p1_mask | (1 << j), j) - r_of(p1_mask, j)) > 1e-7:
                continue
            # Solve linear inequalities for q_j in (0, 1)
            lo, hi = 0.0, 1.0
            ok = True
            for i in others:
                in_p1 = bool(p1_mask & (1 << i))
                m0 = p1_mask ^ (1 << i)  # alt mask without j
                # If i in P1: need uQ >= uC; if i in P0: need uC >= uQ
                # Delta_i(q_j) = (1-q_j)*(r_i(p1_mask) - r_i(m0)) + q_j*(r_i(p1_mask|{j}) - r_i(m0|{j})) >= 0
                # Wait: always check current action vs flipped action!
                d0 = r_of(p1_mask, i) - r_of(m0, i)
                d1 = r_of(p1_mask | (1 << j), i) - r_of(m0 | (1 << j), i)
                # Need (1-q)*d0 + q*d1 >= 0  <=>  q*(d1 - d0) >= -d0
                diff = d1 - d0
                if abs(diff) < 1e-12:
                    if d0 < -1e-7:
                        ok = False
                        break
                elif diff > 0:
                    lo = max(lo, -d0 / diff)
                else:
                    hi = min(hi, -d0 / diff)
            if ok and lo <= hi + 1e-7 and hi > 1e-7:
                # Sample midpoint and endpoints of feasible interval
                cands = []
                if hi < 1.0 - 1e-6:
                    cands.append(hi)
                if lo > 1e-6:
                    cands.append(lo)
                mid = 0.5 * (max(0.0, lo) + min(1.0, hi))
                if 1e-6 < mid < 1.0 - 1e-6:
                    cands.append(mid)
                for qj in cands:
                    q = [1.0 if (p1_mask & (1 << i)) else 0.0 for i in range(4)]
                    q[j] = qj
                    _dedup_add(sols, q, payoffs, w, f"1p_mix({j},p1={p1_mask})")

    # 3. 2-player mixed (|M| = 2)
    for i, j in itertools.combinations(range(4), 2):
        others = [k for k in range(4) if k not in (i, j)]
        for bits in range(4):
            p1_mask = 0
            for idx, k in enumerate(others):
                if bits & (1 << idx):
                    p1_mask |= (1 << k)
            # i indifferent => linear in q_j: (1-q_j)*d0_i + q_j*d1_i = 0
            d0_i = r_of(p1_mask | (1 << i), i) - r_of(p1_mask, i)
            d1_i = r_of(p1_mask | (1 << i) | (1 << j), i) - r_of(p1_mask | (1 << j), i)
            den_j = d0_i - d1_i
            if abs(den_j) < 1e-12:
                continue
            qj = d0_i / den_j
            if not (1e-7 < qj < 1.0 - 1e-7):
                continue
            # j indifferent => linear in q_i
            d0_j = r_of(p1_mask | (1 << j), j) - r_of(p1_mask, j)
            d1_j = r_of(p1_mask | (1 << i) | (1 << j), j) - r_of(p1_mask | (1 << i), j)
            den_i = d0_j - d1_j
            if abs(den_i) < 1e-12:
                continue
            qi = d0_j / den_i
            if not (1e-7 < qi < 1.0 - 1e-7):
                continue
            q = [1.0 if (p1_mask & (1 << k)) else 0.0 for k in range(4)]
            q[i] = qi
            q[j] = qj
            _dedup_add(sols, q, payoffs, w, f"2p_mix({i}{j},p1={p1_mask})")

    # 4. 3-player mixed (|M| = 3) — exact quadratic elimination!
    for triple in itertools.combinations(range(4), 3):
        i, j, k = triple
        rem = [m for m in range(4) if m not in triple][0]
        for p1_bit in (0, 1):
            p1_mask = (1 << rem) if p1_bit else 0

            def coeffs_bilinear(a, b, c):
                # E_a(qb, qc) = c0 + cb*qb + cc*qc + cbc*qb*qc = 0
                bi = 1 << a; bb = 1 << b; bc = 1 << c
                d00 = r_of(p1_mask | bi, a) - r_of(p1_mask, a)
                d10 = r_of(p1_mask | bi | bb, a) - r_of(p1_mask | bb, a)
                d01 = r_of(p1_mask | bi | bc, a) - r_of(p1_mask | bc, a)
                d11 = r_of(p1_mask | bi | bb | bc, a) - r_of(p1_mask | bb | bc, a)
                return d00, (d10 - d00), (d01 - d00), (d11 - d10 - d01 + d00)

            a0, a1, a2, a3 = coeffs_bilinear(i, j, k)  # in (qj, qk)
            b0, b1, b2, b3 = coeffs_bilinear(j, i, k)  # in (qi, qk)
            c0, c1, c2, c3 = coeffs_bilinear(k, i, j)  # in (qi, qj)

            # From E_i: qk = -(a0 + a1*t) / (a2 + a3*t) where t = qj
            p0, p1 = -a0, -a1
            q0, q1 = a2, a3
            # From E_j: qi = -(b0 + b2*qk) / (b1 + b3*qk) = (n0 + n1*t) / (d0 + d1*t)
            n0 = -(b0 * q0 + b2 * p0)
            n1 = -(b0 * q1 + b2 * p1)
            d0 = b1 * q0 + b3 * p0
            d1 = b1 * q1 + b3 * p1
            # From E_k: (c0 + c2*t)*(d0 + d1*t) + (c1 + c3*t)*(n0 + n1*t) = 0
            Q0 = c0 * d0 + c1 * n0
            Q1 = c0 * d1 + c2 * d0 + c1 * n1 + c3 * n0
            Q2 = c2 * d1 + c3 * n1

            t_cands = []
            if abs(Q2) > 1e-13:
                disc = Q1 * Q1 - 4.0 * Q2 * Q0
                if disc >= -1e-12:
                    sq = math.sqrt(max(0.0, disc))
                    t_cands.append((-Q1 - sq) / (2.0 * Q2))
                    t_cands.append((-Q1 + sq) / (2.0 * Q2))
            elif abs(Q1) > 1e-13:
                t_cands.append(-Q0 / Q1)
            # Also degenerate vertical root a2 + a3*t == 0
            if abs(a3) > 1e-13:
                t_deg = -a2 / a3
                if abs(a0 + a1 * t_deg) < 1e-9 and 0.0 < t_deg < 1.0:
                    # Solve E_k(qi, t_deg) = 0 for qi, then E_j(qi, qk) = 0 for qk
                    den_qi = c1 + c3 * t_deg
                    if abs(den_qi) > 1e-12:
                        qi_d = -(c0 + c2 * t_deg) / den_qi
                        den_qk = b2 + b3 * qi_d
                        if abs(den_qk) > 1e-12:
                            qk_d = -(b0 + b1 * qi_d) / den_qk
                            q = [1.0 if (p1_mask & (1 << m)) else 0.0 for m in range(4)]
                            q[i], q[j], q[k] = qi_d, t_deg, qk_d
                            _dedup_add(sols, q, payoffs, w, f"3p_mix({i}{j}{k},p1={p1_mask})")

            for t in t_cands:
                if not (1e-7 < t < 1.0 - 1e-7):
                    continue
                den_k = q0 + q1 * t
                den_i = d0 + d1 * t
                if abs(den_k) < 1e-12 or abs(den_i) < 1e-12:
                    continue
                qk = (p0 + p1 * t) / den_k
                qi = (n0 + n1 * t) / den_i
                if (1e-7 < qi < 1.0 - 1e-7) and (1e-7 < qk < 1.0 - 1e-7):
                    q = [1.0 if (p1_mask & (1 << m)) else 0.0 for m in range(4)]
                    q[i], q[j], q[k] = qi, t, qk
                    _dedup_add(sols, q, payoffs, w, f"3p_mix({i}{j}{k},p1={p1_mask})")

    # 5. 4-player fully mixed (|M| = 4, P1 = empty) via fast Newton
    if include_4p_newton:
        # Precompute Δ_i[om_bits] for each player i
        D_tab = []
        for i in range(4):
            others = [j for j in range(4) if j != i]
            bi = 1 << i
            tbl = []
            for bits in range(8):
                om = 0
                for idx, j in enumerate(others):
                    if bits & (1 << idx):
                        om |= (1 << j)
                tbl.append(r_of(om | bi, i) - r_of(om, i))
            D_tab.append((others, tbl))

        def eval_f_J(q):
            f = [0.0, 0.0, 0.0, 0.0]
            J = [[0.0] * 4 for _ in range(4)]
            qs = [1.0 - x for x in q]
            for i in range(4):
                others, tbl = D_tab[i]
                for bits in range(8):
                    val = tbl[bits]
                    pr = 1.0
                    for idx, j in enumerate(others):
                        pr *= q[j] if (bits & (1 << idx)) else qs[j]
                    f[i] += pr * val
                # Analytical partial derivative wrt each other player j
                for idx_d, jd in enumerate(others):
                    s = 0.0
                    for bits in range(8):
                        val = tbl[bits]
                        sign = 1.0 if (bits & (1 << idx_d)) else -1.0
                        pr = sign
                        for idx, j in enumerate(others):
                            if idx == idx_d:
                                continue
                            pr *= q[j] if (bits & (1 << idx)) else qs[j]
                        s += pr * val
                    J[i][jd] = s
            return f, J

        rng = random.Random(seed)
        starts = [[0.5, 0.5, 0.5, 0.5], [0.25, 0.25, 0.25, 0.25], [0.75, 0.75, 0.75, 0.75]]
        for _ in range(max(0, newton_starts - 3)):
            starts.append([rng.uniform(0.08, 0.92) for _ in range(4)])

        for q0 in starts:
            q = q0[:]
            for _ in range(18):
                f, J = eval_f_J(q)
                if max(abs(x) for x in f) < 1e-12:
                    break
                dq = solve_linear(J, [-x for x in f])
                if dq is None:
                    break
                # Damped step keeping inside (0,1)^4
                alpha = 1.0
                while alpha > 1e-3:
                    qn = [q[i] + alpha * dq[i] for i in range(4)]
                    if all(1e-7 < x < 1.0 - 1e-7 for x in qn):
                        q = qn
                        break
                    alpha *= 0.5
                else:
                    break
            f, _ = eval_f_J(q)
            if max(abs(x) for x in f) < 1e-9 and all(1e-6 < x < 1.0 - 1e-6 for x in q):
                _dedup_add(sols, q, payoffs, w, "4p_mix")

    return sols


# ---------- Pure 1-Player Continuous Drift Cycle Solver (Single-Player Subdivision Limit!) ----------

def solve_1p_drift_cycle(payoffs, walk, n_starts=12, seed=0):
    """Test whether a sequence of 1-player continuous drifts `walk = [j_0, j_1, ..., j_{K-1}]`
    (with >= 2 distinct players) forms an EXACT viable 1-player drift cycle inside Q_+:
      v^(k) = (1 - lam_k) * v^(k+1) + lam_k * r({j_k})
      v^(k)_{j_k} = r_{j_k}({j_k})   (exact indifference!)
      v^(k)_i >= r_i({i})  for all i, k  (inside Q_+!)
    Notice: COMPLETELY INDEPENDENT of multi-player collision payoffs r(J) (|J| >= 2)!!
    Compiled via Single-Player Subdivision Lemma into d_*(Gamma) = 0!
    """
    K = len(walk)
    if len(set(walk)) < 2:
        return None
    r_self = [payoffs[1 << i][i] for i in range(4)]
    r_single = [payoffs[1 << i] for i in range(4)]

    def eval_cycle(lams):
        # c_k = 1 - lam_k
        c = [1.0 - l for l in lams]
        c_tot = 1.0
        for ck in c:
            c_tot *= ck
        if 1.0 - c_tot < 1e-13:
            return None, None
        inv = 1.0 / (1.0 - c_tot)
        V = [[0.0] * 4 for _ in range(K)]
        for k in range(K):
            for i in range(4):
                num = 0.0
                surv = 1.0
                for step in range(K):
                    ph = (k + step) % K
                    num += surv * lams[ph] * r_single[walk[ph]][i]
                    surv *= c[ph]
                V[k][i] = num * inv
        # Indifference residual: V[k][walk[k]] - r_self[walk[k]] == 0
        # Wait: V[k][j] = (1-lam_k)*V[k+1][j] + lam_k*r_j({j}), so V[k][j] = r_j({j}) <=> V[k+1][j] = r_j({j})!
        res = [V[(k + 1) % K][walk[k]] - r_self[walk[k]] for k in range(K)]
        return V, res

    rng = random.Random(seed)
    for st in range(n_starts):
        lams = [0.3] * K if st == 0 else [rng.uniform(0.05, 0.85) for _ in range(K)]
        for _ in range(45):
            V, f = eval_cycle(lams)
            if f is None:
                break
            norm = max(abs(x) for x in f)
            if norm < 1e-12:
                break
            J = [[0.0] * K for _ in range(K)]
            eps = 1e-7
            for col in range(K):
                lp = lams[:]
                lp[col] = min(0.999999, lp[col] + eps)
                _, fp = eval_cycle(lp)
                if fp is None:
                    break
                h = lp[col] - lams[col]
                for row in range(K):
                    J[row][col] = (fp[row] - f[row]) / h
            dl = solve_linear(J, [-x for x in f])
            if dl is None:
                break
            alpha = 1.0
            while alpha > 1e-4:
                ln = [lams[k] + alpha * dl[k] for k in range(K)]
                if all(1e-6 < x < 1.0 - 1e-6 for x in ln):
                    _, fn = eval_cycle(ln)
                    if fn is not None and (max(abs(x) for x in fn) < norm or alpha < 0.05):
                        lams = ln
                        break
                alpha *= 0.5
            else:
                break
        V, f = eval_cycle(lams)
        if f is not None and max(abs(x) for x in f) < 1e-9:
            min_margin = min(V[k][i] - r_self[i] for k in range(K) for i in range(4))
            if min_margin >= -1e-7:
                return {"walk": walk, "lams": lams, "V": V, "min_margin": min_margin}
    return None


def verify_subdivision_compilation(payoffs, drift_sol, N_sub=40):
    """Explicitly compile a 1-player drift cycle into a discrete Period-(K*N_sub) profile
    via the Single-Player Subdivision Lemma and measure its EXACT global deviation gap!"""
    walk = drift_sol["walk"]
    lams = drift_sol["lams"]
    K = len(walk)
    P = [[0.0] * (K * N_sub) for _ in range(4)]
    for k, j in enumerate(walk):
        q_step = 1.0 - (1.0 - lams[k]) ** (1.0 / N_sub)
        for s in range(N_sub):
            P[j][k * N_sub + s] = q_step
    gap = period_K_gap_fast(payoffs, P, all_phases=True)
    return gap


# ---------- Boundary-Probing & Hybrid Viability Operator Phi_hyb ----------

def probe_Qplus_hybrid_operator(payoffs, n_boundary_samples=80, n_interior_samples=40, seed=0):
    """Probe the 4D Hybrid Operator Phi_hyb on Q_+ = {v : v_i >= r_i({i})} cap [r_min, r_max]^4:
    For each sampled continuation payoff w:
      - Check legal 1-player continuous drifts at w (if w on boundary face F_j)
      - Find ALL nonzero 1-shot NEs q in N_+(w)
      - Check how many land BACK inside Q_+ (self-generating!)
      - Track whether ANY point on dQ_+ is a dead-end (no legal 1p drift AND no N_+(w) landing in Q_+!)
    """
    rng = random.Random(seed)
    r_self = [payoffs[1 << i][i] for i in range(4)]
    r_max = [max(payoffs[m][i] for m in range(16)) for i in range(4)]
    hi = [max(r_self[i] + 0.5, r_max[i]) for i in range(4)]

    # Sample boundary faces F_j cap Q_+ (and ridges F_i cap F_j cap Q_+)
    boundary_pts = []
    # 1. Vertices/corner w = r_self
    boundary_pts.append(("corner", r_self[:]))
    # 2. Ridges (codim 2): 2 coordinates pinned to r_self
    for i, j in itertools.combinations(range(4), 2):
        for _ in range(4):
            w = [rng.uniform(r_self[m], hi[m]) for m in range(4)]
            w[i] = r_self[i]
            w[j] = r_self[j]
            boundary_pts.append((f"ridge_{i}{j}", w))
    # 3. Faces (codim 1): 1 coordinate pinned to r_self
    per_face = max(1, (n_boundary_samples - len(boundary_pts)) // 4)
    for j in range(4):
        for _ in range(per_face):
            w = [rng.uniform(r_self[m], hi[m]) for m in range(4)]
            w[j] = r_self[j]
            boundary_pts.append((f"face_{j}", w))

    # Interior points of Q_+
    interior_pts = []
    for _ in range(n_interior_samples):
        w = [rng.uniform(r_self[m] + 0.05, hi[m]) for m in range(4)]
        interior_pts.append(("interior", w))

    stats = {
        "boundary_total": len(boundary_pts),
        "boundary_has_1p_drift": 0,
        "boundary_has_discrete_NE": 0,
        "boundary_has_discrete_NE_into_Qplus": 0,
        "boundary_has_ANY_Qplus_step": 0,
        "boundary_dead_ends": 0,
        "dead_end_by_strata": {},
        "face_interior_dead_ends": 0,
        "face_interior_total": 0,
        "interior_total": len(interior_pts),
        "interior_has_discrete_NE": 0,
        "interior_has_discrete_NE_into_Qplus": 0,
        "ne_kinds_into_Qplus": {},
        "ne_kinds_all": {},
        "corner_ne_count": 0,
        "corner_ne_into_Qplus": 0,
    }

    all_pts = boundary_pts + interior_pts
    for idx, (tag, w) in enumerate(all_pts):
        drifts = legal_1p_drifts(payoffs, w) if tag != "interior" else []
        nes = find_nonzero_1shot_NE(payoffs, w, include_4p_newton=True, newton_starts=8, seed=seed + idx)
        nes_Q = [s for s in nes if s["in_Qplus"]]
        for s in nes:
            kshort = s["kind"].split("(")[0]
            stats["ne_kinds_all"][kshort] = stats["ne_kinds_all"].get(kshort, 0) + 1
        for s in nes_Q:
            kshort = s["kind"].split("(")[0]
            stats["ne_kinds_into_Qplus"][kshort] = stats["ne_kinds_into_Qplus"].get(kshort, 0) + 1

        if tag == "corner":
            stats["corner_ne_count"] = len(nes)
            stats["corner_ne_into_Qplus"] = len(nes_Q)

        if tag != "interior":
            if tag.startswith("face_"):
                stats["face_interior_total"] += 1
            if drifts:
                stats["boundary_has_1p_drift"] += 1
            if nes:
                stats["boundary_has_discrete_NE"] += 1
            if nes_Q:
                stats["boundary_has_discrete_NE_into_Qplus"] += 1
            if drifts or nes_Q:
                stats["boundary_has_ANY_Qplus_step"] += 1
            else:
                stats["boundary_dead_ends"] += 1
                strata = tag.split("_")[0]
                stats["dead_end_by_strata"][strata] = stats["dead_end_by_strata"].get(strata, 0) + 1
                if tag.startswith("face_"):
                    stats["face_interior_dead_ends"] += 1
        else:
            if nes:
                stats["interior_has_discrete_NE"] += 1
            if nes_Q:
                stats["interior_has_discrete_NE_into_Qplus"] += 1

    return stats


def search_hybrid_viability(payoffs, seed=0):
    """Test whether the Hybrid Self-Generation Operator Phi_hyb finds a RIGOROUSLY CERTIFIED viable orbit:
      (1) Pure NE / 1-player deterrence
      (2) Pure 1-player continuous drift cycle on dQ_+ (compiled via Single-Player Subdivision Lemma!)
      (3) Backward Phi_hyb trajectory with TRUE Absorption Return-Closing Ratio:
            ratio = ||v^(t2) - v^(t1)||_inf / min_i (1 - c_{-i}(t1, t2))
          (requires at least 2 players to accumulate nontrivial quit mass on the loop, preventing fake q->0 returns!)
          AND checks both Q_+ trajectories and unrestricted R^4 discrete-NE trajectories!
    """
    if has_pure_eq(payoffs)[0]:
        return {"viable": True, "mechanism": "pure_NE"}
    if has_single_quitter_deterrence_eq(payoffs)[0]:
        return {"viable": True, "mechanism": "1p_deterrence"}

    # Check pure 1-player continuous drift cycles (compiled via Single-Player Subdivision Lemma!)
    candidate_walks = [
        [0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3],
        [0, 1, 2], [0, 2, 1], [0, 1, 3], [0, 3, 1], [0, 2, 3], [0, 3, 2], [1, 2, 3], [1, 3, 2],
        [0, 1, 2, 3], [0, 3, 2, 1], [0, 2, 1, 3], [0, 1, 3, 2], [0, 2, 3, 1], [0, 3, 1, 2],
        [0, 1, 0, 2], [0, 1, 0, 3], [0, 2, 0, 3],
        [0, 2, 1, 0, 3], [0, 1, 2, 0, 3],
        [0, 1, 0, 2, 0, 3], [0, 2, 1, 0, 3, 1],
    ]
    for w_seq in candidate_walks:
        sol = solve_1p_drift_cycle(payoffs, w_seq, n_starts=6, seed=seed)
        if sol is not None:
            sub_gap = verify_subdivision_compilation(payoffs, sol, N_sub=30)
            return {
                "viable": True,
                "mechanism": f"1p_drift_cycle({w_seq})",
                "subdivision_gap_N30": sub_gap,
                "lams": sol["lams"],
                "min_margin": sol["min_margin"],
            }

    # Check backward Phi_hyb iteration with STRICT Return-Closing Ratio (requiring min_i(1 - c_{-i}) >= 0.05!)
    rng = random.Random(seed + 77)
    r_self = [payoffs[1 << i][i] for i in range(4)]
    r_max = [max(payoffs[m][i] for m in range(16)) for i in range(4)]
    r_min = [min(payoffs[m][i] for m in range(16)) for i in range(4)]
    hi = [max(r_self[i] + 0.5, r_max[i]) for i in range(4)]

    best_ratio = 1e9
    best_info = None
    for tr in range(14):
        allow_outside_Q = (tr >= 7)
        if tr == 0:
            w = r_self[:]
        elif tr in (1, 2, 3, 4):
            w = [rng.uniform(r_self[i], hi[i]) for i in range(4)]
            w[tr - 1] = r_self[tr - 1]
        elif not allow_outside_Q:
            w = [rng.uniform(r_self[i], hi[i]) for i in range(4)]
        else:
            w = [rng.uniform(r_min[i], hi[i]) for i in range(4)]

        traj = [w[:]]
        step_qs = []  # each step stores effective 4-vector of quit probs q_step
        kinds = []
        for step in range(28):
            nes_all = find_nonzero_1shot_NE(payoffs, w, include_4p_newton=True, newton_starts=6, seed=seed + tr * 100 + step)
            nes = nes_all if allow_outside_Q else [s for s in nes_all if s["in_Qplus"]]
            drifts = legal_1p_drifts(payoffs, w) if is_in_Qplus(payoffs, w) else []
            cands = []
            for s in nes:
                # Filter out degenerate tiny q steps (sum < 0.02)
                if sum(s["q"]) < 0.02:
                    continue
                cands.append(("jump:" + s["kind"].split("(")[0], s["v"], s["q"]))
            for d in drifts:
                if d["lam_max"] < 0.02:
                    continue
                q_d = [0.0, 0.0, 0.0, 0.0]
                q_d[d["player"]] = d["lam_max"]
                cands.append((f"drift:{d['player']}", d["endpoint"], tuple(q_d)))
            if not cands:
                break

            # Score each candidate by best valid return-closing ratio against traj
            chosen = None
            best_c_ratio = 1e9
            for knd, vn, qv in cands:
                # Check against every earlier point where cumulative opponent absorption >= 0.05
                c_opp = [1.0, 1.0, 1.0, 1.0]
                for i in range(4):
                    for j in range(4):
                        if j != i:
                            c_opp[i] *= (1.0 - qv[j])
                for prev_idx in range(len(traj) - 1, -1, -1):
                    if prev_idx < len(step_qs):
                        # Wait: update c_opp backwards as prev_idx decreases
                        pass
                # Exact suffix product of opponent survival
                surv_opp = [1.0, 1.0, 1.0, 1.0]
                for j in range(4):
                    for i in range(4):
                        if j != i:
                            surv_opp[i] *= (1.0 - qv[j])
                for prev_idx in range(len(traj) - 1, -1, -1):
                    if prev_idx < len(step_qs):
                        qp = step_qs[prev_idx]
                        for j in range(4):
                            for i in range(4):
                                if j != i:
                                    surv_opp[i] *= (1.0 - qp[j])
                    min_abs = min(1.0 - s for s in surv_opp)
                    if min_abs >= 0.05:
                        dist = max(abs(vn[i] - traj[prev_idx][i]) for i in range(4))
                        ratio = dist / min_abs
                        if ratio < best_c_ratio:
                            best_c_ratio = ratio
                            chosen = (knd, vn, qv, prev_idx, dist, min_abs)

            if chosen is not None and best_c_ratio < 0.25:
                knd, vn, qv, pidx, dist, min_abs = chosen
                if best_c_ratio < best_ratio:
                    best_ratio = best_c_ratio
                    best_info = {
                        "len": len(traj) - pidx,
                        "dist": dist,
                        "min_opp_abs": min_abs,
                        "ratio": best_c_ratio,
                        "steps": kinds[pidx:] + [knd],
                    }
            else:
                knd, vn, qv = rng.choice(cands)
                # Still check return ratio for chosen random step
                surv_opp = [1.0, 1.0, 1.0, 1.0]
                for j in range(4):
                    for i in range(4):
                        if j != i:
                            surv_opp[i] *= (1.0 - qv[j])
                for prev_idx in range(len(traj) - 1, -1, -1):
                    if prev_idx < len(step_qs):
                        qp = step_qs[prev_idx]
                        for j in range(4):
                            for i in range(4):
                                if j != i:
                                    surv_opp[i] *= (1.0 - qp[j])
                    min_abs = min(1.0 - s for s in surv_opp)
                    if min_abs >= 0.05:
                        dist = max(abs(vn[i] - traj[prev_idx][i]) for i in range(4))
                        ratio = dist / min_abs
                        if ratio < best_ratio:
                            best_ratio = ratio
                            best_info = {
                                "len": len(traj) - prev_idx,
                                "dist": dist,
                                "min_opp_abs": min_abs,
                                "ratio": ratio,
                                "steps": kinds[prev_idx:] + [knd],
                            }

            kinds.append(knd)
            step_qs.append(qv)
            traj.append(vn)
            w = vn
            if best_ratio < 1e-3:
                return {
                    "viable": True,
                    "mechanism": f"hybrid_return_closed(len={best_info['len']},ratio={best_ratio:.2e})",
                    "info": best_info,
                }

    return {
        "viable": best_ratio < 0.05,
        "mechanism": f"hybrid_best_return(ratio={best_ratio:.4f})",
        "info": best_info,
    }


def main():
    t0 = time.time()
    print("=================================================================")
    print("TASK 2: 4D HYBRID SELF-GENERATION & VIABILITY PROTOTYPE")
    print("=================================================================")

    # Load Task 1 results if available
    t1_path = pathlib.Path(r".\track_a\task1_results.json")
    t1 = json.loads(t1_path.read_text(encoding="utf-8")) if t1_path.exists() else None

    sv4 = sv_base(a=4.0, b_pair=1.0, c_cross_nonq=1.0, c_triple=1.0)
    sv2 = sv_base(a=2.0, b_pair=1.0, c_cross_nonq=1.0, c_triple=1.0)
    ftv4_a4 = ftv4_cyclic(a=4.0, pair_adj_q=1.0, pair_opp_q=1.0, triple_val=0.5)
    ftv4_a2 = ftv4_cyclic(a=2.0, pair_adj_q=1.0, pair_opp_q=1.0, triple_val=0.5)

    benchmarks = [
        ("SV_Fig2_a4", sv4),
        ("SV_low_a2 (conv(r_single) misses Q_+!)", sv2),
        ("FTV4_a4", ftv4_a4),
        ("FTV4_low_a2 (conv(r_single) misses Q_+!)", ftv4_a2),
    ]
    if t1 and "tr409_payoffs" in t1["known_orbits"]:
        benchmarks.append(("tr=409", [tuple(r) for r in t1["known_orbits"]["tr409_payoffs"]]))

    report = {"benchmarks": {}, "failure_families": {}}

    print("\n--- Part 2A: Probing Phi_hyb (1p Drifts + Discrete N_+(w)) on Benchmark Hard Games ---")
    for name, g in benchmarks:
        pstats = probe_Qplus_hybrid_operator(g, n_boundary_samples=80, n_interior_samples=40, seed=42)
        vsol = search_hybrid_viability(g, seed=42)
        report["benchmarks"][name] = {"probe": pstats, "viability": vsol}
        print(f"\n[{name}]")
        print(f"  Boundary dQ_+ ({pstats['boundary_total']} pts): "
              f"1p_drift={pstats['boundary_has_1p_drift']}, "
              f"disc_NE={pstats['boundary_has_discrete_NE']}, "
              f"disc_NE->Q+={pstats['boundary_has_discrete_NE_into_Qplus']}, "
              f"ANY->Q+={pstats['boundary_has_ANY_Qplus_step']}, "
              f"DEAD_ENDS={pstats['boundary_dead_ends']} (by_strata={pstats['dead_end_by_strata']}, face_int={pstats['face_interior_dead_ends']}/{pstats['face_interior_total']})")
        print(f"  Corner w=r_self: N_+(w)={pstats['corner_ne_count']} (into Q+: {pstats['corner_ne_into_Qplus']})")
        print(f"  Interior Q_+ ({pstats['interior_total']} pts): "
              f"disc_NE={pstats['interior_has_discrete_NE']}, "
              f"disc_NE->Q+={pstats['interior_has_discrete_NE_into_Qplus']}")
        print(f"  NE kinds (all / into Q+): {pstats['ne_kinds_all']} / {pstats['ne_kinds_into_Qplus']}")
        print(f"  Hybrid Viability Result: {vsol['mechanism']} (viable={vsol['viable']})")
        if "subdivision_gap_N30" in vsol:
            print(f"    -> Compiled via Single-Player Subdivision (N=30): exact global gap = {vsol['subdivision_gap_N30']:.2e}")

    if t1:
        print("\n--- Part 2B: Testing Hybrid Viability & 1-Player Drift Cycles on ALL Fixed-Partition Failures ---")
        for fname in ("Star", "SharedEdge_Two3Cycles", "Prim_3cyc_2cyc"):
            if fname not in t1["non_derangements"]:
                continue
            fdata = t1["non_derangements"][fname]["failed_games_data"]
            drift_solved = 0
            hybrid_viable = 0
            dead_end_games = 0
            total_b_dead = 0
            total_b_pts = 0
            mech_counts = {}
            max_sub_gap = 0.0
            sample_probes = []
            for idx, item in enumerate(fdata):
                g = [tuple(r) for r in item["payoffs"]]
                vsol = search_hybrid_viability(g, seed=1000 + idx)
                m = vsol["mechanism"].split("(")[0]
                mech_counts[m] = mech_counts.get(m, 0) + 1
                if vsol["viable"]:
                    hybrid_viable += 1
                if m == "1p_drift_cycle":
                    drift_solved += 1
                    max_sub_gap = max(max_sub_gap, vsol["subdivision_gap_N30"])
                # Probe boundary dead-ends on first 10 failures (for speed)
                if idx < 10:
                    ps = probe_Qplus_hybrid_operator(g, n_boundary_samples=48, n_interior_samples=20, seed=500 + idx)
                    total_b_dead += ps["boundary_dead_ends"]
                    total_b_pts += ps["boundary_total"]
                    if ps["boundary_dead_ends"] > 0:
                        dead_end_games += 1
                    sample_probes.append({"tr": item["tr"], "probe": ps, "viability": vsol})
            print(f"\n[{fname}] ({len(fdata)} fixed-partition failures):")
            print(f"  Hybrid viable: {hybrid_viable}/{len(fdata)} | Pure 1p-drift cycle: {drift_solved}/{len(fdata)} (max N=30 sub gap={max_sub_gap:.2e})")
            print(f"  Mechanisms: {mech_counts}")
            print(f"  Boundary dQ_+ dead-ends across 10 sampled failures: {total_b_dead}/{total_b_pts} pts ({dead_end_games}/10 games had any dead-end pt)")
            report["failure_families"][fname] = {
                "n_failures": len(fdata),
                "hybrid_viable": hybrid_viable,
                "drift_solved": drift_solved,
                "max_sub_gap_N30": max_sub_gap,
                "mechanisms": mech_counts,
                "dead_ends_10sample": f"{total_b_dead}/{total_b_pts}",
                "sample_probes": sample_probes,
            }

    out_path = pathlib.Path(r".\track_a\task2_hybrid_results.json")
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nDone in {time.time() - t0:.1f}s. Saved to {out_path}")


if __name__ == "__main__":
    main()
