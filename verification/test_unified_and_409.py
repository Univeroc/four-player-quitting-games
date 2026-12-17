"""Three sharp investigations toward the general 4-player (and n-player) quitting game problem:

1. Verify the Unified Equal-Cycle Cone Theorem (r disjoint L-cycles, n = r*L, period K = L):
   - n=4, r=1, L=4 (general asymmetric 4-cycle, K=4)
   - n=6, r=2, L=3 (two disjoint 3-cycles, K=3)
   - n=6, r=3, L=2 (three disjoint 2-cycles, K=2)
2. Solve tr=409 (the single hardest off-phase exception out of 387 SV4 perturbations)
   using full 8-variable Period-2 Bellman active-set Newton / projected fixed point!
3. Classify ALL 4-vertex digraphs with min out-degree >= 1 to see which 4-player Q-matrix
   structures remain outside derangements (r=1,L=4 and r=2,L=2)!
"""
import itertools
import math
import random

from scan_4p_hard_games import has_pure_eq, has_single_quitter_deterrence_eq, period_K_gap_fast
from scan_4p_sinkfree import sv_base
from newton_period2_sv import newton_solve_p2


# ---------- PART 1: Unified n = r * L Equal-Cycle Cone Theorem Test ----------

def solve_linear(A, b):
    n = len(b)
    M = [A[i][:] + [b[i]] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-14:
            return None
        M[col], M[piv] = M[piv], M[col]
        d = M[col][col]
        for j in range(col, n + 1):
            M[col][j] /= d
        for r in range(n):
            if r != col:
                f = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= f * M[col][j]
    return [M[i][n] for i in range(n)]


def period_K_eval_general(n, payoffs, P):
    """Exact period-K evaluation for arbitrary n players and period K."""
    K = len(P[0])
    # Active players per phase (much faster when sparse!)
    active = [[i for i in range(n) if P[i][k] > 0.0] for k in range(K)]
    c = [1.0] * K
    stage_pay = [[0.0] * n for _ in range(K)]
    for k in range(K):
        act = active[k]
        for bits in range(1 << len(act)):
            mask = 0
            prob = 1.0
            for idx, i in enumerate(act):
                if bits & (1 << idx):
                    mask |= (1 << i)
                    prob *= P[i][k]
                else:
                    prob *= (1.0 - P[i][k])
            if mask == 0:
                c[k] = prob
            else:
                r = payoffs[mask]
                for i in range(n):
                    stage_pay[k][i] += prob * r[i]
    c_tot = 1.0
    for ck in c:
        c_tot *= ck
    V = [[0.0] * n for _ in range(K)]
    inv = 1.0 / (1.0 - c_tot)
    for k in range(K):
        for i in range(n):
            num = 0.0
            surv = 1.0
            for step in range(K):
                ph = (k + step) % K
                num += surv * stage_pay[ph][i]
                surv *= c[ph]
            V[k][i] = num * inv

    max_gap = 0.0
    for i in range(n):
        co = [1.0] * K
        rc = [0.0] * K
        rq = [0.0] * K
        bi = 1 << i
        for k in range(K):
            opp = [j for j in active[k] if j != i]
            for bits in range(1 << len(opp)):
                om = 0
                prob = 1.0
                for idx, j in enumerate(opp):
                    if bits & (1 << idx):
                        om |= (1 << j)
                        prob *= P[j][k]
                    else:
                        prob *= (1.0 - P[j][k])
                rq[k] += prob * payoffs[om | bi][i]
                if om == 0:
                    co[k] = prob
                else:
                    rc[k] += prob * payoffs[om][i]
        co_tot = 1.0
        for ck in co:
            co_tot *= ck
        inv_o = 1.0 / (1.0 - co_tot)
        val_inf = []
        for k in range(K):
            num = 0.0
            surv = 1.0
            for step in range(K):
                ph = (k + step) % K
                num += surv * rc[ph]
                surv *= co[ph]
            val_inf.append(num * inv_o)
        v = [max(rq[k], val_inf[k]) for k in range(K)]
        for _ in range(K):
            for k in range(K):
                cand = rc[k] + co[k] * v[(k + 1) % K]
                if cand > v[k]:
                    v[k] = cand
        for k in range(K):
            g = v[k] - V[k][i]
            if g > max_gap:
                max_gap = g
    return max_gap


def test_equal_cycle_family(r_cycles, L_len, n_games=100, seed=42):
    """Test Unified Equal-Cycle Cone Theorem on n = r_cycles * L_len players, period K = L_len.
    Cycle a (0..r-1) has players [a*L + 0, ..., a*L + L - 1].
    Player i = a*L + ph is active ONLY in phase ph, and wants favorite pi(i) = a*L + (ph - 1) mod L to quit!
    (So in phase ph, active set is A_ph = {a*L + ph : a = 0..r-1}; notice player i's favorite pi(i) is in phase ph-1,
    which is the LAST phase reached after i continues at phase ph!)
    Wait: check direction!
    - For L=2: ph-1 == ph+1 (mod 2), same!
    - For L=4 (FTV-4): player i wants predecessor i-1 (phase ph-1), which comes LAST (after phases ph+1, ph+2),
      so V_i(ph+1) = r_i({i}) < V_i(ph+2) < V_i(ph+3) — INCREASING towards favorite!
    """
    n = r_cycles * L_len
    K = L_len
    rng = random.Random(seed)
    phase_of = [i % L_len for i in range(n)]
    fav_of = [(i // L_len) * L_len + ((i - 1) % L_len) for i in range(n)]
    act_in_phase = [[a * L_len + ph for a in range(r_cycles)] for ph in range(K)]

    solved = 0
    max_gap_all = 0.0

    for tr in range(n_games):
        payoffs = [[0.0] * n for _ in range(1 << n)]
        r_self = [rng.uniform(0.8, 2.5) for _ in range(n)]
        for i in range(n):
            payoffs[1 << i][i] = r_self[i]
            others = [k for k in range(n) if k != i and k != fav_of[i]]
            c_sum = 0.0
            for k in others:
                val = r_self[i] - rng.uniform(0.2, 2.0)
                payoffs[1 << k][i] = val
                c_sum += val
            # Row-sum M*1 < 0 => r_i({fav}) + sum_{others} r_i({k}) > (n-1)*r_i({i})
            min_fav = max(r_self[i] + 0.3, (n - 1) * r_self[i] - c_sum + 0.4)
            payoffs[1 << fav_of[i]][i] = min_fav + rng.uniform(0.0, 4.0)

        # Multi-player payoffs:
        # - Pure co-phase subsets (subset of act_in_phase[ph] containing i): r_i >= r_i({i}) (for A1' & A4)
        # - Off-phase subsets containing i (subset of {i} U act_in_phase[ph'] for ph' != phase_of[i]): r_i <= r_i({i})
        # - All other entries: ARBITRARY in [-4, 4]!
        for mask in range(1, 1 << n):
            if bin(mask).count("1") == 1:
                continue
            members = [j for j in range(n) if mask & (1 << j)]
            phases_hit = {phase_of[j] for j in members}
            for i in range(n):
                if not (mask & (1 << i)):
                    payoffs[mask][i] = rng.uniform(-3.0, 3.0)
                elif len(phases_hit) == 1:
                    # Co-phase collision: >= r_i({i})
                    payoffs[mask][i] = r_self[i] + rng.uniform(0.0, 1.5)
                else:
                    # Off-phase collision: <= r_i({i})
                    payoffs[mask][i] = r_self[i] - rng.uniform(0.0, 3.0)

        # Build exact n-variable indifference system F_i(x) = 0 (active-phase indifference)
        def residuals(x):
            # P[i][phase_of[i]] = 1 - x[i], else 0
            # For each phase ph, compute survival c[ph] and stage_pay[ph][i]
            c = [1.0] * K
            sp = [[0.0] * n for _ in range(K)]
            for ph in range(K):
                act = act_in_phase[ph]
                for bits in range(1 << len(act)):
                    mask = 0
                    prob = 1.0
                    for idx, j in enumerate(act):
                        if bits & (1 << idx):
                            mask |= (1 << j)
                            prob *= (1.0 - x[j])
                        else:
                            prob *= x[j]
                    if mask == 0:
                        c[ph] = prob
                    else:
                        r = payoffs[mask]
                        for i in range(n):
                            sp[ph][i] += prob * r[i]
            res = [0.0] * n
            for i in range(n):
                ph0 = phase_of[i]
                bi = 1 << i
                # On ph0, compute co-phase opp survival, opp-only absorption, and i's immediate-quit payoff u_i
                opp0 = [j for j in act_in_phase[ph0] if j != i]
                c_opp0 = 1.0
                r_opp0 = 0.0
                u_i = 0.0
                for bits in range(1 << len(opp0)):
                    om = 0
                    prob = 1.0
                    for idx, j in enumerate(opp0):
                        if bits & (1 << idx):
                            om |= (1 << j)
                            prob *= (1.0 - x[j])
                        else:
                            prob *= x[j]
                    u_i += prob * payoffs[om | bi][i]
                    if om == 0:
                        c_opp0 = prob
                    else:
                        r_opp0 += prob * payoffs[om][i]
                # If i continues at ph0, total payoff before returning to ph0 is:
                # r_opp0 + c_opp0 * sum_{s=1}^{K-1} (prod_{m=1}^{s-1} c[ph0+m]) * sp[ph0+s][i] + (c_opp0 * prod_{s=1}^{K-1} c[ph0+s]) * u_i
                acc = r_opp0
                surv = c_opp0
                for s in range(1, K):
                    ph = (ph0 + s) % K
                    acc += surv * sp[ph][i]
                    surv *= c[ph]
                res[i] = (1.0 - surv) * u_i - acc
            return res

        # Newton solve on (0, 1)^n
        sol_x = None
        for st in range(15):
            x = [0.75] * n if st == 0 else [rng.uniform(0.2, 0.95) for _ in range(n)]
            for _ in range(45):
                f = residuals(x)
                norm = max(abs(v) for v in f)
                if norm < 1e-12:
                    break
                J = [[0.0] * n for _ in range(n)]
                eps = 1e-7
                for col in range(n):
                    xp = x[:]
                    xp[col] += eps
                    fp = residuals(xp)
                    for row in range(n):
                        J[row][col] = (fp[row] - f[row]) / eps
                dx = solve_linear(J, [-v for v in f])
                if dx is None:
                    break
                alpha = 1.0
                while alpha > 1e-4:
                    xn = [x[k] + alpha * dx[k] for k in range(n)]
                    if all(1e-6 < v < 1.0 - 1e-6 for v in xn):
                        fn = residuals(xn)
                        if max(abs(v) for v in fn) < norm or alpha < 0.05:
                            x = xn
                            break
                    alpha *= 0.5
                else:
                    break
            f = residuals(x)
            if max(abs(v) for v in f) < 1e-10 and all(1e-5 < v < 1.0 - 1e-5 for v in x):
                sol_x = x
                break
        assert sol_x is not None, f"Failed root for r={r_cycles}, L={L_len}, tr={tr}"
        P = [[0.0] * K for _ in range(n)]
        for i in range(n):
            P[i][phase_of[i]] = 1.0 - sol_x[i]
        gap = period_K_eval_general(n, payoffs, P)
        assert gap < 1e-10, f"Off-phase IC failed for r={r_cycles}, L={L_len}, tr={tr}: gap={gap}"
        solved += 1
        max_gap_all = max(max_gap_all, gap)

    print(f"PASS Unified Cone Theorem (r={r_cycles} cycles x L={L_len}, n={n}, K={K}): "
          f"{solved}/{n_games} (100%) exact 0-eq, max_gap={max_gap_all:.2e}", flush=True)


# ---------- PART 2: Crack tr=409 with full 8D Period-2 projected Bellman / active-set ----------

def crack_tr409():
    sv4 = sv_base(a=4.0, b_pair=1.0, c_cross_nonq=1.0, c_triple=1.0)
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
        if has_pure_eq(g)[0] or has_single_quitter_deterrence_eq(g)[0]:
            continue
        if tr == 409:
            g409 = g
            break

    # Compute exact Bellman incentives Delta_{i,k}(P) for full 8D P in [0,1]^{4x2}
    def bellman_incentives(payoffs, P):
        K = 2
        c = [0.0, 0.0]
        sp = [[0.0] * 4 for _ in range(2)]
        co = [[0.0] * 2 for _ in range(4)]
        rc = [[0.0] * 2 for _ in range(4)]
        rq = [[0.0] * 2 for _ in range(4)]
        for k in range(2):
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
            for i in range(4):
                others = [j for j in range(4) if j != i]
                bi = 1 << i
                co[i][k] = qs[others[0]] * qs[others[1]] * qs[others[2]]
                for bits in range(8):
                    om = 0
                    pr = 1.0
                    for idx, j in enumerate(others):
                        if bits & (1 << idx):
                            om |= (1 << j)
                            pr *= ps[j]
                        else:
                            pr *= qs[j]
                    rq[i][k] += pr * payoffs[om | bi][i]
                    if om != 0:
                        rc[i][k] += pr * payoffs[om][i]
        c_tot = c[0] * c[1]
        V = [[0.0] * 4 for _ in range(2)]
        for k in range(2):
            k2 = 1 - k
            for i in range(4):
                V[k][i] = (sp[k][i] + c[k] * sp[k2][i]) / (1.0 - c_tot)
        delta = [[0.0, 0.0] for _ in range(4)]
        for i in range(4):
            for k in range(2):
                k2 = 1 - k
                delta[i][k] = rq[i][k] - (rc[i][k] + co[i][k] * V[k2][i])
        return delta

    # Try projected Bellman iteration + active-set Newton on subsets of the 8 coordinates!
    s13 = newton_solve_p2(g409, "13_24", n_starts=20, seed=409)
    P = [row[:] for row in s13[2]]
    d = bellman_incentives(g409, P)
    print("\n=== Cracking tr=409 (full 8D Period-2) ===", flush=True)
    print("At 13_24 root, Bellman incentives delta[i][k]:", [[round(v, 5) for v in r] for r in d], flush=True)

    # Active-set Newton: try activating subsets of off-phase vars that have positive incentive!
    best_gap = 1e9
    best_P = None
    # Enumerate subsets of the 4 off-phase coordinates (16 subsets!)
    off_coords = [(0, 1), (1, 0), (2, 1), (3, 0)]
    on_coords = [(0, 0), (1, 1), (2, 0), (3, 1)]
    for sub in range(1, 16):
        act = on_coords + [off_coords[b] for b in range(4) if sub & (1 << b)]
        dim = len(act)
        # Initialize from alternating root with small positive values on newly activated coords
        y = [P[i][k] if (i, k) in on_coords else 0.03 for (i, k) in act]
        for _ in range(60):
            Pcur = [[0.0, 0.0] for _ in range(4)]
            for idx, (i, k) in enumerate(act):
                Pcur[i][k] = y[idx]
            del_cur = bellman_incentives(g409, Pcur)
            f = [del_cur[i][k] for (i, k) in act]
            norm = max(abs(v) for v in f)
            if norm < 1e-13:
                break
            J = [[0.0] * dim for _ in range(dim)]
            eps = 1e-7
            for col in range(dim):
                yp = y[:]
                yp[col] += eps
                Pp = [[0.0, 0.0] for _ in range(4)]
                for idx, (i, k) in enumerate(act):
                    Pp[i][k] = yp[idx]
                dp = bellman_incentives(g409, Pp)
                for row, (i, k) in enumerate(act):
                    J[row][col] = (dp[i][k] - f[row]) / eps
            dy = solve_linear(J, [-v for v in f])
            if dy is None:
                break
            alpha = 1.0
            while alpha > 1e-4:
                yn = [y[idx] + alpha * dy[idx] for idx in range(dim)]
                if all(1e-7 < v < 1.0 - 1e-7 for v in yn):
                    Pn = [[0.0, 0.0] for _ in range(4)]
                    for idx, (i, k) in enumerate(act):
                        Pn[i][k] = yn[idx]
                    dn = bellman_incentives(g409, Pn)
                    fn = [dn[i][k] for (i, k) in act]
                    if max(abs(v) for v in fn) < norm or alpha < 0.05:
                        y = yn
                        break
                alpha *= 0.5
            else:
                break
        Pcur = [[0.0, 0.0] for _ in range(4)]
        for idx, (i, k) in enumerate(act):
            Pcur[i][k] = y[idx]
        gap = period_K_gap_fast(g409, Pcur, all_phases=True)
        if gap < best_gap:
            best_gap = gap
            best_P = [r[:] for r in Pcur]
            best_act = act
    print(f"tr=409 8D active-set Newton result: best_gap={best_gap:.2e}, active={best_act}", flush=True)
    print(f"  P={[[round(v, 6) for v in r] for r in best_P]}", flush=True)


# ---------- PART 3: Enumerate ALL 4-vertex digraphs with min out-degree >= 1 ----------

def classify_4_vertex_digraphs():
    """Classify all non-isomorphic simple digraphs on 4 vertices with min out-degree >= 1,
    checking which contain a spanning derangement (2x2 or 4-cycle) vs which have a 3-cycle + tail
    vs which have a 2-cycle + 2 tails!"""
    # Edges: 12 directed edges (i -> j, i != j)
    edges = [(i, j) for i in range(4) for j in range(4) if i != j]
    perms = list(itertools.permutations(range(4)))

    def canon(mask):
        best = mask
        for p in perms:
            m2 = 0
            for idx, (i, j) in enumerate(edges):
                if mask & (1 << idx):
                    ni, nj = p[i], p[j]
                    nidx = edges.index((ni, nj))
                    m2 |= (1 << nidx)
            if m2 < best:
                best = m2
        return best

    seen = set()
    has_derang = 0
    no_derang_graphs = []
    for mask in range(1 << 12):
        # Check out-degree >= 1 for all 4 vertices
        adj = [set() for _ in range(4)]
        for idx, (i, j) in enumerate(edges):
            if mask & (1 << idx):
                adj[i].add(j)
        if any(len(adj[i]) == 0 for i in range(4)):
            continue
        c = canon(mask)
        if c in seen:
            continue
        seen.add(c)
        # Check if digraph contains ANY spanning derangement (4-cycle or 2 disjoint 2-cycles)
        found_d = False
        for p in perms:
            if all(p[i] != i and p[i] in adj[i] for i in range(4)):
                found_d = True
                break
        if found_d:
            has_derang += 1
        else:
            # Classify sink SCCs of this digraph
            no_derang_graphs.append((c, [sorted(adj[i]) for i in range(4)]))

    print(f"\n=== Complete classification of 4-vertex digraphs (min out-degree >= 1) ===", flush=True)
    print(f"Total non-isomorphic digraphs on 4 vertices (all out-deg >= 1): {len(seen)}", flush=True)
    print(f"  Contain a spanning derangement (4-cycle or 2x2 cycles):        {has_derang}", flush=True)
    print(f"  NO spanning derangement (necessarily have a sink SCC of size 2 or 3!): {len(no_derang_graphs)}", flush=True)
    # Verify EVERY graph without a spanning derangement has a closed subset S of size 2 or 3!
    all_have_closed_sub = True
    for _, adj in no_derang_graphs:
        closed_sub = False
        for sz in (2, 3):
            for S in itertools.combinations(range(4), sz):
                Sset = set(S)
                if all(set(adj[i]).issubset(Sset) for i in Sset):
                    closed_sub = True
                    break
            if closed_sub:
                break
        if not closed_sub:
            all_have_closed_sub = False
            print("  EXCEPTION (no closed subgame of size 2 or 3!):", adj)
    print(f"  Every non-derangement digraph has a closed 2- or 3-player subgame? {all_have_closed_sub}", flush=True)


if __name__ == "__main__":
    test_equal_cycle_family(r_cycles=1, L_len=4, n_games=100, seed=101)
    test_equal_cycle_family(r_cycles=2, L_len=2, n_games=100, seed=102)
    test_equal_cycle_family(r_cycles=2, L_len=3, n_games=40, seed=103)
    test_equal_cycle_family(r_cycles=3, L_len=2, n_games=40, seed=104)
    crack_tr409()
    classify_4_vertex_digraphs()
