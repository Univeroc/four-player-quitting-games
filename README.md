# Uniform Approximate Equilibria in Four-Player and General Quitting Games

**Preprint, Lean 4.14.0 Kernel Formalization, and 45-Check Machine-Verification Suite**

Companion repository to the working preprint:

> *Uniform Approximate Equilibria in Four-Player and General Quitting Games: Graph Reductions, Dynamic-Floor Existence Theorems, Multistate Cycle Lifts, and Smooth Dual Obstructions* ([`paper/main.pdf`](paper/main.pdf))

---

## Main Results

1. **Structural Dimension & 218-Digraph Reduction (Section 2)**
   - **Dense Finite Compression (`thm:dense-compression`)**: Lossless horizon halving from $2nm$ to $nm$ for discretized independent quitting strategies and sharpened finite-horizon error bound $G^T(\nu) \le G(\nu) + \frac{2\Delta(H-1)}{T}$.
   - **Dimension Reduction (`thm:sp1-dim`)**: Every finite $n$-player quitting game ($n \ge 2$) with at most three vulnerable players ($|I| \le 3$) unconditionally admits an ordinary uniform equilibrium payoff ($d_*(\Gamma) = 0$), giving a self-contained elementary proof of Solan's three-player theorem.
   - **Complete Four-Player Classification (`thm:sp1-218`)**: Exhaustive audit of all $218$ four-player zero-diagonal singleton-sign digraph isomorphism classes: **$197 / 218$ ($90.4\%$)** close unconditionally regardless of multi-player collision payoffs.
   - **Residual Sharpness (`thm:sp52a-nonsc` + Remark)**: **$21 / 21$** residual classes (all $12$ non-strongly-connected and all $9$ strongly connected classes, including code~$694$) admit exact rational games with no extinction, no stationary equilibrium (exact tensor Bernstein subdivision + native Z3 `unsat`), and no expanding continuous single-actor drift.

2. **All-$n$ Existence Ladder & Multistate Cycle Lift (Sections 3–4)**
   - **Condition `(A)` & Positive-Index Criterion `(P)` (`thm:condA-critP`)**
   - **Protected-Player Theorem (`thm:sp33-ext`)**: Arbitrary protected subset $B \subseteq N$ with $m_b \ge s_b$ under uniform condition `(U)` (no acyclicity required).
   - **Dynamic-Floor, Closed Upper-Set & Polyhedral Half-Space Existence Theorems (`thm:wave4a-dynfloor`, `thm:upper-set`, `thm:polyhedral-halfspace`, `thm:core4-open-ball`, `thm:graph694-open-ball`, `thm:open-595-family`)**: Successive floor lifts $f^0 \le \dots \le f^p \le s$, arbitrary closed upper-set invariance, and an explicit all-$n$ **polyhedral half-space criterion** via $\sum_i w_i(Q_i-s_i)=\sum_A P_q(A)c_A(w)$ closing **full-dimensional $60$-parameter open existence balls across all three residual structural archetypes**: non-SC Graph~$595$, strongly connected flagship `Core4` (Graph~$625$, `65` interval Bernstein boxes, defeating all rectangular Wave 4A chains and all six pairwise disjunctive upper sets), and the unique mutual-pair lone-actor bottleneck Graph~$694$ (SC with derangement, `1,873` interval Bernstein boxes, pure ceilings $< H(y^*)$ on all 4 players, uniform bonus $> 1/16$) — every game having **no extinction, no stationary equilibrium, no expanding continuous drift**, all $m_i < s_i$, and mutual pair bonus, yet satisfying $d_* = 0$ unconditionally.
   - **Periodic Return Equations, Vertex-Only Miranda Corner Theorem & Code~$660$ Separation (`thm:return-schedule`)**: Eliminates continuation variables for arbitrary periodic mixing schedules ($G_k \le 2R(\max_i \prod_t d_{it})^k \to 0 \implies d_* = 0$), gives a multi-affine **vertex-only Miranda corner certificate** for arbitrary pair schedules, leaves **$40$ of $48$ collision entries arbitrary across every one of the $218$ sign classes** with full-dimensional open balls in every generic singleton fiber, and certifies an exact period-$2$ witness on residual **Code~$660$** (zero extinction, zero stationary in `335` exact Bernstein nodes) **strictly defeating Subgame Lifting (all 14 subcoalitions), SP3.3, all Wave 4A rectangular chains, AND every Wave 8B polyhedral half-space** (paired with an honest Z3 obstruction to two-pair cycles on `593`/`594`/`660`).
   - **Kal'tsit Theorem III (`thm:kaltsit-3`, All-$n$ Hybrid Jump-Drift Closure & Full-Dimensional Existence)**: Establishes horizon-independent contraction $G \le R\varepsilon + Rc_*^m + R\rho^m \le R\varepsilon + 2R\rho^m \to 0 \implies d_* = 0$ for arbitrary hybrid cycles of Nash jumps and continuous drift arcs, exact drift & collision-payoff projection (1-scalar reduction on `660`), and full-dimensional nonzero-degree ($\pm 1$) existence across **every strict singleton class (all 218 classes)** for every jump support of size $k \ge 3$.
   - **Kal'tsit Theorem IV (`thm:kaltsit-4`, 60D Core4 Hybrid Witness Defeating All Prior Criteria)**: Flagship rational `Core4` (Graph~$625$) hybrid witness `GOOD` (jump $q=(1/5,2/3,2/9,0)$ + 3 pure drift legs `1, 2, 0`) and centered $60$-dimensional open ball of radius $10^{-12}$ simultaneously defeating extinction (`4x` Z3 `UNSAT`), stationary equilibrium (`381` Bernstein nodes), expanding drift, Subgame Lifting, Condition `(A)`, static SP3.3, all rectangular chains, **even the general compatible closed upper-set criterion (`thm:upper-set`)**, every polyhedral half-space (`thm:polyhedral-halfspace`), and all complementary alternating-pair schedules.
   - **Kal'tsit Theorem V (`thm:kaltsit-5`, Negative-Continuation Adjacent-Macroscopic-Jump Necessity on `625` & `660`)**: Certified zero-extinction (`4x` Z3 `UNSAT` each), zero-stationary (`195` & `381` Bernstein nodes), zero-drift tables `B625` and `B660` where NO simultaneous Nash jump connects two nonnegative continuations, proving every sufficiently good finite independent word must traverse a uniformly negative continuation ($u_i \le -\delta < 0$) between two adjacent macroscopic actions within bounded survival time (yet both tables admit exact adjacent two-jump equilibria, $d_* = 0$).
   - **Kal'tsit Theorem VII (`thm:kaltsit-7`, All-$n$ Negative-Region Signed-Graph Viability & 60D Open Negative-Cut Balls on `625` & `660`)**: Overcomes the negative-cut barrier by establishing an all-$n$ (and multistate) backward-viability existence theorem on compact regions avoiding $Q_+$ and lone-actor equilibria under no-extinction (no upper-set monotonicity, no perturbation, no periodicity, exponential rate $G(W_H) \le 2R(1-\rho_0)^H \to 0$), and upgrades both `B625` and `B660` to full-dimensional **$60$-parameter open balls ($\varepsilon = 10^{-8}$)** where negative-cut necessity and strict signed-parallelepiped contraction ($\|P^{-1}DF_2P\|_\infty \le 0.7596$ / $0.9163 < 1$, two-step opponent survival $\le 0.1260 < 1$) hold simultaneously.
   - **Kal'tsit Theorem VIII (`thm:kaltsit-8`, All-$n$ Negative-Collision Maximal-Activity Selection, Total-Hazard Reduction, $\mathcal{Z}_3$ Boundary Excitation & Sharpness)**: Drops zero-freeness from compact negative-cut viability and proves under negative participant collisions ($r_i(S)\le-\delta<0$) plus no forced-quit equilibrium an all-$n$ maximal-activity selection that eliminates all lone-actor leaks automatically, reduces opponent hazard to scalar total hazard ($\sum H \le C_0 + C_1 \min_i \sum h_i$), excludes all boundary limits with $\le 2$ zero coordinates by Nash index theory, and proves $d_* = 0$ under robust boundary excitation `(BE)` on $\mathcal{Z}_3$; paired with complete sharpness counterexamples on classes `660` and `625` (nonnegative quit-security trapping $T(K)\subseteq Q_+$, plus unique locally contracting finite-hazard orbits converging to $0$ and $(0,0,0,1)$ despite bounded continuous drift).
   - **Kal'tsit Theorem IX (`thm:kaltsit-9`, Six-Way Class `660` Separation & 60D Open Ball `TRUE_SUPER660`)**: Proves subgame lifting fails on every strict class `660` game and certifies a full-dimensional **$60$-parameter open ball ($\varepsilon = 10^{-9}$)** around `TRUE_SUPER660` defeating extinction (`4x` Z3), stationarity (`713` Bernstein nodes), lifting, Condition `(A)`, SP3.3, all Wave 8B half-spaces, all $Q_+\to Q_+$ jumps, all 1-jump+drift hybrid cycles, **and all three complementary alternating-pair cycles even in negative-cut** (`6x` Z3 `UNSAT`), yet closing via a super-contractive **Period-6 multi-support negative-cut limit cycle** (`17`-var `DualIval` Newton-Kantorovich, one-period opponent survival $\le 0.1205 < 1$).
   - **Kal'tsit Theorem XII (`thm:kaltsit-12`, Uniform Small-Step Hazard Bound, Global Macroscopic Recurrence Equivalence & Coexisting Periodic Escapes)**: Proves under bounded continuous drift alone a uniform small-step hazard bound $\sum H(q^t)\le C_\rho$, establishes the exact five-way equivalence among $H_{\sup}=\infty$, unbounded macroscopic stages, non-nilpotency of $\mathcal{R}_\rho=\mathcal{L}_\rho\circ\mathcal{S}_\rho^*$, nonexistence of a bounded global hazard potential $V(y)\ge H(q)+V(F(q,y))$, and nonexistence of a bounded integer rank $J$ (with an invariant-measure criterion), and certifies exact coexisting global periodic escapes for both locally attracting sharpness counterexamples on classes `660` (period-$4$ outside $Q_+$, all opponent survivals $1/64$) and `625` (period-$3$ passing through $Q_+$, survivals $(3/5,2/3,5/8,1/2)$).
   - **Small-Coalition Subgame Lifting (`thm:subgame-lift`)**: Lifts any solvable subcoalition $S \subsetneq N$ (in particular $|S| \le 3$) to $d_*(\Gamma) = 0$ under outsider deterrence, regardless of internal collisions.
   - **Multistate Retry-Cycle Upper-Set & Polyhedral Lifts (`thm:sp71-cycle`, `thm:multistate-upper-set`, `thm:multistate-polyhedral`)**: Lifts closed upper-set chains and multiplicative-retry polyhedral half-space criteria (via exact convex decomposition $Q_i^k(q,y_i)=\alpha_i^k(q)R_i^{k,\mathrm{abs}}(\tilde q^k)+(1-\alpha_i^k(q))y_i$ and automatic empty-visit upper-set invariance) to $d$-phase deterministic retry cycles and finite transient-to-cycle Markov kernels without external stopping theorems, strictly separated from static and rectangular phase chains on a two-phase retry game (`thm:open-595-family`).
   - **Fixed-Prefix Criterion (`thm:fixed-prefix`)**, **Schur-Complement Local Support-Switching Lemma (`thm:sp41-switch`)**, **Core4 Unbounded-$a$ Bridge (`thm:core4-unbounded`)**, **`HF5` 8/8 Closure**, and outward-rounded corner-homoclinic returns.

3. **Smooth Dual Obstructions & Independent-Word Limits (Section 5)**
   - **Public-Signal Curvature Budget & Quadratic Barrier Exclusion (`thm:curvature-budget`, `cor:no-quad-barrier`)**: Every smooth box regret barrier $F = \theta^\top v - P$ obeys $4\gamma \le \inf_y \max_{x \in Y}(x-y)^\top M(x-y)$, forcing $\max_K[-\lambda_{\min}(D^2 F)]_+ \ge 4\gamma$ ($n=4$) and excluding **all** completeness-preserving normalized quadratic polynomial barrier certificates for four players (every normalized certificate has total degree $\ge 3$).
   - **Exact Cubic Jensen--Hessian Identity & Singleton-Hull Chord Theorem (`thm:cubic-jensen`, `thm:singleton-chord`)**: Exact $1/3$-point cubic Hessian formula, singleton-hull chord curvature beating $8m/n$ without sunspots, exclusions of all disconnected additive partitions, multiaffine polynomials, submodular negative-cubic barriers, and quadratic-plus-diagonal-cubic barriers on a Core4 interval ($497/1000 \le t \le 512/1000$), plus an exact rational mixed cubic passing every finite singleton Bellman cut on lower-face minima.
   - **Kal'tsit Theorem VI (`thm:kaltsit-6`, Universal All-$n$ Conical-Ray Unnormalized Cubic Exclusion & $C^4$ Bound Across ALL `21/21` Residual Classes)**: A **3-line pure analytic identity** using ONLY a single boundary point $z$ ($z_S = 0$, zero upper-face normalization `(U)`, zero negative coordinates, zero collisions) excludes every unnormalized cubic and forces explicit closed-form $C^4$ bounds whenever $Mp - z = \alpha(x^* - z)$ for $0 < \alpha \le 1/3$ ($\sup_{[z, x^*]}\|D^4 H\|_{\mathrm{op}} \ge 24m/(\alpha\|x^*-z\|_2^4)$) or $1/3 < \alpha \le T/(2T+1)$ (nonnegative piecewise kernel, exact constant $((3\alpha-1)T+\alpha)/24$). On central Core4 ($M_{625}^{-1} \ge 0$), this immediately covers $7a+11b+6c+6d \ge 3$ ($99.85\%$ of $[0,1]^4$, $\ge 45{,}000\,m$ at $(1/10)^4$) and $7a+11b+6c+6d \ge 2+\max_i x^*_i$ ($>99.98\%$). Exact rational verification confirms $\det(M) > 0$, $Mp > 0$, and $\max_i(Mp)_i \le 1/3$ across **all `21/21` certified residual digraph classes** (minimum witness bound $> 41.54\,m$).
   - **Kal'tsit Theorem XI (`thm:kaltsit-11`, Tightened Ray Threshold & Exact All-Integer Degree-$4$ Sharpness on Unnormalized Core4)**: Tightens the universal conical-ray threshold to $(2+r-s)(H(0)-m)\ge sm$ (excluding cubics for $s\ge 2+r$ on $[0,1]^4$ and $s\ge 2$ on all of $\R_+^4$) and proves degree four is **exact** for unnormalized Core4 via the explicit all-integer quartic $H(x)=1-2\ell(x)+10^9(P(x)-24{,}085{,}333\,abcd)$, certified by exact SOS and Young identities to obey $H\ge 893/1000>0$ on all of $\R_+^4$, $(A_jH)\ge 1$ on all four faces, and a strictly interior global minimizer in $(0,2/125)^4$ (violating `(U)` at $(1,-1,1/2,-1/2)$).
   - **Degree-$\ge 4$ Barrier Obstructions Across Three Strongly Connected Residual Classes (`thm:core4-degree4`, `thm:core4-collision-deg4`, `thm:sc670-bare-deg4`, `thm:sc755-jump-deg4`)**:
     - *Central Core4 (Graph~$625$, $|t-1/2|\le 10^{-16}$)*: five exact integer SOS certificates (`3,500` rational equations, `6,001` positive-definite Gram matrices) exclude **every** $35$-monomial cubic with an interior/stationary minimum under lower-face singleton PDEs and upper-face normalization (forcing total degree $\ge 4$ regardless of collision completion, $\sup\|D_x^4 H\|_{\mathrm{op}} > m/2000$), complemented by single-collision-jump exclusions ($\|D^4 H\|_{\mathrm{op}} > 43m, 19m, 26m$) without stationarity.
     - *Unnormalized Core4 (`NO (U)`, Pure $B=[0,1]^4$, `thm:core4-unnorm-deg4`)*: removing upper-face normalization `(U)`, derivative caps, and all negative-coordinate evaluations entirely on central Core4 ($|t-1/2|\le 10^{-14}$), **50 exact integer tetrahedral SOS certificates** (`398` cube rows, `35,000` polynomial identities, pure integer arithmetic) exclude all cubics with stationary minima on $[1/4,1]^4$, $\{a+b+(c+d)/2 \ge 11/8\}$, and six boundary-reaching boxes with **$\sup_B \|D_x^4 H\|_{\mathrm{op}} > m/10$** (`200x` sharper than Wave 7A), paired with an explicit homogeneous cubic obstruction at the origin.
     - *Strongly Connected Class~$670$*: even the **bare** system `(A) + (U) + floor on B=[0,1]^4` — with **no interior minimum** and **no collision jump** — admits a `36`-row exact rational Farkas dual excluding all $35$-monomial cubics, forcing $\sup\|D_x^4 H\|_{\mathrm{op}} > 19m$, and extending via exact Neumann bounds across a full-dimensional $12$-parameter normalized singleton open ball ($\|M'-M_{670}\|_\infty \le 10^{-9}$, arbitrary $48$-parameter collisions).
     - *Strongly Connected Class~$755$*: a single collision jump ($l_2 \le -1/8$, without stationarity) admits a `36`-row exact rational Farkas dual with $\sup\|D_x^4 H\|_{\mathrm{op}} > 83m$, realized by a 2-entry modification of Wave 5's certified SC~$755$ game (`4x` native Z3 `UNSAT`, `375` exact Bernstein boxes).
   - **Independent-Word Bound & Frozen-Word Information Cost (`thm:indep-word`, `prop:nonstraddling`)**: Sharp bound $\sqrt{\pi_W(01)} + \sqrt{\pi_W(23)} \le 1$ (minimum TV distance $\sqrt{2}-1$ to a balanced pair lottery), exact frozen-word kink premium recursion, non-straddling sunspot derandomization, and a symmetric four-player strict-kink separation example ($E_0 = 0$, $J_i = 1/16 > 0$ on all four players, yet $G(W^*) = 0$).
   - **Kal'tsit Theorem I (`thm:kaltsit-1`, Block-Lottery Dependent-Rounding Purification & 1D–2D Adaptive Dichotomy)**: Horizon-independent marginal-preserving dependent rounding for common-continuation block lotteries ($G_i(W) \le b_{1,i}-u_{1,i}+4d\delta \le b_{1,i}-u_{1,i}+8n\delta$, permitting simultaneous straddling on all players at all dates, plus cyclic version), sharp $2\sqrt{2R\delta}$ product-law martingale rate, and sharp 1D vs.\ 2D adaptive-tree dichotomy refuting unrestricted small-innovation freezing with explicit $1/(16\sqrt{2})$ lower bound on every path of a four-player exact public equilibrium.
   - **Kal'tsit Theorem II (`thm:kaltsit-2`, Single-Macroscopic-Weight LCP Scheduling & 13-Class Macroscopic-Hazard Obstruction)**: Direct independent scheduling for LCP chains as the second-largest exit weight $\beta \to 0$ (arbitrary collision payoffs), paired with a bounded-window macroscopic-hazard obstruction across **13 of 21 residual digraph classes** (`594, 595, 596, 626, 660, 661, 666, 667, 741, 756, 670, 694, 757`; strict `660` under $R_0$ without genericity), proving simultaneous macroscopic weights are unavoidable in long low-seam LCP chains on those 13 classes.
   - **Kal'tsit Theorem X (`thm:kaltsit-10`, Complete $k$-Macroscopic-Weight LCP Solo-Interleaving Characterization & Sharp Product-Rule Obstruction)**: Characterizes fine-mesh independent solo-attempt realizability of any $k$-weight LCP macro-step (arbitrary collisions) via monotone complementary paths ($Aa \le w$, $(-Ba)_j da_j = 0$) and finite grid reachability $\mathcal{G}_m$, establishes global chain conversion under terminal control $P\|y_T-g\|_\infty\to 0$ (with $2^T$ necessity counterexample), completes the two-actor sign classification, and proves the sharp product-rule regret lower bound $\max_{i=1,2}\operatorname{Reg}_i \ge \frac{1}{2}\min\{|M_{12}|,|M_{21}|\} z_1 z_2 > 0$ for mutually negative macroscopic pairs even when intermediate continuations are nonnegative everywhere.

> **Honest Scope:** Unconditional general four-player existence remains open and is isolated precisely as **Reduced Open Lemma 5.1** (`Problem 6.1` in [`paper/main.pdf`](paper/main.pdf)).

---

## Repository Structure

- [`paper/`](paper/) — Self-contained pure-ASCII arXiv-ready LaTeX source (`main.tex`, Sections 1–6, `references.bib`) and compiled PDF ([`paper/main.pdf`](paper/main.pdf)).
- [`lean4/`](lean4/) — Zero-dependency **Lean 4.14.0** kernel formalization ([`Quitting4P/CoreTheorems.lean`](lean4/Quitting4P/CoreTheorems.lean)): **30/30** core algebraic and inductive theorems machine-verified with **zero `sorry`**, **zero warnings**, and **zero custom axioms**.
- [`verification/`](verification/) — Reproducible **45-check** certification suite (`run_all_line3_certifications.py`) plus supplemental exact/interval scripts (`verify_dense_dominance.py`, `verify_core4_middle*.py`, `verify_core4_upper.py`, `verify_hf5_returns.py`).

---

## Quick Reproduction

### 1. Python Environment
```bash
pip install -r requirements.txt
```

### 2. Lean 4.14.0 Kernel Formalization (30/30 Theorems, 0 `sorry`)
Requires [Lean 4.14.0](https://github.com/leanprover/elan) (`lake` on `PATH` or `ELAN_HOME` set):
```bash
cd lean4
lake build
```
Or via the wrapper:
```bash
python verification/verify_lean4_quitting_4p.py
```

### 3. Master 45-Check Certification Suite
```bash
# Run all 45 checks (Checks #6 and #7 run full mpmath.iv interval proofs and take ~5 min total)
python verification/run_all_line3_certifications.py

# Run the recent core checks #23-#45 (SP1 218-digraphs, Waves 2-15, Kal'tsit I-XII, Lean 4.14.0) in ~3 minutes
python verification/run_all_line3_certifications.py --from 23
```

### 4. Supplemental Exact & Interval Checks
```bash
python verification/verify_dense_dominance.py
python verification/verify_core4_middle_identities.py
python verification/verify_core4_middle.py
python verification/verify_core4_upper.py
python verification/verify_hf5_returns.py
```

### 5. Recompiling the Paper PDF
```bash
cd paper
pdflatex main && bibtex main && pdflatex main && pdflatex main
# or: tectonic main.tex
```
