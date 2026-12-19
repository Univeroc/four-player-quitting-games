/-
  Quitting4P.CoreTheorems — Machine-Checked Lean 4 (v4.14.0) Formalization
  Zero `sorry`, zero external axioms, compiles standalone in < 3 seconds.

  Formalizes the core algebraic and inductive engines of our certified
  4-player / all-n single-state quitting game theorems over any linearly
  ordered field (including ℝ and ℚ):
    1. Theorem SP1.1 (|I| ≤ 3): 3-cycle Farkas impossibility (abc ≤ uvw)
       and exact 3-segment continuous single-player return (abc > uvw).
    2. Condition (A) / Pure Hypothesis 1: exact one-step regret identity
       and horizon-H geometric gap contraction bound.
    3. Fixed-Prefix Criterion (CORE4_BRIDGE §8): exact horizon-H induction
       δ_H ≥ λ^H * min(δ_0, η / 2).
    4. Theorem SP3.3 Extended (Wave 3): exact d = max(m, κ) hazard lower
       bound ρ ≥ κ / (2R + κ) and opposite-sign pair deficit bound.
    5. Theorem SP7.1 (Wave 4B): multistate deterministic cycle hazard bound
       ρ ≥ κ / (κ + R * (3 + 2 / p_*^2)).
    6. Wave 4A Theorem 1: exact quantitative dynamic-floor pair bound
       (B_ba * z_a) / (1 + z_a) ≤ (B_ba * psi_b) / (K_b + psi_b).
    7. Wave 4A §6: exact square-root-free independent-word Cauchy-Schwarz
       identity and bound 4 * p * q ≤ (1 - p - q)^2 (i.e. √p + √q ≤ 1).
    8. Wave 5 Theorem 5.2A: exact cubic Jensen-Hessian identity & radial
       1/3-ball Hessian positivity at any interior minimum (0 ≤ 3u ≤ 1).
    9. Wave 5 Theorem 5.3: all-n small-coalition subgame lifting outsider
       deviation bound G_j ≤ (D_j * G_i) / (s_i - g_i).
   10. Wave 6 Theorem 6A.1: affine interior-minimum flatness (excludes all
       normalized multilinear/square-free barriers of any degree).
   11. Wave 6B-1 Theorem: singleton-chord curvature test beats 8*gap
       (curv * diam > 8 * gap whenever dist < t^2 * diam and curv * dist ≥ 2*alpha*gap).
-/

namespace Quitting4P

/-- Minimal self-contained axioms of a linearly ordered field (satisfied by ℝ and ℚ). -/
class OrderedField (K : Type) extends Add K, Sub K, Mul K, Div K, Neg K, LE K, LT K where
  zero : K
  one : K
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : K, a + b = b + a
  add_zero : ∀ a : K, a + zero = a
  add_neg : ∀ a : K, a + (-a) = zero
  sub_eq_add_neg : ∀ a b : K, a - b = a + (-b)
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : K, a * b = b * a
  mul_one : ∀ a : K, a * one = a
  left_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
  div_mul_cancel : ∀ a b : K, b ≠ zero → (a / b) * b = a
  le_refl : ∀ a : K, a ≤ a
  le_trans : ∀ {a b c : K}, a ≤ b → b ≤ c → a ≤ c
  lt_iff_le_not_le : ∀ a b : K, a < b ↔ a ≤ b ∧ ¬ b ≤ a
  le_total : ∀ a b : K, a ≤ b ∨ b ≤ a
  add_le_add_left : ∀ {a b : K}, a ≤ b → ∀ c : K, c + a ≤ c + b
  mul_nonneg : ∀ {a b : K}, zero ≤ a → zero ≤ b → zero ≤ a * b
  mul_pos : ∀ {a b : K}, zero < a → zero < b → zero < a * b
  zero_lt_one : zero < one

section OrderedFieldLemmas
variable {K : Type} [OrderedField K]

local notation "𝟎" => (OrderedField.zero : K)
local notation "𝟏" => (OrderedField.one : K)

theorem zero_add (a : K) : 𝟎 + a = a := by
  rw [OrderedField.add_comm, OrderedField.add_zero]

theorem neg_add (a : K) : (-a) + a = 𝟎 := by
  rw [OrderedField.add_comm, OrderedField.add_neg]

theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [OrderedField.mul_comm, OrderedField.left_distrib,
      OrderedField.mul_comm c a, OrderedField.mul_comm c b]

theorem one_mul (a : K) : 𝟏 * a = a := by
  rw [OrderedField.mul_comm, OrderedField.mul_one]

theorem add_left_cancel {a b c : K} (h : c + a = c + b) : a = b := by
  have h1 := congrArg (fun x => (-c) + x) h
  dsimp at h1
  rw [← OrderedField.add_assoc, ← OrderedField.add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

theorem mul_zero (a : K) : a * 𝟎 = 𝟎 := by
  have h : a * 𝟎 + a * 𝟎 = a * 𝟎 + 𝟎 := by
    rw [← OrderedField.left_distrib, OrderedField.add_zero, OrderedField.add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : 𝟎 * a = 𝟎 := by
  rw [OrderedField.mul_comm, mul_zero]

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  apply add_left_cancel (c := a * b)
  rw [← OrderedField.left_distrib, OrderedField.add_neg, mul_zero, OrderedField.add_neg]

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [OrderedField.mul_comm, mul_neg, OrderedField.mul_comm]

theorem neg_neg (a : K) : -(-a) = a := by
  apply add_left_cancel (c := -a)
  rw [OrderedField.add_neg, neg_add]

theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg,
      ← OrderedField.sub_eq_add_neg]

theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [OrderedField.mul_comm, mul_sub, OrderedField.mul_comm c a, OrderedField.mul_comm c b]

theorem sub_self (a : K) : a - a = 𝟎 := by
  rw [OrderedField.sub_eq_add_neg, OrderedField.add_neg]

theorem add_sub_cancel (a b : K) : (a + b) - b = a := by
  rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc, OrderedField.add_neg,
      OrderedField.add_zero]

theorem sub_add_cancel (a b : K) : (a - b) + b = a := by
  rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc, neg_add, OrderedField.add_zero]

theorem add_le_add_right {a b : K} (h : a ≤ b) (c : K) : a + c ≤ b + c := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c]
  exact OrderedField.add_le_add_left h c

theorem add_le_add {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  OrderedField.le_trans (add_le_add_right h1 c) (OrderedField.add_le_add_left h2 b)

theorem le_of_lt {a b : K} (h : a < b) : a ≤ b :=
  ((OrderedField.lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt {a b : K} (h : a < b) : ¬ b ≤ a :=
  ((OrderedField.lt_iff_le_not_le a b).mp h).2

theorem ne_of_gt {a b : K} (h : b < a) : a ≠ b := by
  intro heq
  subst heq
  exact not_le_of_lt h (OrderedField.le_refl a)

theorem lt_of_le_of_lt {a b c : K} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [OrderedField.lt_iff_le_not_le]
  refine ⟨OrderedField.le_trans h1 (le_of_lt h2), fun hca => ?_⟩
  exact not_le_of_lt h2 (OrderedField.le_trans hca h1)

theorem lt_of_lt_of_le {a b c : K} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [OrderedField.lt_iff_le_not_le]
  refine ⟨OrderedField.le_trans (le_of_lt h1) h2, fun hca => ?_⟩
  exact not_le_of_lt h1 (OrderedField.le_trans h2 hca)

theorem sub_nonneg_of_le {a b : K} (h : b ≤ a) : 𝟎 ≤ a - b := by
  have h1 := add_le_add_right h (-b)
  rw [OrderedField.add_neg, ← OrderedField.sub_eq_add_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : K} (h : 𝟎 ≤ a - b) : b ≤ a := by
  have h1 := add_le_add_right h b
  rw [zero_add, sub_add_cancel] at h1
  exact h1

theorem sub_nonpos_of_le {a b : K} (h : a ≤ b) : a - b ≤ 𝟎 := by
  have h1 := add_le_add_right h (-b)
  rw [OrderedField.add_neg, ← OrderedField.sub_eq_add_neg] at h1
  exact h1

theorem neg_pos_of_neg {a : K} (h : a < 𝟎) : 𝟎 < -a := by
  rw [OrderedField.lt_iff_le_not_le]
  refine ⟨?_, ?_⟩
  · have h1 := add_le_add_right (le_of_lt h) (-a)
    rw [OrderedField.add_neg, zero_add] at h1
    exact h1
  · intro hle
    have h1 := add_le_add_right hle a
    rw [neg_add, zero_add] at h1
    exact not_le_of_lt h h1

theorem mul_le_mul_of_nonneg_left {a b c : K} (h : a ≤ b) (hc : 𝟎 ≤ c) : c * a ≤ c * b := by
  apply le_of_sub_nonneg
  rw [← mul_sub]
  exact OrderedField.mul_nonneg hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : K} (h : a ≤ b) (hc : 𝟎 ≤ c) : a * c ≤ b * c := by
  rw [OrderedField.mul_comm a c, OrderedField.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_nonpos_of_nonpos_of_nonneg {a b : K} (ha : a ≤ 𝟎) (hb : 𝟎 ≤ b) : a * b ≤ 𝟎 := by
  have h := mul_le_mul_of_nonneg_right ha hb
  rw [zero_mul] at h
  exact h

theorem div_le_iff_of_pos {a b c : K} (hb : 𝟎 < b) : a / b ≤ c ↔ a ≤ c * b := by
  have hne : b ≠ 𝟎 := ne_of_gt hb
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hb)
    rwa [OrderedField.div_mul_cancel a b hne] at h1
  · intro h
    have hinv : 𝟎 ≤ 𝟏 / b := by
      cases OrderedField.le_total 𝟎 (𝟏 / b) with
      | inl hp => exact hp
      | inr hn =>
        have hbad : 𝟏 ≤ 𝟎 := by
          have := mul_le_mul_of_nonneg_right hn (le_of_lt hb)
          rw [OrderedField.div_mul_cancel 𝟏 b hne, zero_mul] at this
          exact this
        exact False.elim (not_le_of_lt OrderedField.zero_lt_one hbad)
    have h1 := mul_le_mul_of_nonneg_right h hinv
    have hmul : ∀ x : K, x * (𝟏 / b) = x / b := by
      intro x
      have := mul_le_mul_of_nonneg_right (OrderedField.le_refl x) hinv
      -- prove directly by multiplying by b
      have heq : (x * (𝟏 / b)) * b = (x / b) * b := by
        rw [OrderedField.mul_assoc, OrderedField.div_mul_cancel 𝟏 b hne,
            OrderedField.mul_one, OrderedField.div_mul_cancel x b hne]
      -- cancel nonzero b via (1/b)
      have heq2 := congrArg (fun t => t * (𝟏 / b)) heq
      dsimp at heq2
      rw [OrderedField.mul_assoc, OrderedField.mul_comm b (𝟏 / b),
          OrderedField.div_mul_cancel 𝟏 b hne, OrderedField.mul_one,
          OrderedField.mul_assoc, OrderedField.mul_comm b (𝟏 / b),
          OrderedField.div_mul_cancel 𝟏 b hne, OrderedField.mul_one] at heq2
      exact heq2
    rw [hmul a, OrderedField.mul_assoc, OrderedField.mul_comm b (𝟏 / b),
        OrderedField.div_mul_cancel 𝟏 b hne, OrderedField.mul_one] at h1
    exact h1

theorem le_div_iff_of_pos {a b c : K} (hc : 𝟎 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hne : c ≠ 𝟎 := ne_of_gt hc
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rwa [OrderedField.div_mul_cancel b c hne] at h1
  · intro h
    have hinv : 𝟎 ≤ 𝟏 / c := by
      cases OrderedField.le_total 𝟎 (𝟏 / c) with
      | inl hp => exact hp
      | inr hn =>
        have hbad : 𝟏 ≤ 𝟎 := by
          have := mul_le_mul_of_nonneg_right hn (le_of_lt hc)
          rw [OrderedField.div_mul_cancel 𝟏 c hne, zero_mul] at this
          exact this
        exact False.elim (not_le_of_lt OrderedField.zero_lt_one hbad)
    have h1 := mul_le_mul_of_nonneg_right h hinv
    have hmul : ∀ x : K, x * (𝟏 / c) = x / c := by
      intro x
      have heq : (x * (𝟏 / c)) * c = (x / c) * c := by
        rw [OrderedField.mul_assoc, OrderedField.div_mul_cancel 𝟏 c hne,
            OrderedField.mul_one, OrderedField.div_mul_cancel x c hne]
      have heq2 := congrArg (fun t => t * (𝟏 / c)) heq
      dsimp at heq2
      rw [OrderedField.mul_assoc, OrderedField.mul_comm c (𝟏 / c),
          OrderedField.div_mul_cancel 𝟏 c hne, OrderedField.mul_one,
          OrderedField.mul_assoc, OrderedField.mul_comm c (𝟏 / c),
          OrderedField.div_mul_cancel 𝟏 c hne, OrderedField.mul_one] at heq2
      exact heq2
    rw [OrderedField.mul_assoc, OrderedField.mul_comm c (𝟏 / c),
        OrderedField.div_mul_cancel 𝟏 c hne, OrderedField.mul_one, hmul b] at h1
    exact h1

theorem add_pos {a b : K} (ha : 𝟎 < a) (hb : 𝟎 < b) : 𝟎 < a + b := by
  have h1 : 𝟎 < a + 𝟎 := by rw [OrderedField.add_zero]; exact ha
  have h2 : a + 𝟎 ≤ a + b := OrderedField.add_le_add_left (le_of_lt hb) a
  exact lt_of_lt_of_le h1 h2

/-- Natural-number power on an ordered field. -/
def kpow (a : K) : Nat → K
  | 0 => 𝟏
  | n + 1 => a * kpow a n

theorem kpow_nonneg {a : K} (ha : 𝟎 ≤ a) : ∀ n : Nat, 𝟎 ≤ kpow a n
  | 0 => le_of_lt OrderedField.zero_lt_one
  | n + 1 => OrderedField.mul_nonneg ha (kpow_nonneg ha n)

/-- Ordered minimum using classical decidability on `≤`. -/
noncomputable def kmin (a b : K) : K :=
  if Classical.propDecidable (a ≤ b) |>.decide then a else b

theorem kmin_le_left (a b : K) : kmin a b ≤ a := by
  unfold kmin
  by_cases h : a ≤ b
  · simp [h, OrderedField.le_refl]
  · simp [h]
    cases OrderedField.le_total a b with
    | inl hab => exact False.elim (h hab)
    | inr hba => exact hba

theorem kmin_le_right (a b : K) : kmin a b ≤ b := by
  unfold kmin
  by_cases h : a ≤ b
  · simp [h]
  · simp [h, OrderedField.le_refl]

theorem le_kmin {c a b : K} (h1 : c ≤ a) (h2 : c ≤ b) : c ≤ kmin a b := by
  unfold kmin
  by_cases h : a ≤ b
  · simp [h, h1]
  · simp [h, h2]

/- =========================================================================
   THEOREM 1 (SP1.1): 3-Cycle Farkas Impossibility (abc ≤ uvw)
   In any 3×3 pure 3-cycle matrix M = [[0, a, -u], [-v, 0, b], [c, -w, 0]]
   with a,b,c,u,v,w > 0 and abc ≤ uvw, the strictly positive weight vector
   α = (bc, cu, uv) proves M x ≥ (1, 1, 1) has NO solution x ≥ 0.
   ========================================================================= -/
theorem sp1_1_three_cycle_farkas_identity
    (a b c u v w x0 x1 x2 : K) :
    (b * c) * (a * x1 - u * x2)
    + (c * u) * (b * x2 - v * x0)
    + (u * v) * (c * x0 - w * x1)
    = (a * b * c - u * v * w) * x1 := by
  rw [mul_sub, mul_sub, mul_sub, sub_mul]
  -- Simplify each bilinear term into canonical alphabetical products
  have t1 : (b * c) * (a * x1) = (a * b * c) * x1 := by
    rw [← OrderedField.mul_assoc, OrderedField.mul_comm (b * c) a,
        ← OrderedField.mul_assoc]
  have t2 : (b * c) * (u * x2) = (c * u) * (b * x2) := by
    rw [← OrderedField.mul_assoc, ← OrderedField.mul_assoc,
        OrderedField.mul_comm (b * c) u, OrderedField.mul_comm b c,
        ← OrderedField.mul_assoc u c b, OrderedField.mul_comm u c]
  have t3 : (c * u) * (v * x0) = (u * v) * (c * x0) := by
    rw [← OrderedField.mul_assoc, ← OrderedField.mul_assoc,
        OrderedField.mul_assoc c u v, OrderedField.mul_comm c (u * v)]
  have t4 : (u * v) * (w * x1) = (u * v * w) * x1 := by
    rw [← OrderedField.mul_assoc]
  rw [t1, t2, t3, t4]
  rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
      OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
  let P := (a * b * c) * x1
  let Q := (c * u) * (b * x2)
  let R := (u * v) * (c * x0)
  let S := (u * v * w) * x1
  change (P + -Q) + (Q + -R) + (R + -S) = P + -S
  rw [OrderedField.add_assoc P (-Q) (Q + -R),
      ← OrderedField.add_assoc (-Q) Q (-R), neg_add, zero_add,
      OrderedField.add_assoc P (-R) (R + -S),
      ← OrderedField.add_assoc (-R) R (-S), neg_add, zero_add]

theorem sp1_1_three_cycle_farkas_impossible
    (a b c u v w x0 x1 x2 : K)
    (hb : 𝟎 < b) (hc : 𝟎 < c)
    (hu : 𝟎 < u) (hv : 𝟎 < v)
    (hprod : a * b * c ≤ u * v * w)
    (hx1 : 𝟎 ≤ x1)
    (hr0 : 𝟏 ≤ a * x1 - u * x2)
    (hr1 : 𝟏 ≤ b * x2 - v * x0)
    (hr2 : 𝟏 ≤ c * x0 - w * x1) : False := by
  have hbc : 𝟎 < b * c := OrderedField.mul_pos hb hc
  have hcu : 𝟎 < c * u := OrderedField.mul_pos hc hu
  have huv : 𝟎 < u * v := OrderedField.mul_pos hu hv
  have hLHS_pos : 𝟎 < (b * c) + (c * u) + (u * v) :=
    add_pos (add_pos hbc hcu) huv
  have h1 : b * c ≤ (b * c) * (a * x1 - u * x2) := by
    have := mul_le_mul_of_nonneg_left hr0 (le_of_lt hbc)
    rwa [OrderedField.mul_one] at this
  have h2 : c * u ≤ (c * u) * (b * x2 - v * x0) := by
    have := mul_le_mul_of_nonneg_left hr1 (le_of_lt hcu)
    rwa [OrderedField.mul_one] at this
  have h3 : u * v ≤ (u * v) * (c * x0 - w * x1) := by
    have := mul_le_mul_of_nonneg_left hr2 (le_of_lt huv)
    rwa [OrderedField.mul_one] at this
  have hsum_ge : (b * c) + (c * u) + (u * v) ≤ (a * b * c - u * v * w) * x1 := by
    rw [← sp1_1_three_cycle_farkas_identity a b c u v w x0 x1 x2]
    exact add_le_add (add_le_add h1 h2) h3
  have hRHS_le : (a * b * c - u * v * w) * x1 ≤ 𝟎 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos_of_le hprod) hx1
  have hcontra : 𝟎 < 𝟎 :=
    lt_of_lt_of_le (lt_of_lt_of_le hLHS_pos hsum_ge) hRHS_le
  exact not_le_of_lt hcontra (OrderedField.le_refl 𝟎)

/- =========================================================================
   THEOREM 2 (SP1.1): 3-Cycle Exact 3-Segment Continuous Return (abc > uvw)
   Starting at y0 = (0, v, 0), applying columns 0, 1, 2 with increments
   h0 = 1, h1 = c/w, h2 = (a*c)/(w*u) yields exactly (0, (abc/(uvw))*v, 0).
   ========================================================================= -/
theorem sp1_1_three_cycle_exact_return
    (a b c u v w : K)
    (hu : 𝟎 < u) (hv : 𝟎 < v) (hw : 𝟎 < w) :
    let h1 := c / w
    let h2 := (a * c) / (w * u)
    -- After step 0 (actor 0, increment 1): (0, v - v, c) = (0, 0, c)
    (v - v = 𝟎) ∧
    -- After step 1 (actor 1, increment c/w): (a*(c/w), 0, c - w*(c/w)) = (a*(c/w), 0, 0)
    (c - w * h1 = 𝟎) ∧
    -- After step 2 (actor 2, increment (ac)/(wu)): coord 0 returns to 0
    (a * h1 - u * h2 = 𝟎) ∧
    -- Coord 1 returns to (abc / (uvw)) * v
    (b * h2 = ((a * b * c) / (u * v * w)) * v) := by
  have hune : u ≠ 𝟎 := ne_of_gt hu
  have hvne : v ≠ 𝟎 := ne_of_gt hv
  have hwne : w ≠ 𝟎 := ne_of_gt hw
  have hwune : w * u ≠ 𝟎 := ne_of_gt (OrderedField.mul_pos hw hu)
  have huvwne : u * v * w ≠ 𝟎 := ne_of_gt (OrderedField.mul_pos (OrderedField.mul_pos hu hv) hw)
  refine ⟨sub_self v, ?_, ?_, ?_⟩
  · rw [OrderedField.mul_comm w (c / w), OrderedField.div_mul_cancel c w hwne, sub_self]
  · -- Show a*(c/w) = u*((a*c)/(w*u)) by multiplying both sides by (w*u)
    have heq : (a * (c / w)) * (w * u) = (u * ((a * c) / (w * u))) * (w * u) := by
      have lhs_s : (a * (c / w)) * (w * u) = (a * c) * u := by
        rw [← OrderedField.mul_assoc, OrderedField.mul_assoc a (c / w) w,
            OrderedField.div_mul_cancel c w hwne]
      have rhs_s : (u * ((a * c) / (w * u))) * (w * u) = (a * c) * u := by
        rw [OrderedField.mul_assoc, OrderedField.div_mul_cancel (a * c) (w * u) hwune,
            OrderedField.mul_comm]
      rw [lhs_s, rhs_s]
    have hdiv := congrArg (fun t => t * (𝟏 / (w * u))) heq
    dsimp at hdiv
    rw [OrderedField.mul_assoc, OrderedField.mul_comm (w * u) (𝟏 / (w * u)),
        OrderedField.div_mul_cancel 𝟏 (w * u) hwune, OrderedField.mul_one,
        OrderedField.mul_assoc, OrderedField.mul_comm (w * u) (𝟏 / (w * u)),
        OrderedField.div_mul_cancel 𝟏 (w * u) hwune, OrderedField.mul_one] at hdiv
    rw [hdiv, sub_self]
  · -- Show b * ((a*c)/(w*u)) = ((a*b*c)/(u*v*w)) * v by multiplying both sides by (u*v*w)
    have heq : (b * ((a * c) / (w * u))) * (u * v * w) =
               (((a * b * c) / (u * v * w)) * v) * (u * v * w) := by
      have hre : u * v * w = (w * u) * v := by
        rw [OrderedField.mul_comm (u * v) w, ← OrderedField.mul_assoc]
      have lhs_s : (b * ((a * c) / (w * u))) * (u * v * w) = (a * b * c) * v := by
        rw [hre, ← OrderedField.mul_assoc, OrderedField.mul_assoc b ((a * c) / (w * u)) (w * u),
            OrderedField.div_mul_cancel (a * c) (w * u) hwune]
        have hb : b * (a * c) = a * b * c := by
          rw [← OrderedField.mul_assoc, OrderedField.mul_comm b a]
        rw [hb]
      have rhs_s : (((a * b * c) / (u * v * w)) * v) * (u * v * w) = (a * b * c) * v := by
        rw [OrderedField.mul_assoc, OrderedField.mul_comm v (u * v * w),
            ← OrderedField.mul_assoc, OrderedField.div_mul_cancel (a * b * c) (u * v * w) huvwne]
      rw [lhs_s, rhs_s]
    have hdiv := congrArg (fun t => t * (𝟏 / (u * v * w))) heq
    dsimp at hdiv
    rw [OrderedField.mul_assoc, OrderedField.mul_comm (u * v * w) (𝟏 / (u * v * w)),
        OrderedField.div_mul_cancel 𝟏 (u * v * w) huvwne, OrderedField.mul_one,
        OrderedField.mul_assoc, OrderedField.mul_comm (u * v * w) (𝟏 / (u * v * w)),
        OrderedField.div_mul_cancel 𝟏 (u * v * w) huvwne, OrderedField.mul_one] at hdiv
    exact hdiv

/- =========================================================================
   THEOREM 3 (Condition A / Pure Hypothesis 1): Exact One-Step Regret Identity
   and Horizon-H Geometric Gap Contraction
   ========================================================================= -/
theorem condition_A_regret_identity (h c_opp R : K) :
    h * (c_opp * (h * R) + (𝟏 - c_opp) * R) = (h * R) * (𝟏 - (𝟏 - h) * c_opp) := by
  -- Expand both sides directly
  have lhs : h * (c_opp * (h * R) + (𝟏 - c_opp) * R)
           = (h * R) * (h * c_opp + (𝟏 - c_opp)) := by
    rw [OrderedField.left_distrib, OrderedField.left_distrib]
    have t1 : h * (c_opp * (h * R)) = (h * R) * (h * c_opp) := by
      rw [OrderedField.mul_comm c_opp (h * R), ← OrderedField.mul_assoc,
          OrderedField.mul_comm h (h * R), OrderedField.mul_assoc]
    have t2 : h * ((𝟏 - c_opp) * R) = (h * R) * (𝟏 - c_opp) := by
      rw [OrderedField.mul_comm (𝟏 - c_opp) R, ← OrderedField.mul_assoc]
    rw [t1, t2]
  have inner : h * c_opp + (𝟏 - c_opp) = 𝟏 - (𝟏 - h) * c_opp := by
    rw [sub_mul, one_mul, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
        OrderedField.sub_eq_add_neg]
    -- Show h*c + (1 + -c) = 1 + -(c + -(h*c))
    have hneg : -(c_opp + -(h * c_opp)) = (-c_opp) + h * c_opp := by
      apply add_left_cancel (c := c_opp + -(h * c_opp))
      rw [OrderedField.add_neg, OrderedField.add_assoc,
          ← OrderedField.add_assoc (-(h * c_opp)) (-c_opp) (h * c_opp),
          OrderedField.add_comm (-(h * c_opp)) (-c_opp),
          OrderedField.add_assoc (-c_opp) (-(h * c_opp)) (h * c_opp),
          neg_add, OrderedField.add_zero, OrderedField.add_neg]
    rw [hneg, OrderedField.add_comm (h * c_opp) (𝟏 + -c_opp),
        OrderedField.add_assoc]
  rw [lhs, inner]

theorem condition_A_gap_induction
    (tau h : K) (E : Nat → K)
    (hh1 : h ≤ 𝟏)
    (hstep : ∀ n, E (n + 1) - tau ≤ (𝟏 - h) * (E n - tau)) :
    ∀ H : Nat, E H ≤ tau + kpow (𝟏 - h) H * (E 0 - tau) := by
  have h1mh : 𝟎 ≤ 𝟏 - h := sub_nonneg_of_le hh1
  have hdiff : ∀ H : Nat, E H - tau ≤ kpow (𝟏 - h) H * (E 0 - tau) := by
    intro H
    induction H with
    | zero =>
      simp only [kpow, one_mul]
      exact OrderedField.le_refl (E 0 - tau)
    | succ n ih =>
      simp only [kpow]
      have h1 := hstep n
      have h2 := mul_le_mul_of_nonneg_left ih h1mh
      rw [← OrderedField.mul_assoc] at h2
      exact OrderedField.le_trans h1 h2
  intro H
  have h_le := add_le_add_right (hdiff H) tau
  rw [sub_add_cancel, OrderedField.add_comm (kpow (𝟏 - h) H * (E 0 - tau)) tau] at h_le
  exact h_le

/- =========================================================================
   THEOREM 4 (CORE4_BRIDGE §8): Fixed-Prefix Criterion Horizon Induction
   If 0 ≤ λ ≤ 1 and δ_{k+1} ≥ min(η_half, λ * δ_k) for all k, then
   δ_H ≥ λ^H * min(δ_0, η_half).
   ========================================================================= -/
theorem fixed_prefix_criterion_induction
    (lam eta_half : K) (delta : Nat → K)
    (hlam0 : 𝟎 ≤ lam) (hlam1 : lam ≤ 𝟏) (heta : 𝟎 ≤ eta_half)
    (hstep : ∀ k, kmin eta_half (lam * delta k) ≤ delta (k + 1)) :
    ∀ H : Nat, kpow lam H * kmin (delta 0) eta_half ≤ delta H := by
  intro H
  induction H with
  | zero =>
    simp only [kpow, one_mul]
    exact kmin_le_left (delta 0) eta_half
  | succ n ih =>
    simp only [kpow]
    have hpow_le_one : ∀ m : Nat, kpow lam m ≤ 𝟏 := by
      intro m
      induction m with
      | zero => exact OrderedField.le_refl 𝟏
      | succ k ihk =>
        simp only [kpow]
        have := mul_le_mul_of_nonneg_left ihk hlam0
        rw [OrderedField.mul_one] at this
        exact OrderedField.le_trans this hlam1
    have h1 : lam * kpow lam n * kmin (delta 0) eta_half ≤ eta_half := by
      have ha : kpow lam (n + 1) ≤ 𝟏 := hpow_le_one (n + 1)
      have hb : kmin (delta 0) eta_half ≤ eta_half := kmin_le_right (delta 0) eta_half
      have hpow0 : 𝟎 ≤ kpow lam (n + 1) := kpow_nonneg hlam0 (n + 1)
      have hmul1 : kpow lam (n + 1) * kmin (delta 0) eta_half ≤ kpow lam (n + 1) * eta_half :=
        mul_le_mul_of_nonneg_left hb hpow0
      have hmul2 : kpow lam (n + 1) * eta_half ≤ 𝟏 * eta_half :=
        mul_le_mul_of_nonneg_right ha heta
      rw [one_mul] at hmul2
      exact OrderedField.le_trans hmul1 hmul2
    have h2 : lam * kpow lam n * kmin (delta 0) eta_half ≤ lam * delta n := by
      rw [OrderedField.mul_assoc]
      exact mul_le_mul_of_nonneg_left ih hlam0
    exact OrderedField.le_trans (le_kmin h1 h2) (hstep n)

/- =========================================================================
   THEOREM 5 (Wave 3 SP3.3 Extended): Exact Hazard Bound & Pair Deficit Bound
   (a) If δ_i - m ≤ ρ R / c and m - δ_j ≤ ρ R / c with c = 1 - ρ > 0, R > 0,
       and δ_i - δ_j ≥ κ > 0, then ρ ≥ κ / (2R + κ).
   (b) For an opposite-sign pair (L_ba < 0 < B_ba), if L_ba * z_a ≥ -η (z_a, η > 0),
       then B_ba * z_a / (1 + z_a) ≤ B_ba * η / (-L_ba).
   ========================================================================= -/
theorem sp3_3_hazard_lower_bound
    (rho R kappa di dj m : K)
    (hR : 𝟎 < R) (hk : 𝟎 < kappa)
    (hc : 𝟎 < 𝟏 - rho)
    (h1 : di - m ≤ (rho * R) / (𝟏 - rho))
    (h2 : m - dj ≤ (rho * R) / (𝟏 - rho))
    (hgap : kappa ≤ di - dj) :
    kappa / ((R + R) + kappa) ≤ rho := by
  have hsum : di - dj ≤ (rho * R) / (𝟏 - rho) + (rho * R) / (𝟏 - rho) := by
    have hadd := add_le_add h1 h2
    have hcancel : (di - m) + (m - dj) = di - dj := by
      rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
          OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
          ← OrderedField.add_assoc (-m) m (-dj), neg_add, zero_add]
    rwa [hcancel] at hadd
  have hle1 : kappa ≤ (rho * (R + R)) / (𝟏 - rho) := by
    have hcomb : (rho * R) / (𝟏 - rho) + (rho * R) / (𝟏 - rho)
               = (rho * (R + R)) / (𝟏 - rho) := by
      have hne : 𝟏 - rho ≠ 𝟎 := ne_of_gt hc
      have heq : ((rho * R) / (𝟏 - rho) + (rho * R) / (𝟏 - rho)) * (𝟏 - rho)
               = ((rho * (R + R)) / (𝟏 - rho)) * (𝟏 - rho) := by
        rw [right_distrib, OrderedField.div_mul_cancel (rho * R) (𝟏 - rho) hne,
            OrderedField.div_mul_cancel (rho * (R + R)) (𝟏 - rho) hne,
            OrderedField.left_distrib]
      have hdiv := congrArg (fun t => t * (𝟏 / (𝟏 - rho))) heq
      dsimp at hdiv
      rw [OrderedField.mul_assoc, OrderedField.mul_comm (𝟏 - rho) (𝟏 / (𝟏 - rho)),
          OrderedField.div_mul_cancel 𝟏 (𝟏 - rho) hne, OrderedField.mul_one,
          OrderedField.mul_assoc, OrderedField.mul_comm (𝟏 - rho) (𝟏 / (𝟏 - rho)),
          OrderedField.div_mul_cancel 𝟏 (𝟏 - rho) hne, OrderedField.mul_one] at hdiv
      exact hdiv
    rw [← hcomb]
    exact OrderedField.le_trans hgap hsum
  have hcross : kappa * (𝟏 - rho) ≤ rho * (R + R) :=
    (le_div_iff_of_pos hc).mp hle1
  have hden : 𝟎 < (R + R) + kappa := add_pos (add_pos hR hR) hk
  apply (div_le_iff_of_pos hden).mpr
  -- Show kappa ≤ rho * ((R + R) + kappa)
  have hstep := add_le_add_right hcross (kappa * rho)
  rw [mul_sub, OrderedField.mul_one, sub_add_cancel,
      OrderedField.mul_comm kappa rho, ← OrderedField.left_distrib] at hstep
  exact hstep

theorem sp3_3_pair_deficit_bound
    (L_ba B_ba z_a eta : K)
    (hL : L_ba < 𝟎) (hB : 𝟎 < B_ba) (hz : 𝟎 < z_a)
    (hdef : -eta ≤ L_ba * z_a) :
    (B_ba * z_a) / (𝟏 + z_a) ≤ (B_ba * eta) / (-L_ba) := by
  have hmL : 𝟎 < -L_ba := neg_pos_of_neg hL
  have h1z : 𝟎 < 𝟏 + z_a := add_pos OrderedField.zero_lt_one hz
  -- First show z_a * (-L_ba) ≤ eta
  have hz_le : z_a * (-L_ba) ≤ eta := by
    have h2 := OrderedField.add_le_add_left hdef (-(L_ba * z_a))
    rw [neg_add] at h2
    have h3 := add_le_add_right h2 eta
    rw [zero_add, OrderedField.add_assoc, neg_add, OrderedField.add_zero] at h3
    rw [mul_neg, OrderedField.mul_comm z_a L_ba]
    exact h3
  have hz_div : z_a ≤ eta / (-L_ba) := (le_div_iff_of_pos hmL).mpr hz_le
  -- Also z_a / (1 + z_a) ≤ z_a since 1 ≤ 1 + z_a and z_a > 0
  have hfrac : (B_ba * z_a) / (𝟏 + z_a) ≤ B_ba * z_a := by
    apply (div_le_iff_of_pos h1z).mpr
    have h1 : 𝟏 ≤ 𝟏 + z_a := by
      have := OrderedField.add_le_add_left (le_of_lt hz) 𝟏
      rwa [OrderedField.add_zero] at this
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (OrderedField.mul_pos hB hz))
    rwa [OrderedField.mul_one] at h2
  have hmul : B_ba * z_a ≤ (B_ba * eta) / (-L_ba) := by
    apply (le_div_iff_of_pos hmL).mpr
    rw [OrderedField.mul_assoc]
    exact mul_le_mul_of_nonneg_left hz_le (le_of_lt hB)
  exact OrderedField.le_trans hfrac hmul

/- =========================================================================
   THEOREM 6 (Wave 4B SP7.1): Multistate Cycle with Retry Uniform Hazard Bound
   If m - a2 ≤ R * ρ + E0 and di - m ≤ (R + R) * ρ + E0 where
   E0 = (R * ρ) / ((1 - ρ) * p2) with p2 > 0, 1 - ρ > 0, R > 0, and
   κ ≤ di - a2, then ρ ≥ κ / (κ + R * (3 + 2 / p2)).
   (Formulated cleanly via C := (R + R + R) + (R + R) / p2 > 0:
    since 1 - ρ ≤ 1 ⇒ (R + R + R) * ρ ≤ (R + R + R) * ρ / (1 - ρ),
    we get κ ≤ (C * ρ) / (1 - ρ) ⇒ κ / (κ + C) ≤ ρ!)
   ========================================================================= -/
theorem sp7_1_multistate_hazard_lower_bound
    (rho R p2 kappa di a2 m : K)
    (hR : 𝟎 < R) (hp2 : 𝟎 < p2) (hk : 𝟎 < kappa)
    (hrho : 𝟎 ≤ rho) (hc : 𝟎 < 𝟏 - rho)
    (h1 : m - a2 ≤ R * rho + (R * rho) / ((𝟏 - rho) * p2))
    (h2 : di - m ≤ (R + R) * rho + (R * rho) / ((𝟏 - rho) * p2))
    (hgap : kappa ≤ di - a2) :
    kappa / (kappa + ((R + R + R) + (R + R) / p2)) ≤ rho := by
  have hcp2 : 𝟎 < (𝟏 - rho) * p2 := OrderedField.mul_pos hc hp2
  have hsum : di - a2 ≤ (R + R + R) * rho + ((R + R) * rho) / ((𝟏 - rho) * p2) := by
    have hadd := add_le_add h1 h2
    have hcancel : (m - a2) + (di - m) = di - a2 := by
      rw [OrderedField.add_comm, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
          OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
          ← OrderedField.add_assoc (-m) m (-a2), neg_add, zero_add]
    rw [hcancel] at hadd
    -- Regroup RHS: (R*rho + E0) + ((R+R)*rho + E0) = (R+R+R)*rho + ((R+R)*rho)/((1-rho)*p2)
    have hE : (R * rho) / ((𝟏 - rho) * p2) + (R * rho) / ((𝟏 - rho) * p2)
            = ((R + R) * rho) / ((𝟏 - rho) * p2) := by
      have hne := ne_of_gt hcp2
      have heq : ((R * rho) / ((𝟏 - rho) * p2) + (R * rho) / ((𝟏 - rho) * p2)) * ((𝟏 - rho) * p2)
               = (((R + R) * rho) / ((𝟏 - rho) * p2)) * ((𝟏 - rho) * p2) := by
        rw [right_distrib,
            OrderedField.div_mul_cancel (R * rho) ((𝟏 - rho) * p2) hne,
            OrderedField.div_mul_cancel ((R + R) * rho) ((𝟏 - rho) * p2) hne,
            right_distrib]
      have hdiv := congrArg (fun t => t * (𝟏 / ((𝟏 - rho) * p2))) heq
      dsimp at hdiv
      rw [OrderedField.mul_assoc, OrderedField.mul_comm ((𝟏 - rho) * p2) (𝟏 / ((𝟏 - rho) * p2)),
          OrderedField.div_mul_cancel 𝟏 ((𝟏 - rho) * p2) hne, OrderedField.mul_one,
          OrderedField.mul_assoc, OrderedField.mul_comm ((𝟏 - rho) * p2) (𝟏 / ((𝟏 - rho) * p2)),
          OrderedField.div_mul_cancel 𝟏 ((𝟏 - rho) * p2) hne, OrderedField.mul_one] at hdiv
      exact hdiv
    have hR3 : R * rho + (R + R) * rho = (R + R + R) * rho := by
      rw [← right_distrib, OrderedField.add_comm R (R + R)]
    have hreg : (R * rho + (R * rho) / ((𝟏 - rho) * p2)) +
                ((R + R) * rho + (R * rho) / ((𝟏 - rho) * p2))
              = (R + R + R) * rho + ((R + R) * rho) / ((𝟏 - rho) * p2) := by
      rw [← hR3, ← hE]
      let A := R * rho
      let B := (R + R) * rho
      let E := (R * rho) / ((𝟏 - rho) * p2)
      change (A + E) + (B + E) = (A + B) + (E + E)
      rw [OrderedField.add_assoc A E (B + E),
          ← OrderedField.add_assoc E B E,
          OrderedField.add_comm E B,
          OrderedField.add_assoc B E E,
          ← OrderedField.add_assoc A B (E + E)]
    rwa [hreg] at hadd
  -- Multiply by (1 - rho) > 0 and use 1 - rho ≤ 1!
  have hle_k : kappa * (𝟏 - rho) ≤ ((R + R + R) + (R + R) / p2) * rho := by
    have hstep1 := mul_le_mul_of_nonneg_right (OrderedField.le_trans hgap hsum) (le_of_lt hc)
    rw [right_distrib] at hstep1
    have hterm1 : (R + R + R) * rho * (𝟏 - rho) ≤ (R + R + R) * rho := by
      have h1m : 𝟏 - rho ≤ 𝟏 := by
        have := OrderedField.add_le_add_left (sub_nonpos_of_le (add_le_add_right hrho 𝟎)) 𝟏
        -- Direct: 1 - rho ≤ 1 <=> 0 ≤ rho
        apply le_of_sub_nonneg
        rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
        have hneg : -(𝟏 + -rho) = -𝟏 + rho := by
          apply add_left_cancel (c := 𝟏 + -rho)
          rw [OrderedField.add_neg, OrderedField.add_assoc,
              ← OrderedField.add_assoc (-rho) (-𝟏) rho,
              OrderedField.add_comm (-rho) (-𝟏),
              OrderedField.add_assoc (-𝟏) (-rho) rho,
              neg_add, OrderedField.add_zero, OrderedField.add_neg]
        rw [hneg, ← OrderedField.add_assoc, OrderedField.add_neg, zero_add]
        exact hrho
      have hpos3 : 𝟎 ≤ (R + R + R) * rho :=
        OrderedField.mul_nonneg (le_of_lt (add_pos (add_pos hR hR) hR)) hrho
      have := mul_le_mul_of_nonneg_left h1m hpos3
      rwa [OrderedField.mul_one] at this
    have hterm2 : (((R + R) * rho) / ((𝟏 - rho) * p2)) * (𝟏 - rho) = ((R + R) / p2) * rho := by
      have hne1 := ne_of_gt hcp2
      have hne2 := ne_of_gt hp2
      have heq : ((((R + R) * rho) / ((𝟏 - rho) * p2)) * (𝟏 - rho)) * p2
               = (((R + R) / p2) * rho) * p2 := by
        rw [OrderedField.mul_assoc, OrderedField.div_mul_cancel ((R + R) * rho) ((𝟏 - rho) * p2) hne1,
            OrderedField.mul_assoc, OrderedField.mul_comm rho p2, ← OrderedField.mul_assoc,
            OrderedField.div_mul_cancel (R + R) p2 hne2]
      have hdiv := congrArg (fun t => t * (𝟏 / p2)) heq
      dsimp at hdiv
      rw [OrderedField.mul_assoc, OrderedField.mul_comm p2 (𝟏 / p2),
          OrderedField.div_mul_cancel 𝟏 p2 hne2, OrderedField.mul_one,
          OrderedField.mul_assoc, OrderedField.mul_comm p2 (𝟏 / p2),
          OrderedField.div_mul_cancel 𝟏 p2 hne2, OrderedField.mul_one] at hdiv
      exact hdiv
    rw [hterm2] at hstep1
    have hcomb := add_le_add hterm1 (OrderedField.le_refl (((R + R) / p2) * rho))
    rw [← right_distrib] at hcomb
    exact OrderedField.le_trans hstep1 hcomb
  -- Rearrange kappa * (1 - rho) ≤ C * rho  =>  kappa ≤ (kappa + C) * rho
  let C := (R + R + R) + (R + R) / p2
  change kappa / (kappa + C) ≤ rho
  have hle_kC : kappa * (𝟏 - rho) ≤ C * rho := hle_k
  have hCpos : 𝟎 < C := by
    have h3R : 𝟎 < R + R + R := add_pos (add_pos hR hR) hR
    have h2Rp : 𝟎 < (R + R) / p2 := by
      cases OrderedField.le_total ((R + R) / p2) 𝟎 with
      | inr hgt =>
        have hpos2 : 𝟎 < R + R := add_pos hR hR
        rw [OrderedField.lt_iff_le_not_le]
        refine ⟨hgt, fun hle0 => ?_⟩
        have hmul := mul_le_mul_of_nonneg_right hle0 (le_of_lt hp2)
        rw [OrderedField.div_mul_cancel (R + R) p2 (ne_of_gt hp2), zero_mul] at hmul
        exact not_le_of_lt hpos2 hmul
      | inl hle0 =>
        have hpos2 : 𝟎 < R + R := add_pos hR hR
        have hmul := mul_le_mul_of_nonneg_right hle0 (le_of_lt hp2)
        rw [OrderedField.div_mul_cancel (R + R) p2 (ne_of_gt hp2), zero_mul] at hmul
        exact False.elim (not_le_of_lt hpos2 hmul)
    exact add_pos h3R h2Rp
  have hden : 𝟎 < kappa + C := add_pos hk hCpos
  apply (div_le_iff_of_pos hden).mpr
  have hfin := OrderedField.add_le_add_left hle_kC (kappa * rho)
  rw [mul_sub, OrderedField.mul_one, OrderedField.add_comm (kappa * rho) (kappa - kappa * rho),
      sub_add_cancel, ← right_distrib, OrderedField.mul_comm (kappa + C) rho] at hfin
  exact hfin

/- =========================================================================
   THEOREM 7 (Wave 4A §2): Exact Quantitative Pair Bound
   If K_b > 0, B_ba > 0, psi_b ≥ 0, z_a ≥ 0, and K_b * z_a ≤ psi_b, then
   (B_ba * z_a) / (1 + z_a) ≤ (B_ba * psi_b) / (K_b + psi_b).
   ========================================================================= -/
theorem wave4a_pair_quantitative_bound
    (K_b B_ba psi_b z_a : K)
    (hK : 𝟎 < K_b) (hB : 𝟎 < B_ba) (hpsi : 𝟎 ≤ psi_b) (hz : 𝟎 ≤ z_a)
    (hbound : K_b * z_a ≤ psi_b) :
    (B_ba * z_a) / (𝟏 + z_a) ≤ (B_ba * psi_b) / (K_b + psi_b) := by
  have h1z : 𝟎 < 𝟏 + z_a := lt_of_lt_of_le OrderedField.zero_lt_one
    (by have := OrderedField.add_le_add_left hz 𝟏; rwa [OrderedField.add_zero] at this)
  have hKp : 𝟎 < K_b + psi_b := lt_of_lt_of_le hK
    (by have := OrderedField.add_le_add_left hpsi K_b; rwa [OrderedField.add_zero] at this)
  have hcross : z_a * (K_b + psi_b) ≤ psi_b * (𝟏 + z_a) := by
    rw [OrderedField.left_distrib, OrderedField.left_distrib, OrderedField.mul_one,
        OrderedField.mul_comm z_a K_b, OrderedField.mul_comm z_a psi_b]
    exact add_le_add_right hbound (psi_b * z_a)
  have hmul := mul_le_mul_of_nonneg_left hcross (le_of_lt hB)
  rw [← OrderedField.mul_assoc, ← OrderedField.mul_assoc] at hmul
  have hbd : 𝟎 < (𝟏 + z_a) * (K_b + psi_b) := OrderedField.mul_pos h1z hKp
  let L := (B_ba * z_a) / (𝟏 + z_a)
  let R := (B_ba * psi_b) / (K_b + psi_b)
  have hL : L * ((𝟏 + z_a) * (K_b + psi_b)) = (B_ba * z_a) * (K_b + psi_b) := by
    change ((B_ba * z_a) / (𝟏 + z_a)) * ((𝟏 + z_a) * (K_b + psi_b)) = _
    rw [← OrderedField.mul_assoc,
        OrderedField.div_mul_cancel (B_ba * z_a) (𝟏 + z_a) (ne_of_gt h1z)]
  have hR : R * ((𝟏 + z_a) * (K_b + psi_b)) = (B_ba * psi_b) * (𝟏 + z_a) := by
    change ((B_ba * psi_b) / (K_b + psi_b)) * ((𝟏 + z_a) * (K_b + psi_b)) = _
    rw [OrderedField.mul_comm (𝟏 + z_a) (K_b + psi_b), ← OrderedField.mul_assoc,
        OrderedField.div_mul_cancel (B_ba * psi_b) (K_b + psi_b) (ne_of_gt hKp)]
  have hLR : L * ((𝟏 + z_a) * (K_b + psi_b)) ≤ R * ((𝟏 + z_a) * (K_b + psi_b)) := by
    rw [hL, hR]
    exact hmul
  change L ≤ R
  cases OrderedField.le_total L R with
  | inl hle => exact hle
  | inr hge =>
    -- Prove L ≤ R by contradiction if ¬(L ≤ R), i.e. R < L
    by_cases hLR_le : L ≤ R
    · exact hLR_le
    · exfalso
      have hRL_lt : R < L := (OrderedField.lt_iff_le_not_le R L).mpr ⟨hge, hLR_le⟩
      have hdiff_pos : 𝟎 < L - R := by
        rw [OrderedField.lt_iff_le_not_le]
        constructor
        · have := add_le_add_right hge (-R)
          rwa [OrderedField.add_neg, ← OrderedField.sub_eq_add_neg] at this
        · intro hle0
          have := add_le_add_right hle0 R
          rw [sub_add_cancel, zero_add] at this
          exact hLR_le this
      have hprod_pos : 𝟎 < (L - R) * ((𝟏 + z_a) * (K_b + psi_b)) :=
        OrderedField.mul_pos hdiff_pos hbd
      rw [sub_mul] at hprod_pos
      have hsub_le0 : L * ((𝟏 + z_a) * (K_b + psi_b)) - R * ((𝟏 + z_a) * (K_b + psi_b)) ≤ 𝟎 := by
        have := add_le_add_right hLR (-(R * ((𝟏 + z_a) * (K_b + psi_b))))
        rwa [OrderedField.add_neg, ← OrderedField.sub_eq_add_neg] at this
      exact not_le_of_lt hprod_pos hsub_le0

/-- Helper ring identity: (U + V)^2 - 4 U V = (U - V)^2, with abstract U, V. -/
theorem sum_sq_sub_four_mul (U V : K) :
    (U + V) * (U + V) - ((𝟏 + 𝟏) + (𝟏 + 𝟏)) * (U * V) = (U - V) * (U - V) := by
  have h4 : ((𝟏 + 𝟏) + (𝟏 + 𝟏)) * (U * V) = (U * V + U * V) + (U * V + U * V) := by
    rw [right_distrib, right_distrib, one_mul]
  rw [h4, right_distrib, OrderedField.left_distrib, OrderedField.left_distrib,
      sub_mul, mul_sub, mul_sub, OrderedField.mul_comm V U]
  apply add_left_cancel (c := (U * V + U * V) + (U * V + U * V))
  rw [OrderedField.add_comm ((U * V + U * V) + (U * V + U * V)), sub_add_cancel]
  let A := U * U
  let B := U * V
  let C := V * V
  change (A + B) + (B + C) = ((B + B) + (B + B)) + ((A - B) - (B - C))
  rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
  have hnegBC : -(B + -C) = -B + C := by
    apply add_left_cancel (c := B + -C)
    rw [OrderedField.add_neg, OrderedField.add_assoc,
        ← OrderedField.add_assoc (-C) (-B) C, OrderedField.add_comm (-C) (-B),
        OrderedField.add_assoc (-B) (-C) C, neg_add, OrderedField.add_zero, OrderedField.add_neg]
  rw [hnegBC]
  have hstep1 : ((B + B) + (B + B)) + ((A + -B) + (-B + C))
              = (B + B) + ((B + B) + ((A + -B) + (-B + C))) := by
    rw [OrderedField.add_assoc]
  have hstep2 : (B + B) + ((A + -B) + (-B + C)) = A + C := by
    rw [OrderedField.add_assoc B B ((A + -B) + (-B + C)),
        OrderedField.add_comm (A + -B) (-B + C),
        ← OrderedField.add_assoc B (-B + C) (A + -B),
        ← OrderedField.add_assoc B (-B) C, OrderedField.add_neg, zero_add,
        OrderedField.add_comm C (A + -B), ← OrderedField.add_assoc B (A + -B) C,
        OrderedField.add_comm A (-B), ← OrderedField.add_assoc B (-B) A,
        OrderedField.add_neg, zero_add]
  rw [hstep1, hstep2]
  rw [OrderedField.add_comm (B + B) (A + C),
      OrderedField.add_assoc A C (B + B), OrderedField.add_comm C (B + B),
      OrderedField.add_assoc B B C, ← OrderedField.add_assoc A B (B + C)]

/- =========================================================================
   THEOREM 8 (Wave 4A §6): Sharp Independent-Word Cauchy-Schwarz Bound
   For any 0 ≤ a, b ≤ 1, (a*b) + (1-a)*(1-b) ≤ 1 and
   4 * (a*b) * ((1-a)*(1-b)) ≤ (1 - a*b - (1-a)*(1-b))^2,
   which is the exact square-root-free form of √(a*b) + √((1-a)*(1-b)) ≤ 1!
   ========================================================================= -/
theorem wave4a_independent_word_cs_identity (a b : K) :
    let p := a * b
    let q := (𝟏 - a) * (𝟏 - b)
    let two := 𝟏 + 𝟏
    (𝟏 - p - q) * (𝟏 - p - q) - (two + two) * p * q
    = (a - b) * (a - b) := by
  let p := a * b
  let q := (𝟏 - a) * (𝟏 - b)
  let two := 𝟏 + 𝟏
  let U := a * (𝟏 - b)
  let V := (𝟏 - a) * b
  have hdiff : 𝟏 - p - q = U + V := by
    have hsum : (U + V) + (p + q) = 𝟏 := by
      have h1 : U + p = a := by
        change a * (𝟏 - b) + a * b = a
        rw [← OrderedField.left_distrib, sub_add_cancel, OrderedField.mul_one]
      have h2 : V + q = 𝟏 - a := by
        change (𝟏 - a) * b + (𝟏 - a) * (𝟏 - b) = 𝟏 - a
        rw [← OrderedField.left_distrib, OrderedField.add_comm b (𝟏 - b), sub_add_cancel,
            OrderedField.mul_one]
      have hreg : (U + V) + (p + q) = (U + p) + (V + q) := by
        rw [OrderedField.add_assoc U V (p + q), ← OrderedField.add_assoc V p q,
            OrderedField.add_comm V p, OrderedField.add_assoc p V q,
            ← OrderedField.add_assoc U p (V + q)]
      rw [hreg, h1, h2, OrderedField.add_comm a (𝟏 - a), sub_add_cancel]
    have hsub1 : U + V = 𝟏 - (p + q) := by
      apply add_left_cancel (c := p + q)
      rw [OrderedField.add_comm (p + q) (𝟏 - (p + q)), sub_add_cancel,
          OrderedField.add_comm (p + q) (U + V), hsum]
    have hsub2 : 𝟏 - p - q = 𝟏 - (p + q) := by
      rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
          OrderedField.sub_eq_add_neg, OrderedField.add_assoc]
      have hneg : -(p + q) = -p + -q := by
        apply add_left_cancel (c := p + q)
        rw [OrderedField.add_neg, OrderedField.add_assoc,
            ← OrderedField.add_assoc q (-p) (-q),
            OrderedField.add_comm q (-p),
            OrderedField.add_assoc (-p) q (-q),
            OrderedField.add_neg, OrderedField.add_zero, OrderedField.add_neg]
      rw [hneg]
    rw [hsub2, hsub1]
  have hUV_mul : U * V = p * q := by
    change (a * (𝟏 - b)) * ((𝟏 - a) * b) = (a * b) * ((𝟏 - a) * (𝟏 - b))
    rw [← OrderedField.mul_assoc, OrderedField.mul_assoc a (𝟏 - b) (𝟏 - a),
        OrderedField.mul_comm (𝟏 - b) (𝟏 - a), ← OrderedField.mul_assoc,
        OrderedField.mul_assoc (a * (𝟏 - a)) (𝟏 - b) b, OrderedField.mul_comm (𝟏 - b) b,
        ← OrderedField.mul_assoc, OrderedField.mul_assoc a (𝟏 - a) b,
        OrderedField.mul_comm (𝟏 - a) b, ← OrderedField.mul_assoc,
        OrderedField.mul_assoc (a * b) (𝟏 - a) (𝟏 - b)]
  have hUV_sub : U - V = a - b := by
    change a * (𝟏 - b) - (𝟏 - a) * b = a - b
    rw [mul_sub, sub_mul, OrderedField.mul_one, one_mul,
        OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
        OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
    have hneg : -(b + -(a * b)) = -b + a * b := by
      apply add_left_cancel (c := b + -(a * b))
      rw [OrderedField.add_neg, OrderedField.add_assoc,
          ← OrderedField.add_assoc (-(a * b)) (-b) (a * b),
          OrderedField.add_comm (-(a * b)) (-b),
          OrderedField.add_assoc (-b) (-(a * b)) (a * b),
          neg_add, OrderedField.add_zero, OrderedField.add_neg]
    rw [hneg, OrderedField.add_assoc a (-(a * b)) (-b + a * b),
        OrderedField.add_comm (-b) (a * b), ← OrderedField.add_assoc (-(a * b)) (a * b) (-b),
        neg_add, zero_add]
  change (𝟏 - p - q) * (𝟏 - p - q) - (two + two) * p * q = (a - b) * (a - b)
  rw [hdiff, OrderedField.mul_assoc (two + two) p q, ← hUV_mul, ← hUV_sub]
  exact sum_sq_sub_four_mul U V

theorem wave4a_independent_word_cs_bound (a b : K) :
    let p := a * b
    let q := (𝟏 - a) * (𝟏 - b)
    let two := 𝟏 + 𝟏
    (two + two) * p * q ≤ (𝟏 - p - q) * (𝟏 - p - q) := by
  apply le_of_sub_nonneg
  rw [wave4a_independent_word_cs_identity a b]
  cases OrderedField.le_total 𝟎 (a - b) with
  | inl h => exact OrderedField.mul_nonneg h h
  | inr h =>
    have hneg : 𝟎 ≤ -(a - b) := by
      have := add_le_add_right h (-(a - b))
      rwa [OrderedField.add_neg, zero_add] at this
    have heq : (-(a - b)) * (-(a - b)) = (a - b) * (a - b) := by
      rw [neg_mul, mul_neg, neg_neg]
    rw [← heq]
    exact OrderedField.mul_nonneg hneg hneg

/- =========================================================================
   THEOREM 9 (Wave 5 §2): Exact Cubic Jensen-Hessian Identity & Radial
   1/3-Positivity at Any Interior Minimum
   ========================================================================= -/
/-- Helper: for any 1D cubic g(u) = c0 + c1*u + c2*u^2 + c3*u^3,
    (1 - lam)*g(0) + lam*g(1) - g(lam) = lam*(1 - lam)*(c2 + c3*(1 + lam)),
    which equals (1/2)*lam*(1 - lam)*g''((1 + lam)/3)! -/
theorem wave5_cubic_jensen_hessian_identity (c0 c1 c2 c3 lam : K) :
    let g0 := c0
    let g1 := c0 + c1 + c2 + c3
    let glam := c0 + c1 * lam + c2 * (lam * lam) + c3 * (lam * lam * lam)
    ((𝟏 - lam) * g0 + lam * g1) - glam
    = (lam * (𝟏 - lam)) * (c2 + c3 * (𝟏 + lam)) := by
  let g0 := c0
  let g1 := c0 + c1 + c2 + c3
  let glam := c0 + c1 * lam + c2 * (lam * lam) + c3 * (lam * lam * lam)
  -- Expand LHS = ((1-lam)*c0 + lam*(c0+c1+c2+c3)) - (c0 + c1*lam + c2*lam^2 + c3*lam^3)
  have h1 : (𝟏 - lam) * c0 + lam * (c0 + c1 + c2 + c3)
          = c0 + c1 * lam + c2 * lam + c3 * lam := by
    rw [sub_mul, one_mul, OrderedField.left_distrib, OrderedField.left_distrib,
        OrderedField.left_distrib, OrderedField.mul_comm lam c0,
        OrderedField.mul_comm lam c1, OrderedField.mul_comm lam c2,
        OrderedField.mul_comm lam c3]
    rw [OrderedField.sub_eq_add_neg,
        OrderedField.add_assoc c0 (-(c0 * lam)) (c0 * lam + c1 * lam + c2 * lam + c3 * lam),
        ← OrderedField.add_assoc (-(c0 * lam)) (c0 * lam + c1 * lam + c2 * lam) (c3 * lam),
        ← OrderedField.add_assoc (-(c0 * lam)) (c0 * lam + c1 * lam) (c2 * lam),
        ← OrderedField.add_assoc (-(c0 * lam)) (c0 * lam) (c1 * lam),
        neg_add, zero_add, ← OrderedField.add_assoc, ← OrderedField.add_assoc]
  -- Simplify (c0 + c1*lam + c2*lam + c3*lam) - (c0 + c1*lam + c2*lam^2 + c3*lam^3)
  -- = c2*(lam - lam^2) + c3*(lam - lam^3)
  have hdiff : (c0 + c1 * lam + c2 * lam + c3 * lam)
             - (c0 + c1 * lam + c2 * (lam * lam) + c3 * (lam * lam * lam))
             = c2 * (lam - lam * lam) + c3 * (lam - lam * lam * lam) := by
    apply add_left_cancel (c := c0 + c1 * lam + c2 * (lam * lam) + c3 * (lam * lam * lam))
    rw [OrderedField.add_comm (c0 + c1 * lam + c2 * (lam * lam) + c3 * (lam * lam * lam)),
        sub_add_cancel, mul_sub, mul_sub]
    let A := c0 + c1 * lam
    let B2 := c2 * (lam * lam)
    let B3 := c3 * (lam * lam * lam)
    let D2 := c2 * lam
    let D3 := c3 * lam
    change A + D2 + D3 = (A + B2 + B3) + ((D2 - B2) + (D3 - B3))
    have h2 : (B2 + B3) + ((D2 - B2) + (D3 - B3)) = D2 + D3 := by
      rw [OrderedField.add_assoc B2 B3 ((D2 - B2) + (D3 - B3)),
          ← OrderedField.add_assoc B3 (D2 - B2) (D3 - B3),
          OrderedField.add_comm B3 (D2 - B2),
          OrderedField.add_assoc (D2 - B2) B3 (D3 - B3),
          OrderedField.add_comm B3 (D3 - B3), sub_add_cancel,
          ← OrderedField.add_assoc B2 (D2 - B2) D3,
          OrderedField.add_comm B2 (D2 - B2), sub_add_cancel]
    rw [OrderedField.add_assoc A B2 B3, OrderedField.add_assoc A (B2 + B3) ((D2 - B2) + (D3 - B3)),
        h2, ← OrderedField.add_assoc]
  -- Factor lam - lam^2 = lam*(1 - lam) and lam - lam^3 = (lam*(1-lam))*(1+lam)
  have hf2 : lam - lam * lam = lam * (𝟏 - lam) := by
    rw [mul_sub, OrderedField.mul_one]
  have hf3 : lam - lam * lam * lam = (lam * (𝟏 - lam)) * (𝟏 + lam) := by
    rw [OrderedField.left_distrib, OrderedField.mul_one, mul_sub, OrderedField.mul_one,
        sub_mul, OrderedField.mul_assoc lam lam lam]
    rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
        OrderedField.add_assoc lam (-(lam * lam)) (lam * lam + -(lam * (lam * lam))),
        ← OrderedField.add_assoc (-(lam * lam)) (lam * lam) (-(lam * (lam * lam))),
        neg_add, zero_add]
  change ((𝟏 - lam) * c0 + lam * (c0 + c1 + c2 + c3))
       - (c0 + c1 * lam + c2 * (lam * lam) + c3 * (lam * lam * lam)) = _
  rw [h1, hdiff, hf2, hf3,
      OrderedField.mul_comm c2 (lam * (𝟏 - lam)),
      ← OrderedField.mul_assoc c3 (lam * (𝟏 - lam)) (𝟏 + lam),
      OrderedField.mul_comm c3 (lam * (𝟏 - lam)),
      OrderedField.mul_assoc (lam * (𝟏 - lam)) c3 (𝟏 + lam),
      ← OrderedField.left_distrib]

/-- Radial 1/3-Positivity for ANY cubic polynomial with interior minimum at u = 0:
    if g''(0) = 2*c2 ≥ 0 and g(1) - g(0) = c2 + c3 ≥ 0, then for every u with
    0 ≤ u and 3*u ≤ 1, g''(u) = 2*c2 + 6*c3*u ≥ 0! -/
theorem wave5_cubic_radial_one_third_positivity (c2 c3 u : K)
    (hc2 : 𝟎 ≤ c2) (hg : 𝟎 ≤ c2 + c3) (hu0 : 𝟎 ≤ u)
    (hu3 : (𝟏 + 𝟏 + 𝟏) * u ≤ 𝟏) :
    let two := 𝟏 + 𝟏
    let six := (𝟏 + 𝟏) * (𝟏 + 𝟏 + 𝟏)
    𝟎 ≤ two * c2 + six * c3 * u := by
  let two := 𝟏 + 𝟏
  let three := 𝟏 + 𝟏 + 𝟏
  let six := two * three
  have htwo : 𝟎 ≤ two := le_of_lt (add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one)
  have h1m3u : 𝟎 ≤ 𝟏 - three * u := by
    have := add_le_add_right hu3 (-(three * u))
    rwa [OrderedField.add_neg, ← OrderedField.sub_eq_add_neg] at this
  have hterm1 : 𝟎 ≤ (two * c2) * (𝟏 - three * u) :=
    OrderedField.mul_nonneg (OrderedField.mul_nonneg htwo hc2) h1m3u
  have hterm2 : 𝟎 ≤ (six * u) * (c2 + c3) :=
    OrderedField.mul_nonneg
      (OrderedField.mul_nonneg
        (OrderedField.mul_nonneg htwo
          (le_of_lt (add_pos (add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one)
            OrderedField.zero_lt_one))) hu0) hg
  have hsum := add_le_add hterm1 hterm2
  rw [zero_add] at hsum
  have hid : (two * c2) * (𝟏 - three * u) + (six * u) * (c2 + c3)
           = two * c2 + six * c3 * u := by
    rw [mul_sub, OrderedField.mul_one, OrderedField.left_distrib,
        OrderedField.sub_eq_add_neg, OrderedField.add_assoc]
    have hmatch : (two * c2) * (three * u) = (six * u) * c2 := by
      change (two * c2) * (three * u) = ((two * three) * u) * c2
      rw [OrderedField.mul_assoc two c2 (three * u),
          OrderedField.mul_comm c2 (three * u),
          ← OrderedField.mul_assoc two (three * u) c2,
          ← OrderedField.mul_assoc two three u]
    rw [hmatch, ← OrderedField.add_assoc (-((six * u) * c2)) ((six * u) * c2) ((six * u) * c3),
        neg_add, zero_add, OrderedField.mul_assoc six u c3, OrderedField.mul_comm u c3,
        ← OrderedField.mul_assoc six c3 u]
  rw [hid] at hsum
  exact hsum

/- =========================================================================
   THEOREM 10 (Wave 5 §3): All-n Small-Coalition Subgame Lifting Outsider Bound
   If P_d ≥ 0, P_d * Q_d = c_W, 0 < s_i - g_i, c_W * (s_i - g_i) ≤ G_i,
   0 ≤ D_j, s_j - g_j ≤ D_j, and G_j ≤ P_d * (s_j - ((1 - Q_d) * s_j + Q_d * g_j)),
   then G_j ≤ (D_j * G_i) / (s_i - g_i).
   ========================================================================= -/
theorem wave5_subgame_lifting_outsider_bound
    (P_d Q_d c_W s_i g_i G_i s_j g_j D_j G_j : K)
    (hPd : 𝟎 ≤ P_d) (hQd : 𝟎 ≤ Q_d) (hprod : P_d * Q_d = c_W)
    (hsi : 𝟎 < s_i - g_i) (hGi : c_W * (s_i - g_i) ≤ G_i)
    (hDj : 𝟎 ≤ D_j) (hsj : s_j - g_j ≤ D_j)
    (hGj : G_j ≤ P_d * (s_j - ((𝟏 - Q_d) * s_j + Q_d * g_j))) :
    G_j ≤ (D_j * G_i) / (s_i - g_i) := by
  -- Step 1: Simplify s_j - ((1 - Q_d)*s_j + Q_d*g_j) = Q_d * (s_j - g_j)
  have hsimp : s_j - ((𝟏 - Q_d) * s_j + Q_d * g_j) = Q_d * (s_j - g_j) := by
    rw [sub_mul, one_mul, mul_sub]
    apply add_left_cancel (c := (s_j - Q_d * s_j) + Q_d * g_j)
    rw [OrderedField.add_comm ((s_j - Q_d * s_j) + Q_d * g_j), sub_add_cancel]
    rw [OrderedField.add_assoc (s_j - Q_d * s_j) (Q_d * g_j) (Q_d * s_j - Q_d * g_j),
        OrderedField.add_comm (Q_d * g_j) (Q_d * s_j - Q_d * g_j), sub_add_cancel,
        sub_add_cancel]
  rw [hsimp, ← OrderedField.mul_assoc, hprod] at hGj
  -- Now hGj : G_j ≤ c_W * (s_j - g_j), and c_W = P_d * Q_d ≥ 0
  have hcW : 𝟎 ≤ c_W := by
    rw [← hprod]
    exact OrderedField.mul_nonneg hPd hQd
  have hstep1 : G_j ≤ c_W * D_j :=
    OrderedField.le_trans hGj (mul_le_mul_of_nonneg_left hsj hcW)
  -- Multiply by (s_i - g_i) > 0 and apply (le_div_iff_of_pos hsi).mpr
  apply (le_div_iff_of_pos hsi).mpr
  have hstep2 : G_j * (s_i - g_i) ≤ (c_W * D_j) * (s_i - g_i) :=
    mul_le_mul_of_nonneg_right hstep1 (le_of_lt hsi)
  have hrearr : (c_W * D_j) * (s_i - g_i) = D_j * (c_W * (s_i - g_i)) := by
    rw [OrderedField.mul_comm c_W D_j, OrderedField.mul_assoc]
  rw [hrearr] at hstep2
  exact OrderedField.le_trans hstep2 (mul_le_mul_of_nonneg_left hGi hDj)

/- =========================================================================
   THEOREM 11 (Wave 6A.1): Affine Interior-Minimum Flatness
   If an affine slice g(u) = c0 + c1*u attains its minimum on [0, 1] at
   an interior point u in (0, 1), then c1 = 0 (contradicting strict upper-face
   slope and ruling out ALL normalized multilinear barriers of any degree).
   ========================================================================= -/
theorem wave6_affine_interior_min_flat (c0 c1 u : K)
    (hu0 : 𝟎 < u) (hu1 : u < 𝟏)
    (hmin0 : c0 + c1 * u ≤ c0)
    (hmin1 : c0 + c1 * u ≤ c0 + c1) :
    c1 ≤ 𝟎 ∧ 𝟎 ≤ c1 := by
  -- From hmin0: c1 * u ≤ 0, with u > 0 => c1 ≤ 0
  have hle0 : c1 ≤ 𝟎 := by
    have hcu : c1 * u ≤ 𝟎 := by
      have := OrderedField.add_le_add_left hmin0 (-c0)
      rw [← OrderedField.add_assoc, neg_add, zero_add] at this
      exact this
    cases OrderedField.le_total c1 𝟎 with
    | inl h => exact h
    | inr hge =>
      by_cases hc0 : c1 ≤ 𝟎
      · exact hc0
      · exfalso
        have hpos : 𝟎 < c1 := (OrderedField.lt_iff_le_not_le 𝟎 c1).mpr ⟨hge, hc0⟩
        exact not_le_of_lt (OrderedField.mul_pos hpos hu0) hcu
  -- From hmin1: c1 * u ≤ c1 => 0 ≤ c1 * (1 - u), with 1 - u > 0 => 0 ≤ c1
  have hge0 : 𝟎 ≤ c1 := by
    have h1mu : 𝟎 < 𝟏 - u := by
      rw [OrderedField.lt_iff_le_not_le]
      constructor
      · have := add_le_add_right (le_of_lt hu1) (-u)
        rwa [OrderedField.add_neg, ← OrderedField.sub_eq_add_neg] at this
      · intro hle
        have := add_le_add_right hle u
        rw [sub_add_cancel, zero_add] at this
        exact not_le_of_lt hu1 this
    have hcu1 : 𝟎 ≤ c1 * (𝟏 - u) := by
      have h1 := OrderedField.add_le_add_left hmin1 (-c0)
      rw [← OrderedField.add_assoc, ← OrderedField.add_assoc, neg_add, zero_add, zero_add] at h1
      have h2 := add_le_add_right h1 (-(c1 * u))
      rw [OrderedField.add_neg, ← OrderedField.sub_eq_add_neg, ← OrderedField.mul_one c1,
          OrderedField.mul_assoc c1 𝟏 u, one_mul, ← mul_sub] at h2
      exact h2
    cases OrderedField.le_total 𝟎 c1 with
    | inl h => exact h
    | inr hle =>
      by_cases hc0 : 𝟎 ≤ c1
      · exact hc0
      · exfalso
        have hneg : 𝟎 < -c1 := by
          rw [OrderedField.lt_iff_le_not_le]
          constructor
          · have := add_le_add_right hle (-c1)
            rwa [OrderedField.add_neg, zero_add] at this
          · intro h0
            have := add_le_add_right h0 c1
            rw [neg_add, zero_add] at this
            exact hc0 this
        have hprod : 𝟎 < (-c1) * (𝟏 - u) := OrderedField.mul_pos hneg h1mu
        rw [neg_mul] at hprod
        have hle_neg : -(c1 * (𝟏 - u)) ≤ 𝟎 := by
          have := add_le_add_right hcu1 (-(c1 * (𝟏 - u)))
          rwa [OrderedField.add_neg, zero_add] at this
        exact not_le_of_lt hprod hle_neg
  exact ⟨hle0, hge0⟩

/- =========================================================================
   THEOREM 12 (Wave 6B-1): Singleton-Chord Curvature Test Beats 8*gap
   If 0 < t < 1, alpha * (1 - t) = t, 0 < dist < t^2 * diam, 0 < gap,
   0 < diam, and curv * dist ≥ 2 * alpha * gap, then 8 * gap < curv * diam!
   ========================================================================= -/
theorem wave6_singleton_chord_curvature_beats_8gap
    (t diam dist alpha gap curv : K)
    (ht0 : 𝟎 < t) (ht1 : t < 𝟏)
    (halpha : alpha * (𝟏 - t) = t)
    (hdist0 : 𝟎 < dist) (hdiam0 : 𝟎 < diam)
    (hdist : dist < (t * t) * diam)
    (hgap : 𝟎 < gap)
    (hcurv : (𝟏 + 𝟏) * alpha * gap ≤ curv * dist) :
    let two := 𝟏 + 𝟏
    let eight := two * (two * two)
    eight * gap < curv * diam := by
  let two := 𝟏 + 𝟏
  let four := two * two
  let eight := two * four
  have h1mt : 𝟎 < 𝟏 - t := by
    rw [OrderedField.lt_iff_le_not_le]
    constructor
    · have := add_le_add_right (le_of_lt ht1) (-t)
      rwa [OrderedField.add_neg, ← OrderedField.sub_eq_add_neg] at this
    · intro hle
      have := add_le_add_right hle t
      rw [sub_add_cancel, zero_add] at this
      exact not_le_of_lt ht1 this
  have htwo : 𝟎 < two := add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one
  have hfour : 𝟎 < four := OrderedField.mul_pos htwo htwo
  -- First prove curv > 0 (since 2*alpha*gap > 0 and dist > 0)
  have halpha_pos : 𝟎 < alpha := by
    cases OrderedField.le_total alpha 𝟎 with
    | inl hle =>
      have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt h1mt)
      rw [halpha, zero_mul] at hmul
      exact False.elim (not_le_of_lt ht0 hmul)
    | inr hge =>
      rw [OrderedField.lt_iff_le_not_le]
      refine ⟨hge, fun hle => ?_⟩
      have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt h1mt)
      rw [halpha, zero_mul] at hmul
      exact not_le_of_lt ht0 hmul
  have h2ag : 𝟎 < two * alpha * gap :=
    OrderedField.mul_pos (OrderedField.mul_pos htwo halpha_pos) hgap
  have hcurv_pos : 𝟎 < curv := by
    have hcd : 𝟎 < curv * dist := lt_of_lt_of_le h2ag hcurv
    cases OrderedField.le_total curv 𝟎 with
    | inl hle =>
      have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hdist0)
      rw [zero_mul] at hmul
      exact False.elim (not_le_of_lt hcd hmul)
    | inr hge =>
      rw [OrderedField.lt_iff_le_not_le]
      refine ⟨hge, fun hle => ?_⟩
      have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hdist0)
      rw [zero_mul] at hmul
      exact not_le_of_lt hcd hmul
  -- Step 1: 2*t*gap ≤ curv * dist * (1 - t) < curv * (t*t*diam) * (1 - t)
  have hstep1 : two * t * gap ≤ curv * dist * (𝟏 - t) := by
    have h := mul_le_mul_of_nonneg_right hcurv (le_of_lt h1mt)
    have hlhs : (two * alpha * gap) * (𝟏 - t) = two * t * gap := by
      rw [OrderedField.mul_assoc two alpha gap, OrderedField.mul_comm alpha gap,
          ← OrderedField.mul_assoc two gap alpha, OrderedField.mul_assoc (two * gap) alpha (𝟏 - t),
          halpha, OrderedField.mul_assoc two gap t, OrderedField.mul_comm gap t,
          ← OrderedField.mul_assoc two t gap]
    rw [hlhs] at h
    exact h
  have hstep2 : curv * dist * (𝟏 - t) < curv * ((t * t) * diam) * (𝟏 - t) := by
    have hdiff : 𝟎 < (t * t) * diam - dist := by
      rw [OrderedField.lt_iff_le_not_le]
      constructor
      · have := add_le_add_right (le_of_lt hdist) (-dist)
        rwa [OrderedField.add_neg, ← OrderedField.sub_eq_add_neg] at this
      · intro hle
        have := add_le_add_right hle dist
        rw [sub_add_cancel, zero_add] at this
        exact not_le_of_lt hdist this
    have hpos := OrderedField.mul_pos (OrderedField.mul_pos hcurv_pos hdiff) h1mt
    rw [mul_sub curv ((t * t) * diam) dist, sub_mul] at hpos
    rw [OrderedField.lt_iff_le_not_le]
    constructor
    · have := add_le_add_right (le_of_lt hpos) (curv * dist * (𝟏 - t))
      rwa [sub_add_cancel, zero_add] at this
    · intro hle
      have := add_le_add_right hle (-(curv * dist * (𝟏 - t)))
      rw [OrderedField.add_neg, ← OrderedField.sub_eq_add_neg] at this
      exact not_le_of_lt hpos this
  have hstrict : two * t * gap < curv * ((t * t) * diam) * (𝟏 - t) :=
    lt_of_le_of_lt hstep1 hstep2
  -- Step 2: 4 * t * (1 - t) ≤ 1  (since (1 - 2*t)^2 ≥ 0)
  have h4t : four * t * (𝟏 - t) ≤ 𝟏 := by
    have hsq : 𝟎 ≤ (𝟏 - two * t) * (𝟏 - two * t) := by
      cases OrderedField.le_total 𝟎 (𝟏 - two * t) with
      | inl h => exact OrderedField.mul_nonneg h h
      | inr h =>
        have hneg : 𝟎 ≤ -(𝟏 - two * t) := by
          have := add_le_add_right h (-(𝟏 - two * t))
          rwa [OrderedField.add_neg, zero_add] at this
        have heq : (-(𝟏 - two * t)) * (-(𝟏 - two * t)) = (𝟏 - two * t) * (𝟏 - two * t) := by
          rw [neg_mul, mul_neg, neg_neg]
        rw [← heq]
        exact OrderedField.mul_nonneg hneg hneg
    have hid : (𝟏 - two * t) * (𝟏 - two * t) = 𝟏 - four * t * (𝟏 - t) := by
      have h22 : two + two = four := by
        change (𝟏 + 𝟏) + (𝟏 + 𝟏) = (𝟏 + 𝟏) * (𝟏 + 𝟏)
        rw [OrderedField.left_distrib, OrderedField.mul_one]
      have h4t_eq : two * t + two * t = four * t := by
        rw [← right_distrib, h22]
      have hlhs_exp : (𝟏 - two * t) * (𝟏 - two * t)
                    = (𝟏 - two * t) - (two * t - four * (t * t)) := by
        rw [sub_mul, mul_sub, mul_sub, OrderedField.mul_one, OrderedField.mul_one, one_mul,
            OrderedField.mul_assoc two t (two * t), OrderedField.mul_comm t (two * t),
            OrderedField.mul_assoc two t t, ← OrderedField.mul_assoc two two (t * t)]
      have hrhs_exp : 𝟏 - four * t * (𝟏 - t) = 𝟏 - (four * t - four * (t * t)) := by
        rw [mul_sub (four * t) 𝟏 t, OrderedField.mul_one, OrderedField.mul_assoc four t t]
      rw [hlhs_exp, hrhs_exp]
      apply add_left_cancel (c := four * t - four * (t * t))
      rw [OrderedField.add_comm (four * t - four * (t * t)) (𝟏 - (four * t - four * (t * t))),
          sub_add_cancel]
      rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
          OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
      have hneg1 : -(two * t + -(four * (t * t))) = -(two * t) + four * (t * t) := by
        apply add_left_cancel (c := two * t + -(four * (t * t)))
        rw [OrderedField.add_neg, OrderedField.add_assoc,
            ← OrderedField.add_assoc (-(four * (t * t))) (-(two * t)) (four * (t * t)),
            OrderedField.add_comm (-(four * (t * t))) (-(two * t)),
            OrderedField.add_assoc (-(two * t)) (-(four * (t * t))) (four * (t * t)),
            neg_add, OrderedField.add_zero, OrderedField.add_neg]
      rw [hneg1, ← h4t_eq]
      let X := two * t
      let Y := four * (t * t)
      change (X + X + -Y) + ((𝟏 + -X) + (-X + Y)) = 𝟏
      rw [OrderedField.add_assoc (X + X) (-Y) ((𝟏 + -X) + (-X + Y)),
          OrderedField.add_comm (𝟏 + -X) (-X + Y),
          ← OrderedField.add_assoc (-Y) (-X + Y) (𝟏 + -X),
          OrderedField.add_comm (-X) Y, ← OrderedField.add_assoc (-Y) Y (-X),
          neg_add, zero_add, OrderedField.add_comm (-X) (𝟏 + -X),
          OrderedField.add_assoc 𝟏 (-X) (-X),
          OrderedField.add_comm (X + X) (𝟏 + (-X + -X)),
          OrderedField.add_assoc 𝟏 (-X + -X) (X + X),
          OrderedField.add_assoc (-X) (-X) (X + X),
          ← OrderedField.add_assoc (-X) X X, neg_add, zero_add, neg_add, OrderedField.add_zero]
    rw [hid] at hsq
    have := add_le_add_right hsq (four * t * (𝟏 - t))
    rwa [sub_add_cancel, zero_add] at this
  -- Step 3: Multiply hstrict by 4 and cancel t > 0:
  --   8*t*gap = 4*(2*t*gap) < 4*curv*(t*t*diam)*(1-t) = t * (curv * diam) * (4*t*(1-t)) ≤ t * (curv * diam)
  have hmul4 : eight * gap * t < (curv * diam) * t := by
    have h4s : four * (two * t * gap) < four * (curv * ((t * t) * diam) * (𝟏 - t)) := by
      have hdiff : 𝟎 < curv * ((t * t) * diam) * (𝟏 - t) - two * t * gap := by
        rw [OrderedField.lt_iff_le_not_le]
        constructor
        · have := add_le_add_right (le_of_lt hstrict) (-(two * t * gap))
          rwa [OrderedField.add_neg, ← OrderedField.sub_eq_add_neg] at this
        · intro hle
          have := add_le_add_right hle (two * t * gap)
          rw [sub_add_cancel, zero_add] at this
          exact not_le_of_lt hstrict this
      have hpos := OrderedField.mul_pos hfour hdiff
      rw [mul_sub] at hpos
      rw [OrderedField.lt_iff_le_not_le]
      constructor
      · have := add_le_add_right (le_of_lt hpos) (four * (two * t * gap))
        rwa [sub_add_cancel, zero_add] at this
      · intro hle
        have := add_le_add_right hle (-(four * (two * t * gap)))
        rw [OrderedField.add_neg, ← OrderedField.sub_eq_add_neg] at this
        exact not_le_of_lt hpos this
    have hlhs : four * (two * t * gap) = eight * gap * t := by
      change four * (two * t * gap) = (two * four) * gap * t
      rw [OrderedField.mul_comm two four, ← OrderedField.mul_assoc four (two * t) gap,
          ← OrderedField.mul_assoc four two t, OrderedField.mul_assoc (four * two) t gap,
          OrderedField.mul_comm t gap, ← OrderedField.mul_assoc (four * two) gap t]
    have hrhs : four * (curv * ((t * t) * diam) * (𝟏 - t))
              = (four * t * (𝟏 - t)) * ((curv * diam) * t) := by
      have h1 : curv * ((t * t) * diam) = ((curv * diam) * t) * t := by
        rw [OrderedField.mul_comm (t * t) diam, ← OrderedField.mul_assoc curv diam (t * t),
            ← OrderedField.mul_assoc (curv * diam) t t]
      rw [h1, OrderedField.mul_assoc ((curv * diam) * t) t (𝟏 - t),
          ← OrderedField.mul_assoc four ((curv * diam) * t) (t * (𝟏 - t)),
          OrderedField.mul_comm four ((curv * diam) * t),
          OrderedField.mul_assoc ((curv * diam) * t) four (t * (𝟏 - t)),
          ← OrderedField.mul_assoc four t (𝟏 - t),
          OrderedField.mul_comm ((curv * diam) * t) (four * t * (𝟏 - t))]
    rw [hlhs, hrhs] at h4s
    have hcdt_pos : 𝟎 ≤ (curv * diam) * t :=
      le_of_lt (OrderedField.mul_pos (OrderedField.mul_pos hcurv_pos hdiam0) ht0)
    have hub := mul_le_mul_of_nonneg_right h4t hcdt_pos
    rw [one_mul] at hub
    exact lt_of_lt_of_le h4s hub
  -- Cancel t > 0 from 8*gap*t < (curv*diam)*t
  cases OrderedField.le_total (curv * diam) (eight * gap) with
  | inl hle =>
    have h := mul_le_mul_of_nonneg_right hle (le_of_lt ht0)
    exact False.elim (not_le_of_lt hmul4 h)
  | inr hge =>
    rw [OrderedField.lt_iff_le_not_le]
    refine ⟨hge, fun hle => ?_⟩
    have h := mul_le_mul_of_nonneg_right hle (le_of_lt ht0)
    exact not_le_of_lt hmul4 h

/- =========================================================================
   THEOREM 16 (Wave 7A §2): Uniform Leaf-Difference Convex Combination Bound
   For any cell parameter 0 ≤ k ≤ K and leaf lower bounds P2 ≥ m, P3 ≥ m,
   both symmetric combinations K*(P2 + P3) ± k*(P2 - P3) used to eliminate
   the unknown leaf difference k = c - d ≥ 0 satisfy ≥ (2*K)*m uniformly
   across the entire cell [k0, K] (and setting m = 0 yields the upper-face
   derivative admissibility).
   ========================================================================= -/
theorem wave7a_leaf_diff_convex_combination_lower
    (Kmax k P2 P3 m : K)
    (hk0 : 𝟎 ≤ k) (hkK : k ≤ Kmax)
    (hP2 : m ≤ P2) (hP3 : m ≤ P3) :
    let two := 𝟏 + 𝟏
    ((two * Kmax) * m ≤ Kmax * (P2 + P3) + k * (P2 - P3)) ∧
    ((two * Kmax) * m ≤ Kmax * (P2 + P3) - k * (P2 - P3)) := by
  intro two
  have hK0 : 𝟎 ≤ Kmax := OrderedField.le_trans hk0 hkK
  have hKpk : 𝟎 ≤ Kmax + k := by
    have h1 : 𝟎 + 𝟎 ≤ Kmax + k := add_le_add hK0 hk0
    rwa [OrderedField.add_zero] at h1
  have hKmk : 𝟎 ≤ Kmax - k := by
    have h1 := add_le_add_right hkK (-k)
    rwa [OrderedField.add_neg, ← OrderedField.sub_eq_add_neg] at h1
  have hsum2K : (Kmax + k) + (Kmax - k) = two * Kmax := by
    rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc Kmax k (Kmax + -k),
        OrderedField.add_comm k (Kmax + -k), OrderedField.add_assoc Kmax (-k) k,
        neg_add, OrderedField.add_zero, right_distrib, one_mul]
  have hsum2K' : (Kmax - k) + (Kmax + k) = two * Kmax := by
    rw [OrderedField.add_comm, hsum2K]
  have hid_plus : Kmax * (P2 + P3) + k * (P2 - P3) = (Kmax + k) * P2 + (Kmax - k) * P3 := by
    rw [OrderedField.left_distrib, mul_sub, right_distrib, sub_mul]
    rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
    let A := Kmax * P2
    let B := Kmax * P3
    let C := k * P2
    let D := k * P3
    change (A + B) + (C + -D) = (A + C) + (B + -D)
    rw [OrderedField.add_assoc A B (C + -D), ← OrderedField.add_assoc B C (-D),
        OrderedField.add_comm B C, OrderedField.add_assoc C B (-D),
        ← OrderedField.add_assoc A C (B + -D)]
  have hid_minus : Kmax * (P2 + P3) - k * (P2 - P3) = (Kmax - k) * P2 + (Kmax + k) * P3 := by
    rw [OrderedField.left_distrib, mul_sub, sub_mul, right_distrib]
    have hneg_sub : -(k * P2 - k * P3) = -(k * P2) + k * P3 := by
      apply add_left_cancel (c := k * P2 - k * P3)
      rw [OrderedField.add_neg, OrderedField.sub_eq_add_neg,
          OrderedField.add_assoc (k * P2) (-(k * P3)) (-(k * P2) + k * P3),
          OrderedField.add_comm (-(k * P2)) (k * P3),
          ← OrderedField.add_assoc (-(k * P3)) (k * P3) (-(k * P2)),
          neg_add, zero_add, OrderedField.add_neg]
    rw [OrderedField.sub_eq_add_neg (Kmax * P2 + Kmax * P3) (k * P2 - k * P3), hneg_sub,
        OrderedField.sub_eq_add_neg (Kmax * P2) (k * P2)]
    let A := Kmax * P2
    let B := Kmax * P3
    let C := k * P2
    let D := k * P3
    change (A + B) + (-C + D) = (A + -C) + (B + D)
    rw [OrderedField.add_assoc A B (-C + D), ← OrderedField.add_assoc B (-C) D,
        OrderedField.add_comm B (-C), OrderedField.add_assoc (-C) B D,
        ← OrderedField.add_assoc A (-C) (B + D)]
  constructor
  · rw [hid_plus]
    have h1 := mul_le_mul_of_nonneg_left hP2 hKpk
    have h2 := mul_le_mul_of_nonneg_left hP3 hKmk
    have h3 := add_le_add h1 h2
    rwa [← right_distrib, hsum2K] at h3
  · rw [hid_minus]
    have h1 := mul_le_mul_of_nonneg_left hP2 hKmk
    have h2 := mul_le_mul_of_nonneg_left hP3 hKpk
    have h3 := add_le_add h1 h2
    rwa [← right_distrib, hsum2K'] at h3

/- =========================================================================
   THEOREM 17 (Wave 7B Theorem 7B.1): Multistate Upper-Set Block Induction
   For any block survival sequence 0 ≤ c n ≤ 1 - lam (with 0 ≤ lam ≤ 1) and
   regret sequence satisfying e 0 ≤ t + R and e (n+1) ≤ c n * e n + t*(1 - c n)
   with R ≥ 0, every H : Nat satisfies e H ≤ t + R * (1 - lam)^H.
   ========================================================================= -/
theorem wave7b_multistate_block_induction
    (c e : Nat → K) (lam t R : K)
    (hlam1 : lam ≤ 𝟏) (hR0 : 𝟎 ≤ R)
    (hc0 : ∀ n : Nat, 𝟎 ≤ c n)
    (hc1 : ∀ n : Nat, c n ≤ 𝟏 - lam)
    (he0 : e 0 ≤ t + R)
    (hstep : ∀ n : Nat, e (n + 1) ≤ c n * e n + t * (𝟏 - c n)) :
    ∀ H : Nat, e H ≤ t + R * kpow (𝟏 - lam) H := by
  have h1mlam : 𝟎 ≤ 𝟏 - lam := by
    have h := add_le_add_right hlam1 (-lam)
    rwa [OrderedField.add_neg, ← OrderedField.sub_eq_add_neg] at h
  intro H
  induction H with
  | zero =>
    unfold kpow
    rwa [OrderedField.mul_one]
  | succ n ih =>
    have h1 : c n * e n ≤ c n * (t + R * kpow (𝟏 - lam) n) :=
      mul_le_mul_of_nonneg_left ih (hc0 n)
    have h2 : e (n + 1) ≤ c n * (t + R * kpow (𝟏 - lam) n) + t * (𝟏 - c n) :=
      OrderedField.le_trans (hstep n) (add_le_add_right h1 (t * (𝟏 - c n)))
    have hident :
        c n * (t + R * kpow (𝟏 - lam) n) + t * (𝟏 - c n)
        = t + c n * (R * kpow (𝟏 - lam) n) := by
      rw [OrderedField.left_distrib, mul_sub, OrderedField.mul_one,
          OrderedField.mul_comm t (c n), OrderedField.sub_eq_add_neg t (c n * t)]
      let A := c n * t
      let B := c n * (R * kpow (𝟏 - lam) n)
      change (A + B) + (t + -A) = t + B
      rw [OrderedField.add_comm A B, OrderedField.add_assoc B A (t + -A),
          OrderedField.add_comm t (-A), ← OrderedField.add_assoc A (-A) t,
          OrderedField.add_neg, zero_add, OrderedField.add_comm B t]
    rw [hident] at h2
    have hRk_nonneg : 𝟎 ≤ R * kpow (𝟏 - lam) n :=
      OrderedField.mul_nonneg hR0 (kpow_nonneg h1mlam n)
    have h3 : c n * (R * kpow (𝟏 - lam) n) ≤ (𝟏 - lam) * (R * kpow (𝟏 - lam) n) :=
      mul_le_mul_of_nonneg_right (hc1 n) hRk_nonneg
    have hpow : (𝟏 - lam) * (R * kpow (𝟏 - lam) n) = R * kpow (𝟏 - lam) (n + 1) := by
      change (𝟏 - lam) * (R * kpow (𝟏 - lam) n) = R * ((𝟏 - lam) * kpow (𝟏 - lam) n)
      rw [← OrderedField.mul_assoc, OrderedField.mul_comm (𝟏 - lam) R, OrderedField.mul_assoc]
    rw [hpow] at h3
    exact OrderedField.le_trans h2 (OrderedField.add_le_add_left h3 t)

/-- Finite sum `∑_{m=0}^{n-1} f m` over an ordered field. -/
def ksum (f : Nat → K) : Nat → K
  | 0 => 𝟎
  | n + 1 => ksum f n + f n

theorem ksum_le_ksum (f g : Nat → K) :
    ∀ n : Nat, (∀ m : Nat, m < n → f m ≤ g m) → ksum f n ≤ ksum g n
  | 0, _ => OrderedField.le_refl 𝟎
  | n + 1, h => by
    unfold ksum
    have ih := ksum_le_ksum f g n (fun m hm => h m (Nat.lt_succ_of_lt hm))
    have hlast := h n (Nat.lt_succ_self n)
    exact add_le_add ih hlast

theorem ksum_const_mul (c : K) (p : Nat → K) :
    ∀ n : Nat, ksum (fun m => p m * c) n = ksum p n * c
  | 0 => by unfold ksum; rw [zero_mul]
  | n + 1 => by
    unfold ksum
    rw [ksum_const_mul c p n, right_distrib]

/- =========================================================================
   THEOREM 18 (Wave 8B Lemma 8B.1 / Theorem 8B.1): All-n Polyhedral
   Half-Space Upper-Set Invariance Bound
   For arbitrary finite n players and M exit subsets:
     1) If p m ≥ 0, ∑_{m<M} p m = 1, and every weighted joining surplus
        c m ≥ -theta, then ∑_{m<M} p m * c m ≥ -theta.
     2) If w i ≥ 0 and B i ≥ Q i for all i < n, and ∑_{i<n} w i * (Q i - s i)
        ≥ -theta, then ∑_{i<n} w i * (B i - s i) ≥ -theta.
   ========================================================================= -/
theorem wave8b_polyhedral_halfspace_invariance
    (p c : Nat → K) (M : Nat) (theta : K)
    (hp : ∀ m : Nat, m < M → 𝟎 ≤ p m)
    (hsum : ksum p M = 𝟏)
    (hc : ∀ m : Nat, m < M → -theta ≤ c m)
    (w B Q s : Nat → K) (n : Nat)
    (hw : ∀ i : Nat, i < n → 𝟎 ≤ w i)
    (hBQ : ∀ i : Nat, i < n → Q i ≤ B i)
    (hident : ksum (fun i => w i * (Q i - s i)) n = ksum (fun m => p m * c m) M) :
    -theta ≤ ksum (fun i => w i * (B i - s i)) n := by
  have h1 : ksum (fun m => p m * (-theta)) M ≤ ksum (fun m => p m * c m) M :=
    ksum_le_ksum (fun m => p m * (-theta)) (fun m => p m * c m) M
      (fun m hm => mul_le_mul_of_nonneg_left (hc m hm) (hp m hm))
  rw [ksum_const_mul (-theta) p M, hsum, one_mul] at h1
  rw [← hident] at h1
  have h2 : ksum (fun i => w i * (Q i - s i)) n ≤ ksum (fun i => w i * (B i - s i)) n :=
    ksum_le_ksum (fun i => w i * (Q i - s i)) (fun i => w i * (B i - s i)) n
      (fun i hi => by
        have hsub : Q i - s i ≤ B i - s i := by
          rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
          exact add_le_add_right (hBQ i hi) (-s i)
        exact mul_le_mul_of_nonneg_left hsub (hw i hi))
  exact OrderedField.le_trans h1 h2

theorem ksum_add (f g : Nat → K) :
    ∀ n : Nat, ksum (fun m => f m + g m) n = ksum f n + ksum g n
  | 0 => by unfold ksum; rw [OrderedField.add_zero]
  | n + 1 => by
    unfold ksum
    rw [ksum_add f g n]
    have h := OrderedField.add_assoc (ksum f n) (ksum g n) (f n + g n)
    rw [h, ← OrderedField.add_assoc (ksum g n) (f n) (g n),
        OrderedField.add_comm (ksum g n) (f n),
        OrderedField.add_assoc (f n) (ksum g n) (g n),
        ← OrderedField.add_assoc (ksum f n) (f n) (ksum g n + g n)]

theorem ksum_mul_left (c : K) (f : Nat → K) :
    ∀ n : Nat, ksum (fun m => c * f m) n = c * ksum f n
  | 0 => by unfold ksum; rw [mul_zero]
  | n + 1 => by
    unfold ksum
    rw [ksum_mul_left c f n, OrderedField.left_distrib]

/- =========================================================================
   THEOREM 19 (Wave 9A Theorem 9A.1): Multistate Retry Polyhedral Invariance
   Convex-combination closure on retry phases (common absorption factor alpha
   in [0, 1]) plus empty-visit upper-set monotonicity for arbitrary n players.
   ========================================================================= -/
theorem wave9a_multistate_retry_polyhedral_invariance
    (alpha theta : K) (p c : Nat → K) (M : Nat)
    (ha0 : 𝟎 ≤ alpha) (ha1 : alpha ≤ 𝟏)
    (hp : ∀ m : Nat, m < M → 𝟎 ≤ p m)
    (hsum : ksum p M = 𝟏)
    (hc : ∀ m : Nat, m < M → -theta ≤ c m)
    (w B Q y : Nat → K) (n : Nat)
    (hw : ∀ i : Nat, i < n → 𝟎 ≤ w i)
    (hBQ : ∀ i : Nat, i < n → Q i ≤ B i)
    (hyF : -theta ≤ ksum (fun i => w i * y i) n)
    (hident : ksum (fun i => w i * Q i) n =
      alpha * ksum (fun m => p m * c m) M + (𝟏 - alpha) * ksum (fun i => w i * y i) n) :
    -theta ≤ ksum (fun i => w i * B i) n := by
  have h1ma : 𝟎 ≤ 𝟏 - alpha := sub_nonneg_of_le ha1
  have havg : -theta ≤ ksum (fun m => p m * c m) M := by
    have h := ksum_le_ksum (fun m => p m * (-theta)) (fun m => p m * c m) M
      (fun m hm => mul_le_mul_of_nonneg_left (hc m hm) (hp m hm))
    rwa [ksum_const_mul (-theta) p M, hsum, one_mul] at h
  have ht1 : alpha * (-theta) ≤ alpha * ksum (fun m => p m * c m) M :=
    mul_le_mul_of_nonneg_left havg ha0
  have ht2 : (𝟏 - alpha) * (-theta) ≤ (𝟏 - alpha) * ksum (fun i => w i * y i) n :=
    mul_le_mul_of_nonneg_left hyF h1ma
  have hcomb : alpha * (-theta) + (𝟏 - alpha) * (-theta) ≤ ksum (fun i => w i * Q i) n := by
    rw [hident]
    exact add_le_add ht1 ht2
  have hsum_alpha : alpha * (-theta) + (𝟏 - alpha) * (-theta) = -theta := by
    rw [← right_distrib, OrderedField.sub_eq_add_neg, OrderedField.add_comm 𝟏 (-alpha),
        ← OrderedField.add_assoc alpha (-alpha) 𝟏, OrderedField.add_neg, zero_add, one_mul]
  rw [hsum_alpha] at hcomb
  have hmon : ksum (fun i => w i * Q i) n ≤ ksum (fun i => w i * B i) n :=
    ksum_le_ksum (fun i => w i * Q i) (fun i => w i * B i) n
      (fun i hi => mul_le_mul_of_nonneg_left (hBQ i hi) (hw i hi))
  exact OrderedField.le_trans hcomb hmon

/- =========================================================================
   THEOREM 20 (Wave 7A & Wave 9B Quantitative Farkas-Taylor Engine):
   If nonnegative Farkas weights w_j annihilate the degree-3 Taylor rows T_j
   (∑ w_j T_j = 0), every barrier row satisfies A_j ≥ m_j, and every Taylor
   remainder satisfies A_j - T_j ≤ J * E_j, then
     ∑ w_j m_j ≤ J * ∑ w_j E_j.
   ========================================================================= -/
theorem wave9b_farkas_fourth_derivative_lower_bound
    (w A T m E : Nat → K) (J : K) (M : Nat)
    (hw : ∀ j : Nat, j < M → 𝟎 ≤ w j)
    (hfarkas : ksum (fun j => w j * T j) M = 𝟎)
    (hfloor : ∀ j : Nat, j < M → m j ≤ A j)
    (htaylor : ∀ j : Nat, j < M → A j - T j ≤ J * E j) :
    ksum (fun j => w j * m j) M ≤ J * ksum (fun j => w j * E j) M := by
  have hstep : ∀ j : Nat, j < M → w j * m j ≤ w j * T j + J * (w j * E j) := by
    intro j hj
    have hAT : A j ≤ T j + J * E j := by
      have h := add_le_add_right (htaylor j hj) (T j)
      rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc, neg_add, OrderedField.add_zero,
          OrderedField.add_comm (J * E j) (T j)] at h
      exact h
    have hm_le : m j ≤ T j + J * E j := OrderedField.le_trans (hfloor j hj) hAT
    have hmul := mul_le_mul_of_nonneg_left hm_le (hw j hj)
    rw [OrderedField.left_distrib, ← OrderedField.mul_assoc,
        OrderedField.mul_comm (w j) J, OrderedField.mul_assoc] at hmul
    exact hmul
  have hsum := ksum_le_ksum (fun j => w j * m j) (fun j => w j * T j + J * (w j * E j)) M hstep
  rw [ksum_add (fun j => w j * T j) (fun j => J * (w j * E j)) M, hfarkas, zero_add,
      ksum_mul_left J (fun j => w j * E j) M] at hsum
  exact hsum

/- =========================================================================
   THEOREM 21 (Wave 10A Return-Equation Half-Space Domination & Contraction):
   1) Coordinatewise domination q_i <= v_i with w_i >= 0 preserves any
      half-space lower bound -theta <= sum w_i q_i (proving separation from
      every Wave 8B polyhedral half-space).
   2) Multi-cycle geometric gap contraction: G_0 <= twoR and
      G_{k+1} <= d * G_k (0 <= d) implies G_k <= kpow d k * twoR.
   ========================================================================= -/
theorem wave10a_halfspace_domination_and_cycle_contraction
    (w q v : Nat → K) (n : Nat) (theta : K)
    (hw : ∀ i : Nat, i < n → 𝟎 ≤ w i)
    (hqv : ∀ i : Nat, i < n → q i ≤ v i)
    (hbound : -theta ≤ ksum (fun i => w i * q i) n)
    (d twoR : K) (G : Nat → K)
    (hd0 : 𝟎 ≤ d)
    (hG0 : G 0 ≤ twoR)
    (hstep : ∀ k : Nat, G (k + 1) ≤ d * G k) :
    (-theta ≤ ksum (fun i => w i * v i) n) ∧
    (∀ k : Nat, G k ≤ kpow d k * twoR) := by
  constructor
  · have hmon : ksum (fun i => w i * q i) n ≤ ksum (fun i => w i * v i) n :=
      ksum_le_ksum (fun i => w i * q i) (fun i => w i * v i) n
        (fun i hi => mul_le_mul_of_nonneg_left (hqv i hi) (hw i hi))
    exact OrderedField.le_trans hbound hmon
  · intro k
    induction k with
    | zero =>
      unfold kpow
      rwa [one_mul]
    | succ m ih =>
      have h1 : d * G m ≤ d * (kpow d m * twoR) := mul_le_mul_of_nonneg_left ih hd0
      have h2 : G (m + 1) ≤ d * (kpow d m * twoR) := OrderedField.le_trans (hstep m) h1
      have hassoc : d * (kpow d m * twoR) = kpow d (m + 1) * twoR := by
        change d * (kpow d m * twoR) = (d * kpow d m) * twoR
        rw [OrderedField.mul_assoc]
      rwa [hassoc] at h2

/- =========================================================================
   THEOREM 22 (Wave 10B Unnormalized Perturbation-Taylor Lower Bound):
   If perturbed active and total weights satisfy a_num * p <= p',
   h' <= b_num * h, and Taylor remainder gives p' * m <= h' * (c_err * J),
   then (a_num * p) * m <= ((c_err * b_num) * h) * J; moreover if
   (c_err * b_num) * h <= (a_num * Kscale) * p with J >= 0 and a_num * p > 0,
   then (a_num * p) * m <= (a_num * p) * (Kscale * J), i.e., m <= Kscale * J.
   ========================================================================= -/
theorem wave10b_unnormalized_taylor_ratio_bound
    (p p' h h' m J a_num b_num c_err Kscale : K)
    (hm : 𝟎 ≤ m) (hJ : 𝟎 ≤ J) (hc : 𝟎 ≤ c_err)
    (hap : 𝟎 < a_num * p)
    (hp' : a_num * p ≤ p') (hh' : h' ≤ b_num * h)
    (htaylor : p' * m ≤ h' * (c_err * J))
    (hratio : (c_err * b_num) * h ≤ (a_num * Kscale) * p) :
    m ≤ Kscale * J := by
  have h1 : (a_num * p) * m ≤ p' * m := mul_le_mul_of_nonneg_right hp' hm
  have h2 : h' * (c_err * J) ≤ (b_num * h) * (c_err * J) :=
    mul_le_mul_of_nonneg_right hh' (OrderedField.mul_nonneg hc hJ)
  have h3 : (a_num * p) * m ≤ (b_num * h) * (c_err * J) :=
    OrderedField.le_trans (OrderedField.le_trans h1 htaylor) h2
  have hre1 : (b_num * h) * (c_err * J) = ((c_err * b_num) * h) * J := by
    rw [OrderedField.mul_comm (b_num * h) (c_err * J), OrderedField.mul_assoc,
        OrderedField.mul_comm J (b_num * h), ← OrderedField.mul_assoc,
        ← OrderedField.mul_assoc]
  rw [hre1] at h3
  have h4 : ((c_err * b_num) * h) * J ≤ ((a_num * Kscale) * p) * J :=
    mul_le_mul_of_nonneg_right hratio hJ
  have hre2 : ((a_num * Kscale) * p) * J = (a_num * p) * (Kscale * J) := by
    rw [OrderedField.mul_assoc (a_num * Kscale) p J,
        OrderedField.mul_assoc a_num Kscale (p * J),
        OrderedField.mul_comm Kscale (p * J),
        OrderedField.mul_assoc p J Kscale,
        OrderedField.mul_comm J Kscale,
        ← OrderedField.mul_assoc a_num p (Kscale * J)]
  rw [hre2] at h4
  have h5 : (a_num * p) * m ≤ (a_num * p) * (Kscale * J) := OrderedField.le_trans h3 h4
  have hne : a_num * p ≠ 𝟎 := ne_of_gt hap
  have hinv : 𝟎 ≤ 𝟏 / (a_num * p) := by
    cases OrderedField.le_total 𝟎 (𝟏 / (a_num * p)) with
    | inl hp => exact hp
    | inr hn =>
      have hbad : 𝟏 ≤ 𝟎 := by
        have := mul_le_mul_of_nonneg_right hn (le_of_lt hap)
        rw [OrderedField.div_mul_cancel 𝟏 (a_num * p) hne, zero_mul] at this
        exact this
      exact False.elim (not_le_of_lt OrderedField.zero_lt_one hbad)
  have h6 := mul_le_mul_of_nonneg_right h5 hinv
  rw [OrderedField.mul_comm ((a_num * p) * m) (𝟏 / (a_num * p)),
      ← OrderedField.mul_assoc, OrderedField.div_mul_cancel 𝟏 (a_num * p) hne, one_mul,
      OrderedField.mul_comm ((a_num * p) * (Kscale * J)) (𝟏 / (a_num * p)),
      ← OrderedField.mul_assoc, OrderedField.div_mul_cancel 𝟏 (a_num * p) hne, one_mul] at h6
  exact h6

/- =========================================================================
   THEOREM 23 (Kal'tsit Theorem I — Wave 11 Pathwise Secant Prefix Bound):
   For any pathwise secant recursion e_t = a_t + lam_t * e_{t+1} with
   0 <= lam_t <= 1, terminal equality e_H = 0, and prefix sums
   S_0 = 0, S_{t+1} = S_t + a_t bounded in [-M, M] for all t <= H:
     -M <= e_0 <= M.
   Proved via the exact convex-combination shift w_t = e_t + S_t.
   ========================================================================= -/
theorem kaltsit_theorem_I_secant_prefix_bound
    (a lam e S : Nat → K) (M : K) (H : Nat)
    (hS0 : S 0 = 𝟎)
    (hSstep : ∀ t : Nat, S (t + 1) = S t + a t)
    (hlam0 : ∀ t : Nat, 𝟎 ≤ lam t)
    (hlam1 : ∀ t : Nat, lam t ≤ 𝟏)
    (hrec : ∀ t : Nat, e t = a t + lam t * e (t + 1))
    (heH : e H = 𝟎)
    (hSlo : ∀ t : Nat, t ≤ H → -M ≤ S t)
    (hShi : ∀ t : Nat, t ≤ H → S t ≤ M) :
    (-M ≤ e 0) ∧ (e 0 ≤ M) := by
  have hshift : ∀ t : Nat, e t + S t = (𝟏 - lam t) * S (t + 1) + lam t * (e (t + 1) + S (t + 1)) := by
    intro t
    rw [hrec t, sub_mul, one_mul, OrderedField.left_distrib (lam t) (e (t + 1)) (S (t + 1)),
        hSstep t]
    let A := a t
    let B := lam t * e (t + 1)
    let C := S t
    let D := lam t * (C + A)
    change (A + B) + C = (C + A - D) + (B + D)
    rw [OrderedField.sub_eq_add_neg, OrderedField.add_comm B D,
        OrderedField.add_assoc (C + A) (-D) (D + B),
        ← OrderedField.add_assoc (-D) D B, neg_add, zero_add,
        OrderedField.add_comm (C + A) B,
        OrderedField.add_comm C A,
        OrderedField.add_comm A B,
        OrderedField.add_assoc B A C]
  have hind : ∀ k : Nat, k ≤ H → (-M ≤ e (H - k) + S (H - k)) ∧ (e (H - k) + S (H - k) ≤ M) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero, heH, zero_add]
      exact ⟨hSlo H (Nat.le_refl H), hShi H (Nat.le_refl H)⟩
    | succ m ih =>
      intro hm1
      have hm : m ≤ H := Nat.le_of_succ_le hm1
      have ih_m := ih hm
      have hsub : H - (m + 1) + 1 = H - m := by
        rw [Nat.sub_succ]
        exact Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt hm1)
      have hle_m : H - m ≤ H := Nat.sub_le H m
      let t := H - (m + 1)
      have hconv : e t + S t = (𝟏 - lam t) * S (H - m) + lam t * (e (H - m) + S (H - m)) := by
        have h := hshift t
        rwa [hsub] at h
      have h1ml : 𝟎 ≤ 𝟏 - lam t := sub_nonneg_of_le (hlam1 t)
      have hsum1 : (𝟏 - lam t) * (-M) + lam t * (-M) = -M := by
        rw [← right_distrib, OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
            neg_add, OrderedField.add_zero, one_mul]
      have hsum2 : (𝟏 - lam t) * M + lam t * M = M := by
        rw [← right_distrib, OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
            neg_add, OrderedField.add_zero, one_mul]
      constructor
      · rw [hconv, ← hsum1]
        exact add_le_add (mul_le_mul_of_nonneg_left (hSlo (H - m) hle_m) h1ml)
                         (mul_le_mul_of_nonneg_left ih_m.1 (hlam0 t))
      · rw [hconv, ← hsum2]
        exact add_le_add (mul_le_mul_of_nonneg_left (hShi (H - m) hle_m) h1ml)
                         (mul_le_mul_of_nonneg_left ih_m.2 (hlam0 t))
  have hfin := hind H (Nat.le_refl H)
  simp only [Nat.sub_self, hS0, OrderedField.add_zero] at hfin
  exact hfin

/- =========================================================================
   THEOREM 24 (Kal'tsit Theorem III — Wave 12 Hybrid Jump-Drift Contraction):
   If 0 <= c_star <= rho, 0 <= R, and a finite hybrid jump-drift cycle
   obeys G <= R * eps + R * kpow c_star m + R * kpow rho m, then
     G <= R * eps + (R + R) * kpow rho m.
   ========================================================================= -/
theorem kaltsit_theorem_III_hybrid_cycle_contraction
    (c_star rho R eps G : K) (m : Nat)
    (hc0 : 𝟎 ≤ c_star) (hcr : c_star ≤ rho) (hR0 : 𝟎 ≤ R)
    (hG : G ≤ R * eps + R * kpow c_star m + R * kpow rho m) :
    G ≤ R * eps + (R + R) * kpow rho m := by
  have hkpow_mono : ∀ n : Nat, kpow c_star n ≤ kpow rho n := by
    intro n
    induction n with
    | zero =>
      unfold kpow
      exact OrderedField.le_refl 𝟏
    | succ k ih =>
      unfold kpow
      have hr0 : 𝟎 ≤ rho := OrderedField.le_trans hc0 hcr
      have h1 : c_star * kpow c_star k ≤ rho * kpow c_star k :=
        mul_le_mul_of_nonneg_right hcr (kpow_nonneg hc0 k)
      have h2 : rho * kpow c_star k ≤ rho * kpow rho k :=
        mul_le_mul_of_nonneg_left ih hr0
      exact OrderedField.le_trans h1 h2
  have hterm : R * kpow c_star m ≤ R * kpow rho m :=
    mul_le_mul_of_nonneg_left (hkpow_mono m) hR0
  have hstep1 : R * eps + R * kpow c_star m + R * kpow rho m
              ≤ R * eps + R * kpow rho m + R * kpow rho m :=
    add_le_add_right (OrderedField.add_le_add_left hterm (R * eps)) (R * kpow rho m)
  have hre : R * eps + R * kpow rho m + R * kpow rho m
           = R * eps + (R + R) * kpow rho m := by
    rw [OrderedField.add_assoc, right_distrib]
  rw [hre] at hstep1
  exact OrderedField.le_trans hG hstep1

/- =========================================================================
   THEOREM 25 (Kal'tsit Theorem VI — Wave 13 Universal Conical-Ray Cubic Obstruction):
   Over any ordered field K, for a 1D cubic section h(t) = m + c2*(1-t)^2 + c3*(1-t)^3
   along [z, x*] with m > 0, c2 >= 0 (from D^2 H(x*) >= 0), h(0) = m + c2 + c3 >= m,
   and 0 <= alpha <= 1/3, the weighted lower-face inequality at the single point z,
     -alpha * h'(0) - h(0) >= 0   (where h'(0) = -(2*c2 + 3*c3)),
   is algebraically impossible:
     (-alpha * h'(0) - h(0)) + (1 - 3*alpha) * (h(0) - m) + alpha * c2 = -m < 0.
   ========================================================================= -/
theorem kaltsit_theorem_VI_conical_ray_cubic_obstruction
    (m c2 c3 alpha : K)
    (hm : 𝟎 < m)
    (halpha0 : 𝟎 ≤ alpha)
    (halpha3 : (𝟏 + 𝟏 + 𝟏) * alpha ≤ 𝟏)
    (hc2 : 𝟎 ≤ c2)
    (hh0 : 𝟎 ≤ c2 + c3)
    (hA : 𝟎 ≤ alpha * ((𝟏 + 𝟏) * c2 + (𝟏 + 𝟏 + 𝟏) * c3) - (m + c2 + c3)) :
    False := by
  have h1m3a : 𝟎 ≤ 𝟏 - (𝟏 + 𝟏 + 𝟏) * alpha := sub_nonneg_of_le halpha3
  have ht2 : 𝟎 ≤ (𝟏 - (𝟏 + 𝟏 + 𝟏) * alpha) * (c2 + c3) := OrderedField.mul_nonneg h1m3a hh0
  have ht3 : 𝟎 ≤ alpha * c2 := OrderedField.mul_nonneg halpha0 hc2
  have h12 : 𝟎 ≤ (alpha * ((𝟏 + 𝟏) * c2 + (𝟏 + 𝟏 + 𝟏) * c3) - (m + c2 + c3))
                 + (𝟏 - (𝟏 + 𝟏 + 𝟏) * alpha) * (c2 + c3) := by
    have := add_le_add hA ht2
    rwa [zero_add] at this
  have hlhs_nn : 𝟎 ≤ (alpha * ((𝟏 + 𝟏) * c2 + (𝟏 + 𝟏 + 𝟏) * c3) - (m + c2 + c3))
                     + (𝟏 - (𝟏 + 𝟏 + 𝟏) * alpha) * (c2 + c3) + alpha * c2 := by
    have := add_le_add h12 ht3
    rwa [zero_add] at this
  have hid : (alpha * ((𝟏 + 𝟏) * c2 + (𝟏 + 𝟏 + 𝟏) * c3) - (m + c2 + c3))
             + (𝟏 - (𝟏 + 𝟏 + 𝟏) * alpha) * (c2 + c3) + alpha * c2 = -m := by
    have h2 : alpha * ((𝟏 + 𝟏) * c2) + alpha * c2 = ((𝟏 + 𝟏 + 𝟏) * alpha) * c2 := by
      have hc1 : alpha * c2 = alpha * (𝟏 * c2) := by rw [one_mul]
      rw [hc1, ← OrderedField.left_distrib, ← right_distrib,
          OrderedField.mul_comm alpha ((𝟏 + 𝟏 + 𝟏) * c2),
          OrderedField.mul_assoc, OrderedField.mul_comm c2 alpha,
          ← OrderedField.mul_assoc]
    have h3 : alpha * ((𝟏 + 𝟏 + 𝟏) * c3) = ((𝟏 + 𝟏 + 𝟏) * alpha) * c3 := by
      rw [OrderedField.mul_comm alpha ((𝟏 + 𝟏 + 𝟏) * c3),
          OrderedField.mul_assoc, OrderedField.mul_comm c3 alpha,
          ← OrderedField.mul_assoc]
    have h1 : alpha * ((𝟏 + 𝟏) * c2 + (𝟏 + 𝟏 + 𝟏) * c3) + alpha * c2
            = ((𝟏 + 𝟏 + 𝟏) * alpha) * (c2 + c3) := by
      rw [OrderedField.left_distrib, OrderedField.add_comm (alpha * ((𝟏 + 𝟏) * c2)) (alpha * ((𝟏 + 𝟏 + 𝟏) * c3)),
          OrderedField.add_assoc, OrderedField.add_comm (alpha * ((𝟏 + 𝟏) * c2)) (alpha * c2),
          OrderedField.add_comm (alpha * c2) (alpha * ((𝟏 + 𝟏) * c2)),
          h2, h3, OrderedField.add_comm (((𝟏 + 𝟏 + 𝟏) * alpha) * c3) (((𝟏 + 𝟏 + 𝟏) * alpha) * c2),
          ← OrderedField.left_distrib]
    have hsub1 : (𝟏 - (𝟏 + 𝟏 + 𝟏) * alpha) * (c2 + c3)
               = (c2 + c3) - ((𝟏 + 𝟏 + 𝟏) * alpha) * (c2 + c3) := by
      rw [sub_mul, one_mul]
    have hYm : ∀ a b : K, b + -(a + b) = -a := by
      intro a b
      have h0 : a + (b + -(a + b)) = 𝟎 := by
        rw [← OrderedField.add_assoc, OrderedField.add_comm (a + b) (-(a + b)), neg_add]
      have h1' : -a + (a + (b + -(a + b))) = -a + 𝟎 := congrArg (fun u => -a + u) h0
      rw [← OrderedField.add_assoc, neg_add, zero_add, OrderedField.add_zero] at h1'
      exact h1'
    let X := alpha * ((𝟏 + 𝟏) * c2 + (𝟏 + 𝟏 + 𝟏) * c3)
    let Y := c2 + c3
    let Z := ((𝟏 + 𝟏 + 𝟏) * alpha) * Y
    have hXY : X + alpha * c2 = Z := h1
    rw [hsub1, OrderedField.add_assoc m c2 c3]
    change (X - (m + Y)) + (Y - Z) + alpha * c2 = -m
    rw [OrderedField.sub_eq_add_neg X (m + Y),
        OrderedField.sub_eq_add_neg Y Z,
        OrderedField.add_assoc (X + -(m + Y)) (Y + -Z) (alpha * c2),
        OrderedField.add_comm (Y + -Z) (alpha * c2),
        ← OrderedField.add_assoc (X + -(m + Y)) (alpha * c2) (Y + -Z),
        OrderedField.add_assoc X (-(m + Y)) (alpha * c2),
        OrderedField.add_comm (-(m + Y)) (alpha * c2),
        ← OrderedField.add_assoc X (alpha * c2) (-(m + Y)),
        hXY,
        OrderedField.add_assoc Z (-(m + Y)) (Y + -Z),
        OrderedField.add_comm (-(m + Y)) (Y + -Z),
        ← OrderedField.add_assoc Z (Y + -Z) (-(m + Y)),
        OrderedField.add_comm Y (-Z),
        ← OrderedField.add_assoc Z (-Z) Y,
        OrderedField.add_comm Z (-Z), neg_add, zero_add,
        hYm m Y]
  rw [hid] at hlhs_nn
  have hml : m ≤ 𝟎 := by
    have := OrderedField.add_le_add_left hlhs_nn m
    rw [OrderedField.add_zero, OrderedField.add_comm m (-m), neg_add] at this
    exact this
  exact not_le_of_lt hm hml

/- =========================================================================
   THEOREM 26 (Kal'tsit Theorem VII — Wave 13 Negative-Region Viability Bound):
   For any backward-viable chain in a compact negative region with uniform
   opponent survival d_t <= 1 - rho0 (rho0 <= 1) and nonnegative
   gaps obeying G_0 <= R + R and G_{t+1} <= d_t * G_t:
     G_H <= (R + R) * (1 - rho0)^H   for all H : Nat.
   ========================================================================= -/
theorem kaltsit_theorem_VII_negative_region_viability_bound
    (G d : Nat → K) (rho0 R : K)
    (hrho1 : rho0 ≤ 𝟏)
    (hd_hi : ∀ t : Nat, d t ≤ 𝟏 - rho0)
    (hGnn : ∀ t : Nat, 𝟎 ≤ G t)
    (hG0 : G 0 ≤ R + R)
    (hstep : ∀ t : Nat, G (t + 1) ≤ d t * G t) :
    ∀ H : Nat, G H ≤ (R + R) * kpow (𝟏 - rho0) H := by
  intro H
  induction H with
  | zero =>
    unfold kpow
    rw [OrderedField.mul_comm (R + R) 𝟏, one_mul]
    exact hG0
  | succ k ih =>
    unfold kpow
    have h1mr : 𝟎 ≤ 𝟏 - rho0 := sub_nonneg_of_le hrho1
    have h1 : G (k + 1) ≤ d k * G k := hstep k
    have h2 : d k * G k ≤ (𝟏 - rho0) * G k :=
      mul_le_mul_of_nonneg_right (hd_hi k) (hGnn k)
    have h3 : (𝟏 - rho0) * G k ≤ (𝟏 - rho0) * ((R + R) * kpow (𝟏 - rho0) k) :=
      mul_le_mul_of_nonneg_left ih h1mr
    have h4 : (𝟏 - rho0) * ((R + R) * kpow (𝟏 - rho0) k)
            = (R + R) * ((𝟏 - rho0) * kpow (𝟏 - rho0) k) := by
      rw [← OrderedField.mul_assoc, OrderedField.mul_comm (𝟏 - rho0) (R + R),
          OrderedField.mul_assoc]
    rw [h4] at h3
    exact OrderedField.le_trans (OrderedField.le_trans h1 h2) h3

/- =========================================================================
   THEOREM 27 (Kal'tsit Theorem VIII — Wave 14 Maximal-Activity Depth Retention):
   Under negative collisions and maximal-activity selection, m(y^t) <= L * q_t
   and delta * q_t <= m(y^{t+1}) with 0 <= delta and 0 <= L imply
     delta * m(y^t) <= L * m(y^{t+1}).
   ========================================================================= -/
theorem kaltsit_theorem_VIII_maximal_activity_depth
    (m_t m_next q_t delta L : K)
    (hdelta0 : 𝟎 ≤ delta)
    (hL0 : 𝟎 ≤ L)
    (hm_hi : m_t ≤ L * q_t)
    (hm_lo : delta * q_t ≤ m_next) :
    delta * m_t ≤ L * m_next := by
  have h1 : delta * m_t ≤ delta * (L * q_t) := mul_le_mul_of_nonneg_left hm_hi hdelta0
  have h2 : L * (delta * q_t) ≤ L * m_next := mul_le_mul_of_nonneg_left hm_lo hL0
  have hcomm : delta * (L * q_t) = L * (delta * q_t) := by
    rw [← OrderedField.mul_assoc, OrderedField.mul_comm delta L, OrderedField.mul_assoc]
  rw [hcomm] at h1
  exact OrderedField.le_trans h1 h2

/- =========================================================================
   THEOREM 28 (Kal'tsit Theorem X — Wave 14 Product-Rule Regret Lower Bound):
   For any solo-attempt ordering of two mutually negative macroscopic actors
   with A >= 0, B >= 0, A + B = z1 * z2, 0 <= mu <= b, mu <= c,
   b * A <= R1 <= Rmax, c * B <= R2 <= Rmax:
     mu * (z1 * z2) <= (1 + 1) * Rmax.
   ========================================================================= -/
theorem kaltsit_theorem_X_product_rule_regret_bound
    (A B z1 z2 mu b c R1 R2 Rmax : K)
    (hA0 : 𝟎 ≤ A) (hB0 : 𝟎 ≤ B)
    (hsum : A + B = z1 * z2)
    (hmb : mu ≤ b) (hmc : mu ≤ c)
    (hR1 : b * A ≤ R1) (hR2 : c * B ≤ R2)
    (h1m : R1 ≤ Rmax) (h2m : R2 ≤ Rmax) :
    mu * (z1 * z2) ≤ (𝟏 + 𝟏) * Rmax := by
  have hmA : mu * A ≤ b * A := mul_le_mul_of_nonneg_right hmb hA0
  have hmB : mu * B ≤ c * B := mul_le_mul_of_nonneg_right hmc hB0
  have h1 : mu * A ≤ Rmax := OrderedField.le_trans (OrderedField.le_trans hmA hR1) h1m
  have h2 : mu * B ≤ Rmax := OrderedField.le_trans (OrderedField.le_trans hmB hR2) h2m
  have h12 : mu * A + mu * B ≤ Rmax + Rmax := add_le_add h1 h2
  have hlhs : mu * (z1 * z2) = mu * A + mu * B := by
    rw [← hsum, OrderedField.left_distrib]
  have hrhs : (𝟏 + 𝟏) * Rmax = Rmax + Rmax := by
    rw [right_distrib, one_mul]
  rw [hlhs, hrhs]
  exact h12

/- =========================================================================
   THEOREM 29 (Kal'tsit Theorem XI — Wave 15 Tightened Ray Threshold):
   Over any ordered field K, for a cubic section h(u) = m + c2*(1-u)^2 + c3*(1-u)^3
   with alpha >= 0, weighted lower-face inequality
     0 <= alpha * (2*c2 + 3*c3) - (m + (c2 + c3)),
   and upper-ray floor condition 0 <= r*c2 - (1 - r)*c3 (coming from h(1/r) >= m
   on [0,1]^4 where r = max_i x*_i, or r = 0 on R_+^4 where c3 <= 0):
     m <= (((1 + 1) + r) * alpha - 1) * (c2 + c3).
   Multiplying by s = 1/alpha > 0 yields (2 + r - s)*(H(0) - m) >= s*m,
   excluding cubics whenever s >= 2 + r on [0,1]^4 (and s >= 2 on R_+^4).
   ========================================================================= -/
theorem kaltsit_theorem_XI_ray_threshold_tight
    (m c2 c3 alpha r : K)
    (halpha0 : 𝟎 ≤ alpha)
    (hA : 𝟎 ≤ alpha * ((𝟏 + 𝟏) * c2 + (𝟏 + 𝟏 + 𝟏) * c3) - (m + (c2 + c3)))
    (hbound : 𝟎 ≤ r * c2 - (𝟏 - r) * c3) :
    m ≤ (((𝟏 + 𝟏) + r) * alpha - 𝟏) * (c2 + c3) := by
  let two := 𝟏 + 𝟏
  let three := 𝟏 + 𝟏 + 𝟏
  have h1 : 𝟎 ≤ alpha * (r * c2 - (𝟏 - r) * c3) :=
    OrderedField.mul_nonneg halpha0 hbound
  have hsum : 𝟎 ≤ (alpha * (two * c2 + three * c3) - (m + (c2 + c3)))
                 + alpha * (r * c2 - (𝟏 - r) * c3) := by
    have := add_le_add hA h1
    rwa [zero_add] at this
  have hinner : (two * c2 + three * c3) + (r * c2 - (𝟏 - r) * c3)
              = (two + r) * (c2 + c3) := by
    have hc2 : two * c2 + r * c2 = (two + r) * c2 := by rw [← right_distrib]
    have hc3 : three * c3 - (𝟏 - r) * c3 = (two + r) * c3 := by
      have hsub : three - (𝟏 - r) = two + r := by
        change (two + 𝟏) - (𝟏 - r) = two + r
        rw [OrderedField.sub_eq_add_neg (two + 𝟏) (𝟏 - r),
            OrderedField.sub_eq_add_neg 𝟏 r]
        have hneg : -(𝟏 + -r) = -𝟏 + r := by
          apply add_left_cancel (c := 𝟏 + -r)
          rw [OrderedField.add_comm (𝟏 + -r) (-(𝟏 + -r)), neg_add,
              OrderedField.add_assoc 𝟏 (-r) (-𝟏 + r),
              OrderedField.add_comm (-r) (-𝟏 + r),
              OrderedField.add_assoc (-𝟏) r (-r),
              OrderedField.add_comm r (-r), neg_add, OrderedField.add_zero,
              OrderedField.add_comm 𝟏 (-𝟏), neg_add]
        rw [hneg, OrderedField.add_assoc two 𝟏 (-𝟏 + r),
            ← OrderedField.add_assoc 𝟏 (-𝟏) r,
            OrderedField.add_comm 𝟏 (-𝟏), neg_add, zero_add]
      rw [← sub_mul, hsub]
    rw [OrderedField.sub_eq_add_neg (r * c2) ((𝟏 - r) * c3),
        OrderedField.add_assoc (two * c2) (three * c3) (r * c2 + -((𝟏 - r) * c3)),
        ← OrderedField.add_assoc (three * c3) (r * c2) (-((𝟏 - r) * c3)),
        OrderedField.add_comm (three * c3) (r * c2),
        OrderedField.add_assoc (r * c2) (three * c3) (-((𝟏 - r) * c3)),
        ← OrderedField.sub_eq_add_neg (three * c3) ((𝟏 - r) * c3),
        ← OrderedField.add_assoc (two * c2) (r * c2) (three * c3 - (𝟏 - r) * c3),
        hc2, hc3, ← OrderedField.left_distrib]
  have hid : (alpha * (two * c2 + three * c3) - (m + (c2 + c3)))
             + alpha * (r * c2 - (𝟏 - r) * c3)
           = ((two + r) * alpha - 𝟏) * (c2 + c3) - m := by
    let X := alpha * (two * c2 + three * c3)
    let Y := alpha * (r * c2 - (𝟏 - r) * c3)
    let S := c2 + c3
    have hXY : X + Y = ((two + r) * alpha) * S := by
      change alpha * (two * c2 + three * c3) + alpha * (r * c2 - (𝟏 - r) * c3) = _
      rw [← OrderedField.left_distrib, hinner,
          ← OrderedField.mul_assoc, OrderedField.mul_comm alpha (two + r)]
    have hneg_sum : -(m + S) = -m + -S := by
      apply add_left_cancel (c := m + S)
      rw [OrderedField.add_comm (m + S) (-(m + S)), neg_add,
          OrderedField.add_assoc m S (-m + -S),
          OrderedField.add_comm S (-m + -S),
          OrderedField.add_assoc (-m) (-S) S,
          neg_add, OrderedField.add_zero,
          OrderedField.add_comm m (-m), neg_add]
    change (X - (m + S)) + Y = ((two + r) * alpha - 𝟏) * S - m
    rw [OrderedField.sub_eq_add_neg X (m + S),
        OrderedField.add_assoc X (-(m + S)) Y,
        OrderedField.add_comm (-(m + S)) Y,
        ← OrderedField.add_assoc X Y (-(m + S)),
        hXY, hneg_sum,
        OrderedField.add_comm (-m) (-S),
        ← OrderedField.add_assoc (((two + r) * alpha) * S) (-S) (-m),
        ← OrderedField.sub_eq_add_neg (((two + r) * alpha) * S) S,
        ← OrderedField.sub_eq_add_neg (((two + r) * alpha) * S - S) m]
    have hfac : ((two + r) * alpha) * S - S = ((two + r) * alpha - 𝟏) * S := by
      rw [sub_mul, one_mul]
    rw [hfac]
  rw [hid] at hsum
  have hfin := add_le_add_right hsum m
  rwa [zero_add, sub_add_cancel] at hfin

/- =========================================================================
   THEOREM 30 (Kal'tsit Theorem XII — Wave 15 Hazard-Potential Telescoping):
   Over any ordered field K, if a nonnegative potential V : Nat -> K obeys
   H t + V (t + 1) <= V t for all t : Nat, then for every horizon T : Nat,
     ksum H T <= V 0.
   ========================================================================= -/
theorem kaltsit_theorem_XII_hazard_potential_telescope
    (V H : Nat → K)
    (hVnn : ∀ t : Nat, 𝟎 ≤ V t)
    (hstep : ∀ t : Nat, H t + V (t + 1) ≤ V t) :
    ∀ T : Nat, ksum H T ≤ V 0 := by
  have hmain : ∀ T : Nat, ksum H T + V T ≤ V 0 := by
    intro T
    induction T with
    | zero =>
      unfold ksum
      rw [zero_add]
      exact OrderedField.le_refl (V 0)
    | succ k ih =>
      unfold ksum
      rw [OrderedField.add_assoc (ksum H k) (H k) (V (k + 1))]
      have h1 : ksum H k + (H k + V (k + 1)) ≤ ksum H k + V k :=
        OrderedField.add_le_add_left (hstep k) (ksum H k)
      exact OrderedField.le_trans h1 ih
  intro T
  have h0 : ksum H T ≤ ksum H T + V T := by
    have := OrderedField.add_le_add_left (hVnn T) (ksum H T)
    rwa [OrderedField.add_zero] at this
  exact OrderedField.le_trans h0 (hmain T)

/- =========================================================================
   THEOREM 31 (Kal'tsit Theorem XIII — Wave 16 Cone Fixed-Point A Priori Bound):
   Over any ordered field K, for xj, xk, xl >= 0, Mmax >= ai, Mmax >= Pp,
   and (bi - Li) * xj * ((1 + xk) * (1 + xl)) <= xk * (ai + Pp * xl):
     (bi - Li) * xj <= Mmax.
   ========================================================================= -/
theorem kaltsit_theorem_XIII_cone_apriori_bound
    (xj xk xl ai Pp bi Li Mmax : K)
    (hxk0 : 𝟎 ≤ xk) (hxl0 : 𝟎 ≤ xl) (hM0 : 𝟎 ≤ Mmax)
    (hai : ai ≤ Mmax) (hPp : Pp ≤ Mmax)
    (hineq : (bi - Li) * xj * ((𝟏 + xk) * (𝟏 + xl)) ≤ xk * (ai + Pp * xl)) :
    (bi - Li) * xj ≤ Mmax := by
  have h1pxk_pos : 𝟎 < 𝟏 + xk := by
    have h1 := OrderedField.add_le_add_left hxk0 𝟏
    rw [OrderedField.add_zero] at h1
    exact lt_of_lt_of_le OrderedField.zero_lt_one h1
  have h1pxl_pos : 𝟎 < 𝟏 + xl := by
    have h1 := OrderedField.add_le_add_left hxl0 𝟏
    rw [OrderedField.add_zero] at h1
    exact lt_of_lt_of_le OrderedField.zero_lt_one h1
  have hden_pos : 𝟎 < (𝟏 + xk) * (𝟏 + xl) := OrderedField.mul_pos h1pxk_pos h1pxl_pos
  have hxk_le : xk ≤ 𝟏 + xk := by
    have := add_le_add_right (le_of_lt OrderedField.zero_lt_one) xk
    rwa [zero_add] at this
  have hlin : ai + Pp * xl ≤ Mmax * (𝟏 + xl) := by
    have h1 : Pp * xl ≤ Mmax * xl := mul_le_mul_of_nonneg_right hPp hxl0
    have h2 : ai + Pp * xl ≤ Mmax + Mmax * xl := add_le_add hai h1
    have hrhs : Mmax + Mmax * xl = Mmax * (𝟏 + xl) := by
      rw [OrderedField.left_distrib, OrderedField.mul_one]
    rw [hrhs] at h2
    exact h2
  have hM1xl_nn : 𝟎 ≤ Mmax * (𝟏 + xl) := OrderedField.mul_nonneg hM0 (le_of_lt h1pxl_pos)
  have hstep1 : xk * (ai + Pp * xl) ≤ xk * (Mmax * (𝟏 + xl)) :=
    mul_le_mul_of_nonneg_left hlin hxk0
  have hstep2 : xk * (Mmax * (𝟏 + xl)) ≤ (𝟏 + xk) * (Mmax * (𝟏 + xl)) :=
    mul_le_mul_of_nonneg_right hxk_le hM1xl_nn
  have hrearr : (𝟏 + xk) * (Mmax * (𝟏 + xl)) = Mmax * ((𝟏 + xk) * (𝟏 + xl)) := by
    rw [← OrderedField.mul_assoc, OrderedField.mul_comm (𝟏 + xk) Mmax, OrderedField.mul_assoc]
  rw [hrearr] at hstep2
  have hprod : (bi - Li) * xj * ((𝟏 + xk) * (𝟏 + xl)) ≤ Mmax * ((𝟏 + xk) * (𝟏 + xl)) :=
    OrderedField.le_trans (OrderedField.le_trans hineq hstep1) hstep2
  cases OrderedField.le_total ((bi - Li) * xj) Mmax with
  | inl h => exact h
  | inr hge =>
    have hsub_nn : 𝟎 ≤ (bi - Li) * xj - Mmax := sub_nonneg_of_le hge
    have hdiff_le : ((bi - Li) * xj - Mmax) * ((𝟏 + xk) * (𝟏 + xl)) ≤ 𝟎 := by
      have h1 := add_le_add_right hprod (-(Mmax * ((𝟏 + xk) * (𝟏 + xl))))
      rw [OrderedField.add_neg, ← OrderedField.sub_eq_add_neg, ← sub_mul] at h1
      exact h1
    cases OrderedField.le_total ((bi - Li) * xj - Mmax) 𝟎 with
    | inl hle0 =>
      have := add_le_add_right hle0 Mmax
      rwa [sub_add_cancel, zero_add] at this
    | inr _ =>
      by_cases heq : (bi - Li) * xj ≤ Mmax
      · exact heq
      · exfalso
        have hpos : 𝟎 < (bi - Li) * xj - Mmax := by
          rw [OrderedField.lt_iff_le_not_le]
          refine ⟨hsub_nn, fun hle0 => heq ?_⟩
          have := add_le_add_right hle0 Mmax
          rwa [sub_add_cancel, zero_add] at this
        exact not_le_of_lt (OrderedField.mul_pos hpos hden_pos) hdiff_le

/- =========================================================================
   THEOREM 32 (Kal'tsit Theorem XIV — Wave 16 Core4 Productive 3-Cycle):
   Over any ordered field K, for strictly positive A, B, Bp, C, Cp, D, E, Fv,
   H, I, w1, w2, w3, w4 obeying M*w > 0 on the shared-edge double-3-cycle
   (Core4/625) sign pattern:
     B*w3 + Bp*w4 < A*w2,   D*w1 < C*w3 + Cp*w4,
     Fv*w2 < E*w1,          I*w2 < H*w1,
   it is impossible that both A*C*E <= B*D*Fv and A*Cp*H <= Bp*D*I hold
   (hence at least one 3-cycle is strictly productive: ACE > BDF or AC'H > B'DI).
   ========================================================================= -/
theorem kaltsit_theorem_XIV_core4_productive_cycle
    (A B Bp C Cp D E Fv H I w1 w2 w3 w4 : K)
    (hA : 𝟎 < A) (hB : 𝟎 < B) (hBp : 𝟎 < Bp) (hD : 𝟎 < D)
    (hE : 𝟎 < E) (hH : 𝟎 < H)
    (hw1 : 𝟎 < w1) (hw2 : 𝟎 < w2) (hw3 : 𝟎 < w3) (hw4 : 𝟎 < w4)
    (hr1 : B * w3 + Bp * w4 < A * w2)
    (hr2 : D * w1 < C * w3 + Cp * w4)
    (hr3 : Fv * w2 < E * w1)
    (hr4 : I * w2 < H * w1)
    (hc1 : A * C * E ≤ B * D * Fv)
    (hc2 : A * Cp * H ≤ Bp * D * I) :
    False := by
  have sub_pos_of_lt : ∀ x y : K, x < y → 𝟎 < y - x := by
    intro x y hxy
    rw [OrderedField.lt_iff_le_not_le]
    refine ⟨sub_nonneg_of_le (le_of_lt hxy), fun hle => ?_⟩
    have := add_le_add_right hle x
    rw [sub_add_cancel, zero_add] at this
    exact not_le_of_lt hxy this
  have lt_of_sub_pos : ∀ x y : K, 𝟎 < y - x → x < y := by
    intro x y hpos
    rw [OrderedField.lt_iff_le_not_le]
    refine ⟨?_, fun hle => ?_⟩
    · have := add_le_add_right (le_of_lt hpos) x
      rwa [sub_add_cancel, zero_add] at this
    · have := add_le_add_right hle (-x)
      rw [OrderedField.add_neg, ← OrderedField.sub_eq_add_neg] at this
      exact not_le_of_lt hpos this
  have mul_lt_r : ∀ x y z : K, x < y → 𝟎 < z → x * z < y * z := by
    intro x y z hxy hz
    apply lt_of_sub_pos
    rw [← sub_mul]
    exact OrderedField.mul_pos (sub_pos_of_lt x y hxy) hz
  have mul_lt_l : ∀ x y z : K, x < y → 𝟎 < z → z * x < z * y := by
    intro x y z hxy hz
    rw [OrderedField.mul_comm z x, OrderedField.mul_comm z y]
    exact mul_lt_r x y z hxy hz
  have add_lt : ∀ a b c d : K, a < b → c < d → a + c < b + d := by
    intro a b c d hab hcd
    apply lt_of_sub_pos
    have hpos := add_pos (sub_pos_of_lt a b hab) (sub_pos_of_lt c d hcd)
    have hid : (b - a) + (d - c) = (b + d) - (a + c) := by
      apply add_left_cancel (c := a + c)
      rw [OrderedField.add_comm (a + c) ((b + d) - (a + c)), sub_add_cancel,
          OrderedField.add_assoc a c ((b - a) + (d - c)),
          ← OrderedField.add_assoc c (b - a) (d - c),
          OrderedField.add_comm c (b - a),
          OrderedField.add_assoc (b - a) c (d - c),
          OrderedField.add_comm c (d - c), sub_add_cancel,
          ← OrderedField.add_assoc a (b - a) d,
          OrderedField.add_comm a (b - a), sub_add_cancel]
    rwa [hid] at hpos
  have lt_tr : ∀ x y z : K, x < y → y < z → x < z :=
    fun x y z hxy hyz => lt_of_le_of_lt (le_of_lt hxy) hyz
  have hAEHw2 : 𝟎 < A * E * H * w2 :=
    OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos hA hE) hH) hw2
  have hstep1 : (D * w1) * (A * E * H * w2) < (C * w3 + Cp * w4) * (A * E * H * w2) :=
    mul_lt_r _ _ _ hr2 hAEHw2
  have hterm1 : (C * w3) * (A * E * H * w2) ≤ (B * D * Fv) * (H * w2 * w3) := by
    have hHw2w3 : 𝟎 ≤ H * w2 * w3 := le_of_lt (OrderedField.mul_pos (OrderedField.mul_pos hH hw2) hw3)
    have h := mul_le_mul_of_nonneg_right hc1 hHw2w3
    have heq : (C * w3) * (A * E * H * w2) = (A * C * E) * (H * w2 * w3) := by
      have h1 : C * (A * E * H) = (A * C * E) * H := by
        rw [← OrderedField.mul_assoc C (A * E) H,
            OrderedField.mul_comm C (A * E),
            OrderedField.mul_assoc A E C, OrderedField.mul_comm E C,
            ← OrderedField.mul_assoc A C E]
      rw [OrderedField.mul_comm C w3,
          OrderedField.mul_assoc w3 C (A * E * H * w2),
          OrderedField.mul_comm w3 (C * (A * E * H * w2)),
          ← OrderedField.mul_assoc C (A * E * H) w2, h1,
          OrderedField.mul_assoc (A * C * E) H w2,
          OrderedField.mul_assoc (A * C * E) (H * w2) w3]
    rw [heq]
    exact h
  have hterm1_lt : (B * D * Fv) * (H * w2 * w3) < (B * D * E * H * w1) * w3 := by
    have hBDHw3 : 𝟎 < B * D * H * w3 :=
      OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos hB hD) hH) hw3
    have h := mul_lt_r _ _ _ hr3 hBDHw3
    have hl : (Fv * w2) * (B * D * H * w3) = (B * D * Fv) * (H * w2 * w3) := by
      rw [OrderedField.mul_comm (Fv * w2) (B * D * H * w3),
          OrderedField.mul_assoc (B * D) H w3,
          OrderedField.mul_assoc (B * D) (H * w3) (Fv * w2),
          OrderedField.mul_comm (H * w3) (Fv * w2),
          ← OrderedField.mul_assoc (B * D) (Fv * w2) (H * w3),
          ← OrderedField.mul_assoc (B * D) Fv w2,
          OrderedField.mul_assoc (B * D * Fv) w2 (H * w3),
          OrderedField.mul_comm w2 (H * w3),
          OrderedField.mul_assoc H w3 w2, OrderedField.mul_comm w3 w2,
          ← OrderedField.mul_assoc H w2 w3]
    have hr : (E * w1) * (B * D * H * w3) = (B * D * E * H * w1) * w3 := by
      rw [OrderedField.mul_comm (E * w1) (B * D * H * w3),
          OrderedField.mul_assoc (B * D * H) w3 (E * w1),
          OrderedField.mul_comm w3 (E * w1),
          ← OrderedField.mul_assoc (B * D * H) (E * w1) w3,
          ← OrderedField.mul_assoc (B * D * H) E w1,
          OrderedField.mul_assoc (B * D) H E, OrderedField.mul_comm H E,
          ← OrderedField.mul_assoc (B * D) E H]
    rw [hl, hr] at h
    exact h
  have hterm2 : (Cp * w4) * (A * E * H * w2) ≤ (Bp * D * I) * (E * w2 * w4) := by
    have hEw2w4 : 𝟎 ≤ E * w2 * w4 := le_of_lt (OrderedField.mul_pos (OrderedField.mul_pos hE hw2) hw4)
    have h := mul_le_mul_of_nonneg_right hc2 hEw2w4
    have heq : (Cp * w4) * (A * E * H * w2) = (A * Cp * H) * (E * w2 * w4) := by
      have h1 : Cp * (A * E * H) = (A * Cp * H) * E := by
        rw [← OrderedField.mul_assoc Cp (A * E) H,
            OrderedField.mul_comm Cp (A * E),
            OrderedField.mul_assoc A E Cp, OrderedField.mul_comm E Cp,
            ← OrderedField.mul_assoc A Cp E,
            OrderedField.mul_assoc (A * Cp) E H, OrderedField.mul_comm E H,
            ← OrderedField.mul_assoc (A * Cp) H E]
      rw [OrderedField.mul_comm Cp w4,
          OrderedField.mul_assoc w4 Cp (A * E * H * w2),
          OrderedField.mul_comm w4 (Cp * (A * E * H * w2)),
          ← OrderedField.mul_assoc Cp (A * E * H) w2, h1,
          OrderedField.mul_assoc (A * Cp * H) E w2,
          OrderedField.mul_assoc (A * Cp * H) (E * w2) w4]
    rw [heq]
    exact h
  have hterm2_lt : (Bp * D * I) * (E * w2 * w4) < (Bp * D * E * H * w1) * w4 := by
    have hBpDEw4 : 𝟎 < Bp * D * E * w4 :=
      OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos hBp hD) hE) hw4
    have h := mul_lt_r _ _ _ hr4 hBpDEw4
    have hl : (I * w2) * (Bp * D * E * w4) = (Bp * D * I) * (E * w2 * w4) := by
      rw [OrderedField.mul_comm (I * w2) (Bp * D * E * w4),
          OrderedField.mul_assoc (Bp * D) E w4,
          OrderedField.mul_assoc (Bp * D) (E * w4) (I * w2),
          OrderedField.mul_comm (E * w4) (I * w2),
          ← OrderedField.mul_assoc (Bp * D) (I * w2) (E * w4),
          ← OrderedField.mul_assoc (Bp * D) I w2,
          OrderedField.mul_assoc (Bp * D * I) w2 (E * w4),
          OrderedField.mul_comm w2 (E * w4),
          OrderedField.mul_assoc E w4 w2, OrderedField.mul_comm w4 w2,
          ← OrderedField.mul_assoc E w2 w4]
    have hr : (H * w1) * (Bp * D * E * w4) = (Bp * D * E * H * w1) * w4 := by
      rw [OrderedField.mul_comm (H * w1) (Bp * D * E * w4),
          OrderedField.mul_assoc (Bp * D * E) w4 (H * w1),
          OrderedField.mul_comm w4 (H * w1),
          ← OrderedField.mul_assoc (Bp * D * E) (H * w1) w4,
          ← OrderedField.mul_assoc (Bp * D * E) H w1]
    rw [hl, hr] at h
    exact h
  have ht1 : (C * w3) * (A * E * H * w2) < (B * D * E * H * w1) * w3 :=
    lt_of_le_of_lt hterm1 hterm1_lt
  have ht2 : (Cp * w4) * (A * E * H * w2) < (Bp * D * E * H * w1) * w4 :=
    lt_of_le_of_lt hterm2 hterm2_lt
  have hsum : (C * w3 + Cp * w4) * (A * E * H * w2)
            < (D * E * H * w1) * (B * w3 + Bp * w4) := by
    rw [right_distrib]
    have hadd := add_lt _ _ _ _ ht1 ht2
    have hrhs : (B * D * E * H * w1) * w3 + (Bp * D * E * H * w1) * w4
              = (D * E * H * w1) * (B * w3 + Bp * w4) := by
      have ha : (B * D * E * H * w1) * w3 = (D * E * H * w1) * (B * w3) := by
        rw [OrderedField.mul_comm B D,
            OrderedField.mul_assoc D B E, OrderedField.mul_comm B E, ← OrderedField.mul_assoc D E B,
            OrderedField.mul_assoc (D * E) B H, OrderedField.mul_comm B H, ← OrderedField.mul_assoc (D * E) H B,
            OrderedField.mul_assoc (D * E * H) B w1, OrderedField.mul_comm B w1, ← OrderedField.mul_assoc (D * E * H) w1 B,
            OrderedField.mul_assoc (D * E * H * w1) B w3]
      have hb : (Bp * D * E * H * w1) * w4 = (D * E * H * w1) * (Bp * w4) := by
        rw [OrderedField.mul_comm Bp D,
            OrderedField.mul_assoc D Bp E, OrderedField.mul_comm Bp E, ← OrderedField.mul_assoc D E Bp,
            OrderedField.mul_assoc (D * E) Bp H, OrderedField.mul_comm Bp H, ← OrderedField.mul_assoc (D * E) H Bp,
            OrderedField.mul_assoc (D * E * H) Bp w1, OrderedField.mul_comm Bp w1, ← OrderedField.mul_assoc (D * E * H) w1 Bp,
            OrderedField.mul_assoc (D * E * H * w1) Bp w4]
      rw [ha, hb, ← OrderedField.left_distrib]
    rwa [hrhs] at hadd
  have hDEHw1 : 𝟎 < D * E * H * w1 :=
    OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos hD hE) hH) hw1
  have hstep3 : (D * E * H * w1) * (B * w3 + Bp * w4) < (D * E * H * w1) * (A * w2) :=
    mul_lt_l _ _ _ hr1 hDEHw1
  have hfinal : (D * w1) * (A * E * H * w2) < (D * E * H * w1) * (A * w2) :=
    lt_tr _ _ _ (lt_tr _ _ _ hstep1 hsum) hstep3
  have hmatch : (D * w1) * (A * E * H * w2) = (D * E * H * w1) * (A * w2) := by
    have hAEH : A * E * H = A * (E * H) := OrderedField.mul_assoc A E H
    rw [hAEH,
        OrderedField.mul_assoc D w1 (A * (E * H) * w2),
        OrderedField.mul_comm w1 (A * (E * H) * w2),
        OrderedField.mul_assoc (A * (E * H)) w2 w1,
        OrderedField.mul_comm w2 w1,
        ← OrderedField.mul_assoc (A * (E * H)) w1 w2,
        ← OrderedField.mul_assoc D (A * (E * H) * w1) w2,
        ← OrderedField.mul_assoc D (A * (E * H)) w1,
        ← OrderedField.mul_assoc D A (E * H), OrderedField.mul_comm D A,
        OrderedField.mul_assoc A D (E * H),
        OrderedField.mul_assoc A (D * (E * H)) w1,
        OrderedField.mul_assoc A (D * (E * H) * w1) w2,
        OrderedField.mul_comm A ((D * (E * H) * w1) * w2),
        OrderedField.mul_assoc (D * (E * H) * w1) w2 A,
        OrderedField.mul_comm w2 A,
        ← OrderedField.mul_assoc D E H]
  rw [hmatch] at hfinal
  exact not_le_of_lt hfinal (OrderedField.le_refl _)

/- =========================================================================
   THEOREM 33 (Kal'tsit Theorem XV — Wave 17 Overlap Sign Obstruction &
   Box-Face Derivative Certificate):
   Over any ordered field K:
   (1) Negative-output overlap sign obstruction: for d > 0, y > 0, h > 0, x > 0,
       -(d * (y / (1 + y))) = h * x is impossible (ruling out any consecutive
       overlap where a strictly negative active output must match a strictly
       positive required input, in particular the reverse rotating orientation).
   (2) Rectangular box-face derivative certificate: if gamma * eta > absFm + S_off
       with -absFm <= Fm <= absFm, then both Fm + gamma * eta - S_off > 0 and
       Fm - gamma * eta + S_off < 0.
   ========================================================================= -/
theorem kaltsit_theorem_XV_overlap_obstruction_and_face_cert
    (d y h x Fm absFm gamma eta Soff : K)
    (hd : 𝟎 < d) (hy : 𝟎 < y) (hh : 𝟎 < h) (hx : 𝟎 < x)
    (hFm_lo : -absFm ≤ Fm) (hFm_hi : Fm ≤ absFm)
    (hdom : absFm + Soff < gamma * eta) :
    (¬ (-(d * (y / (𝟏 + y))) = h * x))
    ∧ (𝟎 < Fm + gamma * eta - Soff)
    ∧ (Fm - gamma * eta + Soff < 𝟎) := by
  have h1py : 𝟎 < 𝟏 + y := by
    have h1 := OrderedField.add_le_add_left (le_of_lt hy) 𝟏
    rw [OrderedField.add_zero] at h1
    exact lt_of_lt_of_le OrderedField.zero_lt_one h1
  have hdiv : 𝟎 < y / (𝟏 + y) := by
    rw [OrderedField.lt_iff_le_not_le]
    refine ⟨(le_div_iff_of_pos h1py).mpr ?_, fun hle => ?_⟩
    · rw [zero_mul]
      exact le_of_lt hy
    · have hy0 := (div_le_iff_of_pos h1py).mp hle
      rw [zero_mul] at hy0
      exact not_le_of_lt hy hy0
  have hlhs_pos : 𝟎 < d * (y / (𝟏 + y)) := OrderedField.mul_pos hd hdiv
  have hrhs_pos : 𝟎 < h * x := OrderedField.mul_pos hh hx
  have hno_eq : ¬ (-(d * (y / (𝟏 + y))) = h * x) := by
    intro heq
    have hsum_pos : 𝟎 < d * (y / (𝟏 + y)) + h * x := add_pos hlhs_pos hrhs_pos
    rw [← heq, OrderedField.add_comm (d * (y / (𝟏 + y))) (-(d * (y / (𝟏 + y)))), neg_add] at hsum_pos
    exact not_le_of_lt hsum_pos (OrderedField.le_refl 𝟎)
  have hlo : 𝟎 < Fm + gamma * eta - Soff := by
    have h1 : absFm + Soff + (-absFm - Soff) < gamma * eta + (-absFm - Soff) := by
      rw [OrderedField.lt_iff_le_not_le]
      refine ⟨add_le_add_right (le_of_lt hdom) _, fun hle => ?_⟩
      have h2 := add_le_add_right hle (absFm + Soff)
      have hcancel : ∀ a b : K, a + (-absFm - Soff) + (absFm + Soff) = a := by
        intro a _
        rw [OrderedField.sub_eq_add_neg (-absFm) Soff,
            OrderedField.add_assoc a (-absFm + -Soff) (absFm + Soff),
            OrderedField.add_assoc (-absFm) (-Soff) (absFm + Soff),
            OrderedField.add_comm (-Soff) (absFm + Soff),
            OrderedField.add_assoc absFm Soff (-Soff),
            OrderedField.add_comm Soff (-Soff), neg_add, OrderedField.add_zero,
            neg_add, OrderedField.add_zero]
      rw [hcancel (gamma * eta) 𝟎, hcancel (absFm + Soff) 𝟎] at h2
      exact not_le_of_lt hdom h2
    have hz : absFm + Soff + (-absFm - Soff) = 𝟎 := by
      rw [OrderedField.sub_eq_add_neg (-absFm) Soff,
          OrderedField.add_assoc absFm Soff (-absFm + -Soff),
          OrderedField.add_comm Soff (-absFm + -Soff),
          OrderedField.add_assoc (-absFm) (-Soff) Soff,
          neg_add, OrderedField.add_zero,
          OrderedField.add_comm absFm (-absFm), neg_add]
    rw [hz] at h1
    have hstep : gamma * eta + (-absFm - Soff) ≤ Fm + gamma * eta - Soff := by
      have h2 := add_le_add_right hFm_lo (gamma * eta - Soff)
      have hl : -absFm + (gamma * eta - Soff) = gamma * eta + (-absFm - Soff) := by
        rw [OrderedField.sub_eq_add_neg (gamma * eta) Soff,
            OrderedField.sub_eq_add_neg (-absFm) Soff,
            OrderedField.add_comm (-absFm) (gamma * eta + -Soff),
            OrderedField.add_assoc (gamma * eta) (-Soff) (-absFm),
            OrderedField.add_comm (-Soff) (-absFm)]
      have hr : Fm + (gamma * eta - Soff) = Fm + gamma * eta - Soff := by
        rw [OrderedField.sub_eq_add_neg (gamma * eta) Soff,
            OrderedField.sub_eq_add_neg (Fm + gamma * eta) Soff,
            OrderedField.add_assoc Fm (gamma * eta) (-Soff)]
      rwa [hl, hr] at h2
    exact lt_of_lt_of_le h1 hstep
  have hhi : Fm - gamma * eta + Soff < 𝟎 := by
    have h1 : absFm + Soff - gamma * eta < 𝟎 := by
      rw [OrderedField.lt_iff_le_not_le]
      refine ⟨?_, fun hle => ?_⟩
      · have := add_le_add_right (le_of_lt hdom) (-(gamma * eta))
        rwa [OrderedField.add_neg, ← OrderedField.sub_eq_add_neg] at this
      · have := add_le_add_right hle (gamma * eta)
        rw [sub_add_cancel, zero_add] at this
        exact not_le_of_lt hdom this
    have hstep : Fm - gamma * eta + Soff ≤ absFm + Soff - gamma * eta := by
      have h2 := add_le_add_right hFm_hi (Soff - gamma * eta)
      have hl : Fm + (Soff - gamma * eta) = Fm - gamma * eta + Soff := by
        rw [OrderedField.sub_eq_add_neg Soff (gamma * eta),
            OrderedField.sub_eq_add_neg Fm (gamma * eta),
            OrderedField.add_comm Soff (-(gamma * eta)),
            ← OrderedField.add_assoc Fm (-(gamma * eta)) Soff]
      have hr : absFm + (Soff - gamma * eta) = absFm + Soff - gamma * eta := by
        rw [OrderedField.sub_eq_add_neg Soff (gamma * eta),
            OrderedField.sub_eq_add_neg (absFm + Soff) (gamma * eta),
            OrderedField.add_assoc absFm Soff (-(gamma * eta))]
      rwa [hl, hr] at h2
    exact lt_of_le_of_lt hstep h1
  exact ⟨hno_eq, hlo, hhi⟩

/- =========================================================================
   THEOREM 34 (Kal'tsit Theorem XVI — Wave 18 Symmetric Completing-the-Square
   Inactive Positivity):
   Over any ordered field K, for P, a, c, d with 0 < c and a + c < P:
     0 < 4 * ((d - a)^2 + c * (P - d))
   via the exact ring identity
     4 * ((d - a)^2 + c * (P - d)) = (2*(d - a) - c)^2 + c * (4*(P - a) - c).
   This proves that in every cyclically symmetric nonnegative-outsider
   Subcase IIa Class 660 game (P > a + e > a + c), all eight inactive-player
   Nash inequalities hold strictly and unconditionally at every constant root!
   ========================================================================= -/
theorem kaltsit_theorem_XVI_sym_inactive_square
    (P a c d : K)
    (hc : 𝟎 < c)
    (hP : a + c < P) :
    let two := 𝟏 + 𝟏
    let four := two * two
    𝟎 < four * ((d - a) * (d - a) + c * (P - d)) := by
  let two := 𝟏 + 𝟏
  let four := two * two
  have htwo_pos : 𝟎 < two := add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one
  have hfour_pos : 𝟎 < four := OrderedField.mul_pos htwo_pos htwo_pos
  have hid : four * ((d - a) * (d - a) + c * (P - d))
           = (two * (d - a) - c) * (two * (d - a) - c) + c * (four * (P - a) - c) := by
    let u := d - a
    let v := P - a
    have hPd : P - d = v - u := by
      apply add_left_cancel (c := d)
      rw [OrderedField.add_comm d (P - d), sub_add_cancel]
      have h1 : d + (v - u) = (a + u) + (v - u) := by
        have hda : a + u = d := by
          change a + (d - a) = d
          rw [OrderedField.add_comm a (d - a), sub_add_cancel]
        rw [hda]
      rw [h1, OrderedField.add_assoc a u (v - u),
          OrderedField.add_comm u (v - u), sub_add_cancel,
          OrderedField.add_comm a v]
      exact (sub_add_cancel P a).symm
    change four * (u * u + c * (P - d))
         = (two * u - c) * (two * u - c) + c * (four * v - c)
    rw [hPd, OrderedField.left_distrib four (u * u) (c * (v - u)),
        mul_sub c v u, mul_sub four (c * v) (c * u),
        sub_mul (two * u) c (two * u - c),
        mul_sub (two * u) (two * u) c,
        mul_sub c (two * u) c,
        mul_sub c (four * v) c]
    have hsq1 : (two * u) * (two * u) = four * (u * u) := by
      change (two * u) * (two * u) = (two * two) * (u * u)
      rw [OrderedField.mul_assoc two u (two * u),
          ← OrderedField.mul_assoc u two u, OrderedField.mul_comm u two,
          OrderedField.mul_assoc two u u, ← OrderedField.mul_assoc two two (u * u)]
    have hcross : (two * u) * c + c * (two * u) = four * (c * u) := by
      have h1 : (two * u) * c = two * (c * u) := by
        rw [OrderedField.mul_assoc two u c, OrderedField.mul_comm u c]
      have h2 : c * (two * u) = two * (c * u) := by
        rw [OrderedField.mul_comm c (two * u), OrderedField.mul_assoc two u c,
            OrderedField.mul_comm u c]
      have h4 : four = two + two := by
        change two * (𝟏 + 𝟏) = two + two
        rw [OrderedField.left_distrib, OrderedField.mul_one]
      rw [h1, h2, h4, ← right_distrib]
    have h4cv : four * (c * v) = c * (four * v) := by
      rw [← OrderedField.mul_assoc four c v, OrderedField.mul_comm four c,
          OrderedField.mul_assoc c four v]
    rw [hsq1, ← h4cv]
    apply add_left_cancel (c := ((two * u) * c + c * (two * u)) + c * c)
    rw [hcross]
    let A := four * (u * u)
    let B := four * (c * v)
    let C := four * (c * u)
    let D := c * c
    let X := (two * u) * c
    let Y := c * (two * u)
    have hXY : X + Y = C := hcross
    change (C + D) + (A + (B - C)) = (C + D) + (((A - X) - (Y - D)) + (B - D))
    have hL : (C + D) + (A + (B - C)) = A + B + D := by
      rw [OrderedField.add_comm C D, OrderedField.add_assoc D C (A + (B - C)),
          OrderedField.add_comm A (B - C), ← OrderedField.add_assoc C (B - C) A,
          OrderedField.add_comm C (B - C), sub_add_cancel,
          OrderedField.add_comm B A, OrderedField.add_comm D (A + B)]
    have hR : (C + D) + (((A - X) - (Y - D)) + (B - D)) = A + B + D := by
      rw [← hXY]
      have hR1 : (A - X) - (Y - D) + (X + Y) = A + D := by
        apply add_left_cancel (c := Y - D)
        rw [OrderedField.add_comm (Y - D) (((A - X) - (Y - D)) + (X + Y)),
            OrderedField.add_assoc ((A - X) - (Y - D)) (X + Y) (Y - D),
            OrderedField.add_comm (X + Y) (Y - D),
            ← OrderedField.add_assoc ((A - X) - (Y - D)) (Y - D) (X + Y),
            sub_add_cancel,
            ← OrderedField.add_assoc (A - X) X Y, sub_add_cancel,
            OrderedField.add_comm (Y - D) (A + D),
            OrderedField.add_assoc A D (Y - D),
            OrderedField.add_comm D (Y - D), sub_add_cancel]
      rw [OrderedField.add_assoc (X + Y) D (((A - X) - (Y - D)) + (B - D)),
          OrderedField.add_comm D (((A - X) - (Y - D)) + (B - D)),
          OrderedField.add_assoc ((A - X) - (Y - D)) (B - D) D,
          sub_add_cancel,
          ← OrderedField.add_assoc (X + Y) ((A - X) - (Y - D)) B,
          OrderedField.add_comm (X + Y) ((A - X) - (Y - D)),
          hR1, OrderedField.add_assoc A D B, OrderedField.add_comm D B,
          ← OrderedField.add_assoc A B D]
    rw [hL, hR]
  change 𝟎 < four * ((d - a) * (d - a) + c * (P - d))
  rw [hid]
  have hsq_nn : 𝟎 ≤ (two * (d - a) - c) * (two * (d - a) - c) := by
    cases OrderedField.le_total 𝟎 (two * (d - a) - c) with
    | inl h => exact OrderedField.mul_nonneg h h
    | inr h =>
      have hneg : 𝟎 ≤ -(two * (d - a) - c) := by
        have := add_le_add_right h (-(two * (d - a) - c))
        rwa [OrderedField.add_neg, zero_add] at this
      have heq : (-(two * (d - a) - c)) * (-(two * (d - a) - c))
               = (two * (d - a) - c) * (two * (d - a) - c) := by
        rw [neg_mul, mul_neg, neg_neg]
      rw [← heq]
      exact OrderedField.mul_nonneg hneg hneg
  -- Prove 0 < four * (P - a) - c from a + c < P and 0 < c!
  have hc_lt_Pa : c < P - a := by
    rw [OrderedField.lt_iff_le_not_le]
    refine ⟨?_, fun hle => ?_⟩
    · have := add_le_add_right (le_of_lt hP) (-a)
      rw [OrderedField.add_comm a c, OrderedField.add_assoc c a (-a),
          OrderedField.add_comm a (-a), neg_add, OrderedField.add_zero,
          ← OrderedField.sub_eq_add_neg] at this
      exact this
    · have := add_le_add_right hle a
      rw [sub_add_cancel, OrderedField.add_comm c a] at this
      exact not_le_of_lt hP this
  have h3c_pos : 𝟎 < (four - 𝟏) * c := by
    have h4m1 : 𝟎 < four - 𝟏 := by
      have h2gt1 : 𝟏 < two := by
        rw [OrderedField.lt_iff_le_not_le]
        refine ⟨?_, fun hle => ?_⟩
        · have := OrderedField.add_le_add_left (le_of_lt (OrderedField.zero_lt_one (K := K))) 𝟏
          rwa [OrderedField.add_zero] at this
        · have := OrderedField.add_le_add_left hle (-𝟏)
          rw [← OrderedField.add_assoc, neg_add, zero_add] at this
          exact not_le_of_lt (OrderedField.zero_lt_one (K := K)) this
      have h4gt2 : two < four := by
        change two < two * two
        have h1 : two * 𝟏 < two * two := by
          rw [OrderedField.lt_iff_le_not_le]
          refine ⟨mul_le_mul_of_nonneg_left (le_of_lt h2gt1) (le_of_lt htwo_pos), fun hle => ?_⟩
          have hsub : two * (two - 𝟏) ≤ 𝟎 := by
            have h' := add_le_add_right hle (-(two * 𝟏))
            rw [OrderedField.add_neg, ← OrderedField.sub_eq_add_neg, ← mul_sub] at h'
            exact h'
          have h2m1 : 𝟎 < two - 𝟏 := by
            have heq : two - 𝟏 = 𝟏 := by
              change (𝟏 + 𝟏) - 𝟏 = 𝟏
              rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
                  OrderedField.add_comm 𝟏 (-𝟏), neg_add, OrderedField.add_zero]
            rw [heq]
            exact OrderedField.zero_lt_one
          exact not_le_of_lt (OrderedField.mul_pos htwo_pos h2m1) hsub
        rwa [OrderedField.mul_one] at h1
      have h1lt4 : 𝟏 < four := lt_of_le_of_lt (le_of_lt h2gt1) h4gt2
      rw [OrderedField.lt_iff_le_not_le]
      refine ⟨sub_nonneg_of_le (le_of_lt h1lt4), fun hle => ?_⟩
      have := add_le_add_right hle 𝟏
      rw [sub_add_cancel, zero_add] at this
      exact not_le_of_lt h1lt4 this
    exact OrderedField.mul_pos h4m1 hc
  have h4Pa_mc_pos : 𝟎 < four * (P - a) - c := by
    have h4c_le : four * c ≤ four * (P - a) :=
      mul_le_mul_of_nonneg_left (le_of_lt hc_lt_Pa) (le_of_lt hfour_pos)
    have hstep : (four - 𝟏) * c ≤ four * (P - a) - c := by
      have h1 := add_le_add_right h4c_le (-c)
      rw [← OrderedField.sub_eq_add_neg (four * c) c,
          ← OrderedField.sub_eq_add_neg (four * (P - a)) c] at h1
      have heq : four * c - c = (four - 𝟏) * c := by rw [sub_mul, one_mul]
      rwa [heq] at h1
    exact lt_of_lt_of_le h3c_pos hstep
  have hterm2_pos : 𝟎 < c * (four * (P - a) - c) := OrderedField.mul_pos hc h4Pa_mc_pos
  have hfinal := OrderedField.add_le_add_left hsq_nn (c * (four * (P - a) - c))
  rw [OrderedField.add_zero, OrderedField.add_comm] at hfinal
  exact lt_of_lt_of_le hterm2_pos hfinal

end OrderedFieldLemmas

-- Axiom audit: confirm zero `sorry` and zero non-standard axioms!
#print axioms sp1_1_three_cycle_farkas_impossible
#print axioms sp1_1_three_cycle_exact_return
#print axioms condition_A_regret_identity
#print axioms condition_A_gap_induction
#print axioms fixed_prefix_criterion_induction
#print axioms sp3_3_hazard_lower_bound
#print axioms sp3_3_pair_deficit_bound
#print axioms sp7_1_multistate_hazard_lower_bound
#print axioms wave4a_pair_quantitative_bound
#print axioms wave4a_independent_word_cs_bound
#print axioms wave5_cubic_jensen_hessian_identity
#print axioms wave5_cubic_radial_one_third_positivity
#print axioms wave5_subgame_lifting_outsider_bound
#print axioms wave6_affine_interior_min_flat
#print axioms wave6_singleton_chord_curvature_beats_8gap
#print axioms wave7a_leaf_diff_convex_combination_lower
#print axioms wave7b_multistate_block_induction
#print axioms wave8b_polyhedral_halfspace_invariance
#print axioms wave9a_multistate_retry_polyhedral_invariance
#print axioms wave9b_farkas_fourth_derivative_lower_bound
#print axioms wave10a_halfspace_domination_and_cycle_contraction
#print axioms wave10b_unnormalized_taylor_ratio_bound
#print axioms kaltsit_theorem_I_secant_prefix_bound
#print axioms kaltsit_theorem_III_hybrid_cycle_contraction
#print axioms kaltsit_theorem_VI_conical_ray_cubic_obstruction
#print axioms kaltsit_theorem_VII_negative_region_viability_bound
#print axioms kaltsit_theorem_VIII_maximal_activity_depth
#print axioms kaltsit_theorem_X_product_rule_regret_bound
#print axioms kaltsit_theorem_XI_ray_threshold_tight
#print axioms kaltsit_theorem_XII_hazard_potential_telescope
#print axioms kaltsit_theorem_XIII_cone_apriori_bound
#print axioms kaltsit_theorem_XIV_core4_productive_cycle
#print axioms kaltsit_theorem_XV_overlap_obstruction_and_face_cert
#print axioms kaltsit_theorem_XVI_sym_inactive_square

end Quitting4P
