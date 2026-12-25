import Designs.Strong.Additive.SecondMoments.Trees.Hit.Survive
import Designs.Strong.Additive.SecondMoments.Trees.Local.BlockStep

/-!
# Hitting on the complete `d`-ary tree

If `HasCert q d`, every site activates every other site, with probability bounded below, at one common time
`τ ≤ C H (log (H + 2))^a` (in units where every edge rings at rate `1`).

Proof. A block `blk c i` is good if at least `K i ≈ δ d^i / 8` of its sites are active. By `block_step` a good
block makes a linked block good after time `≤ C^{i+1}`, with failure probability exponentially small in `d^i`.
Along a route of `N = 2H` links (`exists_route`) use the level `i₀ + log₂ log₂ (min j (N − j) + 2)` at step `j`;
the failure probabilities sum to at most `1/8`. The first block is made good from one site, and the last target
is hit, with constant probability. At bounded height a single walk (`exists_walk`, `walk_hit`) is enough.
-/

open Finset

noncomputable section

namespace StrongDesign

open Local

namespace TreeHit

variable {n q d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-! ### Numbers -/

/-- A polylogarithm is eventually below a linear function: here `L` plays the role of `log₂ (k + 3)`. -/
theorem exists_polylog_le (B A : ℕ) : ∃ h : ℕ, ∀ L k : ℕ, 2 ^ L ≤ k + 3 → B * L ^ A ≤ h + k := by
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt A (one_lt_two : (1 : ℝ) < 2)
  have h1 : ∀ᶠ L : ℕ in Filter.atTop, (L : ℝ) ^ A / 2 ^ L < 1 / ((B : ℝ) + 1) :=
    h0.eventually_lt_const (by positivity)
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 h1
  refine ⟨B * L₀ ^ A + 3, fun L k hLk => ?_⟩
  rcases le_total L₀ L with h | h
  · have h2 := hL₀ L h
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at h2
    have h3 : (B : ℝ) * (L : ℝ) ^ A ≤ (2 : ℝ) ^ L := by
      have h4 : (0 : ℝ) ≤ (L : ℝ) ^ A := by positivity
      linarith only [h2, h4]
    have h5 : B * L ^ A ≤ 2 ^ L := by exact_mod_cast h3
    omega
  · have h2 : B * L ^ A ≤ B * L₀ ^ A := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h A)
    omega

/-- The level at distance `k` from the nearer end of the route. -/
def lev (i₀ k : ℕ) : ℕ := i₀ + Nat.log 2 (Nat.log 2 (k + 2))

theorem one_le_log_add_two (k : ℕ) : 1 ≤ Nat.log 2 (k + 2) :=
  Nat.le_log_of_pow_le one_lt_two (by omega)

theorem lev_zero (i₀ : ℕ) : lev i₀ 0 = i₀ := by
  have h : Nat.log 2 2 = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  simp [lev, h]

/-- Levels of neighbouring steps differ by at most one. -/
theorem lev_le_succ (i₀ : ℕ) {k k' : ℕ} (h : k' ≤ k + 1) : lev i₀ k' ≤ lev i₀ k + 1 := by
  have h1 : Nat.log 2 (k' + 2) ≤ Nat.log 2 (k + 2) + 1 := by
    rw [← Nat.log_mul_base one_lt_two (by omega : k + 2 ≠ 0)]
    exact Nat.log_mono_right (by omega)
  have hL := one_le_log_add_two k
  have h2 : Nat.log 2 (Nat.log 2 (k' + 2)) ≤ Nat.log 2 (Nat.log 2 (k + 2)) + 1 := by
    rw [← Nat.log_mul_base one_lt_two (by omega : Nat.log 2 (k + 2) ≠ 0)]
    exact Nat.log_mono_right (by omega)
  unfold lev
  omega

/-- The height needed at level `lev i₀ k` is polylogarithmic in `k`. -/
theorem req_le (ρ : ℕ) {A : ℕ} (hA : 1 ≤ A) (i₀ k : ℕ) :
    ρ * 2 ^ (A * (lev i₀ k + 1)) + lev i₀ k + 1 ≤ (ρ + 1) * 2 ^ (A * (i₀ + 1)) * Nat.log 2 (k + 2) ^ A := by
  set i := lev i₀ k with hi
  have h1 : i + 1 ≤ 2 ^ (A * (i + 1)) :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ hA))
  have h2 : 2 ^ (A * (i + 1)) ≤ 2 ^ (A * (i₀ + 1)) * Nat.log 2 (k + 2) ^ A := by
    have e : A * (i + 1) = A * (i₀ + 1) + Nat.log 2 (Nat.log 2 (k + 2)) * A := by
      rw [hi]; unfold lev; ring
    rw [e, pow_add, pow_mul 2 (Nat.log 2 (Nat.log 2 (k + 2))) A]
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 ?_) A)
    have := one_le_log_add_two k
    omega
  calc ρ * 2 ^ (A * (i + 1)) + i + 1 ≤ (ρ + 1) * 2 ^ (A * (i + 1)) := by
        rw [add_one_mul]; omega
    _ ≤ (ρ + 1) * (2 ^ (A * (i₀ + 1)) * Nat.log 2 (k + 2) ^ A) := Nat.mul_le_mul_left _ h2
    _ = _ := by ring

theorem sq_le_two_pow {i : ℕ} (hi : 4 ≤ i) : i ^ 2 ≤ 2 ^ i := by
  induction i, hi using Nat.le_induction with
  | base => norm_num
  | succ i hi ih =>
    have h1 : 4 * i ≤ i ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hi
    have h2 : (i + 1) ^ 2 = i ^ 2 + 2 * i + 1 := by ring
    rw [pow_succ 2 i]
    omega

theorem two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have := Real.add_one_le_exp 1
  linarith only [this]

theorem two_pow_le_exp (m : ℕ) : (2 : ℝ) ^ m ≤ Real.exp m := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ zero_le_two two_le_exp_one m

/-- The first level: from there on the entropy factor `2 ^ (A (i + 1))` costs half of the exponent. -/
theorem exists_base {d : ℕ} (hd : 2 ≤ d) (A : ℕ) {c₁ δ : ℝ} (hc : 0 < c₁) (hδ : 0 < δ) :
    ∃ i₀ : ℕ, (∀ i, i₀ ≤ i → (2 : ℝ) ^ (A * (i + 1)) * Real.exp (-(c₁ * d ^ i)) ≤ Real.exp (-(c₁ * d ^ i / 2))) ∧
      16 ≤ c₁ * 2 ^ i₀ ∧ 8 / δ ≤ c₁ * 2 ^ i₀ := by
  obtain ⟨M, hM⟩ := exists_nat_ge (4 * A / c₁ + 16 / c₁ + 8 / δ / c₁)
  refine ⟨max 4 M, fun i hi => ?_, ?_⟩
  swap
  · have h1 : (M : ℝ) ≤ 2 ^ max 4 M := by
      have : M ≤ 2 ^ max 4 M := (le_max_right 4 M).trans (Nat.lt_two_pow_self).le
      exact_mod_cast this
    have h2 := mul_le_mul_of_nonneg_left (hM.trans h1) hc.le
    have e : c₁ * (4 * A / c₁ + 16 / c₁ + 8 / δ / c₁) = 4 * A + 16 + 8 / δ := by
      field_simp
    rw [e] at h2
    have h3 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    have h4 : 0 ≤ 8 / δ := by positivity
    exact ⟨by linarith only [h2, h3, h4], by linarith only [h2, h3, h4]⟩
  · have h4 : 4 ≤ i := (le_max_left _ _).trans hi
    have hMi : (M : ℝ) ≤ i := by exact_mod_cast (le_max_right _ _).trans hi
    have h1 : 4 * (A : ℝ) ≤ c₁ * i := by
      have h2 : 4 * A / c₁ ≤ (i : ℝ) := by
        have h5 : 0 ≤ 16 / c₁ := by positivity
        have h6 : 0 ≤ 8 / δ / c₁ := by positivity
        linarith only [hM, hMi, h5, h6]
      rw [div_le_iff₀ hc] at h2
      linarith only [h2]
    have h2 : ((i : ℝ)) ^ 2 ≤ (d : ℝ) ^ i := by
      have : i ^ 2 ≤ d ^ i := (sq_le_two_pow h4).trans (Nat.pow_le_pow_left hd i)
      exact_mod_cast this
    have h3 : ((A * (i + 1) : ℕ) : ℝ) ≤ c₁ * d ^ i / 2 := by
      have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
      have h5 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) i)
      have h6 := mul_le_mul_of_nonneg_left h2 hc.le
      have h7 := mul_le_mul_of_nonneg_left hi1 (Nat.cast_nonneg (α := ℝ) A)
      push_cast
      linarith only [h5, h6, h7]
    refine (mul_le_mul_of_nonneg_right ((two_pow_le_exp _).trans (Real.exp_le_exp.2 h3))
      (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]
    congr 1
    ring

/-- The failure probability of the step at distance `k` from the nearer end. -/
theorem fail_lev_le {d : ℕ} (hd : 2 ≤ d) {A i₀ : ℕ} {c₁ : ℝ} (hc : 0 < c₁)
    (hsmall : ∀ i, i₀ ≤ i → (2 : ℝ) ^ (A * (i + 1)) * Real.exp (-(c₁ * d ^ i)) ≤ Real.exp (-(c₁ * d ^ i / 2)))
    (h16 : 16 ≤ c₁ * 2 ^ i₀) (k : ℕ) :
    (2 : ℝ) ^ (A * (lev i₀ k + 1)) * Real.exp (-(c₁ * d ^ lev i₀ k)) ≤ 1 / 16 * (1 / ((k : ℝ) + 2) ^ 2) := by
  refine (hsmall _ (Nat.le_add_right _ _)).trans ?_
  set L := Nat.log 2 (k + 2) with hL
  have hL1 : 1 ≤ L := one_le_log_add_two k
  have h1 : L + 1 ≤ 2 * 2 ^ Nat.log 2 L := by
    have := Nat.lt_pow_succ_log_self one_lt_two L
    rw [pow_succ] at this
    omega
  have h2 : k + 2 ≤ 2 ^ (L + 1) := (Nat.lt_pow_succ_log_self one_lt_two (k + 2)).le
  have h3 : ((4 * L + 4 : ℕ) : ℝ) ≤ c₁ * d ^ lev i₀ k / 2 := by
    have h4 : (2 : ℝ) ^ i₀ * 2 ^ Nat.log 2 L ≤ (d : ℝ) ^ lev i₀ k := by
      rw [← pow_add]
      exact pow_le_pow_left₀ zero_le_two (by exact_mod_cast hd) _
    have h5 : ((L : ℝ) + 1) ≤ 2 * 2 ^ Nat.log 2 L := by exact_mod_cast h1
    have h6 := mul_le_mul_of_nonneg_left h4 hc.le
    have h7 := mul_le_mul h16 h5 (by positivity) (by positivity)
    push_cast
    linarith only [h6, h7]
  have h8 : 16 * ((k : ℝ) + 2) ^ 2 ≤ Real.exp (c₁ * d ^ lev i₀ k / 2) := by
    have h9 : 16 * (k + 2) ^ 2 ≤ 2 ^ (4 * L + 4) := by
      calc 16 * (k + 2) ^ 2 ≤ 2 ^ 4 * (2 ^ (L + 1)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 2)
        _ = 2 ^ (2 * L + 6) := by rw [← pow_mul, ← pow_add]; congr 1; ring
        _ ≤ 2 ^ (4 * L + 4) := Nat.pow_le_pow_right two_pos (by omega)
    have h10 : 16 * ((k : ℝ) + 2) ^ 2 ≤ (2 : ℝ) ^ (4 * L + 4) := by exact_mod_cast h9
    exact h10.trans ((two_pow_le_exp _).trans (Real.exp_le_exp.2 h3))
  rw [Real.exp_neg, div_mul_div_comm, one_mul, one_div]
  exact inv_anti₀ (by positivity) h8

theorem sum_inv_sq_le (N : ℕ) : ∑ j ∈ range N, 1 / ((j : ℝ) + 2) ^ 2 ≤ 1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have h1 : 1 / ((N : ℝ) + 2) ^ 2 ≤ 1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 2) := by
      have e : 1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 2) = 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
        field_simp
        ring
      rw [e, sq]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith only) (by positivity))
    have e : ((N + 1 : ℕ) : ℝ) + 1 = (N : ℝ) + 2 := by push_cast; ring
    rw [e]
    linarith only [ih, h1]

/-- The reciprocal squares of the distances to the nearer end add up to at most `2`. -/
theorem sum_min_le (N : ℕ) : ∑ j ∈ range N, 1 / (((min j (N - j) : ℕ) : ℝ) + 2) ^ 2 ≤ 2 := by
  have hA : ∑ j ∈ range N, 1 / ((j : ℝ) + 2) ^ 2 ≤ 1 :=
    (sum_inv_sq_le N).trans (sub_le_self _ (by positivity))
  have hB : ∑ j ∈ range N, 1 / (((N - j : ℕ) : ℝ) + 2) ^ 2 ≤ 1 := by
    have h1 : ∑ j ∈ range N, 1 / (((N - j : ℕ) : ℝ) + 2) ^ 2
        = ∑ j ∈ range N, 1 / (((N - 1 - j : ℕ) : ℝ) + 3) ^ 2 := by
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.1 hj
      have e : N - j = N - 1 - j + 1 := by omega
      rw [e, Nat.cast_add, Nat.cast_one]
      ring
    rw [h1, sum_range_reflect (fun m : ℕ => 1 / ((m : ℝ) + 3) ^ 2) N]
    refine le_trans (sum_le_sum fun j _ => ?_) hA
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith only) 2)
  have h : ∀ j ∈ range N, 1 / (((min j (N - j) : ℕ) : ℝ) + 2) ^ 2
      ≤ 1 / ((j : ℝ) + 2) ^ 2 + 1 / (((N - j : ℕ) : ℝ) + 2) ^ 2 := by
    intro j _
    rcases le_total j (N - j) with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (by positivity)
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib]
  linarith only [hA, hB]

/-! ### Constants of one step -/

/-- The number of attempts for an event of probability `κ`. -/
theorem one_sub_pow_ceil_le {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1) : (1 - κ) ^ ⌈κ⁻¹⌉₊ ≤ 1 / 2 := by
  have h2 : (1 - κ) ^ ⌈κ⁻¹⌉₊ ≤ Real.exp (-κ) ^ ⌈κ⁻¹⌉₊ :=
    pow_le_pow_left₀ (sub_nonneg.2 h1) (Real.one_sub_le_exp_neg κ) _
  refine h2.trans ?_
  rw [← Real.exp_nat_mul]
  have h3 : 1 ≤ (⌈κ⁻¹⌉₊ : ℝ) * κ := by
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil κ⁻¹) h0.le
    rwa [inv_mul_cancel₀ h0.ne'] at this
  refine (Real.exp_le_exp.2 (by linarith only [h3] : (⌈κ⁻¹⌉₊ : ℝ) * -κ ≤ -1)).trans ?_
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ two_pos two_le_exp_one

/-- The duration of a step, with a factor to spare, is at most `2 ^ (A (i + 1))`. -/
theorem time_le {d A : ℕ} {κ₀ : ℝ} (hκ0 : 0 < κ₀) (hκ1 : κ₀ ≤ 1) (hd : 1 ≤ d)
    (hA : 40 * (d : ℝ) * κ₀⁻¹ ^ 5 ≤ 2 ^ A) {i i' : ℕ} (hi : i' ≤ i + 1) :
    4 * ((d ^ i' : ℕ) : ℝ) * (⌈(κ₀ ^ (i + i' + 4))⁻¹⌉₊ : ℝ) * ((i + i' + 4 : ℕ) : ℝ) ≤ 2 ^ (A * (i + 1)) := by
  set M := κ₀⁻¹ with hM
  have hM1 : 1 ≤ M := (one_le_inv₀ hκ0).2 hκ1
  set ℓ := i + i' + 4 with hℓ
  have h1 : (⌈(κ₀ ^ ℓ)⁻¹⌉₊ : ℝ) ≤ 2 * (M ^ 5) ^ (i + 1) := by
    have h2 : (κ₀ ^ ℓ)⁻¹ = M ^ ℓ := by rw [hM, inv_pow]
    have h3 : 1 ≤ M ^ ℓ := one_le_pow₀ hM1
    have h4 : M ^ ℓ ≤ (M ^ 5) ^ (i + 1) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hM1 (by omega)
    have h5 := Nat.ceil_lt_add_one (zero_le_one.trans h3)
    rw [h2]
    linarith only [h3, h4, h5]
  have h2 : (ℓ : ℝ) ≤ 5 ^ (i + 1) := by
    have h3 : ∀ j : ℕ, 2 * j + 5 ≤ 5 ^ (j + 1) := by
      intro j
      induction j with
      | zero => norm_num
      | succ j ih => rw [pow_succ 5 (j + 1)]; omega
    have : ℓ ≤ 5 ^ (i + 1) := le_trans (by omega) (h3 i)
    exact_mod_cast this
  have h3 : ((d ^ i' : ℕ) : ℝ) ≤ (d : ℝ) ^ (i + 1) := by
    have : d ^ i' ≤ d ^ (i + 1) := Nat.pow_le_pow_right hd hi
    exact_mod_cast this
  have h4 : (8 : ℝ) * 5 ^ (i + 1) ≤ 40 ^ (i + 1) := by
    have e : (40 : ℝ) ^ (i + 1) = 8 ^ (i + 1) * 5 ^ (i + 1) := by rw [← mul_pow]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  calc 4 * ((d ^ i' : ℕ) : ℝ) * (⌈(κ₀ ^ ℓ)⁻¹⌉₊ : ℝ) * (ℓ : ℝ)
      ≤ 4 * (d : ℝ) ^ (i + 1) * (2 * (M ^ 5) ^ (i + 1)) * 5 ^ (i + 1) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num)) h1 (Nat.cast_nonneg _)
          (by positivity)) h2 (Nat.cast_nonneg _) (by positivity)
    _ = 8 * 5 ^ (i + 1) * ((d : ℝ) ^ (i + 1) * (M ^ 5) ^ (i + 1)) := by ring
    _ ≤ 40 ^ (i + 1) * ((d : ℝ) ^ (i + 1) * (M ^ 5) ^ (i + 1)) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = (40 * (d : ℝ) * M ^ 5) ^ (i + 1) := by rw [mul_pow, mul_pow, mul_assoc]
    _ ≤ (2 ^ A) ^ (i + 1) := pow_le_pow_left₀ (by positivity) hA _
    _ = 2 ^ (A * (i + 1)) := (pow_mul _ _ _).symm

/-- The number of active sites that makes a block of level `i` good. -/
def need (δ : ℝ) (d i : ℕ) : ℕ := ⌈δ * (d : ℝ) ^ i / 8⌉₊

theorem need_le_pow {δ : ℝ} (hδ1 : δ ≤ 1) (d i : ℕ) : need δ d i ≤ d ^ i := by
  refine Nat.ceil_le.2 ?_
  have h : (0 : ℝ) ≤ (d : ℝ) ^ i := by positivity
  have h1 := mul_le_of_le_one_left h hδ1
  push_cast
  linarith only [h, h1]

/-- A good block misses its sources with small probability. -/
theorem one_sub_pow_need_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {d i w : ℕ} (hw : need δ d i ≤ w) :
    (1 - δ) ^ w ≤ Real.exp (-(δ ^ 2 * (d : ℝ) ^ i / 8)) := by
  have h1 : (1 - δ) ^ w ≤ Real.exp (-δ) ^ w := pow_le_pow_left₀ (sub_nonneg.2 hδ1) (Real.one_sub_le_exp_neg δ) _
  refine h1.trans ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have h2 : δ * (d : ℝ) ^ i / 8 ≤ w := by
    have h4 : δ * (d : ℝ) ^ i / 8 ≤ (need δ d i : ℝ) := Nat.le_ceil _
    exact h4.trans (Nat.cast_le.2 hw)
  have h3 := mul_le_mul_of_nonneg_left h2 hδ0
  linarith only [h3]

/-- The failure probability of `block_step`, with `θ = δ / (4 d)` and the block sizes of two neighbouring levels. -/
theorem fail_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {d i i' m w : ℕ} (hd : 2 ≤ d) (hi : i ≤ i' + 1)
    (hi' : i' ≤ i + 1) (hm : 1 ≤ m) {κ : ℝ} (hκ1 : κ ≤ 1) (hhalf : (1 - κ) ^ m ≤ 1 / 2)
    (hw : need δ d i ≤ w) :
    ((1 - δ / (4 * d) * δ * (1 - (1 - κ) ^ m)) ^ (d ^ i') + ((d ^ i' : ℕ) : ℝ) * m * (1 - δ) ^ w)
        / (1 - δ / (4 * d)) ^ need δ d i'
      ≤ 4 * ((d ^ i' : ℕ) : ℝ) * m * Real.exp (-(δ ^ 2 / (16 * (d : ℝ) ^ 2) * (d : ℝ) ^ i)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith only [hd2]
  set θ := δ / (4 * (d : ℝ)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ8 : θ ≤ 1 / 8 := by
    rw [hθ, div_le_iff₀ (by positivity)]
    linarith only [hd2, hδ1]
  set N : ℝ := ((d ^ i' : ℕ) : ℝ) with hN
  have hN1 : 1 ≤ N := by
    have : 1 ≤ d ^ i' := Nat.one_le_pow _ _ (by omega)
    rw [hN]
    exact_mod_cast this
  set E := δ ^ 2 / (16 * (d : ℝ) ^ 2) * (d : ℝ) ^ i with hE
  set X := θ * δ * N / 4 with hX
  have hXN : X = δ ^ 2 / (16 * d) * N := by
    rw [hX, hθ]
    field_simp
    ring
  have hPi : (0 : ℝ) ≤ (d : ℝ) ^ i := by positivity
  have hEX : E ≤ X := by
    have h1 : (d : ℝ) ^ i ≤ N * d := by
      have : d ^ i ≤ d ^ i' * d := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (by omega) hi
      rw [hN]
      exact_mod_cast this
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ δ ^ 2 / (16 * (d : ℝ) ^ 2))
    have e : δ ^ 2 / (16 * (d : ℝ) ^ 2) * (N * d) = X := by
      rw [hXN]
      field_simp
    rwa [e] at h2
  have hXD : X ≤ δ ^ 2 * (d : ℝ) ^ i / 16 := by
    have h1 : N ≤ d * (d : ℝ) ^ i := by
      have : d ^ i' ≤ d * d ^ i := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by omega) hi'
      rw [hN]
      exact_mod_cast this
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ δ ^ 2 / (16 * (d : ℝ)))
    have e : δ ^ 2 / (16 * (d : ℝ)) * (d * (d : ℝ) ^ i) = δ ^ 2 * (d : ℝ) ^ i / 16 := by
      field_simp
    rw [hXN]
    rwa [e] at h2
  have hED : E ≤ δ ^ 2 * (d : ℝ) ^ i / 16 := hEX.trans hXD
  have h1θ : 0 < 1 - θ := by linarith only [hθ8]
  have hinv : ((1 - θ) ^ need δ d i')⁻¹ ≤ Real.exp (X + 2 * θ) := by
    have h1 : (1 - θ)⁻¹ ≤ Real.exp (2 * θ) := by
      rw [inv_le_iff_one_le_mul₀ h1θ]
      have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * θ)) h1θ.le
      have h3 := mul_le_mul_of_nonneg_left hθ8 hθ0.le
      linarith only [h2, h3, hθ0]
    rw [← inv_pow]
    refine (pow_le_pow_left₀ (inv_nonneg.2 h1θ.le) h1 _).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h2 : (need δ d i' : ℝ) ≤ δ * N / 8 + 1 := by
      have h3 := Nat.ceil_lt_add_one (show 0 ≤ δ * (d : ℝ) ^ i' / 8 by positivity)
      rw [hN, Nat.cast_pow]
      exact h3.le
    have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 2 * θ)
    have e : (δ * N / 8 + 1) * (2 * θ) = X + 2 * θ := by rw [hX]; ring
    rwa [e] at h4
  have hq0 : 0 ≤ 1 - (1 - κ) ^ m := by linarith only [hhalf]
  have hq1 : 1 - (1 - κ) ^ m ≤ 1 := sub_le_self _ (pow_nonneg (sub_nonneg.2 hκ1) _)
  have hT1 : (1 - θ * δ * (1 - (1 - κ) ^ m)) ^ (d ^ i') ≤ Real.exp (-(2 * X)) := by
    have h1 : θ * δ * (1 - (1 - κ) ^ m) ≤ 1 := by
      have h2 : θ * δ ≤ 1 := mul_le_one_of_mem (by linarith only [hθ8]) hδ0.le hδ1
      exact mul_le_one_of_mem h2 hq0 hq1
    refine (pow_le_pow_left₀ (sub_nonneg.2 h1) (Real.one_sub_le_exp_neg _) _).trans ?_
    rw [← Real.exp_nat_mul, ← hN]
    refine Real.exp_le_exp.2 ?_
    have h3 : 1 / 2 ≤ 1 - (1 - κ) ^ m := by linarith only [hhalf]
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ N * (θ * δ))
    rw [hX]
    linarith only [h4]
  have hT2 := one_sub_pow_need_le hδ0.le hδ1 hw
  have h2θ : Real.exp (2 * θ) ≤ 2 := by
    refine (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith only [hθ8])).trans ?_
    rw [div_le_iff₀ (by linarith only [hθ8])]
    linarith only [hθ8]
  have hNm : 1 ≤ N * m := one_le_mul_of_one_le_of_one_le hN1 (by exact_mod_cast hm)
  have hA : Real.exp (-(2 * X)) * Real.exp (X + 2 * θ) ≤ 2 * Real.exp (-E) := by
    rw [← Real.exp_add]
    have h1 : Real.exp (-(2 * X) + (X + 2 * θ)) ≤ Real.exp (2 * θ) * Real.exp (-E) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith only [hEX])
    exact h1.trans (mul_le_mul_of_nonneg_right h2θ (Real.exp_pos _).le)
  have hB : Real.exp (-(δ ^ 2 * (d : ℝ) ^ i / 8)) * Real.exp (X + 2 * θ) ≤ 2 * Real.exp (-E) := by
    rw [← Real.exp_add]
    have h1 : Real.exp (-(δ ^ 2 * (d : ℝ) ^ i / 8) + (X + 2 * θ)) ≤ Real.exp (2 * θ) * Real.exp (-E) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith only [hXD, hED])
    exact h1.trans (mul_le_mul_of_nonneg_right h2θ (Real.exp_pos _).le)
  have hT2' : N * m * (1 - δ) ^ w ≤ N * m * Real.exp (-(δ ^ 2 * (d : ℝ) ^ i / 8)) :=
    mul_le_mul_of_nonneg_left hT2 (by positivity)
  rw [div_eq_mul_inv]
  refine (mul_le_mul (add_le_add hT1 hT2') hinv (inv_nonneg.2 (pow_nonneg h1θ.le _)) (by positivity)).trans ?_
  rw [add_mul, mul_assoc (N * m)]
  refine (add_le_add hA (mul_le_mul_of_nonneg_left hB (by positivity))).trans ?_
  have h1 := mul_le_mul_of_nonneg_right hNm (Real.exp_pos (-E)).le
  linarith only [h1]

/-! ### One step of the route -/

/-- At least `K` sites of `U` are active. -/
def atLeast (U : Finset (Fin n)) (K : ℕ) : Fn n := fun D => if K ≤ (D ∩ U).card then 1 else 0

theorem atLeast_nonneg (U : Finset (Fin n)) (K : ℕ) : 0 ≤ atLeast U K := fun D => by
  unfold atLeast; split_ifs <;> norm_num

/-- Survival of a site of height at least `ρ Smax` in its own branch. -/
def Surv (q ρ : ℕ) (δ : ℝ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ) : Prop :=
  ∀ (z : Fin n) (s : ℝ), z ≠ root → 0 ≤ s → ρ * s ≤ ht z →
    δ ≤ semi q (graphRate (treeGraph root par)) (darySub par z) s (ind z) {z}

/-- The conditions of `block_step` for the blocks below the two ends of a link. -/
theorem link_hyp (T : IsDaryTree d H root par ht) {ρ : ℕ} {δ : ℝ} (hsurv : Surv q ρ δ root par ht)
    {c c' : Fin n} (hl : Link root par c c') {i i' S : ℕ} {W U : Finset (Fin n)} (hW : W ⊆ blk par ht c i)
    (hU : U ⊆ blk par ht c' i') (hc : ρ * S + i ≤ ht c) (hc' : ρ * S + i' ≤ ht c') {Smax : ℝ}
    (hS : Smax ≤ S) :
    BlockHyp q (graphRate (treeGraph root par)) W U (darySub par) δ (hopP q d ^ (i + i' + 4))
      ((i + i' + 4 : ℕ) : ℝ) Smax where
  self_mem u _ := mem_darySub_self u
  disj := (T.blk_pairwiseDisjoint hl.2.2.1 hl.1 hl.2.1 i i').subset (coe_subset.2 (union_subset_union hW hU))
  surv u hu s hs0 hs := by
    have key : u ≠ root ∧ ρ * S ≤ ht u := by
      rcases mem_union.1 hu with h | h
      · obtain ⟨-, h1, h2, -⟩ := mem_blk_data T hl.1 (hW h)
        exact ⟨h1, by omega⟩
      · obtain ⟨-, h1, h2, -⟩ := mem_blk_data T hl.2.1 (hU h)
        exact ⟨h1, by omega⟩
    refine hsurv u s key.1 hs0 ?_
    have h1 : (ρ : ℝ) * S ≤ (ht u : ℝ) := by exact_mod_cast key.2
    exact (mul_le_mul_of_nonneg_left (hs.trans hS) (Nat.cast_nonneg ρ)).trans h1
  reach u hu v hv E hE hvE := by
    obtain ⟨p, hp0, hpL, hp, hav⟩ := T.block_walk hl (hW hu) (hU hv)
    have h := T.walk_hit (q := q) (A := univ \ E.biUnion (darySub par)) hp (fun j hj => by
      refine mem_sdiff.2 ⟨mem_univ _, fun hm => ?_⟩
      obtain ⟨l, hlE, hjl⟩ := mem_biUnion.1 hm
      exact hav j hj l (hU (hE hlE)) (fun e => hvE (e ▸ hlE)) hjl)
    rwa [hp0, hpL] at h

/-- The duration of the step from level `i` to level `i'`: one walk for each attempt at each target. -/
def stepT (q d i i' : ℕ) : ℝ :=
  (d ^ i' : ℕ) * (⌈(hopP q d ^ (i + i' + 4))⁻¹⌉₊ : ℝ) * ((i + i' + 4 : ℕ) : ℝ)

theorem stepT_nonneg (q d i i' : ℕ) : 0 ≤ stepT q d i i' := by
  unfold stepT; positivity

theorem stepT_le (hq : 2 ≤ q) (hd : 1 ≤ d) {A i i' : ℕ} (hA : 40 * (d : ℝ) * (hopP q d)⁻¹ ^ 5 ≤ 2 ^ A)
    (hi : i' ≤ i + 1) : 4 * stepT q d i i' ≤ 2 ^ (A * (i + 1)) := by
  have h := time_le (d := d) (A := A) (hopP_pos hq) hopP_le_one hd hA hi
  refine le_trans (le_of_eq ?_) h
  unfold stepT
  ring

/-- **One block step.** A good block makes a linked block of a neighbouring level good. -/
theorem block_advance (T : IsDaryTree d H root par ht) (hq : 2 ≤ q) (hd : 2 ≤ d) {ρ A : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hsurv : Surv q ρ δ root par ht)
    (hA : 40 * (d : ℝ) * (hopP q d)⁻¹ ^ 5 ≤ 2 ^ A) {c c' : Fin n} (hl : Link root par c c') {i i' : ℕ}
    (hi : i ≤ i' + 1) (hi' : i' ≤ i + 1) (hc : ρ * 2 ^ (A * (i + 1)) + i + 1 ≤ ht c)
    (hc' : ρ * 2 ^ (A * (i + 1)) + i + 1 ≤ ht c') :
    atLeast (blk par ht c i) (need δ d i)
        - (fun _ => (2 : ℝ) ^ (A * (i + 1)) * Real.exp (-(δ ^ 2 / (16 * (d : ℝ) ^ 2) * (d : ℝ) ^ i)))
      ≤ semi q (graphRate (treeGraph root par)) univ (stepT q d i i') (atLeast (blk par ht c' i') (need δ d i')) := by
  have hκ0 : 0 < hopP q d := hopP_pos hq
  have hκ1 : hopP q d ≤ 1 := hopP_le_one
  set ℓ := i + i' + 4 with hℓ
  set κ := hopP q d ^ ℓ with hκ
  set m := ⌈κ⁻¹⌉₊ with hm
  have hκℓ0 : 0 < κ := pow_pos hκ0 _
  have hκℓ1 : κ ≤ 1 := pow_le_one₀ hκ0.le hκ1
  have hm1 : 1 ≤ m := Nat.one_le_ceil_iff.2 (inv_pos.2 hκℓ0)
  set U := blk par ht c' i' with hU
  have hUc : U.card = d ^ i' := T.card_blk (by omega)
  have htime : 4 * ((d ^ i' : ℕ) : ℝ) * (m : ℝ) * (ℓ : ℝ) ≤ 2 ^ (A * (i + 1)) :=
    time_le hκ0 hκ1 (by omega) hA hi'
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (U.card : ℝ) * m * ℓ := ⟨_, rfl⟩
  have hτs : stepT q d i i' = τ := by
    rw [hτ, hUc]
    rfl
  have hτ0 : 0 ≤ τ := hτs ▸ stepT_nonneg _ _ _ _
  have h4τ : 4 * τ ≤ 2 ^ (A * (i + 1)) := hτs ▸ stepT_le hq (by omega) hA hi'
  have hτS : τ ≤ ((2 ^ (A * (i + 1)) : ℕ) : ℝ) := by
    push_cast
    linarith only [h4τ, hτ0]
  rw [hτs]
  intro V
  set R := graphRate (treeGraph root par) with hR
  have hRn : ∀ e, 0 ≤ R e := graphRate_nonneg _
  have h0 := semi_nonneg (q := q) (A := univ) hRn hτ0 (atLeast_nonneg U (need δ d i')) V
  have he : (0 : ℝ) ≤ 2 ^ (A * (i + 1)) * Real.exp (-(δ ^ 2 / (16 * (d : ℝ) ^ 2) * (d : ℝ) ^ i)) := by
    positivity
  rw [Pi.sub_apply]
  by_cases hV : need δ d i ≤ (V ∩ blk par ht c i).card
  swap
  · rw [atLeast, ite_eq_right hV]
    rw [Pi.zero_apply] at h0
    linarith only [h0, he]
  rw [atLeast, ite_eq_left hV]
  set W := V ∩ blk par ht c i with hW
  have hyp : BlockHyp q R W U (darySub par) δ κ (ℓ : ℝ) τ :=
    link_hyp T hsurv hl (S := 2 ^ (A * (i + 1))) (inter_subset_right) (subset_refl U) (by omega) (by omega) hτS
  have hd1 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hθ0 : 0 ≤ δ / (4 * d) := by positivity
  have hθ1 : δ / (4 * d) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith only [hd1, hδ1]
  have h := block_step (q := q) hRn hyp hδ0.le hδ1 hκℓ0.le hκℓ1 (Nat.cast_nonneg ℓ) hθ0 hθ1 m
    (need δ d i') hτ.ge (inter_subset_left : W ⊆ V)
  rw [← hτ] at h
  refine le_trans (sub_le_sub_left ?_ 1) h
  rw [hUc]
  refine (fail_le hδ0 hδ1 hd hi hi' hm1 hκℓ1 (one_sub_pow_ceil_le hκℓ0 hκℓ1) hV).trans ?_
  refine mul_le_mul_of_nonneg_right (le_trans ?_ htime) (Real.exp_pos _).le
  exact le_mul_of_one_le_right (by positivity) hℓ1

/-- **Chaining.** Steps with failure probabilities `e j` compose, and the failures add. -/
theorem chain_le {r : Edge n → ℝ} (hr : ∀ e, 0 ≤ r e) (g : ℕ → Fn n) (τ e : ℕ → ℝ) (N : ℕ)
    (hτ : ∀ j < N, 0 ≤ τ j) (he : ∀ j < N, 0 ≤ e j)
    (h : ∀ j < N, g j - (fun _ => e j) ≤ semi q r univ (τ j) (g (j + 1))) :
    g 0 - (fun _ => ∑ j ∈ range N, e j) ≤ semi q r univ (∑ j ∈ range N, τ j) (g N) := by
  induction N with
  | zero =>
    intro V
    simp [semi_zero]
  | succ N ih =>
    intro V
    have ih' := ih (fun j hj => hτ j (by omega)) (fun j hj => he j (by omega)) (fun j hj => h j (by omega))
    have hτN : 0 ≤ ∑ j ∈ range N, τ j := sum_nonneg fun j hj => hτ j (by have := mem_range.1 hj; omega)
    have h1 := semi_le_semi (q := q) (A := univ) hr hτN (h N (by omega)) V
    rw [map_sub, semi_const, ← semi_add_apply, ← sum_range_succ, Pi.sub_apply] at h1
    have h2 := ih' V
    rw [Pi.sub_apply] at h2 ⊢
    rw [sum_range_succ (fun j => e j)]
    linarith only [h1, h2]

/-! ### Ignition -/

/-- All sites of `F` are active. -/
def allOn (F : Finset (Fin n)) : Fn n := fun D => if F ⊆ D then 1 else 0

theorem allOn_nonneg (F : Finset (Fin n)) : 0 ≤ allOn F := fun D => by
  unfold allOn; split_ifs <;> norm_num

theorem allOn_depOn {F Y : Finset (Fin n)} (h : F ⊆ Y) : DepOn Y (allOn F) := by
  intro V V' hV
  have : F ⊆ V ↔ F ⊆ V' := by
    refine forall₂_congr fun u hu => ?_
    have := Finset.ext_iff.1 hV u
    simpa [h hu] using this
  simp only [allOn, this]

/-- One edge of the full process. -/
theorem edge_univ (e : Edge n) (F : Fn n) (V : Finset (Fin n)) :
    edgeGen q univ e F V
      = coefP q * F (Coins.step V e true) + (1 - coefP q) * F (Coins.step V e false) - F V := by
  simp [edgeGen, gateOp]

/-- A function of the sites of `Y` decreases at most at the total rate of those sites. -/
theorem neg_le_gen_of_depOn {r : Edge n → ℝ} (hr : ∀ e, 0 ≤ r e) {Y : Finset (Fin n)} {F : Fn n} (hF : 0 ≤ F)
    (hFd : DepOn Y F) (V : Finset (Fin n)) : -((∑ u ∈ Y, siteRate r u) * F V) ≤ gen q r univ F V := by
  have hsum : ∑ u ∈ Y, siteRate r u = ∑ e, ∑ u ∈ Y, if e.1.1 = u ∨ e.1.2 = u then r e else 0 := by
    unfold siteRate
    exact sum_comm
  rw [hsum, gen_apply, sum_mul, ← sum_neg_distrib]
  refine sum_le_sum fun e _ => ?_
  have hnn : ∀ u ∈ Y, (0 : ℝ) ≤ if e.1.1 = u ∨ e.1.2 = u then r e else 0 := fun u _ => by
    split_ifs
    exacts [hr e, le_rfl]
  by_cases h : e.1.1 ∈ Y ∨ e.1.2 ∈ Y
  · have h1 : r e ≤ ∑ u ∈ Y, if e.1.1 = u ∨ e.1.2 = u then r e else 0 := by
      rcases h with h | h
      · refine le_trans (le_of_eq ?_) (single_le_sum hnn h)
        exact (ite_eq_left (Or.inl rfl)).symm
      · refine le_trans (le_of_eq ?_) (single_le_sum hnn h)
        exact (ite_eq_left (Or.inr rfl)).symm
    refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_right h1 (hF V))) ?_
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_edgeGen univ e hF V) (hr e)
  · rw [not_or] at h
    rw [edgeGen_eq_zero_of_far univ e hFd h.1 h.2, mul_zero]
    exact neg_nonpos.2 (mul_nonneg (sum_nonneg hnn) (hF V))

/-- Sites that are all active stay so with the probability that none of their edges rings. -/
theorem exp_smul_allOn_le {r : Edge n → ℝ} (hr : ∀ e, 0 ≤ r e) (F : Finset (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-((∑ u ∈ F, siteRate r u) * t)) • allOn F ≤ semi q r univ t (allOn F) := by
  set c := ∑ u ∈ F, siteRate r u with hc
  have h := le_semi_of_subsolution (q := q) (A := univ) hr (u := fun s => Real.exp (-(c * s)) • allOn F)
    (u' := fun s => (Real.exp (-(c * s)) * -c) • allOn F) ht (fun s _ V => ?_) (fun s _ V => ?_)
  · simpa using h
  · have h1 : HasDerivAt (fun s => -(c * s)) (-c) s := by
      simpa using ((hasDerivAt_id s).const_mul c).fun_neg
    simpa only [Pi.smul_apply, smul_eq_mul] using h1.exp.mul_const (allOn F V)
  · rw [map_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, neg_mul]
    exact mul_le_mul_of_nonneg_left
      (neg_le_gen_of_depOn hr (allOn_nonneg F) (allOn_depOn (subset_refl F)) V) (Real.exp_pos _).le

/-- One gate from an active site `v ∈ F` adds a neighbour `w` to the active set `F`. -/
theorem smul_allOn_le_insert {r : Edge n → ℝ} (hr : ∀ e, 0 ≤ r e) {F : Finset (Fin n)} {v w : Fin n}
    (hv : v ∈ F) (hvw : v ≠ w) (hr1 : r ⟨(v, w), hvw⟩ ≤ 1) :
    (coefP q * r ⟨(v, w), hvw⟩ * Real.exp (-(∑ u ∈ insert w F, siteRate r u))) • allOn F
      ≤ semi q r univ 1 (allOn (insert w F)) := by
  set e₀ : Edge n := ⟨(v, w), hvw⟩ with he₀
  set F' := insert w F with hF'
  set c := ∑ u ∈ F', siteRate r u with hc
  set a : Fn n := allOn F' with ha
  set b : Fn n := fun V => if F ⊆ V ∧ ¬ F' ⊆ V then coefP q * r e₀ else 0 with hb
  have hp := Coins.coefP_nonneg q
  have ha0 : (0 : Fn n) ≤ a := allOn_nonneg F'
  have hb0 : (0 : Fn n) ≤ b := fun V => by
    rw [hb]
    dsimp only
    split_ifs
    exacts [mul_nonneg hp (hr _), le_rfl]
  have hadep : DepOn F' a := allOn_depOn (subset_refl F')
  have hbdep : DepOn F' b := by
    intro V V' h
    have h1 : F ⊆ V ↔ F ⊆ V' := by
      refine forall₂_congr fun u hu => ?_
      have := Finset.ext_iff.1 h u
      simpa [hF', hu] using this
    have h2 : F' ⊆ V ↔ F' ⊆ V' := by
      refine forall₂_congr fun u hu => ?_
      have := Finset.ext_iff.1 h u
      simpa [hu] using this
    simp only [hb, h1, h2]
  have hLb : ∀ V, -(c * b V) ≤ gen q r univ b V := fun V => neg_le_gen_of_depOn hr hb0 hbdep V
  have hLa : ∀ V, b V - c * a V ≤ gen q r univ a V := by
    intro V
    by_cases hF'V : F' ⊆ V
    · have h1 : b V = 0 := ite_eq_right fun h => h.2 hF'V
      have h2 := neg_le_gen_of_depOn (q := q) hr ha0 hadep V
      rw [h1, zero_sub]
      exact h2
    have h0 : a V = 0 := ite_eq_right hF'V
    rw [h0, mul_zero, sub_zero, gen_apply]
    have hnn : ∀ e ∈ (univ : Finset (Edge n)), 0 ≤ r e * edgeGen q univ e a V := fun e _ => by
      refine mul_nonneg (hr e) ?_
      rw [edge_univ, h0, sub_zero]
      exact add_nonneg (mul_nonneg hp (ha0 _)) (mul_nonneg (sub_nonneg.2 (Coins.coefP_le_one q)) (ha0 _))
    refine le_trans ?_ (single_le_sum hnn (mem_univ e₀))
    by_cases hFV : F ⊆ V
    swap
    · have h1 : b V = 0 := ite_eq_right fun h => hFV h.1
      rw [h1]
      exact hnn e₀ (mem_univ _)
    have h1 : b V = coefP q * r e₀ := ite_eq_left ⟨hFV, hF'V⟩
    have hwV : w ∉ V := fun h => hF'V (insert_subset h hFV)
    have hcf : IsConflict V e₀ := Or.inl ⟨hFV hv, hwV⟩
    have hstep : a (Coins.step V e₀ true) = 1 := by
      rw [Coins.step_true hcf]
      refine ite_eq_left (insert_subset ?_ (hFV.trans ?_))
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact (subset_insert _ _).trans (subset_insert _ _)
    rw [h1, mul_comm, edge_univ, hstep, h0]
    refine mul_le_mul_of_nonneg_left ?_ (hr _)
    have h2 : 0 ≤ (1 - coefP q) * a (Coins.step V e₀ false) :=
      mul_nonneg (sub_nonneg.2 (Coins.coefP_le_one q)) (ha0 _)
    linarith only [h2]
  have h := le_semi_of_subsolution (q := q) (A := univ) hr (u := fun s => Real.exp (-(c * s)) • (a + s • b))
    (u' := fun s => Real.exp (-(c * s)) • (b - c • (a + s • b))) zero_le_one (fun s _ V => ?_)
    (fun s hs V => ?_)
  · intro V
    have h1 := h V
    simp only [mul_one, mul_zero, neg_zero, Real.exp_zero, one_smul, zero_smul, add_zero, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul] at h1
    refine le_trans ?_ h1
    rw [Pi.smul_apply, smul_eq_mul, mul_comm (coefP q * r e₀), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    by_cases hF'V : F' ⊆ V
    · have h2 : a V = 1 := ite_eq_left hF'V
      have h3 : allOn F V = 1 := ite_eq_left ((subset_insert _ _).trans hF'V)
      have h4 : coefP q * r e₀ ≤ 1 := mul_le_one_of_mem (Coins.coefP_le_one q) (hr _) hr1
      rw [h2, h3, mul_one]
      exact h4.trans (le_add_of_nonneg_right (hb0 V))
    · by_cases hFV : F ⊆ V
      · have h2 : allOn F V = 1 := ite_eq_left hFV
        have h3 : b V = coefP q * r e₀ := ite_eq_left ⟨hFV, hF'V⟩
        rw [h2, mul_one, h3]
        exact le_add_of_nonneg_left (ha0 V)
      · have h2 : allOn F V = 0 := ite_eq_right hFV
        rw [h2, mul_zero]
        exact add_nonneg (ha0 V) (hb0 V)
  · have h1 : HasDerivAt (fun s => -(c * s)) (-c) s := by
      simpa using ((hasDerivAt_id s).const_mul c).fun_neg
    have h2 : HasDerivAt (fun s => a V + s * b V) (b V) s := by
      simpa using ((hasDerivAt_id s).mul_const (b V)).const_add (a V)
    have h3 := h1.exp.fun_mul h2
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    refine h3.congr_deriv ?_
    ring
  · rw [map_smul, map_add, map_smul]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_left (hLb V) hs.1
    have h2 := hLa V
    linarith only [h1, h2]

/-- **Ignition.** From one active site the whole block `i₀` levels below it gets active, in bounded time with
probability bounded below. -/
theorem ignite (T : IsDaryTree d H root par ht) (hd : 1 ≤ d) {i₀ : ℕ} {y : Fin n} (hy : i₀ ≤ ht y) :
    (coefP q / 2 * Real.exp (-(((i₀ + 1) * d ^ i₀ : ℕ) * (d + 1)))) ^ ((i₀ + 1) * d ^ i₀)
      ≤ semi q (graphRate (treeGraph root par)) univ (((i₀ + 1) * d ^ i₀ : ℕ) : ℝ) (allOn (blk par ht y i₀))
          {y} := by
  classical
  set Φ := (i₀ + 1) * d ^ i₀ with hΦ
  set R := graphRate (treeGraph root par) with hR
  have hRn : ∀ e, 0 ≤ R e := graphRate_nonneg _
  set κ := coefP q / 2 * Real.exp (-((Φ : ℝ) * (d + 1))) with hκ
  have hp := Coins.coefP_nonneg q
  have hp1 := Coins.coefP_le_one q
  have hκ0 : 0 ≤ κ := by positivity
  set Full := (darySub par y).filter fun u => ht y ≤ ht u + i₀ with hFull
  have hsub : Full ⊆ (range (i₀ + 1)).biUnion fun l => blk par ht y l := by
    intro u hu
    obtain ⟨h1, h2⟩ := mem_filter.1 hu
    have h3 := T.ht_le_of_mem_darySub h1
    refine mem_biUnion.2 ⟨ht y - ht u, mem_range.2 (by omega), mem_filter.2 ⟨h1, by omega⟩⟩
  have hFc : Full.card ≤ Φ := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    have h : ∀ l ∈ range (i₀ + 1), (blk par ht y l).card ≤ d ^ i₀ := by
      intro l hl
      have := mem_range.1 hl
      rw [T.card_blk (by omega)]
      exact Nat.pow_le_pow_right hd (by omega)
    refine (sum_le_sum h).trans (le_of_eq ?_)
    rw [sum_const, card_range, smul_eq_mul]
  have hrate : ∀ F : Finset (Fin n), F ⊆ Full → ∑ u ∈ F, siteRate R u ≤ (Φ : ℝ) * (d + 1) := by
    intro F hF
    refine (sum_le_sum fun u _ => siteRate_tree_le T u).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card hF).trans hFc) (by positivity)
  have hyF : y ∈ Full := mem_filter.2 ⟨mem_darySub_self y, by omega⟩
  -- the active set grows by one site in each unit of time
  have grow : ∀ k : ℕ, ∃ F ⊆ Full, y ∈ F ∧ min (k + 1) Full.card ≤ F.card ∧
      κ ^ k ≤ semi q R univ (k : ℝ) (allOn F) {y} := by
    intro k
    induction k with
    | zero =>
      refine ⟨{y}, singleton_subset_iff.2 hyF, mem_singleton_self y, ?_, ?_⟩
      · rw [card_singleton]
        exact min_le_left _ _
      · simp [semi_zero, allOn]
    | succ k ih =>
      obtain ⟨F, hF, hyF', hcard, hP⟩ := ih
      -- one more unit of time, then the bound for `F`
      have extend : ∀ F' : Finset (Fin n), κ • allOn F ≤ semi q R univ 1 (allOn F') →
          κ ^ (k + 1) ≤ semi q R univ ((k + 1 : ℕ) : ℝ) (allOn F') {y} := by
        intro F' h
        have h1 := semi_le_semi (q := q) (A := univ) hRn (Nat.cast_nonneg k) h {y}
        rw [map_smul, Pi.smul_apply, smul_eq_mul, ← semi_add_apply] at h1
        rw [Nat.cast_succ, pow_succ']
        exact (mul_le_mul_of_nonneg_left hP hκ0).trans h1
      by_cases hFF : F = Full
      · refine ⟨F, hF, hyF', by rw [hFF]; exact min_le_right _ _, extend F ?_⟩
        refine le_trans (fun D => ?_) (exp_smul_allOn_le hRn F zero_le_one)
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_one]
        refine mul_le_mul_of_nonneg_right ?_ (allOn_nonneg F D)
        refine le_trans ?_ (Real.exp_le_exp.2 (neg_le_neg (hrate F hF)))
        exact mul_le_of_le_one_left (Real.exp_pos _).le (by linarith only [hp1])
      have hne : (Full \ F).Nonempty := by
        rw [sdiff_nonempty]
        exact fun h => hFF (subset_antisymm hF h)
      obtain ⟨w, hw, hmax⟩ := exists_max_image (Full \ F) ht hne
      obtain ⟨hwF, hwn⟩ := mem_sdiff.1 hw
      obtain ⟨hwy, hwh⟩ := mem_filter.1 hwF
      have hwy' : w ≠ y := fun h => hwn (h ▸ hyF')
      have hwr : w ≠ root := by
        intro h
        obtain ⟨j, hj⟩ := mem_darySub.1 hwy
        rw [h, Function.iterate_fixed T.par_root] at hj
        exact hwy' (h.trans hj)
      have hparh := T.ht_par w hwr
      have hparF : par w ∈ Full :=
        mem_filter.2 ⟨IsDaryTree.par_mem_darySub hwy hwy', by omega⟩
      have hpar : par w ∈ F := by
        by_contra h
        have := hmax _ (mem_sdiff.2 ⟨hparF, h⟩)
        omega
      have hadj : (treeGraph root par).Adj (par w) w := T.treeGraph_adj.2 (Or.inr ⟨hwr, rfl⟩)
      refine ⟨insert w F, insert_subset hwF hF, mem_insert_of_mem hyF', ?_, extend _ ?_⟩
      · rw [card_insert_of_notMem hwn]
        omega
      have he : R ⟨(par w, w), hadj.ne⟩ = 1 / 2 := ite_eq_left hadj
      refine le_trans (fun D => ?_) (smul_allOn_le_insert hRn hpar hadj.ne (by rw [he]; norm_num))
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (allOn_nonneg F D)
      rw [he, mul_one_div]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (hrate _ (insert_subset hwF hF))))
        (by positivity)
  obtain ⟨F, hF, -, hcard, hP⟩ := grow Φ
  have hFF : F = Full := eq_of_subset_of_card_le hF (by omega)
  refine hP.trans (semi_le_semi (q := q) (A := univ) hRn (Nat.cast_nonneg _) (fun D => ?_) {y})
  have hblk : blk par ht y i₀ ⊆ F := by
    intro u hu
    obtain ⟨h1, h2⟩ := mem_filter.1 hu
    rw [hFF]
    exact mem_filter.2 ⟨h1, by omega⟩
  unfold allOn
  by_cases h : F ⊆ D
  · rw [ite_eq_left h, ite_eq_left (hblk.trans h)]
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

/-! ### The chain along a route -/

/-- The level of the `j`-th block of a route of `2 H` links. -/
def routeLev (i₀ H j : ℕ) : ℕ := lev i₀ (min j (2 * H - j))

/-- The duration of the whole route. -/
def routeT (q d i₀ H : ℕ) : ℝ := ∑ j ∈ range (2 * H), stepT q d (routeLev i₀ H j) (routeLev i₀ H (j + 1))

theorem routeT_nonneg (q d i₀ H : ℕ) : 0 ≤ routeT q d i₀ H := sum_nonneg fun _ _ => stepT_nonneg _ _ _ _

theorem routeLev_adj (i₀ H j : ℕ) :
    routeLev i₀ H j ≤ routeLev i₀ H (j + 1) + 1 ∧ routeLev i₀ H (j + 1) ≤ routeLev i₀ H j + 1 :=
  ⟨lev_le_succ i₀ (by omega), lev_le_succ i₀ (by omega)⟩

/-- The route takes time `H` times a polylogarithm. -/
theorem routeT_le (hq : 2 ≤ q) (hd : 1 ≤ d) {ρ A i₀ H : ℕ} (hρ : 1 ≤ ρ) (hA1 : 1 ≤ A)
    (hA : 40 * (d : ℝ) * (hopP q d)⁻¹ ^ 5 ≤ 2 ^ A) :
    routeT q d i₀ H ≤ 2 * (((ρ + 1) * 2 ^ (A * (i₀ + 1)) : ℕ) : ℝ) * 4 ^ A * H * Real.log (H + 2) ^ A := by
  set B := (ρ + 1) * 2 ^ (A * (i₀ + 1)) with hB
  have h4 : (Nat.log 2 (H + 2) : ℝ) ≤ 4 * Real.log (H + 2) := by
    have h5 : (2 : ℝ) ^ Nat.log 2 (H + 2) ≤ (H : ℝ) + 2 := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : H + 2 ≠ 0)
    have h6 := Real.log_le_log (by positivity) h5
    rw [Real.log_pow] at h6
    have h7 := Real.log_two_gt_d9
    have h8 := mul_le_mul_of_nonneg_left (by linarith only [h7] : (1 / 4 : ℝ) ≤ Real.log 2)
      (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (H + 2)))
    linarith only [h6, h8]
  have h1 : ∀ j ∈ range (2 * H), stepT q d (routeLev i₀ H j) (routeLev i₀ H (j + 1))
      ≤ (B : ℝ) * (4 * Real.log (H + 2)) ^ A := by
    intro j _
    set i := routeLev i₀ H j with hi
    have h2 : stepT q d i (routeLev i₀ H (j + 1)) ≤ 2 ^ (A * (i + 1)) := by
      have h := stepT_le hq hd hA (routeLev_adj i₀ H j).2
      rw [← hi] at h
      have h0 := stepT_nonneg q d i (routeLev i₀ H (j + 1))
      linarith only [h, h0]
    have h3 : 2 ^ (A * (i + 1)) ≤ B * Nat.log 2 (min j (2 * H - j) + 2) ^ A := by
      have h5 : 2 ^ (A * (i + 1)) ≤ ρ * 2 ^ (A * (i + 1)) := Nat.le_mul_of_pos_left _ hρ
      have h6 := req_le ρ hA1 i₀ (min j (2 * H - j))
      rw [show lev i₀ (min j (2 * H - j)) = i from rfl, ← hB] at h6
      omega
    have h5 : Nat.log 2 (min j (2 * H - j) + 2) ≤ Nat.log 2 (H + 2) := Nat.log_mono_right (by omega)
    have h6 : (2 : ℝ) ^ (A * (i + 1)) ≤ (B : ℝ) * (Nat.log 2 (H + 2) : ℝ) ^ A := by
      have := h3.trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left h5 A))
      exact_mod_cast this
    exact h2.trans (h6.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h4 A)
      (Nat.cast_nonneg _)))
  unfold routeT
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul, mul_pow]
  push_cast
  ring

/-- The chain of block steps along a route. -/
theorem route_chain (T : IsDaryTree d H root par ht) (hq : 2 ≤ q) (hd : 2 ≤ d) {ρ A i₀ h₀ : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hsurv : Surv q ρ δ root par ht)
    (hA : 40 * (d : ℝ) * (hopP q d)⁻¹ ^ 5 ≤ 2 ^ A)
    (hsmall : ∀ i, i₀ ≤ i → (2 : ℝ) ^ (A * (i + 1)) * Real.exp (-(δ ^ 2 / (16 * (d : ℝ) ^ 2) * d ^ i))
      ≤ Real.exp (-(δ ^ 2 / (16 * (d : ℝ) ^ 2) * d ^ i / 2)))
    (h16 : 16 ≤ δ ^ 2 / (16 * (d : ℝ) ^ 2) * 2 ^ i₀)
    (hreq : ∀ k k' : ℕ, k ≤ k' + 1 → k ≤ H →
      ρ * 2 ^ (A * (lev i₀ k + 1)) + lev i₀ k + 1 ≤ min (h₀ + k') (H - 2))
    {c : ℕ → Fin n} (hlink : ∀ j < 2 * H, Link root par (c j) (c (j + 1)))
    (hcht : ∀ j ≤ 2 * H, min (h₀ + min j (2 * H - j)) (H - 2) ≤ ht (c j)) :
    atLeast (blk par ht (c 0) i₀) (need δ d i₀) - (fun _ => (1 : ℝ) / 8)
      ≤ semi q (graphRate (treeGraph root par)) univ (routeT q d i₀ H)
          (atLeast (blk par ht (c (2 * H)) i₀) (need δ d i₀)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hc₁0 : 0 < δ ^ 2 / (16 * (d : ℝ) ^ 2) := by positivity
  set g : ℕ → Fn n := fun j => atLeast (blk par ht (c j) (routeLev i₀ H j)) (need δ d (routeLev i₀ H j)) with hg
  set e : ℕ → ℝ := fun j => (2 : ℝ) ^ (A * (routeLev i₀ H j + 1))
    * Real.exp (-(δ ^ 2 / (16 * (d : ℝ) ^ 2) * (d : ℝ) ^ routeLev i₀ H j)) with he
  have hchain : g 0 - (fun _ => ∑ j ∈ range (2 * H), e j)
      ≤ semi q (graphRate (treeGraph root par)) univ (routeT q d i₀ H) (g (2 * H)) := by
    refine chain_le (graphRate_nonneg _) g (fun j => stepT q d (routeLev i₀ H j) (routeLev i₀ H (j + 1))) e
      (2 * H) (fun j _ => stepT_nonneg _ _ _ _) (fun j _ => by positivity) fun j hj => ?_
    have h1 := hreq (min j (2 * H - j)) (min j (2 * H - j)) (by omega) (by omega)
    have h2 := hreq (min j (2 * H - j)) (min (j + 1) (2 * H - (j + 1))) (by omega) (by omega)
    exact block_advance T hq hd hδ0 hδ1 hsurv hA (hlink j hj) (routeLev_adj i₀ H j).1 (routeLev_adj i₀ H j).2
      (h1.trans (hcht j (by omega))) (h2.trans (hcht (j + 1) (by omega)))
  have he8 : ∑ j ∈ range (2 * H), e j ≤ 1 / 8 := by
    have h1 : ∀ j ∈ range (2 * H), e j ≤ 1 / 16 * (1 / (((min j (2 * H - j) : ℕ) : ℝ) + 2) ^ 2) :=
      fun j _ => fail_lev_le hd hc₁0 hsmall h16 (min j (2 * H - j))
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    have h2 := sum_min_le (2 * H)
    linarith only [h2]
  have h0 : routeLev i₀ H 0 = i₀ := by
    unfold routeLev
    rw [Nat.zero_min, lev_zero]
  have hN : routeLev i₀ H (2 * H) = i₀ := by
    unfold routeLev
    rw [Nat.sub_self, Nat.min_zero, lev_zero]
  have hg0 : g 0 = atLeast (blk par ht (c 0) i₀) (need δ d i₀) := by
    simp only [hg, h0]
  have hgN : g (2 * H) = atLeast (blk par ht (c (2 * H)) i₀) (need δ d i₀) := by
    simp only [hg, hN]
  intro V
  have h := hchain V
  rw [hg0, hgN, Pi.sub_apply] at h
  rw [Pi.sub_apply]
  linarith only [h, he8]

/-! ### The last target -/

/-- A walk of length `L` carries the value of a monotone function, with probability at least `hopP ^ L`. -/
theorem walk_value (T : IsDaryTree d H root par ht) {L : ℕ} {p : ℕ → Fin n}
    (hp : LazyWalk (treeGraph root par) L p) {F : Fn n} (hF0 : 0 ≤ F) (hF : Monotone F) :
    hopP q d ^ L * F {p L} ≤ semi q (graphRate (treeGraph root par)) univ L F {p 0} := by
  have h1 : F {p L} • ind (p L) ≤ F := by
    intro U
    rw [Pi.smul_apply, smul_eq_mul]
    unfold ind
    split_ifs with h
    · rw [mul_one]
      exact hF (singleton_subset_iff.2 h)
    · rw [mul_zero]
      exact hF0 U
  have h2 := semi_le_semi (q := q) (A := univ) (graphRate_nonneg (treeGraph root par)) (Nat.cast_nonneg L) h1
    {p 0}
  rw [map_smul, Pi.smul_apply, smul_eq_mul] at h2
  refine le_trans ?_ h2
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (T.walk_hit hp (fun _ _ => mem_univ _)) (hF0 _)

theorem ind_nonneg' (v : Fin n) : (0 : Fn n) ≤ ind v := fun V => by
  unfold ind
  split_ifs <;> norm_num

/-- The duration of the attempts at the last target. -/
def lastT (q d i₀ : ℕ) : ℝ :=
  (⌈(hopP q d ^ (i₀ + 0 + 4))⁻¹⌉₊ : ℝ) * ((i₀ + 0 + 4 : ℕ) : ℝ)

theorem lastT_nonneg (q d i₀ : ℕ) : 0 ≤ lastT q d i₀ := by
  unfold lastT; positivity

/-- **The last target.** From a good block to a site `x`: hit the top `x'` of a linked branch, then walk. -/
theorem last_target (T : IsDaryTree d H root par ht) (hq : 2 ≤ q) (hd : 2 ≤ d) {ρ A i₀ L : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hsurv : Surv q ρ δ root par ht)
    (hA : 40 * (d : ℝ) * (hopP q d)⁻¹ ^ 5 ≤ 2 ^ A)
    (hsmall : ∀ i, i₀ ≤ i → (2 : ℝ) ^ (A * (i + 1)) * Real.exp (-(δ ^ 2 / (16 * (d : ℝ) ^ 2) * d ^ i))
      ≤ Real.exp (-(δ ^ 2 / (16 * (d : ℝ) ^ 2) * d ^ i / 2)))
    (h8 : 8 / δ ≤ δ ^ 2 / (16 * (d : ℝ) ^ 2) * 2 ^ i₀) {c x' x : Fin n} (hl : Link root par c x')
    (hc : ρ * 2 ^ (A * (i₀ + 1)) + i₀ ≤ ht c) (hx' : ρ * 2 ^ (A * (i₀ + 1)) ≤ ht x') {p : ℕ → Fin n}
    (hp : LazyWalk (treeGraph root par) L p) (hp0 : p 0 = x') (hpL : p L = x) :
    (hopP q d ^ L * (δ / 4)) • atLeast (blk par ht c i₀) (need δ d i₀)
      ≤ semi q (graphRate (treeGraph root par)) univ (lastT q d i₀ + L) (ind x) := by
  have hκ0 : 0 < hopP q d := hopP_pos hq
  have hκ1 : hopP q d ≤ 1 := hopP_le_one
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set c₁ := δ ^ 2 / (16 * (d : ℝ) ^ 2) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set R := graphRate (treeGraph root par) with hR
  have hRn : ∀ e, 0 ≤ R e := graphRate_nonneg _
  set ℓ := i₀ + 0 + 4 with hℓ
  set κ := hopP q d ^ ℓ with hκ
  set m := ⌈κ⁻¹⌉₊ with hm
  have hlast : lastT q d i₀ = (m : ℝ) * ℓ := rfl
  have hκℓ0 : 0 < κ := pow_pos hκ0 _
  have hκℓ1 : κ ≤ 1 := pow_le_one₀ hκ0.le hκ1
  have htime := time_le (d := d) (A := A) (i := i₀) (i' := 0) hκ0 hκ1 (by omega) hA (by omega)
  rw [← hℓ, ← hκ, ← hm, pow_zero, Nat.cast_one, mul_one] at htime
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hmℓ0 : (0 : ℝ) ≤ (m : ℝ) * ℓ := hlast ▸ lastT_nonneg q d i₀
  have hmS : (m : ℝ) * ℓ ≤ ((2 ^ (A * (i₀ + 1)) : ℕ) : ℝ) := by
    push_cast
    linarith only [htime, hmℓ0]
  intro V
  rw [Pi.smul_apply, smul_eq_mul, hlast]
  have hF0 : 0 ≤ semi q R univ ((m : ℝ) * ℓ + L) (ind x) :=
    semi_nonneg hRn (add_nonneg hmℓ0 (Nat.cast_nonneg _)) (ind_nonneg' x)
  by_cases hV : need δ d i₀ ≤ (V ∩ blk par ht c i₀).card
  swap
  · rw [atLeast, ite_eq_right hV, mul_zero]
    exact hF0 V
  rw [atLeast, ite_eq_left hV, mul_one]
  set W := V ∩ blk par ht c i₀ with hW
  have hxblk : ({x'} : Finset (Fin n)) ⊆ blk par ht x' 0 :=
    singleton_subset_iff.2 (mem_filter.2 ⟨mem_darySub_self x', rfl⟩)
  have hyp : BlockHyp q R W {x'} (darySub par) δ κ (ℓ : ℝ) ((m : ℝ) * ℓ) :=
    link_hyp T hsurv hl (i := i₀) (i' := 0) (S := 2 ^ (A * (i₀ + 1))) inter_subset_right hxblk hc hx' hmS
  have h1 := target_hit (q := q) hRn hyp hδ0.le hδ1 hκℓ0.le hκℓ1 (Nat.cast_nonneg ℓ) m le_rfl
    (inter_subset_left : W ⊆ V)
  have h5 : (m : ℝ) * (1 - δ) ^ W.card ≤ δ / 4 := by
    have h6 := one_sub_pow_need_le hδ0.le hδ1 hV
    have h7 : Real.exp (-(δ ^ 2 * (d : ℝ) ^ i₀ / 8)) ≤ Real.exp (-(c₁ * (d : ℝ) ^ i₀)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have h9 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
      have h10 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ h9
      have h11 : c₁ ≤ δ ^ 2 / 8 :=
        div_le_div_of_nonneg_left (sq_nonneg δ) (by norm_num) (by linarith only [h10])
      have := mul_le_mul_of_nonneg_right h11 (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ i₀)
      linarith only [this]
    have h11 : (m : ℝ) ≤ 2 ^ (A * (i₀ + 1)) := by
      have := mul_le_mul_of_nonneg_left hℓ1 hm0
      linarith only [this, htime, hmℓ0]
    have h12 := mul_le_mul h11 (h6.trans h7) (pow_nonneg (sub_nonneg.2 hδ1) _) (by positivity)
    refine h12.trans ((hsmall i₀ le_rfl).trans ?_)
    have h13 : 4 / δ ≤ c₁ * (d : ℝ) ^ i₀ / 2 := by
      have h14 : (2 : ℝ) ^ i₀ ≤ (d : ℝ) ^ i₀ := pow_le_pow_left₀ zero_le_two (by exact_mod_cast hd) _
      have h15 := mul_le_mul_of_nonneg_left h14 hc₁0.le
      have e : 8 / δ = 2 * (4 / δ) := by ring
      linarith only [h8, h15, e]
    have h16' : 4 / δ ≤ Real.exp (c₁ * (d : ℝ) ^ i₀ / 2) :=
      h13.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    rw [Real.exp_neg]
    refine (inv_anti₀ (by positivity) h16').trans (le_of_eq ?_)
    rw [inv_div]
  have h2 : δ / 4 ≤ semi q R univ ((m : ℝ) * ℓ) (ind x') V := by
    refine le_trans ?_ h1
    have h3 : 1 / 2 ≤ 1 - (1 - κ) ^ m := by
      have := one_sub_pow_ceil_le hκℓ0 hκℓ1
      rw [← hm] at this
      linarith only [this]
    have h4 := mul_le_mul_of_nonneg_left h3 hδ0.le
    linarith only [h4, h5]
  -- walk from `x'` to `x`
  set G := semi q R univ (L : ℝ) (ind x) with hG
  have hGm : Monotone G := semi_monotone hRn (Nat.cast_nonneg _) (ind_monotone x)
  have hG0 : 0 ≤ G := semi_nonneg hRn (Nat.cast_nonneg _) (ind_nonneg' x)
  have h3 : hopP q d ^ L ≤ G {x'} := by
    have h := T.walk_hit (q := q) (A := univ) hp (fun _ _ => mem_univ _)
    rwa [hp0, hpL] at h
  have h4 : hopP q d ^ L • ind x' ≤ G := by
    intro U
    rw [Pi.smul_apply, smul_eq_mul]
    unfold ind
    split_ifs with h
    · rw [mul_one]
      exact h3.trans (hGm (singleton_subset_iff.2 h))
    · rw [mul_zero]
      exact hG0 U
  have h6 := semi_le_semi (q := q) (A := univ) hRn hmℓ0 h4 V
  rw [map_smul, Pi.smul_apply, smul_eq_mul, hG, ← semi_add_apply] at h6
  exact (mul_le_mul_of_nonneg_left h2 (pow_nonneg hκ0.le _)).trans h6

/-! ### Putting the route together -/

/-- Ignition, the chain and the last target, composed by the semigroup property. -/
theorem compose {r : Edge n → ℝ} (hr : ∀ e, 0 ≤ r e) {t₁ t₂ t₃ a κ : ℝ} (h1 : 0 ≤ t₁) (h2 : 0 ≤ t₂)
    (h3 : 0 ≤ t₃) (ha : 0 ≤ a) {x y' : Fin n} {S g g' : Fn n} (hS : S ≤ g) (hS0 : ∀ V, ¬ S V = 1 → S V = 0)
    (hchain : g - (fun _ => (1 : ℝ) / 8) ≤ semi q r univ t₂ g') (hlast : a • g' ≤ semi q r univ t₃ (ind x))
    (hign : κ ≤ semi q r univ t₁ S {y'}) :
    a * (7 / 8) * κ ≤ semi q r univ (t₁ + (t₂ + t₃)) (ind x) {y'} := by
  have hx : (0 : Fn n) ≤ ind x := ind_nonneg' x
  have hmid : (a * (7 / 8)) • S ≤ semi q r univ t₂ (semi q r univ t₃ (ind x)) := by
    intro V
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hV : S V = 1
    swap
    · rw [hS0 V hV, mul_zero]
      exact semi_nonneg hr h2 (semi_nonneg hr h3 hx) V
    rw [hV, mul_one]
    have h4 := semi_le_semi (q := q) (A := univ) hr h2 hlast V
    rw [map_smul, Pi.smul_apply, smul_eq_mul] at h4
    refine le_trans (mul_le_mul_of_nonneg_left ?_ ha) h4
    have h5 := hchain V
    have h6 := hS V
    rw [Pi.sub_apply] at h5
    linarith only [h5, h6, hV]
  have h7 := semi_le_semi (q := q) (A := univ) hr h1 hmid {y'}
  rw [map_smul, Pi.smul_apply, smul_eq_mul] at h7
  rw [semi_add_apply, semi_add_apply]
  exact (mul_le_mul_of_nonneg_left hign (by positivity)).trans h7

/-- The bound at large height, for one pair of sites. -/
theorem far_hit (T : IsDaryTree d H root par ht) (hq : 2 ≤ q) (hd : 2 ≤ d) {ρ A i₀ h₀ : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hsurv : Surv q ρ δ root par ht)
    (hA : 40 * (d : ℝ) * (hopP q d)⁻¹ ^ 5 ≤ 2 ^ A)
    (hsmall : ∀ i, i₀ ≤ i → (2 : ℝ) ^ (A * (i + 1)) * Real.exp (-(δ ^ 2 / (16 * (d : ℝ) ^ 2) * d ^ i))
      ≤ Real.exp (-(δ ^ 2 / (16 * (d : ℝ) ^ 2) * d ^ i / 2)))
    (h16 : 16 ≤ δ ^ 2 / (16 * (d : ℝ) ^ 2) * 2 ^ i₀) (h8 : 8 / δ ≤ δ ^ 2 / (16 * (d : ℝ) ^ 2) * 2 ^ i₀)
    (hreq : ∀ k k' : ℕ, k ≤ k' + 1 → k ≤ H →
      ρ * 2 ^ (A * (lev i₀ k + 1)) + lev i₀ k + 1 ≤ min (h₀ + k') (H - 2))
    (hH : h₀ + 2 ≤ H) (x y : Fin n) :
    hopP q d ^ (h₀ + 2) * ((hopP q d ^ (h₀ + 2) * (δ / 4)) * (7 / 8)
        * (coefP q / 2 * Real.exp (-(((i₀ + 1) * d ^ i₀ : ℕ) * (d + 1)))) ^ ((i₀ + 1) * d ^ i₀))
      ≤ semi q (graphRate (treeGraph root par)) univ
          (((h₀ + 2 : ℕ) : ℝ) + ((((i₀ + 1) * d ^ i₀ : ℕ) : ℝ) + (routeT q d i₀ H + (lastT q d i₀ + (h₀ + 2 : ℕ)))))
          (ind x) {y} := by
  have hκ0 : 0 < hopP q d := hopP_pos hq
  have hRn : ∀ e, 0 ≤ graphRate (treeGraph root par) e := graphRate_nonneg _
  have hreq0 : ρ * 2 ^ (A * (i₀ + 1)) + i₀ + 1 ≤ min h₀ (H - 2) := by
    have h1 := hreq 0 0 (by omega) (by omega)
    rwa [lev_zero, Nat.add_zero] at h1
  have hreq1 := hreq0.trans (min_le_left _ _)
  obtain ⟨y', hy1, hy2, py, hpy0, hpyL, hpy⟩ := T.exists_near (by omega : 1 ≤ d) hH y
  obtain ⟨x', hx1, hx2, px, hpx0, hpxL, hpx⟩ := T.exists_near (by omega : 1 ≤ d) hH x
  obtain ⟨c, hc0, hlink, hlast, hcht⟩ := T.exists_route hd (h₀ := h₀) (N := 2 * H) le_rfl hy1 hy2 hx1 hx2
  have hchain := route_chain T hq hd hδ0 hδ1 hsurv hA hsmall h16 hreq hlink hcht
  rw [hc0] at hchain
  have hcN : ρ * 2 ^ (A * (i₀ + 1)) + i₀ ≤ ht (c (2 * H)) := by
    have h1 := hcht (2 * H) le_rfl
    rw [Nat.sub_self, Nat.min_zero, Nat.add_zero] at h1
    omega
  have htarget := last_target (L := h₀ + 2) (x := x) T hq hd hδ0 hδ1 hsurv hA hsmall h8 hlast hcN (by omega)
    hpx.reverse (by simpa using hpxL) (by simpa using hpx0)
  have hign := ignite (q := q) T (by omega : 1 ≤ d) (i₀ := i₀) (y := y') (by omega)
  have hS : allOn (blk par ht y' i₀) ≤ atLeast (blk par ht y' i₀) (need δ d i₀) := by
    intro V
    unfold allOn
    split_ifs with h
    · unfold atLeast
      rw [inter_eq_right.2 h, T.card_blk (by omega), ite_eq_left (need_le_pow hδ1 d i₀)]
    · exact atLeast_nonneg _ _ V
  have hS0 : ∀ V, ¬ allOn (blk par ht y' i₀) V = 1 → allOn (blk par ht y' i₀) V = 0 := by
    intro V
    unfold allOn
    split_ifs with h
    · exact fun h' => absurd rfl h'
    · exact fun _ => rfl
  have ha : 0 ≤ hopP q d ^ (h₀ + 2) * (δ / 4) := mul_nonneg (pow_nonneg hκ0.le _) (by positivity)
  have h3 : 0 ≤ lastT q d i₀ + ((h₀ + 2 : ℕ) : ℝ) := add_nonneg (lastT_nonneg _ _ _) (Nat.cast_nonneg _)
  have hcomp := compose (q := q) hRn (Nat.cast_nonneg _) (routeT_nonneg q d i₀ H) h3 ha hS hS0 hchain htarget hign
  set F := semi q (graphRate (treeGraph root par)) univ
    (routeT q d i₀ H + (lastT q d i₀ + ((h₀ + 2 : ℕ) : ℝ))) (ind x) with hF
  set t₁ : ℝ := (((i₀ + 1) * d ^ i₀ : ℕ) : ℝ) with ht₁
  have ht₁0 : 0 ≤ t₁ := Nat.cast_nonneg _
  have ht₂0 : 0 ≤ routeT q d i₀ H + (lastT q d i₀ + ((h₀ + 2 : ℕ) : ℝ)) :=
    add_nonneg (routeT_nonneg _ _ _ _) h3
  rw [semi_add_apply] at hcomp
  rw [semi_add_apply, semi_add_apply]
  rw [← hF] at hcomp ⊢
  have hF0 : 0 ≤ F := semi_nonneg hRn ht₂0 (ind_nonneg' x)
  have hFm : Monotone F := semi_monotone hRn ht₂0 (ind_monotone x)
  have h4 := walk_value (q := q) T hpy (semi_nonneg (q := q) (A := univ) hRn ht₁0 hF0)
    (semi_monotone (q := q) (A := univ) hRn ht₁0 hFm)
  rw [hpy0, hpyL] at h4
  exact (mul_le_mul_of_nonneg_left hcomp (pow_nonneg hκ0.le _)).trans h4

end TreeHit

open TreeHit

theorem tree_hitting {q d : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d) (hcert : HasCert q d) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ a : ℕ,
      ∀ (n H : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ), IsDaryTree d H root par ht → 1 ≤ H →
        ∃ τ : ℝ, 0 < τ ∧ τ ≤ C * H * Real.log (H + 2) ^ a ∧
          ∀ x y : Fin n, c ≤ semi q (graphRate (treeGraph root par)) univ τ (ind x) {y} := by
  obtain ⟨δ, hδ0, hδ1, ρ, hρ, hsurv⟩ := local_survival hq hd hcert
  have hκ0 : 0 < hopP q d := hopP_pos hq
  have hκ1 : hopP q d ≤ 1 := hopP_le_one
  obtain ⟨A, hA⟩ := pow_unbounded_of_one_lt (40 * (d : ℝ) * (hopP q d)⁻¹ ^ 5) (one_lt_two : (1 : ℝ) < 2)
  replace hA := hA.le
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hA1 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with h | h
    swap
    · exact h
    have h1 : (1 : ℝ) ≤ (hopP q d)⁻¹ ^ 5 := one_le_pow₀ ((one_le_inv₀ hκ0).2 hκ1)
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 40 * (d : ℝ))
    rw [h, pow_zero] at hA
    linarith only [hA, h2, h3]
  have hc₁0 : 0 < δ ^ 2 / (16 * (d : ℝ) ^ 2) := by positivity
  obtain ⟨i₀, hsmall, h16, h8⟩ := exists_base hd A hc₁0 hδ0
  obtain ⟨B, hB⟩ : ∃ B, B = (ρ + 1) * 2 ^ (A * (i₀ + 1)) := ⟨_, rfl⟩
  obtain ⟨h₀, hpoly⟩ := exists_polylog_le (2 * B) A
  obtain ⟨Hs, hHs⟩ : ∃ Hs, Hs = h₀ + 4 := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = (i₀ + 1) * d ^ i₀ := ⟨_, rfl⟩
  have hκi0 : 0 < coefP q / 2 * Real.exp (-((Φ : ℝ) * (d + 1))) := by
    have : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hp : 0 < coefP q := by
      unfold coefP
      positivity
    positivity
  obtain ⟨cL, hcL⟩ : ∃ cL, cL = hopP q d ^ (h₀ + 2) * ((hopP q d ^ (h₀ + 2) * (δ / 4)) * (7 / 8)
      * (coefP q / 2 * Real.exp (-((Φ : ℝ) * (d + 1)))) ^ Φ) := ⟨_, rfl⟩
  have hcL0 : 0 < cL := by
    have h1 := pow_pos hκi0 Φ
    have h2 := pow_pos hκ0 (h₀ + 2)
    rw [hcL]
    positivity
  have hcS0 : 0 < hopP q d ^ (2 * Hs) := pow_pos hκ0 _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((h₀ + 2 : ℕ) : ℝ) + (Φ : ℝ) + lastT q d i₀ + ((h₀ + 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    have := lastT_nonneg q d i₀
    rw [hK]
    positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2 * (B : ℝ) * 4 ^ A := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 * (Hs : ℝ) + K + D := ⟨_, rfl⟩
  have hHs0 : (0 : ℝ) < Hs := by exact_mod_cast (by omega : 0 < Hs)
  have hC0 : 0 < C := by linarith only [hHs0, hK0, hD0, hC]
  refine ⟨min cL (hopP q d ^ (2 * Hs)), lt_min hcL0 hcS0, C, hC0, A, ?_⟩
  intro n H root par ht T hH
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hlog : 1 ≤ Real.log (H + 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_three
    linarith only [this, hH1]
  have hHlog : 1 ≤ (H : ℝ) * Real.log (H + 2) ^ A := one_le_mul_of_one_le_of_one_le hH1 (one_le_pow₀ hlog)
  by_cases hbig : H < Hs
  · -- bounded height: one walk
    refine ⟨((2 * Hs : ℕ) : ℝ), by exact_mod_cast (by omega : 0 < 2 * Hs), ?_, fun x y => ?_⟩
    · have h1 : ((2 * Hs : ℕ) : ℝ) ≤ C := by
        push_cast
        linarith only [hK0, hD0, hC]
      have h2 := mul_le_mul_of_nonneg_left hHlog hC0.le
      rw [mul_assoc]
      linarith only [h1, h2]
    obtain ⟨p, hp0, hpL, hp⟩ := T.exists_walk y x (L := 2 * Hs) (by omega)
    have h := T.walk_hit (q := q) (A := univ) hp (fun _ _ => mem_univ _)
    rw [hp0, hpL] at h
    exact (min_le_right _ _).trans h
  · -- large height: the chain of blocks
    rw [not_lt] at hbig
    have hreq : ∀ k k' : ℕ, k ≤ k' + 1 → k ≤ H →
        ρ * 2 ^ (A * (lev i₀ k + 1)) + lev i₀ k + 1 ≤ min (h₀ + k') (H - 2) := by
      intro k k' hk hkH
      have h1 := req_le ρ hA1 i₀ k
      rw [← hB] at h1
      have h2 : 2 ^ Nat.log 2 (k + 2) ≤ k + 2 := Nat.pow_log_le_self 2 (by omega)
      have h3 := hpoly (Nat.log 2 (k + 2)) k' (by omega)
      have h4 := hpoly (Nat.log 2 (k + 2)) H (by omega)
      rw [mul_assoc] at h3 h4
      refine le_min (by omega) ?_
      omega
    have hh₀H : h₀ + 2 ≤ H := by omega
    have hroute : routeT q d i₀ H ≤ D * H * Real.log (H + 2) ^ A := by
      rw [hD, hB]
      exact routeT_le hq (by omega) hρ hA1 hA
    refine ⟨((h₀ + 2 : ℕ) : ℝ) + ((Φ : ℝ) + (routeT q d i₀ H + (lastT q d i₀ + (h₀ + 2 : ℕ)))), ?_, ?_,
      fun x y => (min_le_left _ _).trans ?_⟩
    · have h1 : (0 : ℝ) < ((h₀ + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h₀ + 2)
      have h2 := routeT_nonneg q d i₀ H
      have h3 := lastT_nonneg q d i₀
      positivity
    · have h1 := mul_le_mul_of_nonneg_left hHlog (by linarith only [hK0, hHs0] : 0 ≤ 2 * (Hs : ℝ) + K)
      have e : C * H * Real.log (H + 2) ^ A
          = (2 * (Hs : ℝ) + K) * ((H : ℝ) * Real.log (H + 2) ^ A) + D * H * Real.log (H + 2) ^ A := by
        rw [hC]
        ring
      rw [e]
      linarith only [h1, hroute, hHs0, hK]
    · rw [hcL, hΦ]
      exact far_hit T hq hd hδ0 hδ1 (hsurv n H root par ht T) hA hsmall h16 h8 hreq hh₀H x y

end StrongDesign

end
