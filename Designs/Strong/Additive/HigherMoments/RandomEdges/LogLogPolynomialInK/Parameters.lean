import Designs.Constants.PairDefect
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.ConstantBounds
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.Data
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.ParameterDefs

/-!
# The parameters are valid, and their sizes

`ℓ = 1 + log q`, `L = log (2k)`. All bounds hold for all `q, k ≥ 2`; the worst case is `q = 2`.

## Main results

* `llDelta_bounds`, `llLam_le`, `llRoom`, `llDC_valid`: the conditions of the recursion.
* `llM_le`, `one_div_stepRate_le`, `burnC_le`: the constants that multiply the number of gates. Only these need the
  right power of `k`.
* `llCS_le`, `llCH_le`, `llCD_le`, `one_div_gapG_le`, `three_div_le_one_sub`, `three_div_le_log`: bounds for the
  constants that enter through logarithms.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open StrongDesign SweepColour

variable {q k : ℕ}

/-! ## Elementary facts about `q`, `k` and `log (2k)` -/

private theorem llp_two {m : ℕ} (hm : 2 ≤ m) : (2 : ℝ) ≤ m := by exact_mod_cast hm

private theorem llp_inv {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) * (m : ℝ)⁻¹ = 1 ∧ 0 < (m : ℝ)⁻¹ ∧ (m : ℝ)⁻¹ ≤ 1 / 2 := by
  have h := llp_two hm
  have h0 : (0 : ℝ) < m := by linarith only [h]
  refine ⟨mul_inv_cancel₀ h0.ne', inv_pos.2 h0, ?_⟩
  rw [one_div]
  exact inv_anti₀ (by norm_num) h

private theorem llp_log_ge (hk : 2 ≤ k) : (13 : ℝ) / 10 ≤ Real.log (2 * k) := by
  have h := llp_two hk
  exact ma_log_four.1.trans (Real.log_le_log (by norm_num) (by linarith only [h]))

/-! ## The rates `b₀ < b₁ < β < q` -/

/-- A quarter of `q - b₀`. -/
private def llStep (q k : ℕ) : ℝ := ((q : ℝ) - (q : ℝ)⁻¹) * (k : ℝ)⁻¹ / 4

private theorem llp_b0 (hq : 2 ≤ q) : llB0 q k = q - 4 * llStep q k := by
  have h := (llp_inv hq).1
  unfold llB0 colourAlpha llStep
  linear_combination ((q : ℝ)⁻¹ * (k : ℝ)⁻¹) * h

private theorem llp_beta (hq : 2 ≤ q) : llBeta q k = q - 2 * llStep q k := by
  unfold llBeta
  rw [llp_b0 hq]
  ring

private theorem llp_b1 (hq : 2 ≤ q) : llB1 q k = q - 3 * llStep q k := by
  unfold llB1
  rw [llp_b0 hq, llp_beta hq]
  ring

private theorem llp_step (hq : 2 ≤ q) (hk : 2 ≤ k) :
    0 < llStep q k ∧ 3 / (16 * (k : ℝ)) * q ≤ llStep q k ∧
      llStep q k ≤ ((q : ℝ) - (q : ℝ)⁻¹) / 8 := by
  have h2 := llp_two hq
  have hw := (llp_inv hq).2.2
  obtain ⟨-, hm0, hm⟩ := llp_inv hk
  have hd : 0 < (q : ℝ) - (q : ℝ)⁻¹ := by linarith only [h2, hw]
  have e : 3 / (16 * (k : ℝ)) = 3 / 16 * (k : ℝ)⁻¹ := by ring
  have h3 : 3 / 16 * (q : ℝ) ≤ ((q : ℝ) - (q : ℝ)⁻¹) / 4 := by linarith only [h2, hw]
  rw [e]
  unfold llStep
  refine ⟨div_pos (mul_pos hd hm0) (by norm_num), ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right h3 hm0.le
    linarith only [h]
  · have h := mul_le_mul_of_nonneg_left hm hd.le
    linarith only [h]

private theorem llp_rates (hq : 2 ≤ q) (hk : 2 ≤ k) :
    1 ≤ llB0 q k ∧ llB0 q k < llB1 q k ∧ llB1 q k < llBeta q k ∧ 3 / 2 ≤ llBeta q k ∧
      llBeta q k ≤ q := by
  have h2 := llp_two hq
  have hw := (llp_inv hq).2.1
  obtain ⟨h0, -, h1⟩ := llp_step hq hk
  rw [llp_b1 hq, llp_beta hq, llp_b0 hq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith only [h2, hw, h1]
  · linarith only [h0]
  · linarith only [h0]
  · linarith only [h2, hw, h1]
  · linarith only [h0]

/-! ## The defect `2 - 2q/(q² + 1) (β + 1/β)` -/

/-- With `w = 1/Q`, `m = 1/K`, `p = 1/b`, `l = 2Q/(Q² + 1)` and `Q - b = (Q - w) m/2`, the defect is
`(1 - l w)(1 - p w) m`. -/
private theorem llp_identity {Q w m b p l : ℝ} (hw : Q * w = 1) (hp : b * p = 1)
    (hl : l * (Q ^ 2 + 1) = 2 * Q) (hb : b = Q - (Q - w) * m / 2) :
    2 - l * (b + p) = (1 - l * w) * (1 - p * w) * m := by
  have h1 : l * (Q + w) = 2 := by linear_combination w * hl + (2 - l * Q) * hw
  have h2 : p - w = (Q - b) * p * w := by linear_combination w * hp - p * hw
  have h3 : l * (Q - b) = (1 - l * w) * m := by linear_combination m / 2 * h1 - l * hb
  linear_combination (1 - p * w) * h3 - l * h2 - h1

private theorem llp_room_real {Q w m b p l : ℝ} (hQ : 2 ≤ Q) (hw : Q * w = 1) (hw0 : 0 < w)
    (hw1 : w ≤ 1 / 2) (hm : 0 < m) (hp : b * p = 1) (hp0 : 0 < p) (hp1 : p ≤ 2 / 3) (hl0 : 0 < l)
    (hl : l * (Q ^ 2 + 1) = 2 * Q) (hb : b = Q - (Q - w) * m / 2) :
    9 / 25 * m ≤ 2 - l * (b + p) ∧ 2 - l * (b + p) ≤ m := by
  rw [llp_identity hw hp hl hb]
  have h1 : l * (Q + w) = 2 := by linear_combination w * hl + (2 - l * Q) * hw
  have h2 : l * w ≤ 2 / 5 := by
    have h := mul_le_mul_of_nonneg_left (show 5 * w ≤ Q + w by linarith only [hQ, hw1]) hl0.le
    linarith only [h, h1]
  have h3 : p * w ≤ 1 / 3 := by
    have h := mul_le_mul hp1 hw1 hw0.le (by norm_num)
    linarith only [h]
  have h4 : 0 < l * w := mul_pos hl0 hw0
  have h5 : 0 < p * w := mul_pos hp0 hw0
  constructor
  · have a1 : 3 / 5 ≤ 1 - l * w := by linarith only [h2]
    have a2 : 3 / 5 ≤ 1 - p * w := by linarith only [h3]
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul a1 a2 (by norm_num) (by linarith only [h2])) hm.le
    linarith only [h]
  · have a1 : 1 - l * w ≤ 1 := by linarith only [h4]
    have a2 : 1 - p * w ≤ 1 := by linarith only [h5]
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul a1 a2 (by linarith only [h3]) zero_le_one) hm.le
    linarith only [h]

/-- `9/(25k) ≤ 2 - llLs ≤ 1/k`. -/
private theorem llp_two_sub (hq : 2 ≤ q) (hk : 2 ≤ k) :
    9 / 25 * (k : ℝ)⁻¹ ≤ 2 - llLs q k ∧ 2 - llLs q k ≤ (k : ℝ)⁻¹ := by
  have h2 := llp_two hq
  obtain ⟨hw, hw0, hw1⟩ := llp_inv hq
  have hm0 := (llp_inv hk).2.1
  have hb := (llp_rates hq hk).2.2.2.1
  have hb0 : 0 < llBeta q k := by linarith only [hb]
  have hp : llBeta q k * (1 / llBeta q k) = 1 := mul_one_div_cancel hb0.ne'
  have hp1 : 1 / llBeta q k ≤ 2 / 3 := by
    rw [div_le_iff₀ hb0]
    linarith only [hb]
  have hs : 0 < (q : ℝ) ^ 2 + 1 := by positivity
  have hl0 : 0 < 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) := div_pos (by linarith only [h2]) hs
  have hl : 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) * ((q : ℝ) ^ 2 + 1) = 2 * q :=
    div_mul_cancel₀ _ hs.ne'
  have hbe : llBeta q k = q - ((q : ℝ) - (q : ℝ)⁻¹) * (k : ℝ)⁻¹ / 2 := by
    rw [llp_beta hq]
    unfold llStep
    ring
  unfold llLs
  exact llp_room_real h2 hw hw0 hw1 hm0 hp (one_div_pos.2 hb0) hp1 hl0 hl hbe

private theorem llp_ls (hq : 2 ≤ q) (hk : 2 ≤ k) : 3 / 2 ≤ llLs q k ∧ llLs q k ≤ 2 := by
  obtain ⟨h1, h2⟩ := llp_two_sub hq hk
  obtain ⟨-, hm0, hm⟩ := llp_inv hk
  constructor
  · linarith only [h2, hm]
  · linarith only [h1, hm0]

/-- `δ` is of order `1/k` and less than `1/4`. -/
theorem llDelta_bounds (hq : 2 ≤ q) (hk : 2 ≤ k) : 9 / (100 * (k : ℝ)) ≤ llDelta q k ∧ llDelta q k < 1 / 4 := by
  have h1 := (llp_two_sub hq hk).1
  obtain ⟨h3, h4⟩ := llp_ls hq hk
  have hm0 := (llp_inv hk).2.1
  have hls : 0 < 2 * llLs q k := by linarith only [h3]
  have e : 9 / (100 * (k : ℝ)) = 9 / 100 * (k : ℝ)⁻¹ := by ring
  unfold llDelta
  constructor
  · rw [e, le_div_iff₀ hls]
    have h := mul_le_mul_of_nonneg_left h4 (mul_pos (by norm_num : (0 : ℝ) < 9 / 100) hm0).le
    linarith only [h, h1]
  · rw [div_lt_iff₀ hls]
    linarith only [h3]

/-- `0 < δ < 1/4` and `k δ ≥ 9/100`. -/
private theorem llp_delta (hq : 2 ≤ q) (hk : 2 ≤ k) :
    0 < llDelta q k ∧ llDelta q k < 1 / 4 ∧ 9 / 100 ≤ (k : ℝ) * llDelta q k := by
  obtain ⟨h1, h2⟩ := llDelta_bounds hq hk
  have hK := llp_two hk
  have h100 : 0 < 100 * (k : ℝ) := by linarith only [hK]
  refine ⟨lt_of_lt_of_le (div_pos (by norm_num) h100) h1, h2, ?_⟩
  rw [div_le_iff₀ h100] at h1
  linarith only [h1]

/-! ## The factor `λ` and the room for the weights -/

/-- `λ (β + 1/β) = 1 + llLs/2`. -/
private theorem llp_lam_mul (hq : 2 ≤ q) (hk : 2 ≤ k) :
    stepLam q (llDelta q k) * (llBeta q k + 1 / llBeta q k) = 1 + llLs q k / 2 := by
  have h1 := (llp_ls hq hk).1
  have hls : 0 < 2 * llLs q k := by linarith only [h1]
  have h3 : llDelta q k * (2 * llLs q k) = 2 - llLs q k := by
    unfold llDelta
    exact div_mul_cancel₀ _ hls.ne'
  have h4 : stepLam q (llDelta q k) * (llBeta q k + 1 / llBeta q k) =
      (1 + llDelta q k) * llLs q k := by
    unfold stepLam llLs
    ring
  rw [h4]
  linear_combination h3 / 2

private theorem llp_lam_pos (hq : 2 ≤ q) (hk : 2 ≤ k) : 0 < stepLam q (llDelta q k) := by
  have h0 := (llp_delta hq hk).1
  have h2 := llp_two hq
  unfold stepLam
  exact mul_pos (by linarith only [h0]) (div_pos (by linarith only [h2]) (by positivity))

theorem llLam_le (hq : 2 ≤ q) (hk : 2 ≤ k) : stepLam q (llDelta q k) ≤ 9 / 10 := by
  have h2 := llp_two hq
  have hb := (llp_rates hq hk).2.2.2.1
  have hb0 : 0 < llBeta q k := by linarith only [hb]
  have hp : llBeta q k * (1 / llBeta q k) = 1 := mul_one_div_cancel hb0.ne'
  have hs : 2 ≤ llBeta q k + 1 / llBeta q k := by
    have e : llBeta q k + 1 / llBeta q k - 2 = 1 / llBeta q k * (llBeta q k - 1) ^ 2 := by
      linear_combination (2 - llBeta q k) * hp
    have h := mul_nonneg (one_div_pos.2 hb0).le (sq_nonneg (llBeta q k - 1))
    linarith only [e, h]
  have hs0 : 0 < llBeta q k + 1 / llBeta q k := by linarith only [hs]
  have hl : 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) ≤ 4 / 5 := by
    rw [div_le_iff₀ (by positivity)]
    have h := mul_nonneg (show 0 ≤ (q : ℝ) - 2 by linarith only [h2])
      (show 0 ≤ 2 * (q : ℝ) - 1 by linarith only [h2])
    nlinarith only [h]
  have hls : llLs q k ≤ 4 / 5 * (llBeta q k + 1 / llBeta q k) := by
    unfold llLs
    exact mul_le_mul_of_nonneg_right hl hs0.le
  refine le_of_mul_le_mul_right ?_ hs0
  rw [llp_lam_mul hq hk]
  linarith only [hls, hs]

/-- The rates `b₁ < β` leave room for the weights. -/
theorem llRoom (hq : 2 ≤ q) (hk : 2 ≤ k) (D₀ : ℝ) : Room (llDC q k D₀) (llBeta q k) (llB1 q k) := by
  obtain ⟨-, h1, h2, -, -⟩ := llp_rates hq hk
  have h3 := (llp_two_sub hq hk).1
  have hm0 := (llp_inv hk).2.1
  have h4 : stepLam q (llDelta q k) * (llBeta q k + 1 / llBeta q k) < 2 := by
    rw [llp_lam_mul hq hk]
    linarith only [h3, hm0]
  exact ⟨h1, h2, h4⟩

/-- `1 - b₀/b₁` and `1 - b₁/β` are of order `1/k`. -/
theorem three_div_le_one_sub (hq : 2 ≤ q) (hk : 2 ≤ k) :
    3 / (16 * (k : ℝ)) ≤ 1 - llB0 q k / llB1 q k ∧ 3 / (16 * (k : ℝ)) ≤ 1 - llB1 q k / llBeta q k := by
  have h1 := (llp_step hq hk).2.1
  obtain ⟨r0, r1, r2, -, r4⟩ := llp_rates hq hk
  have key : ∀ x y : ℝ, 0 < y → y ≤ q → y - x = llStep q k →
      3 / (16 * (k : ℝ)) ≤ 1 - x / y := by
    intro x y hy hyq e
    have e1 : 1 - x / y = llStep q k / y := by rw [← e, sub_div, div_self hy.ne']
    rw [e1, le_div_iff₀ hy]
    exact (mul_le_mul_of_nonneg_left hyq (by positivity)).trans h1
  constructor
  · refine key _ _ (by linarith only [r0, r1]) (by linarith only [r2, r4]) ?_
    rw [llp_b1 hq, llp_b0 hq]
    ring
  · refine key _ _ (by linarith only [r0, r1, r2]) r4 ?_
    rw [llp_b1 hq, llp_beta hq]
    ring

/-- `log (b₁/b₀)` and `log (β/b₁)` are of order `1/k`. -/
theorem three_div_le_log (hq : 2 ≤ q) (hk : 2 ≤ k) :
    3 / (16 * (k : ℝ)) ≤ Real.log (llB1 q k / llB0 q k) ∧ 3 / (16 * (k : ℝ)) ≤ Real.log (llBeta q k / llB1 q k) := by
  obtain ⟨r0, r1, r2, -, -⟩ := llp_rates hq hk
  obtain ⟨h1, h2⟩ := three_div_le_one_sub hq hk
  have key : ∀ x y : ℝ, 0 < x → 0 < y → 1 - x / y ≤ Real.log (y / x) := by
    intro x y hx hy
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
    rwa [inv_div] at h
  exact ⟨h1.trans (key _ _ (by linarith only [r0]) (by linarith only [r0, r1])),
    h2.trans (key _ _ (by linarith only [r0, r1]) (by linarith only [r0, r1, r2]))⟩

private theorem llp_gapG (hq : 2 ≤ q) (hk : 2 ≤ k) (D₀ : ℝ) :
    gapG (llDC q k D₀) (llBeta q k) = (2 - llLs q k) / 8 := by
  have h := llp_lam_mul hq hk
  change (1 - stepLam q (llDelta q k) / 2 * (llBeta q k + 1 / llBeta q k)) / 2 =
    (2 - llLs q k) / 8
  linear_combination (-1 / 4) * h

/-- `g > 0` and `k g ≥ 9/200`. -/
private theorem llp_gapG_ge (hq : 2 ≤ q) (hk : 2 ≤ k) (D₀ : ℝ) :
    0 < gapG (llDC q k D₀) (llBeta q k) ∧
      9 / 200 ≤ (k : ℝ) * gapG (llDC q k D₀) (llBeta q k) := by
  have h1 := (llp_two_sub hq hk).1
  obtain ⟨hKm, hm0, -⟩ := llp_inv hk
  have h := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) k)
  rw [llp_gapG hq hk]
  constructor
  · linarith only [h1, hm0]
  · have e : (k : ℝ) * (9 / 25 * (k : ℝ)⁻¹) = 9 / 25 := by linear_combination 9 / 25 * hKm
    rw [e] at h
    linarith only [h]

theorem one_div_gapG_le (hq : 2 ≤ q) (hk : 2 ≤ k) (D₀ : ℝ) :
    1 / gapG (llDC q k D₀) (llBeta q k) ≤ 200 * k / 9 := by
  obtain ⟨h0, h1⟩ := llp_gapG_ge hq hk D₀
  rw [div_le_iff₀ h0]
  linarith only [h1]

/-! ## The parameters of the inequality for one gate -/

private theorem llp_R (hq : 2 ≤ q) (hk : 2 ≤ k) :
    192 ≤ 1 + llR q k ∧ 1 + llR q k ≤ 1600 / 3 * k := by
  obtain ⟨h0, h1, h9⟩ := llp_delta hq hk
  have e : 1 + llR q k = 48 / llDelta q k := by
    unfold llR
    ring
  rw [e]
  constructor
  · rw [le_div_iff₀ h0]
    linarith only [h1]
  · rw [div_le_iff₀ h0]
    linarith only [h9]

private theorem llp_N (hq : 2 ≤ q) (hk : 2 ≤ k) : 0 ≤ llN q k ∧ llN q k ≤ 47 * k := by
  obtain ⟨h0, -, h9⟩ := llp_delta hq hk
  have h := mul_le_mul_of_nonneg_right (llp_two hk) h0.le
  unfold llN
  constructor
  · positivity
  · rw [div_le_iff₀ h0]
    linarith only [h9, h]

private theorem llp_Ent (hq : 2 ≤ q) (hk : 2 ≤ k) :
    0 ≤ llEnt q k ∧ llEnt q k ≤ 178 * ((k : ℝ) ^ 2 * Real.log q) := by
  obtain ⟨h0, -, h9⟩ := llp_delta hq hk
  have hx := rs_log_q_nonneg hq
  have hKx : 0 ≤ (k : ℝ) * Real.log q := mul_nonneg (Nat.cast_nonneg k) hx
  have h := mul_le_mul_of_nonneg_left h9 hKx
  unfold llEnt
  constructor
  · positivity
  · rw [div_le_iff₀ h0]
    linarith only [h, hKx]

private theorem llp_T (hq : 2 ≤ q) (hk : 2 ≤ k) :
    0 < llT q k ∧ (1 + 1 / llT q k) * (2 + llT q k) ≤ 271 * k := by
  obtain ⟨h0, h1, h9⟩ := llp_delta hq hk
  have hK := llp_two hk
  have ht : llT q k = llDelta q k / 12 := rfl
  have ht0 : 0 < llT q k := by linarith only [ht, h0]
  refine ⟨ht0, ?_⟩
  have h2 : 1 / llT q k ≤ 400 / 3 * k := by
    rw [div_le_iff₀ ht0, ht]
    linarith only [h9]
  have h3 : 1 + 1 / llT q k ≤ 1 + 400 / 3 * (k : ℝ) := by linarith only [h2]
  have h4 : 2 + llT q k ≤ 97 / 48 := by linarith only [ht, h1]
  refine (mul_le_mul h3 h4 (by linarith only [ht0]) (by linarith only [hK])).trans ?_
  linarith only [hK]

private theorem llp_entTerm_nonneg (hq : 2 ≤ q) (hk : 2 ≤ k) :
    0 ≤ llEnt q k * llN q k * (1 + 1 / llT q k) * (2 + llT q k) := by
  have h1 := (llp_Ent hq hk).1
  have h2 := (llp_N hq hk).1
  have h3 := (llp_T hq hk).1
  positivity

private theorem one_le_llCS (hq : 2 ≤ q) (hk : 2 ≤ k) : 1 ≤ llCS q k := by
  have hR := (llp_R hq hk).1
  have hx := rs_log_q_nonneg hq
  have h0 : 0 ≤ 8 * (k : ℝ) * Real.log q := by positivity
  have h6 : 6 ≤ 6 + 8 * (k : ℝ) * Real.log q := by linarith only [h0]
  have h1 := mul_le_mul hR h6 (by norm_num) (by linarith only [hR])
  unfold llCS
  exact (by norm_num : (1 : ℝ) ≤ 192 * 6 + 0).trans (add_le_add h1 (llp_entTerm_nonneg hq hk))

theorem llCS_le (hq : 2 ≤ q) (hk : 2 ≤ k) : llCS q k ≤ 3 * 10 ^ 6 * ((k : ℝ) ^ 4 * (1 + Real.log q)) := by
  have hK := llp_two hk
  have hK0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hK1 : (1 : ℝ) ≤ k := by linarith only [hK]
  have hx := rs_log_q_nonneg hq
  have hR := (llp_R hq hk).2
  obtain ⟨hN0, hN⟩ := llp_N hq hk
  have hE := (llp_Ent hq hk).2
  obtain ⟨ht0, hT⟩ := llp_T hq hk
  have h1 : (1 + llR q k) * (6 + 8 * k * Real.log q) ≤
      1600 / 3 * k * (6 + 8 * k * Real.log q) :=
    mul_le_mul_of_nonneg_right hR (by positivity)
  have h2 : llEnt q k * llN q k * (1 + 1 / llT q k) * (2 + llT q k) ≤
      178 * ((k : ℝ) ^ 2 * Real.log q) * (47 * k) * (271 * k) := by
    rw [mul_assoc (llEnt q k * llN q k)]
    exact mul_le_mul (mul_le_mul hE hN hN0 (by positivity)) hT (by positivity) (by positivity)
  have h3 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK1 (by norm_num)
  have h4 : (k : ℝ) ^ 2 * Real.log q ≤ (k : ℝ) ^ 4 * Real.log q :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1 (by norm_num)) hx
  have h5 : 0 ≤ (k : ℝ) ^ 4 * Real.log q := by positivity
  unfold llCS
  refine (add_le_add h1 h2).trans ?_
  linarith only [h3, h4, h5, hK0]

private theorem llCH_nonneg (hq : 2 ≤ q) (hk : 2 ≤ k) : 0 ≤ llCH q k := by
  have hR := (llp_R hq hk).1
  have hR0 : 0 ≤ llR q k := by linarith only [hR]
  have hN0 := (llp_N hq hk).1
  have hE0 := (llp_Ent hq hk).1
  have hx := rs_log_q_nonneg hq
  unfold llCH
  positivity

theorem llCH_le (hq : 2 ≤ q) (hk : 2 ≤ k) : llCH q k ≤ 3 * 10 ^ 4 * ((k : ℝ) ^ 3 * (1 + Real.log q)) := by
  have hK := llp_two hk
  have hK1 : (1 : ℝ) ≤ k := by linarith only [hK]
  have hx := rs_log_q_nonneg hq
  have hR := (llp_R hq hk).2
  have hR' : llR q k ≤ 1600 / 3 * k := by linarith only [hR]
  obtain ⟨hN0, hN⟩ := llp_N hq hk
  have hE := (llp_Ent hq hk).2
  have hKx : 0 ≤ (k : ℝ) * Real.log q := by positivity
  have h1 : 2 * llR q k * k * Real.log q ≤ 3200 / 3 * ((k : ℝ) ^ 2 * Real.log q) := by
    have h := mul_le_mul_of_nonneg_right hR' hKx
    linarith only [h]
  have h2 : llEnt q k * llN q k ≤ 178 * ((k : ℝ) ^ 2 * Real.log q) * (47 * k) :=
    mul_le_mul hE hN hN0 (by positivity)
  have h3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hK1
  have a0 : Real.log q ≤ (k : ℝ) ^ 3 * Real.log q := le_mul_of_one_le_left hx h3
  have a1 : (k : ℝ) * Real.log q ≤ (k : ℝ) ^ 3 * Real.log q :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hK1 (by norm_num)) hx
  have a2 : (k : ℝ) ^ 2 * Real.log q ≤ (k : ℝ) ^ 3 * Real.log q :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1 (by norm_num)) hx
  unfold llCH
  linarith only [h1, h2, h3, a0, a1, a2, hx]

/-! ## The constant of the local comparisons -/

private theorem llp_gap (hq : 2 ≤ q) : 1 / 5 ≤ llGap q := by
  have h2 := llp_two hq
  have h := mul_nonneg (show 0 ≤ (q : ℝ) - 2 by linarith only [h2])
    (show 0 ≤ 2 * (q : ℝ) - 1 by linarith only [h2])
  unfold llGap
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [h]

private theorem llp_gap_pos (hq : 2 ≤ q) : 0 < llGap q :=
  lt_of_lt_of_le (by norm_num) (llp_gap hq)

private theorem llp_path_nonneg (hq : 2 ≤ q) (k : ℕ) : 0 ≤ pfCpath q k (llGap q) := by
  have h := pfKleaf_ge_four (by omega : 1 ≤ q) (k := k) (llp_gap_pos hq)
  unfold pfCpath
  exact mul_nonneg (by linarith only [h]) pfGamma_pos'.le

private theorem llp_path_le (hq : 2 ≤ q) (hk : 2 ≤ k) :
    pfCpath q k (llGap q) ≤ 92160 * ((k : ℝ) ^ 2 * (1 + Real.log q)) := by
  have hK := llp_two hk
  have hK0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hx := rs_log_q_nonneg hq
  have hG : pfGamma ≤ 3 := pfGamma_le.trans (by norm_num)
  have hW : ((8 * pfW q k : ℕ) : ℝ) ≤ 192 * k := by
    have h1 := pfW_le_twelve_log hq hk
    have h2 := Real.log_le_self (show (0 : ℝ) ≤ 2 * k by linarith only [hK])
    push_cast
    linarith only [h1, h2]
  have hKx : 0 ≤ (k : ℝ) * Real.log q := mul_nonneg hK0 hx
  have h1 := mul_le_mul_of_nonneg_right hW hKx
  have hN : 0 ≤ 32 * (k : ℝ) * ((8 * pfW q k : ℕ) : ℝ) * Real.log q + 8 := by positivity
  have hK2 : 4 ≤ (k : ℝ) ^ 2 := by nlinarith only [hK]
  have hleaf : pfKleaf q k (llGap q) ≤ 30720 * ((k : ℝ) ^ 2 * (1 + Real.log q)) := by
    unfold pfKleaf
    refine (add_le_add (pk_div_le hN (llp_gap hq)) (le_refl (4 : ℝ))).trans ?_
    generalize ((8 * pfW q k : ℕ) : ℝ) = W at h1 ⊢
    linarith only [h1, hK2]
  unfold pfCpath
  calc pfKleaf q k (llGap q) * pfGamma
      ≤ 30720 * ((k : ℝ) ^ 2 * (1 + Real.log q)) * 3 :=
        mul_le_mul hleaf hG pfGamma_pos'.le (by positivity)
    _ = 92160 * ((k : ℝ) ^ 2 * (1 + Real.log q)) := by ring

private theorem one_le_llCD (hq : 2 ≤ q) (k : ℕ) : 1 ≤ llCD q k := by
  have hF := lcF_pos' hq k (llp_gap_pos hq)
  have hA := arbK4_ge_four (k := k) (by omega : 1 ≤ q) (llp_gap_pos hq)
  have h := mul_nonneg (show 0 ≤ 3 * arbK4 q k (llGap q) by linarith only [hA])
    (llp_path_nonneg hq k)
  unfold llCD
  linarith only [hF, h]

theorem llCD_le (hq : 2 ≤ q) (hk : 2 ≤ k) : llCD q k ≤ 2 ^ 28 * ((k : ℝ) ^ 3 * (1 + Real.log q) ^ 2) := by
  have hK := llp_two hk
  have hK1 : (1 : ℝ) ≤ k := by linarith only [hK]
  have hx := rs_log_q_nonneg hq
  have hF := pk_lcF_le hq hk (llp_gap hq)
  have hA := pk_arbK4_le hq hk (llp_gap hq)
  have h1 : 3 * arbK4 q k (llGap q) * pfCpath q k (llGap q) ≤
      22118400 * ((k : ℝ) ^ 3 * (1 + Real.log q) ^ 2) := by
    calc 3 * arbK4 q k (llGap q) * pfCpath q k (llGap q)
        ≤ 3 * (80 * ((k : ℝ) * (1 + Real.log q))) *
            (92160 * ((k : ℝ) ^ 2 * (1 + Real.log q))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) (llp_path_le hq hk)
            (llp_path_nonneg hq k) (by positivity)
      _ = 22118400 * ((k : ℝ) ^ 3 * (1 + Real.log q) ^ 2) := by ring
  have h2 : 1 ≤ (k : ℝ) ^ 3 * (1 + Real.log q) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1) (one_le_pow₀ (by linarith only [hx]))
  unfold llCD
  generalize (k : ℝ) ^ 3 * (1 + Real.log q) ^ 2 = X at hF h1 h2 ⊢
  linarith only [hF, h1, h2]

/-! ## The block scale -/

private theorem llp_nine_cast : ((9 * 1 + 1 : ℕ) : ℝ) = 10 := by norm_num

/-- The coefficient of the Bell defect is at most linear in the block scale. -/
private theorem llp_c7_linear (hq : 2 ≤ q) (k : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    rsC7k q k M ≤ M * rsC7k q k 1 := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hx := rs_log_q_nonneg hq
  have hKx : 0 ≤ (k : ℝ) * Real.log q := mul_nonneg (Nat.cast_nonneg k) hx
  have h9 : ((9 * M + 1 : ℕ) : ℝ) ≤ 10 * M := by
    push_cast
    linarith only [hM']
  have h := mul_le_mul_of_nonneg_left h9 hKx
  have h2 : 10 + 104 / 5 * (k : ℝ) * ((9 * M + 1 : ℕ) : ℝ) * Real.log q ≤
      M * (10 + 104 / 5 * (k : ℝ) * 10 * Real.log q) := by
    generalize ((9 * M + 1 : ℕ) : ℝ) = b at h ⊢
    linarith only [h, hM']
  unfold rsC7k
  rw [llp_nine_cast]
  calc 6 * (k : ℝ) ^ 2 * (10 + 104 / 5 * (k : ℝ) * ((9 * M + 1 : ℕ) : ℝ) * Real.log q)
      ≤ 6 * (k : ℝ) ^ 2 * (M * (10 + 104 / 5 * (k : ℝ) * 10 * Real.log q)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = M * (6 * (k : ℝ) ^ 2 * (10 + 104 / 5 * (k : ℝ) * 10 * Real.log q)) := by ring

private theorem llp_c7_one_le (hq : 2 ≤ q) (hk : 2 ≤ k) :
    rsC7k q k 1 ≤ 1248 * ((k : ℝ) ^ 3 * (1 + Real.log q)) := by
  have hK := llp_two hk
  have hK1 : (1 : ℝ) ≤ k := by linarith only [hK]
  have h : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ hK1 (by norm_num)
  have h0 : 0 ≤ (k : ℝ) ^ 2 := by positivity
  unfold rsC7k
  rw [llp_nine_cast]
  linarith only [h, h0]

private theorem llp_countConst (hq : 2 ≤ q) (hk : 2 ≤ k) :
    1 ≤ SetChain.countConst (stepLam q (llDelta q k)) ∧
      SetChain.countConst (stepLam q (llDelta q k)) ≤ 2700000 := by
  have h0 := llp_lam_pos hq hk
  have h1 := llLam_le hq hk
  refine ⟨?_, countConst_le h0 h1⟩
  generalize stepLam q (llDelta q k) = lam at h0 h1 ⊢
  have hl : 0 < 1 - lam := by linarith only [h1]
  have hs := one_sub_sqrt_ge h0.le (by linarith only [h1])
  have hs0 : 0 < 1 - Real.sqrt lam := by linarith only [hs, hl]
  have h2 : 1 ≤ 2 / (1 - lam) := by
    rw [le_div_iff₀ hl]
    linarith only [h0]
  have h3 : 0 ≤ 4 * (2 / (1 - lam) + 1) * (4 / (1 - lam) + 4 / (1 - Real.sqrt lam) ^ 3) := by
    positivity
  unfold SetChain.countConst
  linarith only [h2, h3]

private theorem llp_arg_pos (hq : 2 ≤ q) (hk : 2 ≤ k) : 0 < llScaleArg q k := by
  have h1 : 0 < SetChain.countConst (stepLam q (llDelta q k)) :=
    lt_of_lt_of_le one_pos (llp_countConst hq hk).1
  have h2 : 0 < llCS q k := lt_of_lt_of_le one_pos (one_le_llCS hq hk)
  have h3 : 0 < llCD q k := lt_of_lt_of_le one_pos (one_le_llCD hq k)
  have h4 := rsC7k_pos hq hk 1
  unfold llScaleArg
  positivity

private theorem llp_arg_le (hq : 2 ≤ q) (hk : 2 ≤ k) :
    llScaleArg q k ≤ 2 ^ 108 * ((k : ℝ) ^ 10 * (1 + Real.log q) ^ 4) := by
  have hx := rs_log_q_nonneg hq
  have hD0 : 0 ≤ llCD q k := zero_le_one.trans (one_le_llCD hq k)
  have hS0 : 0 ≤ llCS q k := zero_le_one.trans (one_le_llCS hq hk)
  have h1 : SetChain.countConst (stepLam q (llDelta q k)) * (llCS q k * llCD q k) ≤
      2700000 * (3 * 10 ^ 6 * ((k : ℝ) ^ 4 * (1 + Real.log q)) *
        (2 ^ 28 * ((k : ℝ) ^ 3 * (1 + Real.log q) ^ 2))) :=
    mul_le_mul (llp_countConst hq hk).2
      (mul_le_mul (llCS_le hq hk) (llCD_le hq hk) hD0 (by positivity))
      (mul_nonneg hS0 hD0) (by norm_num)
  unfold llScaleArg
  calc 4 * 1038 * 49 ^ 2 * 10 *
        (SetChain.countConst (stepLam q (llDelta q k)) * (llCS q k * llCD q k)) * rsC7k q k 1
      ≤ 4 * 1038 * 49 ^ 2 * 10 * (2700000 * (3 * 10 ^ 6 * ((k : ℝ) ^ 4 * (1 + Real.log q)) *
          (2 ^ 28 * ((k : ℝ) ^ 3 * (1 + Real.log q) ^ 2)))) *
            (1248 * ((k : ℝ) ^ 3 * (1 + Real.log q))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) (llp_c7_one_le hq hk)
          (rsC7k_pos hq hk 1).le (by positivity)
    _ = 4 * 1038 * 49 ^ 2 * 10 * 2700000 * (3 * 10 ^ 6) * 2 ^ 28 * 1248 *
          ((k : ℝ) ^ 10 * (1 + Real.log q) ^ 4) := by ring
    _ ≤ 2 ^ 108 * ((k : ℝ) ^ 10 * (1 + Real.log q) ^ 4) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private theorem llp_logb_arg_le (hq : 2 ≤ q) (hk : 2 ≤ k) :
    Real.logb 2 (llScaleArg q k) ≤ 108 + 29 / 2 * Real.log (2 * k) + 29 / 5 * Real.log q := by
  have hK := llp_two hk
  have hK0 : (0 : ℝ) < k := by linarith only [hK]
  have hx := rs_log_q_nonneg hq
  have hl0 : 0 < 1 + Real.log q := by linarith only [hx]
  have hL : 0 ≤ Real.log (2 * k) := le_trans (by norm_num) (llp_log_ge hk)
  have h2 : 69 / 100 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hKL : Real.log k ≤ Real.log (2 * k) := Real.log_le_log hK0 (by linarith only [hK0])
  have hll := Real.log_le_sub_one_of_pos hl0
  have h := Real.log_le_log (llp_arg_pos hq hk) (llp_arg_le hq hk)
  rw [Real.log_mul (by positivity : (2 : ℝ) ^ 108 ≠ 0)
      (by positivity : (k : ℝ) ^ 10 * (1 + Real.log q) ^ 4 ≠ 0),
    Real.log_mul (by positivity : (k : ℝ) ^ 10 ≠ 0)
      (by positivity : (1 + Real.log q) ^ 4 ≠ 0), Real.log_pow, Real.log_pow, Real.log_pow] at h
  push_cast at h
  have ha := mul_le_mul_of_nonneg_left h2 hL
  have hb := mul_le_mul_of_nonneg_left h2 hx
  unfold Real.logb
  rw [div_le_iff₀ (by linarith only [h2])]
  linarith only [h, hKL, hll, ha, hb, hL, hx]

private theorem llp_clog_le (hk : 2 ≤ k) :
    (Nat.clog 2 (2 * k) : ℝ) ≤ 3 / 2 * Real.log (2 * k) + 1 := by
  have hL : 0 ≤ Real.log (2 * k) := le_trans (by norm_num) (llp_log_ge hk)
  have h2 : 69 / 100 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have ha := mul_le_mul_of_nonneg_left h2 hL
  have h : Real.logb ((2 : ℕ) : ℝ) ((2 * k : ℕ) : ℝ) ≤ 3 / 2 * Real.log (2 * k) := by
    unfold Real.logb
    push_cast
    rw [div_le_iff₀ (by linarith only [h2])]
    linarith only [ha, hL]
  rw [← Real.natCeil_logb_natCast]
  exact ma_ceil_le h (by linarith only [hL])

/-- **The block scale** is of order `log (2k)`. -/
theorem llM_le (hq : 2 ≤ q) (hk : 2 ≤ k) : (llM q k : ℝ) ≤ 70 * (1 + Real.log q) * Real.log (2 * k) := by
  have hx := rs_log_q_ge hq
  have hL := llp_log_ge hk
  have hxL := mul_nonneg (show 0 ≤ Real.log q - 69 / 100 by linarith only [hx])
    (show 0 ≤ Real.log (2 * k) - 13 / 10 by linarith only [hL])
  unfold llM
  rw [Nat.cast_max, Nat.cast_max]
  refine max_le ?_ (max_le ?_ ?_)
  · have h := pfW_le_twelve_log hq hk
    linarith only [h, hx, hL, hxL]
  · have h := llp_clog_le hk
    linarith only [h, hx, hL, hxL]
  · refine (ma_ceil_le (llp_logb_arg_le hq hk) (by linarith only [hx, hL])).trans ?_
    linarith only [hx, hL, hxL]

/-! ## The conditions of the recursion -/

/-- `M⁶ ≤ 1038 · 2^M`; the largest ratio is at `M = 9`. -/
private theorem llp_pow_six (M : ℕ) : M ^ 6 ≤ 1038 * 2 ^ M := by
  rcases le_total M 9 with h | h
  · interval_cases M <;> norm_num
  · induction M, h using Nat.le_induction with
    | base => norm_num
    | succ M hM ih =>
      have h1 : 9 * (M + 1) ≤ 10 * M := by omega
      have h2 := Nat.pow_le_pow_left h1 6
      rw [mul_pow 9 (M + 1) 6, mul_pow 10 M 6] at h2
      have h3 : (M + 1) ^ 6 ≤ 2 * M ^ 6 := by
        refine Nat.le_of_mul_le_mul_left (c := 9 ^ 6) (h2.trans ?_) (by norm_num : 0 < 9 ^ 6)
        calc 10 ^ 6 * M ^ 6 ≤ 9 ^ 6 * 2 * M ^ 6 := Nat.mul_le_mul_right _ (by norm_num)
          _ = 9 ^ 6 * (2 * M ^ 6) := Nat.mul_assoc _ _ _
      calc (M + 1) ^ 6 ≤ 2 * M ^ 6 := h3
        _ ≤ 2 * (1038 * 2 ^ M) := Nat.mul_le_mul_left 2 ih
        _ = 1038 * 2 ^ (M + 1) := by ring

/-- The arithmetic of the condition on the block scale: `m` is the scale, `P = 2^m`, `F` the load,
`a` the block size, `S` the factor of the source and `h` the coefficient of the Bell defect. -/
private theorem llp_small_arith {m C c7 P h F a S : ℝ} (hm : 1 ≤ m) (hC : 1 ≤ C) (hc7 : 0 ≤ c7)
    (hP : 0 < P) (hm6 : m ^ 6 ≤ 1038 * P) (hA : 4 * 1038 * 49 ^ 2 * 10 * C * c7 ≤ P)
    (hF0 : 0 ≤ F) (hF : F ≤ 49 * m ^ 2) (ha0 : 0 ≤ a) (ha : a ≤ 10 * m) (hS : S ≤ C * (F * a))
    (hh0 : 0 ≤ h) (hh : h ≤ m * c7 / (P * P)) : max 1 S * F * h ≤ 1 / 4 := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hm0 : 0 ≤ m := zero_le_one.trans hm
  have hB : max 1 S ≤ C * (49 * m ^ 2 * (10 * m)) := by
    refine max_le ?_ ?_
    · have h1 : 1 ≤ m ^ 2 := one_le_pow₀ hm
      exact one_le_mul_of_one_le_of_one_le hC
        (one_le_mul_of_one_le_of_one_le (by linarith only [h1]) (by linarith only [hm]))
    · exact hS.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul hF ha ha0 (by positivity)) hC0)
  have hX : 0 ≤ C * c7 := mul_nonneg hC0 hc7
  have h1 := mul_le_mul_of_nonneg_left hm6 hX
  have h2 := mul_le_mul_of_nonneg_right hA hP.le
  calc max 1 S * F * h
      ≤ C * (49 * m ^ 2 * (10 * m)) * (49 * m ^ 2) * (m * c7 / (P * P)) :=
        mul_le_mul (mul_le_mul hB hF hF0 (by positivity)) hh hh0 (by positivity)
    _ = 24010 * (C * c7 * m ^ 6) / (P * P) := by ring
    _ ≤ 1 / 4 := by
        rw [div_le_iff₀ (mul_pos hP hP)]
        linarith only [h1, h2]

private theorem five_le_llM (q k : ℕ) : 5 ≤ llM q k := by
  unfold llM
  exact (five_le_pfW q k).trans (le_max_left _ _)

private theorem llp_h_nonneg (hq : 2 ≤ q) (hk : 2 ≤ k) :
    0 ≤ rsC7k q k (llM q k) / (q : ℝ) ^ (2 * llM q k) :=
  div_nonneg (rsC7k_pos hq hk _).le (by positivity)

private theorem llp_small (hq : 2 ≤ q) (hk : 2 ≤ k) :
    max 1 (SetChain.countConst (stepLam q (llDelta q k)) *
          (((33 * llM q k ^ 2 : ℕ) : ℝ) + 16) * ((9 * llM q k + 1 : ℕ) : ℝ) *
          (llCS q k * llCD q k)) *
        (((33 * llM q k ^ 2 : ℕ) : ℝ) + 16) *
      (rsC7k q k (llM q k) / (q : ℝ) ^ (2 * llM q k)) ≤ 1 / 4 := by
  have hM1 : 1 ≤ llM q k := le_trans (by norm_num) (five_le_llM q k)
  have hm : (1 : ℝ) ≤ llM q k := by exact_mod_cast hM1
  have hm2 : (1 : ℝ) ≤ (llM q k : ℝ) ^ 2 := one_le_pow₀ hm
  have hC : 1 ≤ SetChain.countConst (stepLam q (llDelta q k)) * (llCS q k * llCD q k) :=
    one_le_mul_of_one_le_of_one_le (llp_countConst hq hk).1
      (one_le_mul_of_one_le_of_one_le (one_le_llCS hq hk) (one_le_llCD hq k))
  have hP : (0 : ℝ) < 2 ^ llM q k := by positivity
  have hm6 : (llM q k : ℝ) ^ 6 ≤ 1038 * 2 ^ llM q k := by
    exact_mod_cast llp_pow_six (llM q k)
  have hceil : ⌈Real.logb 2 (llScaleArg q k)⌉₊ ≤ llM q k := by
    unfold llM
    exact le_max_of_le_right (le_max_right _ _)
  have hA : 4 * 1038 * 49 ^ 2 * 10 *
      (SetChain.countConst (stepLam q (llDelta q k)) * (llCS q k * llCD q k)) * rsC7k q k 1 ≤
        2 ^ llM q k := by
    have h := two_pow_ge_of_logb (llp_arg_pos hq hk) hceil
    unfold llScaleArg at h
    exact h
  have hF : ((33 * llM q k ^ 2 : ℕ) : ℝ) + 16 ≤ 49 * (llM q k : ℝ) ^ 2 := by
    push_cast
    linarith only [hm2]
  have ha : ((9 * llM q k + 1 : ℕ) : ℝ) ≤ 10 * (llM q k : ℝ) := by
    push_cast
    linarith only [hm]
  have hh : rsC7k q k (llM q k) / (q : ℝ) ^ (2 * llM q k) ≤
      llM q k * rsC7k q k 1 / ((2 : ℝ) ^ llM q k * 2 ^ llM q k) :=
    div_le_div₀ (mul_nonneg (Nat.cast_nonneg _) (rsC7k_pos hq hk 1).le)
      (llp_c7_linear hq k hM1) (mul_pos hP hP) (two_pow_mul_two_pow_le hq _)
  refine llp_small_arith hm hC (rsC7k_pos hq hk 1).le hP hm6 hA (by positivity) hF
    (Nat.cast_nonneg _) ha ?_ (llp_h_nonneg hq hk) hh
  exact le_of_eq (by ring)

/-- Dropping the maximum with `1` and the summand `16` of the load. -/
private theorem llp_small_weak {cc μ a sd h : ℝ} (hcc : 0 ≤ cc) (hμ : 0 ≤ μ) (ha : 0 ≤ a)
    (hsd : 0 ≤ sd) (hh : 0 ≤ h) (H : max 1 (cc * (μ + 16) * a * sd) * (μ + 16) * h ≤ 1 / 4) :
    cc * μ * a * sd * h ≤ 1 / 4 := by
  have h1 : cc * μ ≤ cc * (μ + 16) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) hcc
  have h2 : cc * μ * a * sd ≤ cc * (μ + 16) * a * sd :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 ha) hsd
  have h3 : cc * μ * a * sd ≤ max 1 (cc * (μ + 16) * a * sd) := h2.trans (le_max_right _ _)
  have h4 : (0 : ℝ) ≤ max 1 (cc * (μ + 16) * a * sd) := zero_le_one.trans (le_max_left _ _)
  have h5 : max 1 (cc * (μ + 16) * a * sd) ≤ max 1 (cc * (μ + 16) * a * sd) * (μ + 16) :=
    le_mul_of_one_le_right h4 (by linarith only [hμ])
  exact (mul_le_mul_of_nonneg_right (h3.trans h5) hh).trans H

private theorem llp_small_old (hq : 2 ≤ q) (hk : 2 ≤ k) :
    SetChain.countConst (stepLam q (llDelta q k)) * ((33 * llM q k ^ 2 : ℕ) : ℝ) *
        ((9 * llM q k + 1 : ℕ) : ℝ) * (llCS q k * llCD q k) *
      (rsC7k q k (llM q k) / (q : ℝ) ^ (2 * llM q k)) ≤ 1 / 4 :=
  llp_small_weak (zero_le_one.trans (llp_countConst hq hk).1) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)
    (mul_nonneg (zero_le_one.trans (one_le_llCS hq hk)) (zero_le_one.trans (one_le_llCD hq k)))
    (llp_h_nonneg hq hk) (llp_small hq hk)

private theorem llp_valid (hq : 2 ≤ q) (hk : 2 ≤ k) {D₀ : ℝ} (hD : 1 ≤ D₀) :
    (llDC q k D₀).Valid := by
  have hq2 := llp_two hq
  have hx := rs_log_q_nonneg hq
  have hM : 0 < llM q k := lt_of_lt_of_le (by norm_num) (five_le_llM q k)
  have hR := llRoom hq hk D₀
  exact
    { lam_pos := llp_lam_pos hq hk
      lam_lt := lt_of_le_of_lt (llLam_le hq hk) (by norm_num)
      qi_pos := by
        change (0 : ℝ) < 1 / q
        exact one_div_pos.2 (by linarith only [hq2])
      qi_le := one_div_le_one_div_of_le (by norm_num) hq2
      nonneg := by
        refine ⟨zero_le_one.trans (one_le_llCS hq hk), lt_of_lt_of_le one_pos (one_le_llCD hq k),
          ?_, llCH_nonneg hq hk, ?_, le_max_left _ _, llp_h_nonneg hq hk, hD⟩
        · change 0 ≤ 2 * (k : ℝ) * Real.log q
          exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) hx
        · change 0 ≤ 4 * (k : ℝ) * Real.log q
          exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) hx
      b₀_ge := (llp_rates hq hk).1
      room := ⟨llBeta q k, hR.b₀_lt.trans hR.lt, hR.room⟩
      a_ge := by
        change 1 ≤ 9 * llM q k + 1
        omega
      mult_ge := by
        change 1 ≤ 33 * llM q k ^ 2
        exact Nat.succ_le_of_lt (Nat.mul_pos (by norm_num) (pow_pos hM 2))
      small := llp_small_old hq hk }

/-- **The record is valid** at the explicit block scale. -/
theorem llDC_valid (hq : 2 ≤ q) (hk : 2 ≤ k) {D₀ : ℝ} (hD : 1 ≤ D₀) : TreeValid (llDC q k D₀) (llM q k) where
  valid := llp_valid hq hk hD
  M_ge := le_trans (by norm_num) (five_le_llM q k)
  a_eq := rfl
  mult_eq := rfl
  small' := by
    unfold wSrcC famLoad
    exact llp_small hq hk

/-! ## The rate and the waiting time -/

/-- `32 a' ≤ 4·10⁷ (1 + log q)² k log (2k)`. -/
private theorem llp_a'_le (hq : 2 ≤ q) (hk : 2 ≤ k) (D₀ : ℝ) :
    32 * (llDC q k D₀).a' ≤ 4 * 10 ^ 7 * (1 + Real.log q) ^ 2 * (k * Real.log (2 * k)) := by
  have hK := llp_two hk
  have hK0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hx := rs_log_q_nonneg hq
  have hL : 1 ≤ Real.log (2 * k) := one_le_log_two_mul hk
  have hl : 1 ≤ 1 + Real.log q := by linarith only [hx]
  have hC : locC q (llGap q) / 2 ≤ 1600 * (1 + Real.log q) := by
    have h := pk_locC_le hq (llp_gap hq)
    linarith only [h]
  have h1 : 1 ≤ (1 + Real.log q) * Real.log (2 * k) := one_le_mul_of_one_le_of_one_le hl hL
  have hb : ((9 * llM q k + 1 : ℕ) : ℝ) ≤ 631 * ((1 + Real.log q) * Real.log (2 * k)) := by
    have h := llM_le hq hk
    push_cast
    linarith only [h, h1]
  have hW : 1 ≤ (1 + Real.log q) ^ 2 * (k * Real.log (2 * k)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl)
      (one_le_mul_of_one_le_of_one_le (by linarith only [hK]) hL)
  have h2 : locC q (llGap q) / 2 * k * ((9 * llM q k + 1 : ℕ) : ℝ) ≤
      1009600 * ((1 + Real.log q) ^ 2 * (k * Real.log (2 * k))) := by
    calc locC q (llGap q) / 2 * k * ((9 * llM q k + 1 : ℕ) : ℝ)
        ≤ 1600 * (1 + Real.log q) * k * (631 * ((1 + Real.log q) * Real.log (2 * k))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hC hK0) hb (Nat.cast_nonneg _) (by positivity)
      _ = 1009600 * ((1 + Real.log q) ^ 2 * (k * Real.log (2 * k))) := by ring
  have h3 : (llDC q k D₀).a' ≤ 1009600 * ((1 + Real.log q) ^ 2 * (k * Real.log (2 * k))) := by
    change max 1 (locC q (llGap q) / 2 * k * ((9 * llM q k + 1 : ℕ) : ℝ)) ≤ _
    exact max_le (by linarith only [hW]) h2
  rw [mul_assoc (4 * 10 ^ 7 : ℝ)]
  generalize (1 + Real.log q) ^ 2 * (k * Real.log (2 * k)) = X at h3 hW ⊢
  linarith only [h3, hW]

/-- `k mu ≥ 9/400`. -/
private theorem llp_gapMu_ge (hq : 2 ≤ q) (hk : 2 ≤ k) (D₀ : ℝ) :
    9 / 400 * (k : ℝ)⁻¹ ≤ gapMu (llDC q k D₀) (llBeta q k) := by
  have hm := (llp_inv hk).2.2
  have h1 := (llp_two_sub hq hk).1
  have hs := one_div_forty_le (llp_lam_pos hq hk).le (llLam_le hq hk)
  unfold gapMu
  refine le_min ?_ ?_
  · rw [llp_gapG hq hk]
    linarith only [h1]
  · change _ ≤ (1 - Real.sqrt (stepLam q (llDelta q k))) / 2
    linarith only [hs, hm]

/-- **The rate** is at least of order `1/(k log (2k))`. -/
theorem one_div_stepRate_le (hq : 2 ≤ q) (hk : 2 ≤ k) (D₀ : ℝ) :
    1 / stepRate (llDC q k D₀) (llBeta q k) ≤ 4 * 10 ^ 7 * (1 + Real.log q) ^ 2 * (k * Real.log (2 * k)) := by
  have hK := llp_two hk
  have hK0 : (0 : ℝ) < k := by linarith only [hK]
  have hx := rs_log_q_nonneg hq
  have hL : 1 ≤ Real.log (2 * k) := one_le_log_two_mul hk
  have ha := llp_a'_le hq hk D₀
  have ha1 : 1 ≤ (llDC q k D₀).a' := le_max_left _ _
  have hT1 : 800 / 9 * (k : ℝ) ≤
      4 * 10 ^ 7 * (1 + Real.log q) ^ 2 * (k * Real.log (2 * k)) := by
    have h1 : 1 ≤ (1 + Real.log q) ^ 2 := one_le_pow₀ (by linarith only [hx])
    have h2 : (k : ℝ) ≤ k * Real.log (2 * k) := le_mul_of_one_le_right hK0.le hL
    exact mul_le_mul (by linarith only [h1]) h2 hK0.le (by positivity)
  generalize 4 * 10 ^ 7 * (1 + Real.log q) ^ 2 * (k * Real.log (2 * k)) = T at ha hT1 ⊢
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT1
  have hmin : 1 / T ≤ stepRate (llDC q k D₀) (llBeta q k) := by
    unfold stepRate
    refine le_min ?_ (one_div_le_one_div_of_le (by linarith only [ha1]) ha)
    have h1 := one_div_le_one_div_of_le (by positivity) hT1
    have h2 := llp_gapMu_ge hq hk D₀
    have e : 1 / (800 / 9 * (k : ℝ)) = 9 / 800 * (k : ℝ)⁻¹ := by ring
    rw [e] at h1
    linarith only [h1, h2]
  have h := one_div_le_one_div_of_le (one_div_pos.2 hT0) hmin
  rwa [one_div_one_div] at h

/-- The arithmetic of `burnC_le`: `g` is the gain per boundary edge and `y` the reciprocal of the
waiting rate. -/
private theorem llp_burn_arith {K g y : ℝ} (hK : 2 ≤ K) (hL : 13 / 10 ≤ Real.log (2 * K))
    (hg0 : 0 < g) (hg : 9 / 200 ≤ K * g) (hy0 : 0 ≤ y) (hy : y ≤ 200 / 9 * K) :
    (8 + Real.log ((1 + y) ^ 2 + 2)) / g + 1 ≤ 300 * (K * Real.log (2 * K)) := by
  have hK0 : 0 < K := by linarith only [hK]
  have h1 : (1 + y) ^ 2 + 2 ≤ 2 ^ 8 * (2 * K) ^ 2 := by
    have a1 : 1 + y ≤ 23 * K := by linarith only [hy, hK]
    have a2 := pow_le_pow_left₀ (by linarith only [hy0] : 0 ≤ 1 + y) a1 2
    have a3 := mul_le_mul hK hK (by norm_num) hK0.le
    linarith only [a2, a3]
  have h2 : Real.log ((1 + y) ^ 2 + 2) ≤ 6 + 2 * Real.log (2 * K) := by
    have h := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith only [h, Real.log_two_lt_d9]
  have h3 : (8 + Real.log ((1 + y) ^ 2 + 2)) / g ≤ 300 * (K * Real.log (2 * K)) - K / 2 := by
    rw [div_le_iff₀ hg0]
    have h := mul_le_mul_of_nonneg_right hg
      (show 0 ≤ 300 * Real.log (2 * K) - 1 / 2 by linarith only [hL])
    linarith only [h, h2, hL]
  linarith only [h3, hK]

/-- **The waiting time** for the weights is of order `k log (2k)`. -/
theorem burnC_le (hq : 2 ≤ q) (hk : 2 ≤ k) (D₀ : ℝ) :
    burnC (llDC q k D₀) (llBeta q k) ≤ 300 * (k * Real.log (2 * k)) := by
  obtain ⟨hg0, hg⟩ := llp_gapG_ge hq hk D₀
  have hb := (llp_rates hq hk).2.2.2.1
  have hb0 : 0 < llBeta q k := by linarith only [hb]
  have hp0 : 0 < 1 / llBeta q k := one_div_pos.2 hb0
  have hp1 : 1 / llBeta q k ≤ 1 := by
    rw [div_le_iff₀ hb0]
    linarith only [hb]
  have hF0 : 0 ≤ (llDC q k D₀).lam * Fb (llBeta q k) := by
    change 0 ≤ stepLam q (llDelta q k) * (llBeta q k - 1 / llBeta q k)
    exact mul_nonneg (llp_lam_pos hq hk).le (by linarith only [hb, hp1])
  have hF : (llDC q k D₀).lam * Fb (llBeta q k) ≤ 2 := by
    change stepLam q (llDelta q k) * (llBeta q k - 1 / llBeta q k) ≤ 2
    have h1 := mul_le_mul_of_nonneg_left
      (show llBeta q k - 1 / llBeta q k ≤ llBeta q k + 1 / llBeta q k by linarith only [hp0])
      (llp_lam_pos hq hk).le
    rw [llp_lam_mul hq hk] at h1
    have h2 := (llp_ls hq hk).2
    linarith only [h1, h2]
  have h2g : 0 < 2 * gapG (llDC q k D₀) (llBeta q k) := by linarith only [hg0]
  have e := one_div_div (2 * gapG (llDC q k D₀) (llBeta q k))
    ((llDC q k D₀).lam * Fb (llBeta q k))
  unfold burnC
  rw [e]
  refine llp_burn_arith (llp_two hk) (llp_log_ge hk) hg0 hg (div_nonneg hF0 h2g.le) ?_
  rw [div_le_iff₀ h2g]
  linarith only [hF, hg]

end StrongKDesign.ScaleChain

end
