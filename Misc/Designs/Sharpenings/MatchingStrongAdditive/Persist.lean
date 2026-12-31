import Misc.Designs.Sharpenings.MatchingStrongAdditive.Pattern
import Misc.Designs.Sharpenings.MatchingsHoles.Tail

/-!
# A large support stays large

A support with more than `δ n` sites has at most `δ n` sites after a random perfect matching only with exponentially small
probability, if `δ` is small. The mean of the new size is at least `(2 - u) (v - v²/2) n` for `v n` sites, and this exceeds `v
n` by a constant factor for small `v`.
-/

open Finset

noncomputable section

namespace StrongKDesign.MatchAdd

open StrongDesign MatchWeak

section Layer

open Graphical LayerGates PairCount SharpLower

variable {n q : ℕ}

theorem smallInd_mem_unit (x : ℝ) (V : Finset (Fin n)) : 0 ≤ smallInd x V ∧ smallInd x V ≤ 1 := by
  unfold smallInd
  split_ifs <;> norm_num

/-- The exponential of the size bounds the indicator of the small sets. -/
theorem smallInd_le_exp {μ x : ℝ} (hμ : 0 ≤ μ) (W : Finset (Fin n)) :
    smallInd x W ≤ Real.exp (Real.log (1 + μ) * x) * ((1 / (1 + μ)) ^ W.card * 1) := by
  have hm : 0 < 1 + μ := by linarith only [hμ]
  have hL0 : 0 ≤ Real.log (1 + μ) := Real.log_nonneg (by linarith only [hμ])
  have e : Real.exp (Real.log (1 + μ) * x) * ((1 / (1 + μ)) ^ W.card * 1) =
      Real.exp (Real.log (1 + μ) * (x - W.card)) := by
    have e1 : (1 / (1 + μ)) ^ W.card = Real.exp (-(W.card * Real.log (1 + μ))) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hm, one_div, inv_pow]
    rw [e1, mul_one, ← Real.exp_add]
    congr 1
    ring
  rw [e]
  unfold smallInd
  split_ifs with h
  · exact Real.one_le_exp (mul_nonneg hL0 (by linarith only [h]))
  · exact Real.exp_nonneg _

theorem meetCount_add_insideCount (hn : Even n) (V : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    meetCount V (matchLayer σ) + insideCount V σ = V.card := by
  have h1 := meetCount_eq hn σ V
  rw [← insideCount_cast] at h1
  have h2 : (meetCount V (matchLayer σ) : ℝ) + insideCount V σ = V.card := by linarith only [h1]
  exact_mod_cast h2

/-- Numbers for `layerOp_smallInd_le`: the exponent per site. -/
theorem persist_exponent {u δ y : ℝ} (hu : u ≤ 2 / 5) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (h1 : δ ≤ y) (h2 : y ≤ 1) :
    δ / 10 * δ - (2 - u) * (δ / 10) * (y - y ^ 2 / 2) + (δ / 10) ^ 2 * (y + y ^ 2 / 2) ≤ -(δ ^ 2 / 40) := by
  have h3 : 7 / 8 * δ ≤ y - y ^ 2 / 2 := by
    have h4 : 0 ≤ (y - δ) * (1 - (y + δ) / 2) := mul_nonneg (sub_nonneg.2 h1) (by linarith only [h1, h2])
    have h5 : 0 ≤ δ * (1 / 4 - δ) := mul_nonneg hδ.le (sub_nonneg.2 hδ1)
    linarith only [h4, h5]
  have h6 : 7 / 5 * δ ≤ (2 - u) * (y - y ^ 2 / 2) := by
    have h7 : 0 ≤ (2 / 5 - u) * (y - y ^ 2 / 2) :=
      mul_nonneg (sub_nonneg.2 hu) (le_trans (by positivity) h3)
    linarith only [h3, h7]
  have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ δ / 10 by positivity)
  have h9 : y + y ^ 2 / 2 ≤ 3 / 2 := by
    have h10 : 0 ≤ (1 - y) * (1 + y) := mul_nonneg (sub_nonneg.2 h2) (by linarith only [h1, hδ])
    linarith only [h2, h10]
  have h11 := mul_le_mul_of_nonneg_left h9 (show 0 ≤ (δ / 10) ^ 2 by positivity)
  linarith only [h8, h11]

/-- One layer, with explicit constants. -/
theorem layerOp_smallInd_le (hq : 2 ≤ q) (hn : Even n) (h2 : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (V : Finset (Fin n)) (hV : δ * n < V.card) :
    StrongDesign.layerOp q (smallInd (δ * n)) V ≤ Real.exp (-(δ ^ 2 / 40) * n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hu0 := oneSiteProb_pos q
  have hu1 := oneSiteProb_le_one hq
  have hu2 : oneSiteProb q ≤ 2 / 5 := SharpLower.oneSiteProb_le hq
  obtain ⟨μ, hμd⟩ : ∃ μ : ℝ, μ = δ / 10 := ⟨_, rfl⟩
  have hμ : 0 ≤ μ := by rw [hμd]; positivity
  have hm : 0 < 1 + μ := by linarith only [hμ]
  have ha : 0 < 1 + oneSiteProb q * μ := by positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 + μ) ^ 2 / (1 + oneSiteProb q * μ) := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by
    rw [ht, one_le_div ha]
    nlinarith only [hμ, mul_le_mul_of_nonneg_right hu1 hμ, sq_nonneg μ]
  have hty : yy (oneSiteProb q) (1 / (1 + μ)) * t = 1 := by
    rw [yy_inv hμ, ht]
    field_simp
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = yy (oneSiteProb q) (1 / (1 + μ)) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβ]; exact yy_nonneg hu0 hu1 (by positivity)
  have hpt : ∀ σ : Equiv.Perm (Fin n), suppEx q (matchLayer σ) (fun φ => smallInd (δ * n) (φ V)) ≤
      Real.exp (Real.log (1 + μ) * (δ * n)) * β ^ V.card * t ^ insideCount V σ := by
    intro σ
    refine (suppEx_mono_nested (by omega) _ fun φ _ _ => smallInd_le_exp (x := δ * n) hμ (φ V)).trans (le_of_eq ?_)
    rw [suppEx_const_mul, SharpLower.suppEx_size hn σ V fun w => (1 / (1 + μ)) ^ w * 1, sizeEx_pow, mul_one, mul_assoc]
    congr 1
    change yy (oneSiteProb q) (1 / (1 + μ)) ^ meetCount V (matchLayer σ) = _
    have h4 := meetCount_add_insideCount hn V σ
    rw [← h4, pow_add, mul_assoc, ← mul_pow, hβ, hty, one_pow, mul_one]
  have h3 : StrongDesign.layerOp q (smallInd (δ * n)) V ≤
      Real.exp (Real.log (1 + μ) * (δ * n)) * β ^ V.card * permAvg n (fun σ => t ^ insideCount V σ) := by
    rw [← permAvg_const_mul]
    exact permAvg_mono hpt
  refine h3.trans ?_
  have h7 := permAvg_pow_insideCount_le hn h2 V ht1
  -- `β ≤ exp (u μ - 2 log (1 + μ))`
  have h8 : β ≤ Real.exp (oneSiteProb q * μ - 2 * Real.log (1 + μ)) := by
    have e2 : Real.exp (2 * Real.log (1 + μ)) = (1 + μ) ^ 2 := by
      rw [two_mul, Real.exp_add, Real.exp_log hm, sq]
    rw [hβ, yy_inv hμ, Real.exp_sub, e2]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith only [Real.add_one_le_exp (oneSiteProb q * μ)]
  have h9 : β ^ V.card ≤ Real.exp (V.card * (oneSiteProb q * μ - 2 * Real.log (1 + μ))) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hβ0 h8 _
  have h10 : Real.exp (Real.log (1 + μ) * (δ * n)) * β ^ V.card ≤ Real.exp (Real.log (1 + μ) * (δ * n)) *
      Real.exp (V.card * (oneSiteProb q * μ - 2 * Real.log (1 + μ))) :=
    mul_le_mul_of_nonneg_left h9 (Real.exp_nonneg _)
  have h11 : 0 ≤ Real.exp (Real.log (1 + μ) * (δ * n)) * β ^ V.card :=
    mul_nonneg (Real.exp_nonneg _) (pow_nonneg hβ0 _)
  refine (mul_le_mul_of_nonneg_left h7 h11).trans ((mul_le_mul_of_nonneg_right h10 (Real.exp_nonneg _)).trans ?_)
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  -- the exponent
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = V.card / n := ⟨_, rfl⟩
  have hyn : (V.card : ℝ) = y * n := by rw [hy]; field_simp
  have hy1 : y ≤ 1 := by
    rw [hy, div_le_one hn0]
    exact_mod_cast (card_le_univ V).trans_eq (Fintype.card_fin n)
  have hyδ : δ ≤ y := by
    rw [hy, le_div_iff₀ hn0]
    exact hV.le
  have h12 : μ - μ ^ 2 / 2 ≤ Real.log (1 + μ) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg hμ)
    rw [le_div_iff₀ (by linarith only [hμ])]
    nlinarith only [pow_nonneg hμ 3]
  have h13 : (t - 1) * ((V.card : ℝ) ^ 2 / (2 * n)) ≤ ((2 - oneSiteProb q) * μ + μ ^ 2) * (n * (y ^ 2 / 2)) := by
    have e3 : (V.card : ℝ) ^ 2 / (2 * n) = n * (y ^ 2 / 2) := by
      rw [hyn, div_eq_iff (by positivity)]
      ring
    rw [e3, ht]
    exact mul_le_mul_of_nonneg_right (inv_yy_sub_one_le hu0.le hu1 hμ) (by positivity)
  have h14 : (μ - μ ^ 2 / 2) * ((2 * y - δ) * n) ≤ Real.log (1 + μ) * ((2 * y - δ) * n) :=
    mul_le_mul_of_nonneg_right h12 (mul_nonneg (by linarith only [hyδ, hδ]) hn0.le)
  have h15 := mul_le_mul_of_nonneg_right (persist_exponent hu2 hδ hδ1 hyδ hy1) hn0.le
  rw [← hμd] at h15
  have h16 : 0 ≤ μ ^ 2 * δ / 2 * n := by positivity
  rw [hyn] at h13 ⊢
  linarith only [h13, h14, h15, h16]

/-- `T` layers, from any set. -/
theorem iterate_smallInd_le (hq : 1 ≤ q) {x e : ℝ} (he : 0 ≤ e)
    (h : ∀ V : Finset (Fin n), x < V.card → StrongDesign.layerOp q (smallInd x) V ≤ e) (T : ℕ) (V : Finset (Fin n)) :
    (StrongDesign.layerOp q)^[T] (smallInd x) V ≤ smallInd x V + T * e := by
  induction T generalizing V with
  | zero => simp
  | succ T ih =>
    rw [Function.iterate_succ_apply']
    have h1 : StrongDesign.layerOp q ((StrongDesign.layerOp q)^[T] (smallInd x)) V ≤
        StrongDesign.layerOp q (fun W => 1 * smallInd x W + T * e) V :=
      permAvg_mono fun σ => suppEx_mono_nested hq (matchLayer σ) fun φ _ _ =>
        (ih (φ V)).trans_eq (by
          show smallInd x (φ V) + T * e = 1 * smallInd x (φ V) + T * e
          rw [one_mul])
    refine h1.trans ?_
    rw [(isMarkov_layerOp hq).affine 1 (T * e) (smallInd x) V]
    have h2 : StrongDesign.layerOp q (smallInd x) V ≤ smallInd x V + e := by
      by_cases hV : (V.card : ℝ) ≤ x
      · have h3 := (layerOp_mem_unit hq (smallInd_mem_unit x) V).2
        have h4 : smallInd x V = 1 := by
          unfold smallInd
          exact ite_eq_left hV
        linarith only [h3, h4, he]
      · linarith only [h V (not_le.1 hV), (smallInd_mem_unit x V).1]
    push_cast
    linarith only [h2]

end Layer

/-- **One layer.** -/
theorem exists_layerOp_smallInd_le {q : ℕ} (hq : 2 ≤ q) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ n : ℕ, n₀ ≤ n → Even n → ∀ V : Finset (Fin n), δ * n < V.card →
      StrongDesign.layerOp q (smallInd (δ * n)) V ≤ Real.exp (-c * n) :=
  ⟨1 / 4, by norm_num, fun δ hδ hδ1 => ⟨δ ^ 2 / 40, 2, by positivity, fun _ hn2 hn V hV =>
    layerOp_smallInd_le hq hn hn2 hδ hδ1 V hV⟩⟩

/-- **`T` layers.** -/
theorem exists_iterate_smallInd_le {q : ℕ} (hq : 2 ≤ q) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ n T : ℕ, n₀ ≤ n → Even n → ∀ V : Finset (Fin n), δ * n < V.card →
      (StrongDesign.layerOp q)^[T] (smallInd (δ * n)) V ≤ T * Real.exp (-c * n) := by
  refine ⟨1 / 4, by norm_num, fun δ hδ hδ1 => ⟨δ ^ 2 / 40, 2, by positivity, fun n T hn2 hn V hV => ?_⟩⟩
  have h1 := iterate_smallInd_le (le_trans one_le_two hq) (Real.exp_nonneg _)
    (fun W hW => layerOp_smallInd_le hq hn hn2 hδ hδ1 W hW) T V
  have h2 : smallInd (δ * n) V = 0 := by
    unfold smallInd
    exact ite_eq_right (not_le.2 hV)
  rwa [h2, zero_add] at h1

end StrongKDesign.MatchAdd

end
