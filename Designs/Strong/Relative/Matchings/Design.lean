import Designs.Strong.Additive.HigherMoments.Matchings.Middle
import Designs.Strong.Relative.BurnIn
import Designs.Strong.Relative.MatchingDesign
import Designs.Strong.Relative.Matchings.LayerNorm
import Designs.Weak.Relative.HigherMoments.Matchings.Proof
import Results.Strong.Relative

/-!
# Strong relative-error `k`-designs from random matchings, for many sites

The first `5 · 10¹⁴ log(q) relCount k n 1` layers are a weak `k`-design with relative error `1` (`relMatching`). Every
further layer contracts towards the global twirl by any factor above `2 / (q² + 1)`, if there are many sites
(`exists_layerAvg_norm`). The number of layers follows from `isStrongRelativeDesign_of_burnIn_count`.

## Main results

* `measChoi_matchingSchedule`: the Choi matrix of `T` layers;
* **`matchingRelDesign : MatchingRelDesign`**.
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign scheduleLaw)

variable {n q : ℕ}

/-- The Choi matrix of `T` random matching layers is the image of the entangled state under their averaged channel. -/
theorem measChoi_matchingSchedule (p p' T : ℕ) : measChoi p p' (scheduleLaw q (matchingSchedule n T)) =
    matchOut p p' (PReg n q p p') n T (bellOmega (PReg n q p p')) := by
  rw [← (isLawOf_scheduleLaw (matchingSchedule n T)).secChoi_eq p p', randLaw_matchingSchedule, secChoi_matchLaw,
    secChoi_matchAvgC]

/-- **Strong relative-error `k`-designs from independent random matchings, for many sites**, with the first layers as a
burn-in. -/
theorem matchingRelDesign : MatchingRelDesign := by
  intro q r hq hr hr1
  have hq1 : 1 ≤ q := by omega
  have hr0 : 0 < r := lt_trans (by positivity) hr
  -- a rate `κ ≤ 1/2`
  obtain ⟨κ, hκ, hκr, hκh⟩ : ∃ κ : ℝ, 2 / ((q : ℝ) ^ 2 + 1) < κ ∧ κ ≤ r ∧ κ ≤ 1 / 2 := by
    refine ⟨min r (1 / 2), lt_min hr ?_, min_le_left _ _, min_le_right _ _⟩
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith only [hq2]
  have hκ0 : 0 < κ := lt_trans (by positivity) hκ
  have hρ : 0 < Real.log (1 / r) := Real.log_pos ((one_lt_div hr0).2 hr1)
  have hρκ : Real.log (1 / r) ≤ Real.log (1 / κ) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hκ0 hκr)
  have hρ' := hρ.trans_le hρκ
  have hκ2 : 1 / 2 ≤ Real.log (1 / κ) := by
    have h1 : (2 : ℝ) ≤ 1 / κ := (le_div_iff₀ hκ0).2 (by linarith only [hκh])
    linarith only [Real.log_le_log two_pos h1, Real.log_two_gt_d9]
  obtain ⟨n₁, hnorm⟩ := exists_layerAvg_norm hq hκ
  refine ⟨max n₁ 2, fun n k ε hn hk hε hε1 T hT => ?_⟩
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hW := one_le_log_mul_relCount hq hk (by omega : 1 ≤ n)
  have hE : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hQ : 0 ≤ n * k * Real.log q := mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hq1))
  -- the burn-in
  set T₀ := ⌈5 * 10 ^ 14 * Real.log q * relCount k n 1⌉₊ with hT₀
  have hburn : IsRelativeDesign (scheduleLaw q (matchingSchedule n T₀)) k 1 :=
    relMatching q k n T₀ 1 hq hk hn2 one_pos le_rfl (Nat.le_ceil _)
  rw [mul_assoc (5 * 10 ^ 14 : ℝ)] at hT₀
  rw [mul_assoc (10 ^ 15 : ℝ)] at hT
  set W := Real.log q * relCount k n 1 with hWdef
  have hT₀1 : (T₀ : ℝ) < 5 * 10 ^ 14 * W + 1 := hT₀ ▸ Nat.ceil_lt_add_one (by linarith only [hW])
  have hmain : (n * k * Real.log q + Real.log (1 / ε) + 6 * W) / Real.log (1 / κ) + T₀ ≤ T := by
    refine le_trans ?_ hT
    have h1 : (n * k * Real.log q + Real.log (1 / ε)) / Real.log (1 / κ) ≤
        (n * k * Real.log q + Real.log (1 / ε)) / Real.log (1 / r) :=
      div_le_div_of_nonneg_left (add_nonneg hQ hE) hρ hρκ
    have h2 : 6 * W / Real.log (1 / κ) ≤ 12 * W := by
      rw [div_le_iff₀ hρ']
      have := mul_le_mul_of_nonneg_left hκ2 (by linarith only [hW] : 0 ≤ 12 * W)
      linarith only [this]
    rw [add_div]
    linarith only [hT₀1, h1, h2, hW]
  have h0 : 0 ≤ (n * k * Real.log q + Real.log (1 / ε) + 6 * W) / Real.log (1 / κ) :=
    div_nonneg (by linarith only [hQ, hE, hW]) hρ'.le
  obtain ⟨T₁, rfl⟩ : ∃ T₁, T = T₀ + T₁ := by
    have h1 : T₀ ≤ T := by
      have : (T₀ : ℝ) ≤ T := by linarith only [hmain, h0]
      exact_mod_cast this
    exact ⟨T - T₀, by omega⟩
  have := nonempty_reg (n := n) hq1
  refine isStrongRelativeDesign_of_burnIn_count (ν₁ := scheduleLaw q (matchingSchedule n T₀))
    (D := T₁ * Real.log (1 / κ)) hq hk hε (fun p p' hp V => (formAvg_sectorVec_le hburn hp V).trans
      (by linarith only [(Nat.cast_nonneg k.factorial : (0 : ℝ) ≤ _)])) (fun p p' _ => ?_) ?_
  · have h := hsN_matchOut_sub_haarCE_le_of_layer
      (hnorm n ((le_max_left _ _).trans hn) p p' (PReg n q p p')) T₁
      (measChoi p p' (scheduleLaw q (matchingSchedule n T₀)))
    have e : κ ^ T₁ = Real.exp (-(T₁ * Real.log (1 / κ))) := by
      rw [← mul_neg, Real.exp_nat_mul, one_div, Real.log_inv, neg_neg, Real.exp_log hκ0]
    rw [e, measChoi_matchingSchedule p p' T₀, ← matchOut_add, haarCE_matchOut, ← measChoi_haar,
      ← measChoi_matchingSchedule, ← measChoi_matchingSchedule] at h
    exact h
  · rw [← div_le_iff₀ hρ']
    push_cast at hmain ⊢
    linarith only [hmain]

end StrongKDesign

end
