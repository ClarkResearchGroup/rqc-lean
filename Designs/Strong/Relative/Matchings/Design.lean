import Designs.Strong.Additive.HigherMoments.Matchings.Middle
import Designs.Strong.Relative.BurnIn.General
import Designs.Strong.Relative.MatchingDesign
import Designs.Strong.Relative.Matchings.LayerNorm
import Designs.Strong.Relative.Matchings.Windows
import Designs.Weak.Relative.HigherMoments.Criteria.Proof

/-!
# Strong relative-error `k`-designs from random matchings, for many sites

The first `T₀` layers contain many disjoint windows with high probability. If they do, they are a weak `k`-design with
relative error `1` (`relKDesign`), and the quadratic forms of their Choi matrix are at most `2 k!` at the matrices `R(V)`. If they
do not, the forms are at most `q^(2nk)`, so the probability of this case must be at most `q^(−2nk)`.

`6 (2 R + m)` layers contain fewer than `R` windows with probability at most `(2/n)^m` (`matchAvg_fail_le`). Hence
`m = 2 n k log q / log (n/2)` is enough. For large `n` this is a small part of the total depth, and it is absorbed by the
difference between `r` and `2 / (q² + 1)`.

## Main results

* `formAvg_matching_le`: the forms after the burn-in;
* **`matchingRelDesign : MatchingRelDesign`**.
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw scheduleLaw)

variable {n q : ℕ}

/-! ## The burn-in -/

/-- The forms for random matchings are the averages of the forms for the fixed schedules. -/
theorem formAvg_scheduleLaw {p p' : ℕ} (T : ℕ) (z : PReg n q p p' × PReg n q p p' → ℂ) :
    formAvg (scheduleLaw q (matchingSchedule n T)) z = matchAvg n T fun l => formAvg (circuitLaw q l.get) z := by
  have hc : Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => Complex.normSq (secForm z U) :=
    Complex.continuous_normSq.comp (continuous_finsetSum _ fun s _ =>
      continuous_const.mul (continuous_parRep_apply p p' s.1 s.2 continuous_id))
  refine (ApproxDesign.integral_scheduleLaw (matchingSchedule n T) hc).trans (sum_congr rfl fun σ _ => ?_)
  exact congrArg _ (ApproxDesign.integral_circuitLaw (matchSched σ).get hc).symm

/-- **The forms after the burn-in**: at most `2 k! + Pr(fewer than R windows) q^(2nk)`, if `R` windows are a weak `k`-design with
relative error `1`. -/
theorem formAvg_matching_le (hq : 1 ≤ q) {k T R : ℕ}
    (hweak : ∀ l : List (Edge n), HasWindowsL l R IsWindow → IsRelativeDesign (circuitLaw q l.get) k 1) {p p' : ℕ} (hp : p + p' ≤ k)
    (V : UG (Reg n q)) :
    formAvg (scheduleLaw q (matchingSchedule n T)) (sectorVec p p' (V : Matrix (Reg n q) (Reg n q) ℂ)) ≤
      2 * (k.factorial : ℝ) + ((q : ℝ) ^ (k * n)) ^ 2 * matchAvg n T (failInd R) := by
  have := nonempty_reg (n := n) hq
  rw [formAvg_scheduleLaw, ← matchAvg_const_mul]
  nth_rewrite 1 [← matchAvg_const (n := n) (T := T) (2 * (k.factorial : ℝ))]
  rw [← matchAvg_add]
  refine matchAvg_mono fun σ => ?_
  unfold failInd
  split_ifs with h
  · rw [mul_zero, add_zero]
    exact formAvg_sectorVec_le (hweak _ h) hp V
  · rw [mul_one]
    exact (formAvg_sectorVec_le_pow hq hp V).trans (le_add_of_nonneg_left (by positivity))

/-- The Choi matrix of `T` random matching layers is the image of the entangled state under their averaged channel. -/
theorem measChoi_matchingSchedule (p p' T : ℕ) : measChoi p p' (scheduleLaw q (matchingSchedule n T)) =
    matchOut p p' (PReg n q p p') n T (bellOmega (PReg n q p p')) := by
  rw [← (isLawOf_scheduleLaw (matchingSchedule n T)).secChoi_eq p p', randLaw_matchingSchedule, secChoi_matchLaw,
    secChoi_matchAvgC]

/-! ## The design -/

/-- **Strong relative-error `k`-designs from independent random matchings, for many sites**, with the first layers as a
burn-in. -/
theorem matchingRelDesign : MatchingRelDesign := by
  intro q r hq hr hr1
  have hq1 : 1 ≤ q := by omega
  have hr0 : 0 < r := lt_trans (by positivity) hr
  -- a smaller rate `κ ≤ 1/2`
  obtain ⟨κ, hκ, hκm⟩ := exists_between (lt_min hr (show 2 / ((q : ℝ) ^ 2 + 1) < 1 / 2 by
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith only [hq2]))
  have hκr := hκm.trans_le (min_le_left _ _)
  have hκ0 : 0 < κ := lt_trans (by positivity) hκ
  have hρ : 0 < Real.log (1 / r) := Real.log_pos ((one_lt_div hr0).2 hr1)
  have hρκ : Real.log (1 / r) < Real.log (1 / κ) := Real.log_lt_log (by positivity) (one_div_lt_one_div_of_lt hκ0 hκr)
  have hρ' := hρ.trans hρκ
  have hκ2 : 1 / 2 ≤ Real.log (1 / κ) := by
    have h1 : (2 : ℝ) ≤ 1 / κ := (le_div_iff₀ hκ0).2 (by linarith only [hκm.trans_le (min_le_right _ _)])
    linarith only [Real.log_le_log two_pos h1, Real.log_two_gt_d9]
  obtain ⟨s, hs⟩ : ∃ s, s = 1 / Real.log (1 / r) - 1 / Real.log (1 / κ) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact sub_pos.2 (one_div_lt_one_div_of_lt hρ hρκ)
  obtain ⟨n₁, hnorm⟩ := exists_layerAvg_norm hq hκ
  refine ⟨max n₁ (max 4 ⌈2 * Real.exp (12 / s)⌉₊), fun n k ε hn hk hε hε1 T hT => ?_⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hxn : 2 * Real.exp (12 / s) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hW := one_le_log_mul_relCount hq hk (by omega : 1 ≤ n)
  have hE : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hQ : 0 ≤ n * k * Real.log q := mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hq1))
  -- the numbers of windows and of layers of the burn-in
  set R := ⌈4 * 10 ^ 11 * Real.log q * relCount k n 1⌉₊ with hRdef
  have hweak : ∀ l : List (Edge n), HasWindowsL l R IsWindow → IsRelativeDesign (circuitLaw q l.get) k 1 := fun l hl =>
    relKDesign q k n _ R l.get 1 hq hk (by omega) one_pos le_rfl ((hasWindows_get_iff _ _ _).2 hl) (Nat.le_ceil _)
  rw [mul_assoc (10 ^ 13 : ℝ)] at hT
  rw [mul_assoc] at hRdef
  set W := Real.log q * relCount k n 1 with hWdef
  have hRlt : (R : ℝ) < 4 * 10 ^ 11 * W + 1 := hRdef ▸ Nat.ceil_lt_add_one (by linarith only [hW])
  set m := ⌈n * k * Real.log q * s / 6⌉₊ with hm
  have hmlt : (m : ℝ) < n * k * Real.log q * s / 6 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmle : n * k * Real.log q * s / 6 ≤ m := Nat.le_ceil _
  set T₀ := 6 * (2 * R + m) with hT₀
  have hmain : (n * k * Real.log q + Real.log (1 / ε) + 6 * W) / Real.log (1 / κ) + T₀ ≤ T := by
    refine le_trans ?_ hT
    have h2 : n * k * Real.log q * s = n * k * Real.log q / Real.log (1 / r) - n * k * Real.log q / Real.log (1 / κ) := by
      rw [hs]; ring
    have h3 : Real.log (1 / ε) / Real.log (1 / κ) ≤ Real.log (1 / ε) / Real.log (1 / r) :=
      div_le_div_of_nonneg_left hE hρ hρκ.le
    have h4 : 6 * W / Real.log (1 / κ) ≤ 12 * W := by
      rw [div_le_iff₀ hρ']
      have := mul_le_mul_of_nonneg_left hκ2 (by linarith only [hW] : 0 ≤ 12 * W)
      linarith only [this]
    rw [add_div, add_div, add_div, hT₀]
    push_cast
    linarith only [hRlt, hmlt, h2, h3, h4, hW]
  have h0 : 0 ≤ (n * k * Real.log q + Real.log (1 / ε) + 6 * W) / Real.log (1 / κ) :=
    div_nonneg (by linarith only [hQ, hE, hW]) hρ'.le
  obtain ⟨T₁, rfl⟩ : ∃ T₁, T = T₀ + T₁ := by
    have h1 : T₀ ≤ T := by
      have : (T₀ : ℝ) ≤ T := by linarith only [hmain, h0]
      exact_mod_cast this
    exact ⟨T - T₀, by omega⟩
  -- the probability of too few windows
  have hfail : ((q : ℝ) ^ (k * n)) ^ 2 * matchAvg n T₀ (failInd R) ≤ 1 := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h1 : 2 / (n : ℝ) ≤ Real.exp (-(12 / s)) := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ hn0 (Real.exp_pos _), one_mul]
      exact hxn
    have h2 := (matchAvg_fail_le hn4 R m).trans (pow_le_pow_left₀ (by positivity) h1 m)
    rw [← Real.exp_nat_mul] at h2
    have h3 : ((q : ℝ) ^ (k * n)) ^ 2 = Real.exp (((k * n * 2 : ℕ) : ℝ) * Real.log q) := by
      rw [← pow_mul, Real.exp_nat_mul, Real.exp_log hq0]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    rw [h3, ← Real.exp_add]
    refine Real.exp_le_one_iff.2 ?_
    have h4 := mul_le_mul_of_nonneg_right hmle (show 0 ≤ 12 / s by positivity)
    rw [show n * k * Real.log q * s / 6 * (12 / s) = 2 * (n * k * Real.log q) by field_simp; ring] at h4
    push_cast
    linarith only [h4]
  refine isStrongRelativeDesign_of_burnIn_count (ν₁ := scheduleLaw q (matchingSchedule n T₀))
    (D := T₁ * Real.log (1 / κ)) hq hk hε (fun p p' hp V => ?_) (fun p p' _ => ?_) ?_
  · have h1 := formAvg_matching_le (T := T₀) hq1 hweak hp V
    have h2 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
    linarith only [h1, h2, hfail]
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
