import Designs.Strong.Relative.EveryArchitecture
import Misc.Designs.Sharpenings.SlowestGraphConstants.Sectors
import Misc.Designs.Sharpenings.SlowestGraphConstants.Statement
import Misc.Designs.Sharpenings.SlowestGraphWeak.Proof

/-!
# Strong 2-designs with relative error on every connected graph

After a burn-in of order `E log n` gates, `E (2 n log q + log (1/ε)) / weakGap q` further gates are enough.

## Main results

* `strongRelTwo_of_cutBound`: the count for any law of the edges, with an explicit constant for the burn-in.
* `strongRelConnected : StrongRelConnected`.
-/

open MeasureTheory

noncomputable section

namespace StrongKDesign.SlowestGraphConstants

open StrongDesign StrongDesign.SlowestGraphWeak
open ApproxDesign (IsRelativeDesign IsStrongRelativeDesign randomEdgeLaw)

private theorem weakGap_le_one' (q : ℕ) : weakGap q ≤ 1 := by
  unfold weakGap
  rw [div_le_one (by positivity)]
  have h : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  linarith only [h]

/-- `1/5 ≤ weakGap q`, with equality for qubits. -/
private theorem one_le_five_mul_weakGap {q : ℕ} (hq : 2 ≤ q) : 1 ≤ 5 * weakGap q := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h := mul_nonneg (sub_nonneg.2 hq2) (by linarith only [hq2] : 0 ≤ 2 * (q : ℝ) - 1)
  unfold weakGap
  rw [mul_div_assoc', one_le_div (by positivity)]
  linarith only [h]

/-- **The count.** Every cut has weight at least `c` under the law `w` of the edges. -/
theorem strongRelTwo_of_cutBound (q n : ℕ) (w : Edge n → ℝ) (c : ℝ) (T : ℕ) (ε : ℝ) (hq : 2 ≤ q) (hn : 2 ≤ n)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 < c) (hw : IsCutBoundE w c)
    (hT : (2 * n * Real.log q + Real.log (1 / ε)) / (weakGap q * c) +
      3 * 10 ^ 6 * (Real.log q * relCount 2 n 1) / c ≤ T) :
    IsStrongRelativeDesign (randomEdgeLaw q w T) 2 ε := by
  have hW := one_le_log_mul_relCount hq one_le_two (by omega : 1 ≤ n)
  have hE : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hQ : 0 ≤ 2 * n * Real.log q :=
    mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q)))
  have hc1 := IsCutBoundE.le_one hn hw
  have hρ1 := one_le_five_mul_weakGap hq
  have hρ := weakGap_pos hq
  have hκ := one_sub_mul_weakGap_pos hq hn hw
  -- the burn-in
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = ⌈2 * 10 ^ 6 * Real.log q / c * relCount 2 n 1⌉₊ := ⟨_, rfl⟩
  have hburn : IsRelativeDesign (randomEdgeLaw q w T₀) 2 1 := by
    refine relRandomEdge q 2 n w c T₀ 1 hq one_le_two hn one_pos le_rfl hc hw ?_
    rw [hT₀]
    exact Nat.le_ceil _
  rw [show 2 * 10 ^ 6 * Real.log q / c * relCount 2 n 1 = 2 * 10 ^ 6 * (Real.log q * relCount 2 n 1) / c by ring] at hT₀
  obtain ⟨W, hWdef⟩ : ∃ W, W = Real.log q * relCount 2 n 1 := ⟨_, rfl⟩
  rw [← hWdef] at hW hT hT₀
  have hW0 : 0 ≤ W := by linarith only [hW]
  have hT1 : (T₀ : ℝ) < 2 * 10 ^ 6 * W / c + 1 := by
    rw [hT₀]
    exact Nat.ceil_lt_add_one (by positivity)
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * n * Real.log q + Real.log (1 / ε) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact add_nonneg hQ hE
  rw [← hA] at hT
  have hρc : 0 < weakGap q * c := mul_pos hρ hc
  have hmain : (A + 6 * W) / (weakGap q * c) + T₀ ≤ T := by
    have h1 : 6 * W / (weakGap q * c) ≤ 30 * W / c := by
      rw [div_le_div_iff₀ hρc hc]
      have h := mul_le_mul_of_nonneg_left hρ1 (mul_nonneg (by linarith only [hW0] : 0 ≤ 6 * W) hc.le)
      linarith only [h]
    have h2 : 1 ≤ 6 * W / c := (one_le_div hc).2 (hc1.trans hW)
    have h4 : 0 ≤ W / c := div_nonneg hW0 hc.le
    rw [mul_div_assoc] at h2 hT1
    rw [mul_div_assoc (3 * 10 ^ 6 : ℝ) W] at hT
    rw [mul_div_assoc 30 W] at h1
    rw [add_div]
    linarith only [hT1, h1, h2, h4, hT]
  have h0 : 0 ≤ (A + 6 * W) / (weakGap q * c) := div_nonneg (by linarith only [hA0, hW0]) hρc.le
  -- the other gates
  obtain ⟨T₁, rfl⟩ : ∃ T₁, T = T₀ + T₁ := by
    have h1 : T₀ ≤ T := by
      have h2 : (T₀ : ℝ) ≤ T := by linarith only [hmain, h0]
      exact_mod_cast h2
    exact ⟨T - T₀, by omega⟩
  have := nonempty_reg (n := n) (show 1 ≤ q by omega)
  have := hburn.1
  have := ApproxDesign.isProbabilityMeasure_randomEdgeLaw (q := q) hw.1 hw.2.1 (T₀ + T₁)
  refine isStrongRelativeDesign_of_burnIn_count (D := T₁ * (c * weakGap q)) hq one_le_two hε (fun p p' hp V =>
    (formAvg_sectorVec_le hburn hp V).trans
      (by linarith only [(Nat.cast_nonneg (Nat.factorial 2) : (0 : ℝ) ≤ _)]))
    (fun p p' hp => ?_) ?_
  · have h := hsN_annChanW_sub_haarCE_le_two hq hn hw hp T₁ (measChoi p p' (randomEdgeLaw q w T₀))
    rw [measChoi_randomEdgeLaw p p' hw.1 hw.2.1 T₀, ← annChanW_add, haarCE_annChanW _ _ _ _ hw.2.1,
      ← measChoi_haar, ← measChoi_randomEdgeLaw p p' hw.1 hw.2.1, ← measChoi_randomEdgeLaw p p' hw.1 hw.2.1] at h
    refine h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_pos hκ _).le ?_ 2) (hsN_nonneg _))
    rw [← mul_neg, Real.exp_nat_mul]
    refine pow_le_pow_left₀ hκ.le ?_ T₁
    have h1 := Real.add_one_le_exp (-(c * weakGap q))
    linarith only [h1]
  · rw [Nat.cast_add] at hmain
    have h1 : (A + 6 * W) / (weakGap q * c) ≤ T₁ := by linarith only [hmain]
    rw [div_le_iff₀ hρc] at h1
    have e : (n : ℝ) * ((2 : ℕ) : ℝ) * Real.log q = 2 * n * Real.log q := by
      rw [Nat.cast_ofNat]
      ring
    rw [e, ← hA, ← hWdef]
    linarith only [h1]

/-- The burn-in is of lower order. -/
theorem burnIn_le (q : ℕ) (δ : ℝ) (hq : 2 ≤ q) (hδ : 0 < δ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    3 * 10 ^ 6 * (Real.log q * relCount 2 n 1) ≤ δ * (2 * n * Real.log q / weakGap q) := by
  obtain ⟨x₁, hx₁⟩ := TorusWeak.poly_le_exp one_pos (3 * 10 ^ 6 * 9 / (2 * δ)) 1
  obtain ⟨n₁, h₁⟩ := exists_log_ge (max 1 x₁)
  refine ⟨max n₁ 1, fun n hn => ?_⟩
  obtain ⟨hn₁, hn1⟩ : n₁ ≤ n ∧ 1 ≤ n := max_le_iff.1 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hg := weakGap_pos hq
  have hL : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log n := ⟨_, rfl⟩
  have hxm : max 1 x₁ ≤ x := by
    rw [hx]
    exact h₁ n hn₁
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hxm
  -- the logarithm is small compared with the number of sites
  have h2 : 3 * 10 ^ 6 * 9 * x ≤ 2 * δ * n := by
    have h3 := hx₁ x ((le_max_right _ _).trans hxm)
    rw [pow_one, one_mul, hx, Real.exp_log hn0, ← hx, div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hδ])] at h3
    linarith only [h3]
  -- the burn-in
  have h4 : relCount 2 n 1 ≤ 9 * x := by
    have h5 : Real.log (2 * ((2 : ℕ) : ℝ)) ≤ 3 := by
      have h6 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 * ((2 : ℕ) : ℝ))
      refine h6.trans ?_
      norm_num
    rw [relCount_one, ← hx]
    have h7 := (min_le_left (Real.log (2 * ((2 : ℕ) : ℝ))) (n : ℝ)).trans h5
    have h8 := mul_le_mul_of_nonneg_right h5 (by linarith only [hx1] : 0 ≤ x)
    have h9 : ((2 : ℕ) : ℝ) * min (Real.log (2 * ((2 : ℕ) : ℝ))) (n : ℝ) ≤ ((2 : ℕ) : ℝ) * 3 :=
      mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg 2)
    have h10 : ((2 : ℕ) : ℝ) * 3 = 6 := by norm_num
    linarith only [h8, h9, h10, hx1]
  have h5 : 3 * 10 ^ 6 * (Real.log q * relCount 2 n 1) ≤ Real.log q * (2 * δ * n) := by
    have h6 := mul_le_mul_of_nonneg_left h4 hL
    have h7 := mul_le_mul_of_nonneg_left h2 hL
    linarith only [h6, h7]
  have h6 : 2 * n * Real.log q ≤ 2 * n * Real.log q / weakGap q := by
    rw [le_div_iff₀ hg]
    exact mul_le_of_le_one_right (mul_nonneg (by positivity) hL) (weakGap_le_one' q)
  have h7 := mul_le_mul_of_nonneg_left h6 hδ.le
  linarith only [h5, h7]

/-- **Strong 2-designs with relative error on every connected graph** (`StrongRelConnected`). -/
theorem strongRelConnected : StrongRelConnected := by
  intro q δ hq hδ
  obtain ⟨n₁, h₁⟩ := burnIn_le q δ hq hδ
  refine ⟨max n₁ 2, fun n hn G _ hG ε hε hε1 T hT => ?_⟩
  obtain ⟨hn₁, hn2⟩ : n₁ ≤ n ∧ 2 ≤ n := max_le_iff.1 hn
  have hg := weakGap_pos hq
  have hE : (0 : ℝ) < reE G := by exact_mod_cast reE_pos hn2 hG
  have hw : IsCutBoundE (reW G) (((1 : ℕ) : ℝ) / reE G) :=
    isCutBoundE_reW hn2 hG (SimpleGraph.isEdgeConnected_one.2 hG.preconnected)
  rw [Nat.cast_one] at hw
  refine strongRelTwo_of_cutBound q n (reW G) (1 / reE G) T ε hq hn2 hε hε1 (one_div_pos.2 hE) hw (le_trans ?_ hT)
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have h2 := mul_le_mul_of_nonneg_right (h₁ n hn₁) hE.le
  have h3 : 0 ≤ δ * ((reE G : ℝ) * Real.log (1 / ε) / weakGap q) :=
    mul_nonneg hδ.le (div_nonneg (mul_nonneg hE.le hl) hg.le)
  have e1 : (2 * n * Real.log q + Real.log (1 / ε)) / (weakGap q * (1 / (reE G : ℝ))) =
      (reE G : ℝ) * (2 * n * Real.log q + Real.log (1 / ε)) / weakGap q := by
    rw [mul_one_div, div_div_eq_mul_div, mul_comm (reE G : ℝ)]
  have e2 : 3 * 10 ^ 6 * (Real.log q * relCount 2 n 1) / (1 / (reE G : ℝ)) =
      3 * 10 ^ 6 * (Real.log q * relCount 2 n 1) * reE G := by
    rw [div_div_eq_mul_div, div_one]
  have e3 : δ * (2 * n * Real.log q / weakGap q) * reE G + δ * ((reE G : ℝ) * Real.log (1 / ε) / weakGap q) =
      δ * ((reE G : ℝ) * (2 * n * Real.log q + Real.log (1 / ε)) / weakGap q) := by
    ring
  rw [e1, e2, one_add_mul]
  linarith only [h2, h3, e3]

end StrongKDesign.SlowestGraphConstants

end
