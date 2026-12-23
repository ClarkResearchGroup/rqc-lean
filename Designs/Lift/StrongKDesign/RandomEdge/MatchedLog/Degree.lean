import StrongKDesign.RandomEdge.Cuts
import StrongKDesign.RandomEdge.Matched.Convert
import StrongKDesign.RandomEdge.Matched.CouponLower
import StrongKDesign.RandomEdge.Matched.CutLower

/-!
# Matched reduction at any bounded degree, from the reduction with an additive `log n`

`G` is a connected graph on `n` sites with `E` edges, edge connectivity `c` and maximum degree at most `D`, and `T₂`
random edges have strong 2-error at most `θ ≤ 1/4`. Two lower bounds on `T₂` absorb the term `(E/c) log n` of
`RandomEdgeMatchedLog`: the coupon collector `(E/(8D)) (log n − 6) ≤ T₂` for `log n ≥ 12`, and the cut bound
`(E/c) log (1/θ) ≤ 24 T₂` for `log n < 12`.

## Main results

* `ml_div_mul_log_le`: `(E/c) log n ≤ (16 (D + 1) + 209) T₂`.
* `RandomEdgeMatchedLog.degAny`: `RandomEdgeMatchedLog` implies `RandomEdgeMatchedDegAny`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- **The term `(E/c) log n` is at most a multiple of `T₂`** on graphs of maximum degree at most `D`. -/
theorem ml_div_mul_log_le (hq : 2 ≤ q) (hn : 2 ≤ n) (hconn : G.Connected) {c D : ℕ} (hc : IsMinCut G c)
    (hD : MaxDegLe G D) {T₂ : ℕ} {θ : ℝ} (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4)
    (h : SErrLe (iidLawW n q (reW G) T₂) 2 θ) :
    (reE G : ℝ) / c * Real.log n ≤ (16 * ((D : ℝ) + 1) + 209) * T₂ := by
  have hA : AFwdLe (iidLawW n q (reW G) T₂) 2 θ := aFwdLe_iidLawW_of_sErrLe (by omega) h
  have hE := reE_pos hn hconn
  have hE0 : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (hc.bounds hconn).1
  have hT0 : (0 : ℝ) ≤ T₂ := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hEc : (reE G : ℝ) / c ≤ reE G := div_le_self hE0.le hc1
  have hEc0 : 0 ≤ (reE G : ℝ) / c := by positivity
  have hDT : 0 ≤ (D : ℝ) * T₂ := mul_nonneg hD0 hT0
  rcases hn.eq_or_lt with h2 | h3
  · subst h2
    have hT1 : (1 : ℝ) ≤ T₂ := by
      exact_mod_cast one_le_of_parErrLe hq le_rfl (reW_nonneg G) (sum_reW hE) (by linarith) (hA 2 0 (by omega))
    have hE1 : (reE G : ℝ) ≤ 1 := by
      have h1 := G.card_edgeFinset_le_card_choose_two
      rw [Fintype.card_fin, Nat.choose_self] at h1
      rw [reE_eq_card_edgeFinset]
      exact_mod_cast h1
    have hl : Real.log ((2 : ℕ) : ℝ) ≤ 1 := by
      have := Real.log_two_lt_d9
      norm_num at this ⊢
      linarith
    have hl0 : 0 ≤ Real.log ((2 : ℕ) : ℝ) := Real.log_natCast_nonneg 2
    have h5 : (reE G : ℝ) / c * Real.log ((2 : ℕ) : ℝ) ≤ 1 * 1 := mul_le_mul (hEc.trans hE1) hl hl0 one_pos.le
    linarith
  · have hln0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    rcases le_or_gt 12 (Real.log n) with h12 | h12
    · have hD' : MaxDegLe G (D + 1) := fun v => (hD v).trans (Nat.le_succ D)
      have h1 := Coupon.couponLower_maxDeg hq hθ4 (hA 1 0 (by omega)) hD'
      push_cast at h1
      have hDp : (0 : ℝ) < 8 * ((D : ℝ) + 1) := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hDp] at h1
      have h2 : (reE G : ℝ) * (Real.log n / 2) ≤ reE G * (Real.log n - 6) :=
        mul_le_mul_of_nonneg_left (by linarith) hE0.le
      have h3 : (reE G : ℝ) / c * Real.log n ≤ reE G * Real.log n := mul_le_mul_of_nonneg_right hEc hln0
      linarith
    · obtain ⟨-, S, hS, hS', hcard⟩ := hc
      have h1 := graph_log_lower_of_parErrLe hq h3 hS hS' hcard hθ4 (hA 2 0 (by omega))
      have hL : 69 / 50 ≤ Real.log (1 / θ) := by
        have h4 : Real.log 4 ≤ Real.log (1 / θ) := by
          refine Real.log_le_log (by norm_num) ?_
          rw [le_div_iff₀ hθ]
          linarith
        have h5 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          norm_num
        have h6 := Real.log_two_gt_d9
        norm_num at h6
        linarith
      have h7 : (reE G : ℝ) / c * (69 / 50) ≤ (reE G : ℝ) / c * Real.log (1 / θ) :=
        mul_le_mul_of_nonneg_left hL hEc0
      have h8 : (reE G : ℝ) / c * Real.log n ≤ (reE G : ℝ) / c * 12 :=
        mul_le_mul_of_nonneg_left h12.le hEc0
      linarith

/-- **Bounded degree from the additive form**: `RandomEdgeMatchedLog` implies `RandomEdgeMatchedDegAny`. -/
theorem RandomEdgeMatchedLog.degAny (H : RandomEdgeMatchedLog) : RandomEdgeMatchedDegAny := by
  intro q k D hq hk hgap
  obtain ⟨C, hC, h⟩ := H q k hq hk hgap
  refine ⟨C * (1 + (16 * ((D : ℝ) + 1) + 209)), by positivity, ?_⟩
  intro n θ G _ T₂ T hn hθ hθ4 hconn hD hS hT
  obtain ⟨c, hc⟩ := me_exists_minCut (G := G) hn
  refine h n c θ G T₂ T hn hθ hθ4 hconn hc hS (le_trans ?_ hT)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  linarith [ml_div_mul_log_le hq hn hconn hc hD hθ hθ4 hS]

end StrongKDesign

end
