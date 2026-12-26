import Designs.CutBounds.ManyCuts
import Designs.KCopies.Step2GatesToRegion.PathGapValue
import Designs.Operational.Graph
import Designs.Strong.Additive.HigherMoments.RandomEdges.BoundedDegree
import Designs.Strong.Additive.HigherMoments.RandomEdges.Cascade
import Results.Constants
import Results.Strong.Additive.HigherMoments.RandomEdges.AnyGraph
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.MinCutLaw
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step8PairsBack.MixtureInvariance

/-!
# Matched reduction for random edges: accuracy of the cascade and the lower bound on `T₂`

Two lemmas for the proofs of the matched theorems in `PolynomialInK/Design.lean` and `LogLogPolynomialInK/`.
`randomEdgeStrongOfParallel` with `j = 1` turns two circuits of parallel error
`β = θ² / (2 (4k + 2)²)` into one of strong error `θ`.

## Main results

* `casc_beta_facts`: `0 < β ≤ θ`, `log (1/β) ≤ maKCasc k · log (1/θ)` and `(4k + 2) √(2β) = θ`.
* `ml_div_mul_log_le_of_aFwdLe`: `(E/c) log n ≤ (16 (D + 1) + 209) T₂` at maximum degree at most `D`, if `T₂` gates have
  parallel error at most `1/4` in every sector `p + p' ≤ 2`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The block accuracy `θ² / (2 (4k + 2)²)` of the cascade. -/
theorem casc_beta_facts {θ : ℝ} (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (k : ℕ) :
    0 < θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2) ∧ θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2) ≤ θ ∧
      Real.log (1 / (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2))) ≤ maKCasc k * Real.log (1 / θ) ∧
      (4 * (k : ℝ) + 2) * √((2 * (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2))) ^ 1) = θ := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set a : ℝ := 4 * (k : ℝ) + 2 with ha
  have ha2 : 2 ≤ a := by rw [ha]; linarith
  have ha0 : 0 < a := by linarith
  have hb : 1 ≤ 2 * a ^ 2 := by nlinarith only [ha2]
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have h1 : θ * θ ≤ θ * 1 := mul_le_mul_of_nonneg_left (by linarith) hθ.le
    have h2 : θ * 1 ≤ θ * (2 * a ^ 2) := mul_le_mul_of_nonneg_left hb hθ.le
    rw [sq]
    exact h1.trans h2
  · have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hX : Real.log 4 ≤ Real.log (1 / θ) := by
      refine Real.log_le_log (by norm_num) ?_
      rw [le_div_iff₀ hθ]; linarith
    have hL : 0 ≤ Real.log (2 * a ^ 2) := Real.log_nonneg hb
    have h1 : Real.log (2 * a ^ 2) ≤ Real.log (2 * a ^ 2) / Real.log 4 * Real.log (1 / θ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h4]
      exact mul_le_mul_of_nonneg_left hX hL
    have h2 : Real.log (1 / (θ ^ 2 / (2 * a ^ 2))) = Real.log (2 * a ^ 2) + 2 * Real.log (1 / θ) := by
      rw [one_div_div, Real.log_div (by positivity) (by positivity), Real.log_pow, one_div, Real.log_inv]
      push_cast; ring
    rw [h2]
    unfold maKCasc
    rw [← ha]
    linarith only [h1]
  · have h : (2 * (θ ^ 2 / (2 * a ^ 2))) ^ 1 = (θ / a) ^ 2 := by
      rw [pow_one, div_pow]; field_simp
    rw [h, Real.sqrt_sq (by positivity)]
    field_simp

theorem maKCasc_nonneg (k : ℕ) : 0 ≤ maKCasc k := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hb : (1 : ℝ) ≤ 2 * (4 * (k : ℝ) + 2) ^ 2 := by nlinarith only [hk0]
  unfold maKCasc
  have h1 := div_nonneg (Real.log_nonneg hb) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
  linarith

/-- **The term `(E/c) log n` is at most a multiple of `T₂`** on graphs of maximum degree at most `D`,
from the parallel errors in the sectors `p + p' ≤ 2` alone. -/
theorem ml_div_mul_log_le_of_aFwdLe {n q : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hq : 2 ≤ q) (hn : 2 ≤ n) (hconn : G.Connected) {c D : ℕ} (hc : IsMinCut G c)
    (hD : MaxDegLe G D) {T₂ : ℕ} {θ : ℝ} (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4)
    (hA : AFwdLe (iidLawW n q (reW G) T₂) 2 θ) :
    (reE G : ℝ) / c * Real.log n ≤ (16 * ((D : ℝ) + 1) + 209) * T₂ := by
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
      have h1 := lowDegree_lower_maxDeg hq hn hθ4 (hA 2 0 (by omega)) hD'
      push_cast at h1
      have hDp : (0 : ℝ) < 4 * ((D : ℝ) + 1) := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hDp] at h1
      have h2 : (reE G : ℝ) * (Real.log n / 4) ≤ reE G * (Real.log n - 9) :=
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

end StrongKDesign

end
