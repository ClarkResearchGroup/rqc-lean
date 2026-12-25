import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.PairProfile
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.ExitLoad

/-!
# The one-step operator on product weights

`Qe G lam E` is the averaged one-step operator on set functions
(`Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/OneStep.lean`) and `prodW b A` is the product of the
site weights `b x` over `x ∈ A`. This file connects the edge inequality for site weights (`bd_weight_ge` in
`SiteWeights.lean`) with the hypothesis `hsup` of `profile_le` in `PairProfile.lean`.

## Main results

* `Qe_prodW`: the exact value of `Qe G lam E (prodW b)` at a set `A`.
* `Qe_prodW_le`: if `g |∂A| ≤ ∑_{(x, y) ∈ ∂A} (1 - (lam / 2) (b y + 1 / b x))`, then
  `Qe G lam E (prodW b) A ≤ (1 - g |∂A| / E) prodW b A`.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset SetChain

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The one-step operator multiplies a product weight by `1 - (1/E) ∑_{(x, y) ∈ ∂A} (1 - (lam/2) (b y + 1 / b x))`. -/
theorem Qe_prodW (lam E : ℝ) {b : V → ℝ} (hb : ∀ x, 0 < b x) (A : Finset V) :
    Qe G lam E (prodW b) A =
      (1 - (∑ p ∈ bd G A, (1 - lam / 2 * (b p.2 + 1 / b p.1))) / E) * prodW b A := by
  have h : ∀ p ∈ bd G A, prodW b (A.erase p.1) + prodW b (insert p.2 A) =
      (b p.2 + 1 / b p.1) * prodW b A := by
    intro p hp
    obtain ⟨h1, h2, -⟩ := mem_bd.mp hp
    rw [prodW_erase hb h1, prodW_insert h2]
    ring
  rw [Qe, sum_congr rfl h, ← sum_mul, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
  ring

/-- A product weight that satisfies the edge inequality at `A` is a supersolution at `A`. -/
theorem Qe_prodW_le {lam E g : ℝ} (hE : 0 < E) {b : V → ℝ} (hb : ∀ x, 0 < b x) {A : Finset V}
    (hw : g * (bd G A).card ≤ ∑ p ∈ bd G A, (1 - lam / 2 * (b p.2 + 1 / b p.1))) :
    Qe G lam E (prodW b) A ≤ (1 - g * (bd G A).card / E) * prodW b A := by
  rw [Qe_prodW G lam E hb]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left ((div_le_div_iff_of_pos_right hE).2 hw) 1) (prodW_pos hb A).le

end StrongKDesign.ScaleChain

end
