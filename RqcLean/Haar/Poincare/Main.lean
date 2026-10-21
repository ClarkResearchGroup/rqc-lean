import RqcLean.Haar.Basic
import RqcLean.Haar.Poincare.Mollifier
import RqcLean.Haar.Poincare.Smooth
import RqcLean.Haar.Poincare.Statement

/-!
# The Poincaré inequality `Rqc.PoincareU d`, proved

`Rqc.poincareU (d : ℕ) : Rqc.PoincareU d` holds for every `d`, with no hypothesis:
* `d = 0`: `UG 0` is a single point; `d = 1`: phase invariance makes `g` constant (`Rqc.Poincare.varU_of_const`);
* `d ≥ 2`: `Rqc.Poincare.var_le_of_upperGrad` (geodesic coupling + twirl + short logarithms + smoothing).

The Statement-layer form `ExactEntropyStatement.PoincareU'` is discharged in the project
(`ExactEntropy/PoincareBridge.lean`), because the core never imports project files.
-/

open MeasureTheory Matrix Filter

namespace Rqc.Poincare

variable {d : ℕ}

theorem varU_of_const {g : UG d → ℝ} (h : ∀ u, g u = g 1) : varU g = 0 := by
  have hm : ∫ w, g w ∂haarU = g 1 := by
    rw [integral_congr_ae (Eventually.of_forall h), integral_const]
    simp
  unfold varU
  rw [hm]
  simp [h]

end Rqc.Poincare

namespace Rqc

theorem poincareU (d : ℕ) : Rqc.PoincareU d := by
  intro g Γ hg hΓ hph hug
  show Rqc.Poincare.varU g ≤ _
  have hΓ2 : 0 ≤ ∫ u, Γ u ^ 2 ∂haarU := integral_nonneg fun u => sq_nonneg _
  rcases Nat.lt_or_ge d 2 with hd | hd
  · have hconst : ∀ u : UG d, g u = g 1 := by
      intro u
      interval_cases d
      · congr 1
        apply Subtype.ext
        ext i
        exact i.elim0
      · apply hph 1 u ((u : Matrix (Fin 1) (Fin 1) ℂ) 0 0)
        ext i j
        fin_cases i; fin_cases j
        simp
    rw [Rqc.Poincare.varU_of_const hconst]
    positivity
  · exact Rqc.Poincare.var_le_of_upperGrad hd hg hΓ hph hug

end Rqc
