import ExactEntropy.PoincareProof.Smooth
import ExactEntropy.Variance.Poincare
import ExactEntropy.VarianceStatement

/-!
# The Poincaré inequality `Variance.PoincareU d`, proved (P6)

* `d = 0`: `UG 0` is a single point; `d = 1`: phase invariance makes `g` constant;
* `d ≥ 2`: `var_le_of_upperGrad` (geodesic coupling + twirl + short logarithms + smoothing).
-/

open MeasureTheory Matrix Filter
open HaarTwirl

namespace PoincareProof

variable {d : ℕ}

theorem varU_of_const {g : UG d → ℝ} (h : ∀ u, g u = g 1) : varU g = 0 := by
  have hm : ∫ w, g w ∂haarU = g 1 := by
    rw [integral_congr_ae (Eventually.of_forall h), integral_const]
    simp
  unfold varU
  rw [hm]
  simp [h]

theorem poincareU (d : ℕ) : Variance.PoincareU d := by
  intro g Γ hg hΓ hph hug
  show varU g ≤ _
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
    rw [varU_of_const hconst]
    positivity
  · exact var_le_of_upperGrad hd hg hΓ hph hug

theorem poincareU' (d : ℕ) : ExactEntropyStatement.PoincareU' d := poincareU d

end PoincareProof

#print axioms PoincareProof.poincareU
#print axioms PoincareProof.poincareU'
