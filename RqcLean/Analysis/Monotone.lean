import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Sign of a function from the sign of its derivative

* `Rqc.nonneg_of_deriv_nonneg`: `f 0 = 0` and `f' ≥ 0` on `[0, ∞)` give `f ≥ 0` on `[0, ∞)`.
-/

namespace Rqc

/-- If `f(0) = 0` and `f' ≥ 0` on `[0,∞)` then `f ≥ 0` on `[0,∞)`. -/
theorem nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (hf x).continuousAt.continuousWithinAt
    · exact fun x _ => (hf x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hf x).deriv]
      exact hf' x (le_of_lt hx)
  have := hmono (le_refl (0:ℝ)) ht ht
  rwa [h0] at this


end Rqc
