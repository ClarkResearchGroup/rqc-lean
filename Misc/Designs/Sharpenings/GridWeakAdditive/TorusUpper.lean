import Misc.Designs.Sharpenings.GridWeakAdditive.Fold
import Misc.Designs.Sharpenings.GridWeakAdditive.Reverse
import Misc.Designs.Sharpenings.TorusWeakRel.Upper

/-!
# Brickwork on the periodic grid, weak additive error: the upper bound

`torusAdditive_upper`: depth `(1 + η) log (n/ε²) / (2 log (1/b))` is enough for a weak 2-design with additive error `ε`, if
the side is large. Here `b = decayRate q σ`, which is the same for the reversed order of the layers.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive

open TorusWeak (Paired decayRate)
open StrongKDesign (torusBrickwork)
open ApproxDesign (IsWeakDesign circuitLaw)

variable {q D : ℕ} {σ : ℕ → Fin D × Fin 2}

theorem torusAdditive_upper (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) {η : ℝ} (hη : 0 < η) :
    ∃ L₀ : ℕ, ∀ (L T : ℕ) (ε : ℝ), L₀ ≤ L → Even L → 0 < ε → ε ≤ 1 → Real.log (1 / ε) ^ 3 ≤ L →
      (1 + η) * (Real.log ((L : ℝ) ^ D / ε ^ 2) / (2 * Real.log (1 / decayRate q σ))) ≤ T →
      IsWeakDesign (circuitLaw q (torusBrickwork L D T σ).get) 2 ε := by
  sorry

end StrongDesign.GridAdditive

end
