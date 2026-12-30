import Misc.Designs.Sharpenings.TorusWeakRel.TorusMap
import Misc.Designs.Sharpenings.TorusWeakRel.Rate

/-!
# Brickwork in reversed order

Read backwards, whole periods of brickwork are brickwork with another order of the layers, `revOrder σ`. It satisfies the
same conditions as `σ`. All orders that satisfy them have the same weights and the same decay rate, because the infinite
grid has symmetries that carry one order into the other.

* `paired_revOrder`: the reversed order has the two layers of each direction next to each other.
* `schedAct_slab_reverse`, `schedAct_tslab_reverse`: the gates in reversed order, on the open and on the periodic grid.
* `supWeight_eq_of_paired`, `decayRate_eq_of_paired`: the rate does not depend on the order.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive

open GridWeak (slab)
open TorusWeak (Paired tslab supWeight decayRate)
open StrongDesign.WeakRelativeLower (schedAct)

variable {q L D : ℕ} {σ τ : ℕ → Fin D × Fin 2}

/-- The order of the layers of brickwork read backwards from the end of a period. -/
def revOrder (σ : ℕ → Fin D × Fin 2) (t : ℕ) : Fin D × Fin 2 := σ (2 * D - 1 - t % (2 * D))

theorem paired_revOrder (hσ : Paired D σ) : Paired D (revOrder σ) := by
  sorry

theorem schedAct_slab_reverse (hσ : Paired D σ) (P : ℕ) (f : Finset (Fin (L ^ D)) → ℝ) (A : Finset (Fin (L ^ D))) :
    schedAct (q : ℝ) (slab L D σ 0 (2 * D * P)).reverse f A =
      schedAct (q : ℝ) (slab L D (revOrder σ) 0 (2 * D * P)) f A := by
  sorry

theorem schedAct_tslab_reverse [NeZero L] (hL : Even L) (hσ : Paired D σ) (P : ℕ) (f : Finset (Fin (L ^ D)) → ℝ)
    (A : Finset (Fin (L ^ D))) : schedAct (q : ℝ) (tslab L D σ 0 (2 * D * P)).reverse f A =
      schedAct (q : ℝ) (tslab L D (revOrder σ) 0 (2 * D * P)) f A := by
  sorry

/-- **The weights do not depend on the order of the layers.** -/
theorem supWeight_eq_of_paired (hσ : Paired D σ) (hτ : Paired D τ) (T : ℕ) : supWeight q σ T = supWeight q τ T := by
  sorry

theorem decayRate_eq_of_paired (hσ : Paired D σ) (hτ : Paired D τ) : decayRate q σ = decayRate q τ := by
  sorry

end StrongDesign.GridAdditive

end
