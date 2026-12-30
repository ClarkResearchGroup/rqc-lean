import Misc.Designs.Sharpenings.GridWeakAdditive.Lower
import Misc.Designs.Sharpenings.TorusWeakRel.Gates
import Misc.Designs.Sharpenings.TorusWeakRel.Translates

/-!
# Independent translates on the open and on the periodic grid

* `hasTranslates_slab`: the open grid. The translates and all they reach stay inside the grid, so the sides do not matter.
* `hasTranslates_tslab`: the periodic grid (`exists_translates`).
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive

open GridWeak (slab)
open TorusWeak (Paired tslab)

variable {q L D : ℕ} {σ : ℕ → Fin D × Fin 2}

theorem hasTranslates_slab (hL : 1 ≤ L) (T : ℕ) : HasTranslates q σ L T (slab L D σ 0 T) := by
  sorry

theorem hasTranslates_tslab [NeZero L] (hL : Even L) (T : ℕ) : HasTranslates q σ L T (tslab L D σ 0 T) := by
  sorry

end StrongDesign.GridAdditive

end
