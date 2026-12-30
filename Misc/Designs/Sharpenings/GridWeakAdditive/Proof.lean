import Misc.Designs.Sharpenings.GridWeakAdditive.GridTranslates
import Misc.Designs.Sharpenings.GridWeakAdditive.GridUpper
import Misc.Designs.Sharpenings.GridWeakAdditive.TorusUpper
import Misc.Designs.Sharpenings.TorusWeakRel.Bound

/-!
# Brickwork on grids, two queries, weak additive error: the theorems

* `gridWeakAdditive : GridWeakAdditive` is in `GridUpper.lean`.
* **`torusWeakAdditiveSharp : TorusWeakAdditiveSharp`**.
* **`gridWeakAdditiveLower : GridWeakAdditiveLower`**.
-/

noncomputable section

namespace StrongDesign.GridAdditive

open StrongKDesign (torusBrickwork)
open TorusWeak (decayRate_lt_one isDecayRate_decayRate two_div_le_decayRate)

theorem torusWeakAdditiveSharp : StrongKDesign.TorusWeakAdditiveSharp := by
  sorry

theorem gridWeakAdditiveLower : StrongKDesign.GridWeakAdditiveLower := by
  sorry

end StrongDesign.GridAdditive

end
