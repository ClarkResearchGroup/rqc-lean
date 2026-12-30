import Misc.Designs.Sharpenings.GridWeakAdditive.Fold
import Misc.Designs.Sharpenings.GridWeakAdditive.Reverse
import Misc.Designs.Sharpenings.GridWeakAdditive.Statement

/-!
# Brickwork on the open grid, weak additive error: the upper bound

`gridWeakAdditive`: depth `log n / (4 log ((q² + 1)/(2 q)))`, up to lower-order terms, is enough.

The circuit has `M = w₁ + w₂ + 1 + ⌈P/2⌉` periods. In the round trip a set passes `1 + ⌈P/2⌉` periods before the turn and
all `M` periods after it. By `wt_grid_le` it has at least `4 D P` conflicts in the bulk of the grid, so `P` is chosen as
for relative error `ε²`.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive

theorem gridWeakAdditive : StrongKDesign.GridWeakAdditive := by
  sorry

end StrongDesign.GridAdditive

end
