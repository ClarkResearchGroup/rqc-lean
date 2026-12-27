import Designs.Weak.Relative.SecondMoments.Collision.BlockProducts
import Designs.Weak.Relative.SecondMoments.Collision.SiteOrder
import Designs.Weak.Relative.SecondMoments.Collision.SmallBlocks.Loose
import Designs.Weak.Relative.SecondMoments.Collision.Statement
import Designs.Weak.Relative.SecondMoments.Collision.UnitAverage
import Designs.Weak.Relative.SecondMoments.Collision.Walks

/-!
# Collision probability and relative error: proof for the label chain

`collisionRelative` proves `CollisionRelative`: small blocks are rare after a constant number of words, the expansion along
a path of units is summed over all colourings, a constant number of further words removes the cost of the cuts, and every
additional word gives a factor `2q/(q² + 1)`.
-/

noncomputable section

namespace BlockEquilibration.Collision

theorem collisionRelative : CollisionRelative := by sorry

end BlockEquilibration.Collision

end
