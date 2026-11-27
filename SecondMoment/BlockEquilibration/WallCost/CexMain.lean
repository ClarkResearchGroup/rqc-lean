import BlockEquilibration.WallCost.CexMstar
import BlockEquilibration.WallCost.CexBad
import BlockEquilibration.WallCost.CexGood
import BlockEquilibration.WallCost.CexRefute

/-!
# Proposition 8: the refutation

`cexRefutes` (conclusion (i) of Proposition 8): from `cexMstar` (`m*(S_M) = M`) and `cexBadOrder`
(`δ(S_M) ≥ (1 - ρ_r)^M`), no wall bound `δ(S) ≤ C n^a θ^{c m*(S)}` holds for `c > c₀`.
-/

namespace BlockEquilibration

/-- **Proposition 8, conclusion (i)**. -/
theorem cexRefutes : CexRefutes := cexRefutes_of cexMstar cexBadOrder

end BlockEquilibration
