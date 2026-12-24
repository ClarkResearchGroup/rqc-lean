import RqcLean.Entropy.FamilyPinch
import RqcLean.Graph.ClusterWalk
import StrongDesign.ExpanderDefs
import StrongKDesign.Witness.K1

/-!
# The number of sites in an interval of positions

For an order `v : Fin n ≃ Fin n` of the sites, `pathSitesV v a b` is the set of sites at the positions `[a, b)`. The
cells of an order, the cell graph and the leaves are in `Misc/StrongKDesign/Graph/Cells/Defs.lean`.

## Main results

* `card_pathSitesV_le`: `pathSitesV v a b` has at most `b − a` sites.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

section Positions

variable {m : ℕ}

/-- An interval of positions has at most as many sites as positions. -/
theorem card_pathSitesV_le (v : Fin n ≃ Fin n) (a b : ℕ) : (pathSitesV v a b).card ≤ b - a := by
  rw [pathSitesV, Finset.card_map, Finset.card_attachFin, Nat.card_Ico]
  omega

end Positions

end StrongKDesign
