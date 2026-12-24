import RqcLean.Entropy.FamilyPinch
import RqcLean.Graph.ClusterWalk
import StrongDesign.ExpanderDefs
import StrongKDesign.Witness.K1

/-!
# Cells of an order, the cell graph, leaves and the bad-pattern projector of a leaf

For the single-log strong `k`-design theorem on bounded-degree expanders. Fix an order `v : Fin n ≃ Fin n` of the
sites and a cell size `m ≥ 2` with `n % m ≤ n / m`. The positions `[0, n)` are cut into `n / m` consecutive cells:
the first `n % m` cells have `m + 1` positions, the others `m`. Cell `i` starts at the position
`cellStart n m i = i m + min i (n % m)`, its sites are `cellSites v m i`, and `cellOf n m x` is the cell of the
position `x`. `cellQ` is the family of the projectors `Q_{cell i} = latQ (cellSites v m i)` ("no pair on the cell").
The cell graph `cellGraph G v m` joins two cells when an edge of `G` joins them. The leaf of the virtual edge `j`
(positions `j`, `j + 1`) is the set `leafCells n m j` of the one or two cells that contain these positions, with sites
`leafSites v m j`. `leafBadProj Q Gc L S` is the sum of the pattern projectors `patProj Q s` whose cluster of
paired cells around `L` has at least `S` members.

## Main definitions
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## Positions of the cells -/

section Positions

variable {m : ℕ}

/-- An interval of positions has at most as many sites as positions. -/
theorem card_pathSitesV_le (v : Fin n ≃ Fin n) (a b : ℕ) : (pathSitesV v a b).card ≤ b - a := by
  rw [pathSitesV, Finset.card_map, Finset.card_attachFin, Nat.card_Ico]
  omega

end Positions

end StrongKDesign
