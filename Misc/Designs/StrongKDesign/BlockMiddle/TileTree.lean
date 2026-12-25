import Designs.Model.TwoQueries.Statement

/-!
# Tiles in a rooted tree

Plan: `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`. A *block middle* is a middle segment made of two layers of block
circuits: the sites are cut into tiles arranged in a rooted tree, the block of a tile is the tile together with the
tiles of its children, and the blocks of one depth parity form one layer (they are disjoint). Each block runs a
circuit that approximates the Haar twirl on the block (`LocalApprox`,
`Designs/KCopies/HilbertSchmidt/BlockSweeps.lean`).

## Main definitions

* `TileTree n`: tiles with a parent map (`par i < i`), two alternating layers, `TileTree.block`.
* `TileTree.layerList C circ b`: the gate lists `circ i` of the blocks of layer `b`, concatenated in index order.
* `bmV n k θ = θ² / (128 k⁴ n)`: the seed accuracy and tile scale `q^{−ℓ} ≤ bmV`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- Tiles in a rooted tree. Tile `0` is the root; every other tile has a parent of smaller index. Tiles are
pairwise disjoint and cover the sites. `layer` alternates along the tree. -/
structure TileTree (n : ℕ) where
  t : ℕ
  t_pos : 0 < t
  tile : Fin t → Finset (Fin n)
  par : Fin t → Fin t
  par_lt : ∀ i : Fin t, 0 < i.val → par i < i
  disj : ∀ i j : Fin t, i ≠ j → Disjoint (tile i) (tile j)
  cover : ∀ x : Fin n, ∃ i, x ∈ tile i
  layer : Fin t → Bool
  layer_par : ∀ i : Fin t, 0 < i.val → layer i ≠ layer (par i)

namespace TileTree

variable (C : TileTree n)

/-- The children of tile `i`. -/
def children (i : Fin C.t) : Finset (Fin C.t) :=
  Finset.univ.filter fun c => 0 < c.val ∧ C.par c = i

/-- The block of tile `i`: the tile and the tiles of its children. -/
def block (i : Fin C.t) : Finset (Fin n) :=
  C.tile i ∪ (C.children i).biUnion C.tile

/-- The gate lists of the blocks of layer `b`, concatenated in index order. -/
def layerList (circ : Fin C.t → List (Edge n)) (b : Bool) : List (Edge n) :=
  ((List.finRange C.t).filter fun i => C.layer i = b).flatMap circ

end TileTree

/-- Seed accuracy of a block middle with target `θ`: `θ² / (128 k⁴ n)`. The tile scale satisfies `q^{−ℓ} ≤ bmV`. -/
def bmV (n k : ℕ) (θ : ℝ) : ℝ := θ ^ 2 / (128 * (k : ℝ) ^ 4 * n)

end StrongKDesign
