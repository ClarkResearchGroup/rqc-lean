import Designs.Model.TwoQueries.RandomEdgeStatement
import Designs.Model.TwoQueries.WindowStatement

/-!
# Fractional spanning-tree packings of an edge-weighted graph: the interface

Plan `Notes/plans/WEAK_RANDOM_EDGE_PROOF.md`, step 3a. Edges are ordered pairs of distinct sites (`Edge n`), and
a weight `w : Edge n → ℝ` gives the unordered pair `{i, j}` the weight `w (i, j) + w (j, i)`. A spanning tree is a
duplicate-free gate list whose graph is connected on all `n` sites (`IsWindow`). This file only fixes the
definition shared by the tree-packing theorem and the assembly of the random-edge theorem.

## Main definitions

* `TreePackingE w c`: a probability distribution `π` on finitely many spanning trees `T i` such that every edge
  `e` lies in the random tree with probability at most `(2 / c) (w e + w (edgeSwap e))`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- A fractional spanning-tree packing at level `c`: a probability distribution on finitely many spanning trees
(duplicate-free connected gate lists) in which every edge `e`, in either orientation, has probability at most
`(2 / c) (w e + w (edgeSwap e))`. -/
def TreePackingE (w : Edge n → ℝ) (c : ℝ) : Prop :=
  ∃ (m : ℕ) (π : Fin m → ℝ) (T : Fin m → List (Edge n)),
    (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧ (∀ i, IsWindow (T i) ∧ (T i).Nodup) ∧
    ∀ e : Edge n, ∑ i, π i * (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ) ≤ (2 / c) * (w e + w (edgeSwap e))

end StrongKDesign
