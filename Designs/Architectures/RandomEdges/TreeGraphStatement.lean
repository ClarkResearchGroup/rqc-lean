import StrongDesign.RandomEdge.Statement

/-!
# Statement: the complete `d`-ary tree and uniform weights on its edges

This file imports only Mathlib (through `StrongDesign/RandomEdge/Statement.lean`) and is an audit surface. It holds
only definitions; the facts about them are in `Architectures/RandomEdges/TreeGraph.lean`.

* `IsDaryTree d H root par ht`: `par` is the parent map of a complete `d`-ary tree of height `H` on `Fin n` with root
  `root`, and `ht` is the height function. The tree is described by structural axioms only (no vertex numbering).
* `treeW root par`: the uniform law on the ordered tree edges, `1 / (2 (n - 1))` on `(x, par x)` and `(par x, x)`
  for each `x ≠ root`.
-/

namespace StrongDesign

variable {n : ℕ}

/-- `par` is the parent map of a complete `d`-ary tree of height `H` on `Fin n` with root `root`
(the root is its own parent); `ht x` is the height of `x` (leaves have height `0`). -/
structure IsDaryTree (d H : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ) : Prop where
  par_root : par root = root
  ht_root : ht root = H
  ht_par : ∀ x, x ≠ root → ht (par x) = ht x + 1
  card_children : ∀ z, 1 ≤ ht z → (Finset.univ.filter fun x => x ≠ root ∧ par x = z).card = d

/-- Uniform weights on the ordered tree edges: `1 / (2 (n - 1))` on `(x, par x)` and `(par x, x)` for `x ≠ root`. -/
noncomputable def treeW (root : Fin n) (par : Fin n → Fin n) (e : Edge n) : ℝ :=
  if (e.1.1 ≠ root ∧ par e.1.1 = e.1.2) ∨ (e.1.2 ≠ root ∧ par e.1.2 = e.1.1) then 1 / (2 * ((n : ℝ) - 1))
  else 0

end StrongDesign
