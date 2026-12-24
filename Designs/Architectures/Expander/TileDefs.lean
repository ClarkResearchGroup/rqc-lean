import StrongKDesign.Graph.Expander.Coloring
import StrongKDesign.Hyp
import StrongKDesign.Rows.Statement
import StrongKDesign.Middle.PathGap
import StrongDesign.ExpanderDefs
import Mathlib

/-!
# Shared definitions for cutting an expander into a tree of tiles

Plan: `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`, Lemma 2.1 of the expander note. Connectivity of a set of sites inside
`G` is stated without subtypes, through the restriction of `G` to the set.

## Main definitions

* `restrG G B`: the graph on `Fin n` with the edges of `G` that lie inside `B`.
* `ConnIn G B`: any two sites of `B` are joined by a path of `G` inside `B`.
* `expR D h = 2 + ⌈D (D + 1) / h⌉₊` (defined in `Architectures/Expander/ExpanderLogStatement.lean`): the degree bound of the
  spanning tree of the quotient graph.
-/

namespace StrongKDesign

variable {n : ℕ}

/-- The edges of `G` with both ends in `B`, as a graph on `Fin n`. -/
def restrG (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj x y := x ∈ B ∧ y ∈ B ∧ G.Adj x y
  symm := by constructor; intro x y h; exact ⟨h.2.1, h.1, h.2.2.symm⟩
  loopless := by constructor; intro x h; exact h.2.2.ne rfl

instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Finset (Fin n)) : DecidableRel (restrG G B).Adj :=
  fun x y => inferInstanceAs (Decidable (x ∈ B ∧ y ∈ B ∧ G.Adj x y))

theorem restrG_adj {G : SimpleGraph (Fin n)} {B : Finset (Fin n)} {x y : Fin n} :
    (restrG G B).Adj x y ↔ x ∈ B ∧ y ∈ B ∧ G.Adj x y := Iff.rfl

/-- Any two sites of `B` are joined by a path of `G` inside `B`. -/
def ConnIn (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, (restrG G B).Reachable x y


end StrongKDesign
