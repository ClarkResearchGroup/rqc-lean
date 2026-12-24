import Mathlib

/-!
# Bounded degree and edge expansion of a graph: definitions

This file imports only Mathlib and is part of the audit surface: the statements about expanders and about random edges
of a graph, for 2-designs (`StrongDesign`) and for `k`-designs (`StrongKDesign`, `Architectures`), use these
definitions for their graph conditions.

## Main definitions

* `MaxDegLe G D`: every vertex of `G` has at most `D` neighbours.
* `EdgeExpansionGe G h`: every set `A` with `0 < |A| ≤ n/2` has at least `h|A|` edges leaving it.
-/

namespace StrongDesign

variable {n : ℕ}

/-- Every vertex of `G` has at most `D` neighbours. -/
def MaxDegLe (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ) : Prop :=
  ∀ v, (Finset.univ.filter fun w => G.Adj v w).card ≤ D

/-- Edge expansion at least `h`: every set `A` with `0 < |A| ≤ n/2` has at least `h|A|` edges leaving it. -/
def EdgeExpansionGe (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h : ℝ) : Prop :=
  ∀ A : Finset (Fin n), 0 < A.card → 2 * A.card ≤ n →
    h * A.card ≤ ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card

end StrongDesign
