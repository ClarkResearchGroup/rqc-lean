import Mathlib

/-!
# Connected sets of edges

A finite set of edges `Γ : Finset (Sym2 V)` together with its set of endpoints `U : Finset V`. This is the shape of
a block in `Notes/13_12_single_log_middle_any_graph.tex`: the local comparison and the source estimate are stated
for a connected set of edges and the sites it touches.

## Main definitions

* `ConnOn Γ U`: `Γ` has no loops, `U` is the set of endpoints of the edges of `Γ`, and any two sites of `U` are
  joined by a walk along edges of `Γ`.
-/

namespace StrongKDesign

variable {V : Type*}

/-- `Γ` is a connected set of edges with vertex set `U`: no edge of `Γ` is a loop, a site is in `U` exactly when
it is an endpoint of an edge of `Γ`, and any two sites of `U` are joined by a walk along edges of `Γ`. -/
def ConnOn (Γ : Finset (Sym2 V)) (U : Finset V) : Prop :=
  (∀ z ∈ Γ, ¬ z.IsDiag) ∧ (∀ x, x ∈ U ↔ ∃ z ∈ Γ, x ∈ z) ∧
    ∀ x ∈ U, ∀ y ∈ U, (SimpleGraph.fromEdgeSet (Γ : Set (Sym2 V))).Reachable x y

end StrongKDesign
