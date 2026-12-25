import Mathlib
import Designs.Model.PathGapStatement

/-!
# Connected sets of edges, and edges along a list of sites

A finite set of edges `Γ : Finset (Sym2 V)` together with its set of endpoints `U : Finset V`. This is the shape of
a block in `Notes/13_12_single_log_middle_any_graph.tex`: the local comparison and the source estimate are stated
for a connected set of edges and the sites it touches.

## Main definitions

* `ConnOn Γ U`: `Γ` has no loops, `U` is the set of endpoints of the edges of `Γ`, and any two sites of `U` are
  joined by a walk along edges of `Γ`.
* `mapEdge s e`: the image of the edge `e` under an injective site map `s`; `blockEdge s i`: the edge
  `(s i, s (i + 1))` of the path block `s`.
-/

namespace StrongKDesign

variable {V : Type*}

/-- `Γ` is a connected set of edges with vertex set `U`: no edge of `Γ` is a loop, a site is in `U` exactly when
it is an endpoint of an edge of `Γ`, and any two sites of `U` are joined by a walk along edges of `Γ`. -/
def ConnOn (Γ : Finset (Sym2 V)) (U : Finset V) : Prop :=
  (∀ z ∈ Γ, ¬ z.IsDiag) ∧ (∀ x, x ∈ U ↔ ∃ z ∈ Γ, x ∈ z) ∧
    ∀ x ∈ U, ∀ y ∈ U, (SimpleGraph.fromEdgeSet (Γ : Set (Sym2 V))).Reachable x y

/-! ## The edges of a path block -/

section BlockEdges

open StrongDesign

variable {n b : ℕ} (s : Fin b ↪ Fin n)

/-- The edge `(s i, s j)` of the `n` sites of the block edge `e = (i, j)`. -/
def mapEdge (e : Edge b) : Edge n := ⟨(s e.1.1, s e.1.2), fun h => e.2 (s.injective h)⟩

/-- The edge `(s i, s (i + 1))` of the block path. -/
abbrev blockEdge (i : Fin (b - 1)) : Edge n := mapEdge s (pathEdge b i)

end BlockEdges

end StrongKDesign
