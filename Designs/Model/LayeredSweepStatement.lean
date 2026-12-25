import Designs.Model.TwoQueries.LightConeStatement

/-!
# Layered sweeps of a graph: definition

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

`LayeredSweep G χ B`: the gates of `B` are edges of `G`, every edge of `G` occurs exactly once, and `B` is a
concatenation of at most `χ` layers of vertex-disjoint gates (`GateDisjoint`).
-/

namespace StrongKDesign

open StrongDesign

/-- `B` fires every edge of `G` exactly once, has no other gates, and is a concatenation of at most `χ` layers of
vertex-disjoint gates. -/
def LayeredSweep {n : ℕ} (G : SimpleGraph (Fin n)) (χ : ℕ) (B : List (Edge n)) : Prop :=
  (∀ e ∈ B, G.Adj e.1.1 e.1.2) ∧ (∀ u v, G.Adj u v → s(u, v) ∈ B.map edgeSym) ∧ (B.map edgeSym).Nodup ∧
    ∃ Ls : List (List (Edge n)), Ls.length ≤ χ ∧ B = Ls.flatten ∧ ∀ L ∈ Ls, L.Pairwise GateDisjoint

end StrongKDesign
