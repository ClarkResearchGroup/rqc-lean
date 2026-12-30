import Designs.Model.TwoQueries.LightConeStatement

/-!
# Fixed circuits made of consecutive windows: definitions

This file imports only Mathlib (through the other Statement files) and is an audit surface. It defines the two kinds of
windows in `Results/Weak/Relative/HigherMomentsWindows.lean`. A gate is an ordered pair of different sites; the order
of the two sites of a gate and the order of the gates of a window are arbitrary, and gates may be repeated.

* `HasLayers χ B`: the gate list `B` is the concatenation of at most `χ` layers of disjoint gates.
* `IsGraphWindow G χ B`: `B` uses only edges of the graph `G`, contains every edge of `G` and has at most `χ` layers.
* `IsStarSweep c B`: every gate of `B` contains the site `c`, and every other site is in a gate of `B`.
-/

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- The gate list `B` is the concatenation of at most `χ` layers, and the gates of a layer are pairwise disjoint. -/
def HasLayers (χ : ℕ) (B : List (Edge n)) : Prop :=
  ∃ Ls : List (List (Edge n)), Ls.length ≤ χ ∧ (∀ M ∈ Ls, M.Pairwise GateDisjoint) ∧ B = Ls.flatten

/-- A window on the graph `G`: all gates of `B` are on edges of `G`, every edge of `G` has at least one gate, and `B`
has at most `χ` layers. -/
def IsGraphWindow (G : SimpleGraph (Fin n)) (χ : ℕ) (B : List (Edge n)) : Prop :=
  (∀ e ∈ B, G.Adj e.1.1 e.1.2) ∧ (∀ x y, G.Adj x y → ∃ e ∈ B, edgeSym e = s(x, y)) ∧ HasLayers χ B

/-- A sweep of the star with centre `c`: every gate of `B` contains `c`, and every other site is in at least one gate.
-/
def IsStarSweep (c : Fin n) (B : List (Edge n)) : Prop :=
  (∀ e ∈ B, e.1.1 = c ∨ e.1.2 = c) ∧ ∀ x, x ≠ c → ∃ e ∈ B, e.1.1 = x ∨ e.1.2 = x

end StrongKDesign
