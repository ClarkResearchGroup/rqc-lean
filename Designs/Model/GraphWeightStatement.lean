import Designs.Model.TwoQueries.SameTypeTimeStatement

/-!
# Random edges of a graph: the model and its 2-design count

This file contains definitions only, imports only Mathlib (through the Statement files it imports) and is part of the
audit surface.

## The model

`G` is a graph on the `n` sites with `E = reE G` edges (`reEdges G`, each once). Each of `T` gates is an independent
Haar gate on `U(q²)` acting on an ordered pair of adjacent sites drawn uniformly (`reW G`, weight `1/(2E)` on each of
the `2E` ordered adjacent pairs), all choices independent: the law `iidLawW n q (reW G) T`. Errors are in the half norm
(`SErrLe`).

## Main definitions

* `reEdges G`, `reE G`, `reW G`: the edges of `G`, their number, the uniform weight on ordered edges.
* `cutEdges G A`: the number of edges of `G` from `A` to its complement.
* `cutCap k A = min(|A|, |Aᶜ|, log (2k))`: the size of the smaller side of a cut, but at most `log (2k)`.
* `reChat = h / (n E)`: sparsest-cut constant of `reW G` for edge expansion at least `h`.
* `reT2 n q E h η = ⌈34 (E/h) log (2n/η)⌉`: gates of a strong 2-design at accuracy `η`. It does not depend on `q`.

The constants of the older theorem with explicit constants for expanders are in
`Misc/Designs/StrongKDesign/RandomEdge/ExpanderStatement.lean`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The edges of `G`, each once, oriented from the smaller site (same body as `gEdges`). -/
def reEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Edge n) :=
  Finset.univ.filter fun e => e.1.1 < e.1.2 ∧ G.Adj e.1.1 e.1.2

/-- The number of edges of `G`. -/
def reE {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ := (reEdges G).card

/-- The uniform weight on the ordered edges of `G`: `1/(2E)` on each of the `2E` ordered adjacent pairs. -/
def reW {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Edge n → ℝ :=
  fun e => if G.Adj e.1.1 e.1.2 then 1 / (2 * (reE G : ℝ)) else 0

/-- The number of edges of `G` from `A` to its complement. -/
def cutEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) : ℕ :=
  ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card

/-- The size of the smaller side of the cut `A | Aᶜ`, but at most `log (2k)`. -/
def cutCap {n : ℕ} (k : ℕ) (A : Finset (Fin n)) : ℝ :=
  min (min (A.card : ℝ) (Aᶜ.card : ℝ)) (Real.log (2 * k))

/-- Sparsest-cut constant of the uniform ordered-edge weight: `h / (n E)`. -/
def reChat (n E : ℕ) (h : ℝ) : ℝ := h / ((n : ℝ) * (E : ℝ))

/-- Gates of one strong 2-design block at accuracy `η`, from the edge boundaries. The count is the same for every
local dimension. -/
def reT2 (n _q E : ℕ) (h η : ℝ) : ℕ := ⌈34 * ((E : ℝ) / h) * Real.log (2 * n / η)⌉₊

end StrongKDesign

end
