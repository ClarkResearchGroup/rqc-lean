import StrongDesign.ExpanderDefs
import StrongKDesign.Rows.Statement
import StrongKDesign.Middle.PathGap
import StrongKDesign.MiddleArbPinchStatement
import StrongKDesign.ArbStatement

/-!
# Single-log strong `k`-designs on bounded-degree expanders for graph-window schedules: constants

Notes: `Notes/wip/witness/single_log_expander.md` (with its referee report and `errata.md`), `mixed_constant.md`
(Theorem M and its lemmas) and `expander_theorem.md` (Theorem B); the Lean form of the argument is section 2 of
`Notes/wip/witness/expander_blueprint.md` ("The mathematics in the form the Lean files prove"). This file imports only
Mathlib (through the Statement files `StrongDesign/ExpanderDefs.lean`, `StrongKDesign/Rows/Statement.lean`,
`StrongKDesign/Middle/PathGap.lean`, `StrongKDesign/MiddleArbPinchStatement.lean`, `StrongKDesign/ArbStatement.lean`
and those they import) and is part of the audit surface. It holds the definitions that the general cell machinery
(`StrongKDesign/Cells/`, `StrongKDesign/RandomEdgeExp/`) uses. The headline Props `MiddleGraphGapS`,
`ExpanderGraphKGapS`, `ExpanderGraphKGapAll` and their window counts `sleRstar`, `sleRmid` are in
`Architectures/Expander/ExpanderSingleLogStatement.lean`; the proofs are in
`Architectures/Expander/ExpanderSingleLogFree.lean`.

A *graph window* of a graph `G` (`GraphWin G g`) is a `g`-sweep (`IsGSweep g`) in which every edge of `G` is a gate,
in either orientation. A schedule is counted in disjoint consecutive graph windows (`HasWindows`), extra gates allowed
before, between and after them. Every gate is an independent Haar gate on `U(q²)`; errors are in the half norm
(`SErrLe`). No path-gap hypothesis is needed (`pathGap_pos`).

## Constants

With `P = ⌊k²/4⌋` (`sleP`), the sites are cut into cells of `m₀` or `m₀ + 1` sites, `m₀ = sleM0 q k d` the least
`m` with the cell condition `SleCellCond q k d m` (`2 ≤ m`, `2k ≤ q^m`, `32 P (m+1) d ≤ q^{2m}`,
`(8 ((m+1)d)² P)^P ≤ q^{2m}`), capped at the explicit `sleM0Bound k d`, at which the condition holds. With
`m₁ = m₀ + 1`, `d_c = m₁ d`, `x̄ = 2P/q^{2m₀}`, `κ = x̄/(1 − x̄)`, `1/t = q^{2m₁}`, `ω = 2P q²`:

## Main definitions

* `GraphWin G g`: a graph window; `sleWallH d h`: its wall expansion.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- A graph window: a `g`-sweep in which every edge of `G` is a gate, in either orientation. -/
def GraphWin {n : ℕ} (G : SimpleGraph (Fin n)) (g : ℕ) (B : List (Edge n)) : Prop :=
  IsGSweep g B ∧ ∀ u v, G.Adj u v → ∃ e ∈ B, edgeSym e = s(u, v)

end StrongKDesign

end
