import Misc.Designs.StrongKDesign.RandomEdge.Annealed.Base
import Designs.KCopies.Averages.RandomEdge

/-!
# Domination of the uniform entropy production by a gate law

`GDomLe n q k w C`: in every sector `(p, p')` with `p + p' ≤ k` and for every positive definite state `ρ` of trace
one, the entropy produced by one gate on a uniformly random pair is at most `C` times the entropy produced by one
gate drawn from `w`: `gAvg ρ ≤ C · gAvgW w ρ`. Every static inequality of the all-to-all single-log proof
(`x ≤ c · gAvg + β`) then holds for `w` with `c` replaced by `C c`.

## Main definitions

* `GDomLe`: the domination hypothesis.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open scoped ComplexOrder

/-- The uniform entropy production is at most `C` times the production of a gate drawn from `w`, in every sector
`p + p' ≤ k`, for positive definite states of trace one. -/
def GDomLe (n q k : ℕ) (w : Edge n → ℝ) (C : ℝ) : Prop :=
  ∀ (p p' : ℕ), p + p' ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α]
    (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ), ρ.PosDef → ρ.trace.re = 1 →
      gAvg (n := n) (q := q) p p' α ρ ≤ C * gAvgW (n := n) (q := q) p p' α w ρ

end StrongKDesign

end
