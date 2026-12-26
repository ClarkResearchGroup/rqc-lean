import Designs.TwoCopies.ConflictCounts.WallCostStatement
import Designs.TwoCopies.MeasurableError.Statement

/-!
# Strong 2-designs on the hypercube: statements

Note: `Designs/TwoCopies/note/theorem_v.md` (2026-11-24), Section 4c (Lemma C(d)). This file imports only Mathlib
(through
the Statement files `Designs/TwoCopies/ConflictCounts/WallCostStatement.lean` and
`Designs/TwoCopies/MeasurableError/Statement.lean`) and is an audit surface; the proofs are in `HypercubeWall.lean`.

## Main statements

* `hcLayer`, `hcBlock`: layer `i` of the hypercube on `2^d` sites, and one layer per dimension in a given order.
* `HypercubeWall` (Lemma C(d)): on `2^d` sites, one layer per dimension in any order has wall cost
  `≥ min(|A|, 2^d − |A|)`.

The strong 2-design on the hypercube is `twoDesignHypercube`
(`Designs/Strong/Additive/SecondMoments/Architectures.lean`); the statements from the expansion bound
(`StrongDesignHypercube`) are in `Misc/Designs/Sharpenings/HypercubeStatement.lean`.
-/

noncomputable section

namespace StrongDesign

section TheoremV

open Real

/-- Layer `i` of the hypercube on `2^d` sites: the gates `(x, x + 2^i)` for the `x` with bit `i` equal to `0`. -/
def hcLayer (d i : ℕ) : List (Edge (2 ^ d)) :=
  (List.finRange (2 ^ d)).filterMap fun x =>
    if h : ¬ x.val.testBit i ∧ x.val + 2 ^ i < 2 ^ d then
      some ⟨(x, ⟨x.val + 2 ^ i, h.2⟩), Fin.ne_of_val_ne (by simp)⟩
    else none

/-- A hypercube block: one layer per dimension, in the order `σ`. -/
def hcBlock (d : ℕ) (σ : Equiv.Perm (Fin d)) : List (Edge (2 ^ d)) :=
  (List.ofFn fun j : Fin d => hcLayer d (σ j)).flatten

/-- Lemma C(d): a hypercube block has wall cost `≥ min(|A|, 2^d − |A|)`. -/
def HypercubeWall : Prop :=
  ∀ (d : ℕ) (σ : Equiv.Perm (Fin d)) (A : Finset (Fin (2 ^ d))), min A.card (2 ^ d - A.card) ≤ wallCost (hcBlock d σ) A

end TheoremV

end StrongDesign
