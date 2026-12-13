import StrongDesign.MeasurableStatement

/-!
# Strong 2-designs on the hypercube: statements

Note: `StrongDesign/note/theorem_v.md` (2026-11-24), Section 4c (Lemma C(d)). This file imports only Mathlib (through
the Statement files `StrongDesign/TheoremVStatement.lean` and `StrongDesign/MeasurableStatement.lean`) and is an audit
surface; the proofs are in `Architectures/Hypercube/HypercubeWall.lean` and
`Architectures/Hypercube/TheoremVHypercube.lean`.

## Main statements

* `hcLayer`, `hcBlock`: layer `i` of the hypercube on `2^d` sites, and one layer per dimension in a given order.
* `HypercubeWall` (Lemma C(d)): on `2^d` sites, one layer per dimension in any order has wall cost
  `≥ min(|A|, 2^d − |A|)`.
* `StrongDesignHypercube`: `R ≥ 4(1 + m₀)/c (2 log n + log(n/ε))` hypercube blocks (and `R ≥ sameTypeCount`) give
  advantage `≤ ε` for every two-query experiment (the case `h = 1` of `StrongDesignExpansion`).
* `StrongDesignHypercubeMeas`: the same hypotheses give measurable error `≤ ε` (`MeasErrLe`).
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

/-- Strong 2-design on the hypercube: `R` hypercube blocks (any order of the dimensions in each),
`R ≥ 4(1 + m₀)/c (2 log n + log(n/ε))` and `R ≥ sameTypeCount n q ε`, `n = 2^d`. -/
def StrongDesignHypercube : Prop :=
  ∀ (d q : ℕ) [NeZero q] (L R : ℕ) (S : Fin L → Edge (2 ^ d)) (ε : ℝ), 1 ≤ d → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R (fun B => ∃ σ : Equiv.Perm (Fin d), B = hcBlock d σ) →
    4 * (1 + m0U q 1) / cU q 1 * (2 * Real.log ((2 : ℝ) ^ d) + Real.log ((2 : ℝ) ^ d / ε)) ≤ R →
    sameTypeCount (2 ^ d) q ε ≤ R →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment (2 ^ d) q α), advantage S Q₁ Q₂ x ≤ ε

end TheoremV

section Meas

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

/-- `StrongDesignHypercube` in measurable error. -/
def StrongDesignHypercubeMeas : Prop :=
  ∀ (d q : ℕ) [NeZero q] (L R : ℕ) (S : Fin L → Edge (2 ^ d)) (ε : ℝ), 1 ≤ d → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R (fun B => ∃ σ : Equiv.Perm (Fin d), B = hcBlock d σ) →
    4 * (1 + m0U q 1) / cU q 1 * (2 * Real.log ((2 : ℝ) ^ d) + Real.log ((2 : ℝ) ^ d / ε)) ≤ R →
    sameTypeCount (2 ^ d) q ε ≤ R →
    MeasErrLe (q := q) S ε

end Meas

end StrongDesign
