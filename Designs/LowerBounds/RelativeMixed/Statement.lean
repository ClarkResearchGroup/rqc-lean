import Designs.Model.RandomEdgeStatement
import Designs.Model.RandomScheduleStatement
import Designs.Model.RelativeErrorStatement
import Results.LowerBounds.RelativeError

/-!
# Relative error with one forward and one conjugate query forces order `n` gates across every cut: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface. The proofs
are in `Proof.lean`.

## The hypothesis

`R(U) = U ⊗ Ū` (`parRep 1 1 U`, `Designs/Model/ErrorStatement.lean`) is one copy of `U` and one copy of its entrywise
complex
conjugate. The only hypothesis of the results is `SecRelUpper μ 1 1 C` (`Designs/Model/RelativeErrorStatement.lean`):
for the ensemble `μ` the channel `Y ↦ 𝔼_μ R(U) Y R(U)ᴴ` is at most `C` times that of Haar in the completely positive
order. This is one half (the upper bound) of relative error `C − 1` in the sector with one copy of `U` and one of `Ū`.
Strong relative error `ε` of order `k ≥ 2` (`StrongRelLe μ k ε`) implies it with `C = 1 + ε`.

## Notation

`n` sites of dimension `q ≥ 2`, `Q = q²`. `X` is a random schedule (a finitely supported random list of two-site
gates), and `randLaw q X` is the law of its circuit with independent Haar gates. For a set `A` of sites,
`cutGates A S` is the number of gates of the list `S` with exactly one end in `A`.

## Main statements

* `MixedCutBound`: `𝔼_X (Q+1)^(−cutGates A) ≤ C (Q^|A| − 1)/(Q^n − 1)` for every nonempty proper `A`.
* `MixedIidBound`: for `T` independent edges with law `w` and a cut `A` of least weight `c`,
  `n log q − log C ≤ 3 c T` when `n ≥ 3`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-! ## Counting gates -/

/-- The number of gates of the list `S` with exactly one end in `A`. -/
def cutGates (A : Finset (Fin n)) (S : List (Edge n)) : ℕ := S.countP fun e => decide (¬(e.1.1 ∈ A ↔ e.1.2 ∈ A))

/-- The weight of the cut `A` for the edge weights `w`: the total weight of the pairs with exactly one end in `A`. -/
def edgeCutWeight (w : Edge n → ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ e : Edge n, if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then 0 else w e

/-! ## Statements -/

/-- **Every cut is crossed.** With `Q = q²`, if the channel of `U ⊗ Ū` of the random circuit `X` is at most `C` times
the Haar one, then `𝔼_X (Q+1)^(−t_A) ≤ C (Q^|A| − 1)/(Q^n − 1)` for every nonempty proper set `A`, where `t_A` is the
number of gates across `A`. -/
def MixedCutBound : Prop :=
  ∀ (n q : ℕ), 2 ≤ q → ∀ (X : RandomSchedule n) (C : ℝ), SecRelUpper (randLaw q X) 1 1 C →
    ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ →
      X.mean (fun S => ((((q : ℝ) ^ 2 + 1) ^ cutGates A S))⁻¹) ≤
        C * ((((q : ℝ) ^ 2) ^ A.card - 1) / (((q : ℝ) ^ 2) ^ n - 1))

/-- **Independent random edges.** `w` is a probability vector on ordered pairs of distinct sites and `A` a nonempty
proper set of least cut weight `c`. If `T` independent edges drawn from `w` satisfy the hypothesis with constant `C`
and `n ≥ 3`, then `n log q − log C ≤ 3 c T`. -/
def MixedIidBound : Prop :=
  ∀ (n q T : ℕ), 2 ≤ q → 3 ≤ n → ∀ (w : Edge n → ℝ), (∀ e, 0 ≤ w e) → ∑ e, w e = 1 →
    ∀ (C : ℝ), SecRelUpper (iidLawW n q w T) 1 1 C → ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ →
      (∀ B : Finset (Fin n), B.Nonempty → B ≠ Finset.univ → edgeCutWeight w A ≤ edgeCutWeight w B) →
        (n : ℝ) * Real.log q - Real.log C ≤ 3 * edgeCutWeight w A * T

end StrongKDesign

end
