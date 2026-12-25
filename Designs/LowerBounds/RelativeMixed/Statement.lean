import StrongKDesign.RandomSchedule.LawStatement
import StrongKDesign.RandomEdge.WeakStatement
import StrongKDesign.RelErrorStatement

/-!
# Relative error with one forward and one conjugate query forces order `n` gates across every cut: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface. The proofs
are in `LowerBounds/RelativeMixed/Proof.lean`.

## The hypothesis

`R(U) = U ⊗ Ū` (`parRep 1 1 U`, `StrongKDesign/Defs.lean`) is one copy of `U` and one copy of its entrywise complex
conjugate. For an ensemble `μ`, `mixedChoi μ` is the Choi matrix of the channel `Y ↦ 𝔼_μ R(U) Y R(U)ᴴ`. The only
hypothesis of the results is `MixedRelLe μ C`: `mixedChoi μ ≤ C · mixedChoi Haar` in the positive semidefinite
order. This is one half (the upper bound) of relative error `C − 1` in the sector with one copy of `U` and one of `Ū`:
it is `SecRelUpper μ 1 1 C` of `StrongKDesign/RelErrorStatement.lean` (`mixedRelLe_iff_secRelUpper`,
`LowerBounds/RelErrorForms.lean`). The average `cAvg μ` of a complex function is defined there.

## Notation

`n` sites of dimension `q ≥ 2`, `Q = q²`. `X` is a random schedule (a finitely supported random list of two-site
gates), and `randLaw q X` is the law of its circuit with independent Haar gates. For a set `A` of sites,
`cutGates A S` is the number of gates of the list `S` with exactly one end in `A`.

## Main statements

* `MixedCutBound`: `𝔼_X (Q+1)^(−cutGates A) ≤ C (Q^|A| − 1)/(Q^n − 1)` for every nonempty proper `A`.
* `MixedFixedBound`: a fixed circuit has at least `((n−1) log Q − log C)/log(Q+1)` gates at every site, hence at least
  `n/2` times this number of gates.
* `MixedRandomBound`: for every random schedule the same bound holds for the expected number of gates at each site, and
  `n/2` times it bounds the expected number of gates.
* `MixedIidBound`: for `T` independent edges with law `w` and a cut `A` of least weight `c`,
  `n log q − log C ≤ 3 c T` when `n ≥ 3`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Relative error for one copy of `U` and one of `Ū` -/

/-- Row or column index of the Choi matrix: an output and an input basis label of `U ⊗ Ū`. -/
abbrev MixedIdx (n q : ℕ) := PReg n q 1 1 × PReg n q 1 1

/-- The Choi matrix of `Y ↦ 𝔼_μ R(U) Y R(U)ᴴ` with `R(U) = U ⊗ Ū`: the entry at `(k, l)` is
`𝔼_μ [R(U)_k · conj (R(U)_l)]`. -/
def mixedChoi (μ : Avg n q) : Matrix (MixedIdx n q) (MixedIdx n q) ℂ :=
  Matrix.of fun k l => cAvg μ fun U => parRep 1 1 U k.1 k.2 * star (parRep 1 1 U l.1 l.2)

/-- The channel of `U ⊗ Ū` for `μ` is at most `C` times the Haar one in completely positive order:
`mixedChoi μ ≤ C · mixedChoi haarLaw` in the positive semidefinite order. -/
def MixedRelLe (μ : Avg n q) (C : ℝ) : Prop :=
  ((C : ℂ) • mixedChoi (haarLaw : Avg n q) - mixedChoi μ).PosSemidef

/-! ## Counting gates -/

/-- The number of gates of the list `S` with exactly one end in `A`. -/
def cutGates (A : Finset (Fin n)) (S : List (Edge n)) : ℕ := S.countP fun e => decide (¬(e.1.1 ∈ A ↔ e.1.2 ∈ A))

/-- The number of gates of the list `S` that act on the site `v`. -/
def siteGates (v : Fin n) (S : List (Edge n)) : ℕ := S.countP fun e => decide (e.1.1 = v ∨ e.1.2 = v)

/-- The number of gates per site that the bounds require: `((n−1) log q² − log C)/log(q²+1)`. -/
def mixedGateBound (n q : ℕ) (C : ℝ) : ℝ :=
  (((n : ℝ) - 1) * Real.log ((q : ℝ) ^ 2) - Real.log C) / Real.log ((q : ℝ) ^ 2 + 1)

/-- The weight of the cut `A` for the edge weights `w`: the total weight of the pairs with exactly one end in `A`. -/
def edgeCutWeight (w : Edge n → ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ e : Edge n, if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then 0 else w e

/-! ## Statements -/

/-- **Every cut is crossed.** With `Q = q²`, if the channel of `U ⊗ Ū` of the random circuit `X` is at most `C` times
the Haar one, then `𝔼_X (Q+1)^(−t_A) ≤ C (Q^|A| − 1)/(Q^n − 1)` for every nonempty proper set `A`, where `t_A` is the
number of gates across `A`. -/
def MixedCutBound : Prop :=
  ∀ (n q : ℕ), 2 ≤ q → ∀ (X : RandomSchedule n) (C : ℝ), MixedRelLe (randLaw q X) C →
    ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ →
      X.mean (fun S => ((((q : ℝ) ^ 2 + 1) ^ cutGates A S))⁻¹) ≤
        C * ((((q : ℝ) ^ 2) ^ A.card - 1) / (((q : ℝ) ^ 2) ^ n - 1))

/-- **Fixed circuits.** Every site carries at least `((n−1) log q² − log C)/log(q²+1)` gates, and the circuit has at
least `n/2` times this number of gates. -/
def MixedFixedBound : Prop :=
  ∀ (n q L : ℕ), 2 ≤ q → 2 ≤ n → ∀ (S : Fin L → Edge n) (C : ℝ), MixedRelLe (lawAvg (q := q) S) C →
    (∀ v : Fin n, mixedGateBound n q C ≤ siteGates v (List.ofFn S)) ∧ (n : ℝ) / 2 * mixedGateBound n q C ≤ L

/-- **Random circuits.** The expected number of gates at every site is at least
`((n−1) log q² − log C)/log(q²+1)`, and the expected number of gates is at least `n/2` times this. -/
def MixedRandomBound : Prop :=
  ∀ (n q : ℕ), 2 ≤ q → 2 ≤ n → ∀ (X : RandomSchedule n) (C : ℝ), MixedRelLe (randLaw q X) C →
    (∀ v : Fin n, mixedGateBound n q C ≤ X.mean fun S => (siteGates v S : ℝ)) ∧
      (n : ℝ) / 2 * mixedGateBound n q C ≤ X.mean fun S => (S.length : ℝ)

/-- **Independent random edges.** `w` is a probability vector on ordered pairs of distinct sites and `A` a nonempty
proper set of least cut weight `c`. If `T` independent edges drawn from `w` satisfy the hypothesis with constant `C`
and `n ≥ 3`, then `n log q − log C ≤ 3 c T`. -/
def MixedIidBound : Prop :=
  ∀ (n q T : ℕ), 2 ≤ q → 3 ≤ n → ∀ (w : Edge n → ℝ), (∀ e, 0 ≤ w e) → ∑ e, w e = 1 →
    ∀ (C : ℝ), MixedRelLe (iidLawW n q w T) C → ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ →
      (∀ B : Finset (Fin n), B.Nonempty → B ≠ Finset.univ → edgeCutWeight w A ≤ edgeCutWeight w B) →
        (n : ℝ) * Real.log q - Real.log C ≤ 3 * edgeCutWeight w A * T

end StrongKDesign

end
