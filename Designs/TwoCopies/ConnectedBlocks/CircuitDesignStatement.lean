import Designs.TwoCopies.ConnectedBlocks.EquilibrationStatement
import ExactEntropy.Statement

/-!
# Random circuits form relative-error unitary 2-designs: statement

Audit surface for the circuit-level theorem. Imports only the statement of the classical chain and
`ExactEntropy/Statement.lean`, whose `U d` and `haar` are the unitary group and its Haar measure.

A circuit on `n` qudits of integer dimension `q` has one independent Haar-random gate on `U(q²)` for
each pair of the schedule. For a finite ancilla `R`, its second moment is
`X ↦ 𝔼[(C ⊗ C ⊗ 1) X (C ⊗ C ⊗ 1)†]`. The theorem compares this with the same map for a Haar-random
`C ∈ U(qⁿ)`, in the positive semidefinite order for every ancilla, which is the completely positive
order of the usual definition of a relative-error design.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace BlockEquilibration

open ExactEntropyStatement

variable {n q : ℕ}

/-- Computational basis states of `n` qudits. -/
abbrev Basis (n q : ℕ) := Fin n → Fin q

/-- The unitary `u ∈ U(q²)` acting on the two sites of `e`, with `e.fst` the first tensor factor,
and the identity on the other sites. -/
def twoSiteGate (e : Gate n) (u : U (q * q)) : Matrix (Basis n q) (Basis n q) ℂ := fun x y =>
  if ∀ k, k ≠ e.fst → k ≠ e.snd → x k = y k then
    (u : Matrix (Fin (q * q)) (Fin (q * q)) ℂ)
      (finProdFinEquiv (x e.fst, x e.snd)) (finProdFinEquiv (y e.fst, y e.snd))
  else 0

/-- The circuit `C = U₁ U₂ ⋯ U_m`, one gate for each entry of the schedule. The head of the list is
the leftmost factor, as in `schedKernel`. Windows are symmetric under reversal, so the theorems hold
for either order of the gates. -/
def circuit (S : List (Gate n)) (u : Fin S.length → U (q * q)) : Matrix (Basis n q) (Basis n q) ℂ :=
  (List.ofFn fun i => twoSiteGate (S.get i) (u i)).prod

/-- A unitary of `U(qⁿ)` as an operator on `n` qudits. -/
def globalUnitary (u : U (q ^ n)) : Matrix (Basis n q) (Basis n q) ℂ :=
  (u : Matrix (Fin (q ^ n)) (Fin (q ^ n)) ℂ).submatrix finFunctionFinEquiv finFunctionFinEquiv

/-- `(C ⊗ C ⊗ 1) X (C ⊗ C ⊗ 1)†`. -/
def twoCopyConj {R : Type} [Fintype R] [DecidableEq R] (C : Matrix (Basis n q) (Basis n q) ℂ)
    (X : Matrix ((Basis n q × Basis n q) × R) ((Basis n q × Basis n q) × R) ℂ) :
    Matrix ((Basis n q × Basis n q) × R) ((Basis n q × Basis n q) × R) ℂ :=
  ((C ⊗ₖ C) ⊗ₖ (1 : Matrix R R ℂ)) * X * ((C ⊗ₖ C) ⊗ₖ (1 : Matrix R R ℂ))ᴴ

/-- The second moment of the random circuit with independent Haar gates. -/
def circuitMoment {R : Type} [Fintype R] [DecidableEq R] (S : List (Gate n))
    (X : Matrix ((Basis n q × Basis n q) × R) ((Basis n q × Basis n q) × R) ℂ) :
    Matrix ((Basis n q × Basis n q) × R) ((Basis n q × Basis n q) × R) ℂ :=
  Matrix.of fun a b => ∫ u, twoCopyConj (circuit S u) X a b
    ∂(Measure.pi fun _ : Fin S.length => (haar : Measure (U (q * q))))

/-- The second moment of a Haar-random unitary on `n` qudits. -/
def haarMoment {R : Type} [Fintype R] [DecidableEq R]
    (X : Matrix ((Basis n q × Basis n q) × R) ((Basis n q × Basis n q) × R) ℂ) :
    Matrix ((Basis n q × Basis n q) × R) ((Basis n q × Basis n q) × R) ℂ :=
  Matrix.of fun a b => ∫ u, twoCopyConj (globalUnitary (n := n) (q := q) u) X a b
    ∂(haar : Measure (U (q ^ n)))

/-- `a · 𝔼_Haar ≼ 𝔼_circuit ≼ b · 𝔼_Haar` in the completely positive order. -/
def MomentBetween (S : List (Gate n)) (a b : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R]
    (X : Matrix ((Basis n q × Basis n q) × R) ((Basis n q × Basis n q) × R) ℂ), X.PosSemidef →
    (circuitMoment (q := q) S X - (a : ℂ) • haarMoment X).PosSemidef ∧
    ((b : ℂ) • haarMoment X - circuitMoment (q := q) S X).PosSemidef

/-- **Circuit form of Theorem 1.** -/
def CircuitTheorem : Prop :=
  ∀ (n q : ℕ) (S : List (Gate n)) (K : ℕ), 2 ≤ n → 2 ≤ q → 1 ≤ K →
    HasDisjointWindows S K → delta n q K < 1 →
    MomentBetween (q := q) S (1 - delta n q K) (1 / (1 - delta n q K))

/-- **Circuit form of Corollary 2**: `log (2n/ε) / log ((q+1)²/(4q))` connected blocks of Haar gates form a
relative-error `ε` approximate unitary 2-design, for every architecture. (`DepthCorollary` is stated with twice the
coefficient of `log (n/ε)`.) -/
def DesignCorollary : Prop :=
  ∀ (n q : ℕ) (ε : ℝ) (S : List (Gate n)), 2 ≤ n → 2 ≤ q → 0 < ε → ε ≤ 1 →
    Real.log (2 * n / ε) / Real.log (((q : ℝ) + 1) ^ 2 / (4 * q)) ≤ windowNumber S →
    MomentBetween (q := q) S (1 - ε) (1 + ε)

end BlockEquilibration
