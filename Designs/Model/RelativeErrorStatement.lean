import Designs.Model.ErrorStatement

/-!
# Relative error of an ensemble of unitaries: definitions

This file imports only Mathlib (through `ErrorStatement.lean`) and is part of the audit surface. It has definitions
only.

An ensemble of unitaries on `n` sites of dimension `q` is given by its expectation functional `μ : Avg n q`
(`ErrorStatement.lean`): the law of a fixed circuit (`lawAvg S`), of a circuit with random schedule (`randLaw q X`),
of random edges (`iidLawW n q w T`) or Haar (`haarLaw`). The sector `(p, p')` is the representation
`R(U) = U^{⊗p} ⊗ Ū^{⊗p'}` (`parRep p p' U`), and the twirl of `μ` in this sector is the channel `X ↦ E_μ R(U) X R(U)†`.
Relative error compares it with the twirl of Haar in the completely positive order, which is the positive semidefinite
(PSD) order of the Choi matrices.

## Main definitions

* `cAvg μ`: the expectation of a complex function, `μ` applied to the real and to the imaginary part.
* `secChoi p p' avg`: the matrix `J[s, s'] = avg (U ↦ R(U)_s · conj R(U)_{s'})`, the Choi matrix of the twirl in the
  sector `(p, p')`, where `s = (row, column)` and `avg` is a complex expectation. The one of `μ` is
  `secChoi p p' (cAvg μ)`.
* `SecRelUpper μ p p' C`, `SecRelLower μ p p' c`: `J_μ ≤ C · J_Haar`, resp. `c · J_Haar ≤ J_μ`, in PSD order, in the
  sector `(p, p')`.
* `WeakRelLe μ k ε`: weak relative error `ε` of order `k`, `(1 − ε) J_Haar ≤ J_μ ≤ (1 + ε) J_Haar` in the sectors
  `(t, 0)`, `t ≤ k` (copies of `U` only).
* `StrongRelLe μ k ε`: strong relative error `ε` of order `k`, the same in all sectors `(p, p')` with `p + p' ≤ k`.

The theorems on relative error in `Designs/Strong/`, `Designs/Weak/` and `Designs/LowerBounds/` are stated with these definitions.
The equivalence with the other forms of relative error in the repository, among them the order of the two-copy channels
on all positive inputs with a reference system, is proved in `Designs/Operational/RelativeForms.lean`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## The Choi matrix of a sector -/

/-- The average of a complex function of `U` for the ensemble `μ`: `μ` applied to the real and imaginary parts. -/
def cAvg (μ : Avg n q) (F : Matrix (Reg n q) (Reg n q) ℂ → ℂ) : ℂ :=
  ⟨μ fun U => (F U).re, μ fun U => (F U).im⟩

/-- The Choi matrix of the twirl `X ↦ avg R(U) X R(U)†` with `R(U) = U^{⊗p} ⊗ Ū^{⊗p'}`, for an ensemble given by its
complex expectation `avg`. The indices are pairs (row, column) of `R(U)`. -/
def secChoi (p p' : ℕ) (avg : (Matrix (Reg n q) (Reg n q) ℂ → ℂ) → ℂ) :
    Matrix (PReg n q p p' × PReg n q p p') (PReg n q p p' × PReg n q p p') ℂ :=
  Matrix.of fun s s' => avg fun U => parRep p p' U s.1 s.2 * star (parRep p p' U s'.1 s'.2)

/-! ## Bounds by a multiple of Haar in one sector -/

/-- In the sector `(p, p')` the twirl of `μ` is at most `C` times that of Haar, in completely positive order. -/
def SecRelUpper (μ : Avg n q) (p p' : ℕ) (C : ℝ) : Prop :=
  ((C : ℂ) • secChoi p p' (cAvg (haarLaw : Avg n q)) - secChoi p p' (cAvg μ)).PosSemidef

/-- In the sector `(p, p')` the twirl of `μ` is at least `c` times that of Haar, in completely positive order. -/
def SecRelLower (μ : Avg n q) (p p' : ℕ) (c : ℝ) : Prop :=
  (secChoi p p' (cAvg μ) - (c : ℂ) • secChoi p p' (cAvg (haarLaw : Avg n q))).PosSemidef

/-! ## Weak and strong relative error -/

/-- **Weak relative error `ε` of order `k`**: for every `t ≤ k` the twirl by `U^{⊗t}` lies between `1 − ε` and `1 + ε`
times that of Haar, in completely positive order. -/
def WeakRelLe (μ : Avg n q) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ t ≤ k, SecRelLower μ t 0 (1 - ε) ∧ SecRelUpper μ t 0 (1 + ε)

/-- **Strong relative error `ε` of order `k`**: for all `p + p' ≤ k` the twirl by `U^{⊗p} ⊗ Ū^{⊗p'}` lies between
`1 − ε` and `1 + ε` times that of Haar, in completely positive order. -/
def StrongRelLe (μ : Avg n q) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ p p' : ℕ, p + p' ≤ k → SecRelLower μ p p' (1 - ε) ∧ SecRelUpper μ p p' (1 + ε)

end StrongKDesign

end
