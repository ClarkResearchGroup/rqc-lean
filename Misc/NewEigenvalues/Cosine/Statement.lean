import Mathlib

/-!
# Cosines, projectors and the dual-unitary limit of the `[(3k)², k⁶]` shifts (note §7.3–7.4): statements

Note: `NewEigenvalues/note/main.tex`, Lemmas 7.5, 7.6 (layer A) and Corollary 7.7 (layer B, modulo
(I4)). This file imports only Mathlib and is the audit surface. Proofs are in
`Misc/NewEigenvalues/Cosine/Proof.lean`.

## Main definitions

* `cosDensity θ = (4/π) sin² θ` on `[0, π/2]` (the law of `θ` under `ν`).
* `projL P = P 0 - (1/2)(P 2 + P (-2))` for a family `P : ℤ → Matrix` (absent terms are `0`).
* `duTransfer n s P θ = (-1)^n Σ_{κ ∈ s} cos(κθ) P κ`, the transfer on the dual-unitary line
  ((I4)(iii)).

## Main statements

* `CosMoment` (Lemma 7.5): `E cos(κθ) = 1, -1/2, 0` for even `κ = 0`, `κ = ±2`, `|κ| ≥ 4`.
* `CosSqLaw` (Lemma 7.5): `cos² θ` has density `(2/π) y^{-1/2} (1-y)^{1/2}`.
* `ProjSpec` (Lemma 7.6): `-1/2 ≤ L ≤ 1` and `spec L ⊆ [-1/2, 1]`.
* `CorXiMean`, `CorXiBounds` (Corollary 7.7): `E_ν T = (-1)^n L`, and the eigenvalues of
  `(3/2) E_ν T` lie in `[-3/4, 3/2]` (even `n`) resp. `[-3/2, 3/4]` (odd `n`). Input (I4)(i),(ii) (that
  the limits `c_δ` are the eigenvalues of `(3/2) E_ν T`) is not formalized; these are the statements
  about `E_ν T` that the corollary derives from it.
-/

open MeasureTheory Real Matrix
open scoped ComplexOrder

noncomputable section

namespace NewEigenvalues

/-- The density `(4/π) sin² θ` on `[0, π/2]`. -/
def cosDensity (θ : ℝ) : ℝ := 4 / π * Real.sin θ ^ 2

/-- Lemma 7.5: cosine moments for even `κ`. -/
def CosMoment : Prop :=
  ∀ κ : ℤ, Even κ →
    ∫ θ in (0 : ℝ)..(π / 2), Real.cos (κ * θ) * cosDensity θ =
      if κ = 0 then 1 else if κ = 2 ∨ κ = -2 then -1 / 2 else 0

/-- Lemma 7.5: `cos² θ ∼ Beta(1/2, 3/2)`, tested against continuous functions. -/
def CosSqLaw : Prop :=
  ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 1) →
    ∫ θ in (0 : ℝ)..(π / 2), g (Real.cos θ ^ 2) * cosDensity θ =
      ∫ y in (0 : ℝ)..1, g y * (2 / π * y ^ (-(1 / 2 : ℝ)) * (1 - y) ^ (1 / 2 : ℝ))

/-- `L = P₀ - (P₂ + P₋₂)/2`. -/
def projL {d : ℕ} (P : ℤ → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  P 0 - (1 / 2 : ℂ) • (P 2 + P (-2))

/-- Lemma 7.6: for a resolution of the identity into positive semidefinite `P κ`, `κ ∈ s`,
`-1/2 ≤ L ≤ 1` and the eigenvalues of `L` lie in `[-1/2, 1]`. -/
def ProjSpec : Prop :=
  ∀ (d : ℕ) (s : Finset ℤ) (P : ℤ → Matrix (Fin d) (Fin d) ℂ),
    (∀ κ, (P κ).PosSemidef) → (∀ κ ∉ s, P κ = 0) → ∑ κ ∈ s, P κ = 1 →
      (projL P + (1 / 2 : ℂ) • 1).PosSemidef ∧ (1 - projL P).PosSemidef ∧
      ∃ hL : (projL P).IsHermitian, ∀ i, hL.eigenvalues i ∈ Set.Icc (-1 / 2 : ℝ) 1

/-- The transfer `T(θ) = (-1)^n Σ_κ P_κ cos κθ` on the dual-unitary line ((I4)(iii)). -/
def duTransfer {d : ℕ} (n : ℕ) (s : Finset ℤ) (P : ℤ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (-1 : ℂ) ^ n • ∑ κ ∈ s, (Real.cos (κ * θ) : ℂ) • P κ

/-- Corollary 7.7, first step: `E_ν T = (-1)^n L` when only even `κ` occur. -/
def CorXiMean : Prop :=
  ∀ (d n : ℕ) (s : Finset ℤ) (P : ℤ → Matrix (Fin d) (Fin d) ℂ),
    (∀ κ ∈ s, Even κ) → (∀ κ ∉ s, P κ = 0) →
      (fun i j => ∫ θ in (0 : ℝ)..(π / 2), duTransfer n s P θ i j * (cosDensity θ : ℂ)) =
        (-1 : ℂ) ^ n • projL P

/-- Corollary 7.7: the eigenvalues of `(3/2)(-1)^n L` lie in `[-3/4, 3/2]` for even `n` and in
`[-3/2, 3/4]` for odd `n`. -/
def CorXiBounds : Prop :=
  ∀ (d n : ℕ) (s : Finset ℤ) (P : ℤ → Matrix (Fin d) (Fin d) ℂ),
    (∀ κ, (P κ).PosSemidef) → (∀ κ ∉ s, P κ = 0) → ∑ κ ∈ s, P κ = 1 →
      ∃ hc : (((3 / 2 : ℂ) * (-1) ^ n) • projL P).IsHermitian, ∀ i,
        hc.eigenvalues i ∈
          Set.Icc (if Even n then (-3 / 4 : ℝ) else -3 / 2) (if Even n then (3 / 2 : ℝ) else 3 / 4)

end NewEigenvalues
