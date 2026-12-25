import Mathlib

/-!
# The realignment variable `ξ` and its moments (note §7.1–7.2): statements

Note: `NewEigenvalues/note/main.tex`, Definition 7.1 and the facts after it (layer A), Theorem 7.2
and Prop. 7.3 (layer B, modulo (I3) and the computer check), Conjecture 7.4 (equivalent forms).
This file imports only Mathlib and is the audit surface. Proofs are in `Misc/NewEigenvalues/Xi/Proof.lean`.

## Main definitions

* `realign U`, with `realign U (a,c) (b,d) = U (a,b) (c,d)`, and `xi U = det (realign U) / det U`
  for `U` on `ℂ² ⊗ ℂ²` (index type `Fin 2 × Fin 2`).

## Main statements

* `RealignLocal`, `XiLocalInvariant`: `R((u₁⊗u₂)U(v₁⊗v₂)) = (u₁⊗v₁ᵀ) R(U) (u₂ᵀ⊗v₂)`, so `ξ` is
  invariant under local gates and phases.
* `XiAbsLe`: `|ξ(U)| ≤ 1` for unitary `U`.
* `XiFromTauSum`, `XiMomentsOfTau`, `XiHaarMoments` (Prop. 7.3, layer-A step): the moments
  `E τ^{2i} = 3/((2i+1)(2i+3))`, odd moments `0`, of `τ = 2ξ - 1` give `E ξ^j = 6/((j+2)(j+3))`
  (for all `j`, given those of `τ` up to order `j`).
* `XiEigenForm` (Prop. 7.3): `E ξ^{2k} = 6/((2k+2)(2k+3)) = 54/((t+6)(t+9))` at `t = 6k`.
* `TauLawMoment`, `Beta22Moment` (Conjecture 7.4, equivalent forms): `τ` of density `(3/4)(1-τ²)`
  on `[-1,1]` has these moments, and `Beta(2,2)` has the moments `6/((j+2)(j+3))`.
-/

open MeasureTheory Matrix
open scoped Kronecker

noncomputable section

namespace NewEigenvalues

/-- The realignment `R(U)_{(ac),(bd)} = U_{(ab),(cd)}`. -/
def realign (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun r c => U (r.1, c.1) (r.2, c.2)

/-- `ξ(U) = det R(U) / det U`. -/
def xi (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℂ := (realign U).det / U.det

/-- Realignment of a locally dressed gate. -/
def RealignLocal : Prop :=
  ∀ (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (u₁ u₂ v₁ v₂ : Matrix (Fin 2) (Fin 2) ℂ),
    realign ((u₁ ⊗ₖ u₂) * U * (v₁ ⊗ₖ v₂)) = (u₁ ⊗ₖ v₁ᵀ) * realign U * (u₂ᵀ ⊗ₖ v₂)

/-- `ξ` is invariant under `U ↦ e^{iφ}(u₁⊗u₂)U(v₁⊗v₂)` (any invertible local factors and nonzero
scalar). -/
def XiLocalInvariant : Prop :=
  ∀ (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (u₁ u₂ v₁ v₂ : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ),
    u₁.det ≠ 0 → u₂.det ≠ 0 → v₁.det ≠ 0 → v₂.det ≠ 0 → c ≠ 0 →
      xi (c • ((u₁ ⊗ₖ u₂) * U * (v₁ ⊗ₖ v₂))) = xi U

/-- `|ξ(U)| ≤ 1` for unitary `U`. -/
def XiAbsLe : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ, ‖xi U‖ ≤ 1

/-- The binomial identity behind `E ξ^j = 2^{-j} Σ_i C(j,2i) E τ^{2i}`. -/
def XiFromTauSum : Prop :=
  ∀ j : ℕ,
    (∑ i ∈ Finset.range (j / 2 + 1),
        (j.choose (2 * i) : ℝ) * (3 / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3)))) / 2 ^ j =
      6 / (((j : ℝ) + 2) * ((j : ℝ) + 3))

/-- Prop. 7.3, layer-A step: for any law `μ` of `ξ` on the closed unit disc whose `τ = 2ξ-1` has
the moments of the conjecture up to order `2K`, the moments of `ξ` up to order `2K` are
`6/((j+2)(j+3))`. With `K = 20` (computer-checked, given the COE reduction) this is `j ≤ 40`. -/
def XiMomentsOfTau : Prop :=
  ∀ (μ : Measure ℂ) [IsProbabilityMeasure μ] (K : ℕ),
    (∀ᵐ z ∂μ, ‖z‖ ≤ 1) →
    (∀ m ≤ 2 * K, ∫ z, (2 * z - 1) ^ m ∂μ =
        if Even m then (3 / (((m : ℂ) + 1) * ((m : ℂ) + 3))) else 0) →
      ∀ j ≤ 2 * K, ∫ z, z ^ j ∂μ = 6 / (((j : ℂ) + 2) * ((j : ℂ) + 3))

/-- Prop. 7.3 for a law `ν` of `U` on `U(4)` (e.g. Haar): the `τ`-moments `E_ν (2ξ(U) - 1)^m` up to
order `2K` (computer-checked for Haar, `K = 20`, given the COE reduction) give `E_ν ξ(U)^j` up to
order `2K`. -/
def XiHaarMoments : Prop :=
  ∀ (ν : Measure (Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)) [IsProbabilityMeasure ν] (K : ℕ),
    (∀ m ≤ 2 * K, ∫ U, (2 * xi (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - 1) ^ m ∂ν =
        if Even m then (3 / (((m : ℂ) + 1) * ((m : ℂ) + 3))) else 0) →
      ∀ j ≤ 2 * K, ∫ U, xi (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ^ j ∂ν =
        6 / (((j : ℂ) + 2) * ((j : ℂ) + 3))

/-- Prop. 7.3, the arithmetic step only: `6/((2k+2)(2k+3)) = 54/((t+6)(t+9))` at `t = 6k`. -/
def XiEigenForm : Prop :=
  ∀ k : ℕ, (6 : ℝ) / ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3)) =
    54 / ((6 * (k : ℝ) + 6) * (6 * (k : ℝ) + 9))

/-- Conjecture 7.4: the even moments of the density `(3/4)(1-τ²)` on `[-1,1]`; odd moments vanish. -/
def TauLawMoment : Prop :=
  ∀ m : ℕ, ∫ τ in (-1 : ℝ)..1, τ ^ m * (3 / 4 * (1 - τ ^ 2)) =
    if Even m then 3 / (((m : ℝ) + 1) * ((m : ℝ) + 3)) else 0

/-- Conjecture 7.4: the moments of `Beta(2,2)`, density `6ξ(1-ξ)` on `[0,1]`. -/
def Beta22Moment : Prop :=
  ∀ j : ℕ, ∫ x in (0 : ℝ)..1, x ^ j * (6 * x * (1 - x)) = 6 / (((j : ℝ) + 2) * ((j : ℝ) + 3))

end NewEigenvalues
