import Mathlib

/-!
# The B and B' cusp symbols at `y = 0` (note §6.1, Props. 6.4, 6.5): statements

Note: `NewEigenvalues/note/main.tex`, Props. 6.4 and 6.5 (layer A). This file imports only Mathlib
and is the audit surface. Proofs are in `Misc/NewEigenvalues/Symbols/Proof.lean`.

## Main definitions

* `TB g x = -e₁e₁ᵀ + (g/2) u vᵀ + (x/2) v uᵀ`, `u = e₀+e₁`, `v = e₁+e₂`, and `MB = (1/4)[[0,1,1],[1,-2,1],[1,1,0]]`.
* `TB' g x` on `ℝ⁴` and `MB' = TB' (1/2) (1/2)`.

## Main statements

* `SymbolBExpect`, `SymbolBCharpoly`, `SymbolBSpectrum`, `SymbolBValue` (Prop. 6.4). The expectation
  is over any two probability measures with mean `1/2` (the note: only `E g = E x = 1/2` is used).
* `SymbolB'Expect`, `SymbolB'Charpoly`, `SymbolB'Top`, `SymbolB'Spectrum` (Prop. 6.5). For independent `g, x` with mean
  `1/2`, `E T_{B'} = T_{B'}(1/2, 1/2)` because `T_{B'}` is affine in `g`, in `x` and in `g x`.
-/

open MeasureTheory Matrix Polynomial Real

noncomputable section

namespace NewEigenvalues

/-- `M_B` of Prop. 6.4. -/
def MB : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1/4, 1/4; 1/4, -1/2, 1/4; 1/4, 1/4, 0]

/-- `T_B(g,x)` of Prop. 6.4. -/
def TB (g x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  -vecMulVec ![0, 1, 0] ![0, 1, 0] + (g / 2) • vecMulVec ![1, 1, 0] ![0, 1, 1] +
    (x / 2) • vecMulVec ![0, 1, 1] ![1, 1, 0]

/-- Prop. 6.4: `M_B = E T_B(g,x)` for independent `g ∼ μ`, `x ∼ ν` with `E g = E x = 1/2`. -/
def SymbolBExpect : Prop :=
  ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    Integrable id μ → Integrable id ν → ∫ g, g ∂μ = 1 / 2 → ∫ x, x ∂ν = 1 / 2 →
      (fun i j => ∫ g, ∫ x, TB g x i j ∂ν ∂μ) = MB

/-- Prop. 6.4: the characteristic polynomial of `M_B`. -/
def SymbolBCharpoly : Prop :=
  MB.charpoly = (X + C (1 / 4)) * (X ^ 2 + C (1 / 4) * X - C (1 / 4))

/-- Prop. 6.4: the eigenvalues of `M_B` are `(-1 ± √17)/8` and `-1/4`. -/
def SymbolBSpectrum : Prop :=
  spectrum ℝ MB = {(-1 + √17) / 8, (-1 - √17) / 8, -1 / 4}

/-- Prop. 6.4: `(3π²/4) (-1-√17)/8 = -3π²(1+√17)/32 ≈ -4.74028`. -/
def SymbolBValue : Prop :=
  3 * π ^ 2 / 4 * ((-1 - √17) / 8) = -(3 * π ^ 2 * (1 + √17) / 32) ∧
    -4.7403 < 3 * π ^ 2 / 4 * ((-1 - √17) / 8) ∧ 3 * π ^ 2 / 4 * ((-1 - √17) / 8) < -4.7402

/-- The vector `w = e₀ + e₁ - e₂ - e₃/√2` of Prop. 6.5. -/
def wB' : Fin 4 → ℝ := ![1, 1, -1, -(1 / √2)]

/-- `T_{B'}(g,x)` of Prop. 6.5. -/
def TB' (g x : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  vecMulVec ![1, 0, 0, 0] ![1, 0, 0, 0] + (g / 2) • vecMulVec ![-1, 0, 1, 0] ![1, 1, 0, 0] +
    (x / 2) • vecMulVec ![1, 1, 0, 0] ![-1, 0, 1, 0] + (g * x / 2) • vecMulVec wB' wB'

/-- `M_{B'}`: the value of `T_{B'}` at the moments `E g = E x = 1/2`, `E gx = 1/4`. -/
def MB' : Matrix (Fin 4) (Fin 4) ℝ := TB' (1 / 2) (1 / 2)

/-- Prop. 6.5: `M_{B'} = E T_{B'}(g,x)` for independent `g ∼ μ`, `x ∼ ν` with mean `1/2`. -/
def SymbolB'Expect : Prop :=
  ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    Integrable id μ → Integrable id ν → ∫ g, g ∂μ = 1 / 2 → ∫ x, x ∂ν = 1 / 2 →
      (fun i j => ∫ g, ∫ x, TB' g x i j ∂ν ∂μ) = MB'

/-- Prop. 6.5: `char M_{B'} = (1/256)(4λ-1)(64λ³-44λ²-λ+1)`, written monic. -/
def SymbolB'Charpoly : Prop :=
  MB'.charpoly = (X - C (1 / 4)) * (X ^ 3 - C (11 / 16) * X ^ 2 - C (1 / 64) * X + C (1 / 64))

/-- Prop. 6.5: the largest root `λ* ≈ 0.6764520` of `64λ³-44λ²-λ+1`, with
`(3π²/4) λ* ≈ 5.00724` and `12π² λ* ≈ 80.12`. -/
def SymbolB'Top : Prop :=
  ∃ r : ℝ, 64 * r ^ 3 - 44 * r ^ 2 - r + 1 = 0 ∧ 0.676451 < r ∧ r < 0.676453 ∧
    (∀ m : ℝ, 64 * m ^ 3 - 44 * m ^ 2 - m + 1 = 0 → m ≤ r) ∧
    5.0072 < 3 * π ^ 2 / 4 * r ∧ 3 * π ^ 2 / 4 * r < 5.0073 ∧
    80.1 < 12 * π ^ 2 * r ∧ 12 * π ^ 2 * r < 80.2

/-- Prop. 6.5: the eigenvalues of `M_{B'}` are `1/4` and the three roots `≈ 0.6764520, 0.1576062,
-0.1465581` of the cubic; the top one is `λ*`. -/
def SymbolB'Spectrum : Prop :=
  ∃ r₁ r₂ r₃ : ℝ, spectrum ℝ MB' = {1 / 4, r₁, r₂, r₃} ∧
    0.676451 < r₁ ∧ r₁ < 0.676453 ∧ 0.157606 < r₂ ∧ r₂ < 0.157607 ∧
    -0.146559 < r₃ ∧ r₃ < -0.146558 ∧ (∀ m ∈ spectrum ℝ MB', m ≤ r₁)

end NewEigenvalues
