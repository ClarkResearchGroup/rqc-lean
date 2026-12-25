import Mathlib

/-!
# Elementary bounds for the `[k⁴, k⁴]` eigenvalue (note §5.4, §5.5(a)): statements

Note: `NewEigenvalues/note/main.tex`, Theorem L (5.7) (closed form and inequality, layer A) and
Theorem U (5.8)(a) (the integral, layer A). This file imports only Mathlib and is the audit surface.
Proofs are in `Misc/NewEigenvalues/RectBounds/Proof.lean`.

## Main definitions

* `Lk k = E[(l₁ - y/2)₊^{2k}]` with `l₁` of density `3 l²` on `[0,1]` and `y` uniform, independent.

## Main statements

* `LkClosedForm`, `LkGt`, `LkValues` (Theorem L (5.7)): the closed form, `(k+2)(k+3) L_k > 3/2` and
  `L₁, L₂, L₃ ≈ 0.308, 0.147, 0.085`.
* `UpperTrivialIntegral`, `UpperTrivial` (Theorem U (5.8)(a)): `∫₀¹ 3((1+l)/2)^{2k} dl =
  6(1 - 2^{-(2k+1)})/(2k+1)` and `E((1+l₁)/2)^{2k} ≤ 6/(2k+1)`.
-/

open MeasureTheory Real

noncomputable section

namespace NewEigenvalues

/-- `L_k = E[(l₁ - y/2)₊^{2k}]`. -/
def Lk (k : ℕ) : ℝ :=
  ∫ l in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, 3 * l ^ 2 * (max (l - y / 2) 0) ^ (2 * k)

/-- Theorem L (5.7): the closed form of `L_k`. -/
def LkClosedForm : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    Lk k = 6 / (2 * (k : ℝ) + 1) *
      (1 / (2 * (k : ℝ) + 4) - (1 / 2) ^ (2 * k + 4) *
        (1 / (2 * (k : ℝ) + 4) + 2 / (2 * (k : ℝ) + 3) + 1 / (2 * (k : ℝ) + 2)))

/-- Theorem L (5.7): `(k+2)(k+3) L_k > 3/2`. -/
def LkGt : Prop := ∀ k : ℕ, 1 ≤ k → 3 / 2 < ((k : ℝ) + 2) * ((k : ℝ) + 3) * Lk k

/-- Theorem L (5.7): `L₁, L₂, L₃ = 0.308, 0.147, 0.085` to three digits. -/
def LkValues : Prop :=
  |Lk 1 - 0.308| < 0.0005 ∧ |Lk 2 - 0.147| < 0.0005 ∧ |Lk 3 - 0.085| < 0.0005

/-- Theorem U (5.8)(a): the integral `∫₀¹ 3((1+l)/2)^{2k} dl`. -/
def UpperTrivialIntegral : Prop :=
  ∀ k : ℕ, ∫ l in (0 : ℝ)..1, 3 * ((1 + l) / 2) ^ (2 * k) =
    6 * (1 - (1 / 2) ^ (2 * k + 1)) / (2 * (k : ℝ) + 1)

/-- Theorem U (5.8)(a): `E((1+l₁)/2)^{2k} ≤ 6/(2k+1)` for `l₁` of density `3 l²`. -/
def UpperTrivial : Prop :=
  ∀ k : ℕ, ∫ l in (0 : ℝ)..1, 3 * l ^ 2 * ((1 + l) / 2) ^ (2 * k) ≤ 6 / (2 * (k : ℝ) + 1)

end NewEigenvalues
