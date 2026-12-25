import Mathlib

/-!
# The law of `P` and the Jacobi density (note §5.2, Lemmas 5.1, 5.2): statements

Note: `NewEigenvalues/note/main.tex`, Lemma 5.1 (the density `6(l₁-l₂)` and its marginal) and
Lemma 5.2(iii), (iv) (layer A). (F4) is used only to say that two coordinates of a uniform point of
`S²` have the density `discDensity`; the lemmas are stated for that density. This file imports only
Mathlib and is the audit surface. Proofs are in `Misc/NewEigenvalues/LawP/Proof.lean`.

## Main definitions

* `discDensity ξ = (2π)^{-1}(1 - ξ₁² - ξ₂²)^{-1/2}` on the open unit disc, `0` outside.
* `mfun z = min(1, √π/(2√z))`, with `mfun 0 = 1`.

## Main statements

* `JacobiMass`, `JacobiMarginal` (Lemma 5.1): `6(l₁-l₂)` is a probability density on
  `0 < l₂ < l₁ < 1` with `l₁`-marginal `3 l₁²`.
* `DiscMass`, `DiscMarginal` ((F4)): `discDensity` is a probability density and each coordinate is
  uniform on `[-1,1]`.
* `BoxBound` (Lemma 5.2(iii)), `GaussBound` (Lemma 5.2(iv)).
-/

open MeasureTheory Real

noncomputable section

namespace NewEigenvalues

/-- Lemma 5.1: `∫∫_{0<l₂<l₁<1} 6(l₁-l₂) = 1`. -/
def JacobiMass : Prop := ∫ l₁ in (0 : ℝ)..1, ∫ l₂ in (0 : ℝ)..l₁, 6 * (l₁ - l₂) = 1

/-- Lemma 5.1: the marginal of `l₁` is `3 l₁²`. -/
def JacobiMarginal : Prop := ∀ l₁ : ℝ, ∫ l₂ in (0 : ℝ)..l₁, 6 * (l₁ - l₂) = 3 * l₁ ^ 2

/-- The density of two coordinates of a uniform point of `S²`. -/
def discDensity (ξ : ℝ × ℝ) : ℝ :=
  if ξ.1 ^ 2 + ξ.2 ^ 2 < 1 then 1 / (2 * π) * (1 - ξ.1 ^ 2 - ξ.2 ^ 2) ^ (-(1 / 2 : ℝ)) else 0

/-- `discDensity` is a probability density. -/
def DiscMass : Prop := ∫ ξ, discDensity ξ = 1

/-- Each coordinate is uniform on `[-1,1]` under `discDensity` (tested on bounded Borel `g`). -/
def DiscMarginal : Prop :=
  ∀ g : ℝ → ℝ, Measurable g → (∃ C, ∀ t, |g t| ≤ C) →
    (∫ ξ, discDensity ξ * g ξ.1 = ∫ t in (-1 : ℝ)..1, g t / 2) ∧
      ∫ ξ, discDensity ξ * g ξ.2 = ∫ t in (-1 : ℝ)..1, g t / 2

/-- Lemma 5.2(iii) (box): `P(|ξ₁| ≤ t₁, |ξ₂| ≤ t₂) ≤ 2 min(1,t₁) min(1,t₂)`. -/
def BoxBound : Prop :=
  ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ →
    ∫ ξ in {ξ : ℝ × ℝ | |ξ.1| ≤ t₁ ∧ |ξ.2| ≤ t₂}, discDensity ξ ≤ 2 * min 1 t₁ * min 1 t₂

/-- `m(z) = min(1, √π/(2√z))`, `m(0) = 1`. -/
def mfun (z : ℝ) : ℝ := if z = 0 then 1 else min 1 (√π / (2 * √z))

/-- Lemma 5.2(iv) (Gaussian): `E e^{-Aξ₁² - Bξ₂²} ≤ 2 m(A) m(B)`. -/
def GaussBound : Prop :=
  ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
    ∫ ξ, discDensity ξ * exp (-A * ξ.1 ^ 2 - B * ξ.2 ^ 2) ≤ 2 * mfun A * mfun B

end NewEigenvalues
