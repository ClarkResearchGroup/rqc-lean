import Mathlib

/-!
# Beta moment and characteristic function of the `[t,t]` law (note §4.2): statements

Note: `NewEigenvalues/note/main.tex`, §4.2 (layer A) and the closed form of Theorem 4.1 (layer B,
modulo (I1)). This file imports only Mathlib and is the audit surface for §4.2. Proofs are in
`Misc/NewEigenvalues/Beta/Proof.lean`.

## Main definitions

* `ballDensity`: the density `(3/π)(1 - |w|)` on the unit ball of `ℝ³` (the law of `w` in
  Theorem 4.1, which is input (I1)).
* `cfValue κ = 12 (2 - 2 cos κ - κ sin κ) / κ⁴`.

## Main statements

* `BetaMoment` (Lemma 4.2): `∫₀¹ 12 r^{t+2}(1-r) dr = 12/((t+3)(t+4))` for real `t > -3`.
* `BallRadialLaw` (Lemma 4.2, last claim): under `ballDensity`, `|w|` has density `12 r²(1-r)`,
  stated for every test function `g`.
* `BallMoment`, `BallTotalMass`: hence `E|w|^t = 12/((t+3)(t+4))` (the value `a_{[t,t]}` of
  Theorem 4.1, given (I1)) and `ballDensity` is a probability density.
* `CharFunRadial`, `CharFunLimit` (Lemma 4.3): the radial integral of the sphere average
  `sin(κr)/(κr)` against `12 r²(1-r)` is `cfValue κ`, and `cfValue κ → 1` as `κ → 0`.
* `CharFun3D` (Lemma 4.3 in `ℝ³`): `∫_{ball} ballDensity(w) e^{i k·w} dw = cfValue |k|`.
-/

open MeasureTheory Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace NewEigenvalues

/-- Lemma 4.2: the `Beta(3,2)` moments. -/
def BetaMoment : Prop :=
  ∀ t : ℝ, -3 < t → ∫ r in (0 : ℝ)..1, 12 * r ^ (t + 2) * (1 - r) = 12 / ((t + 3) * (t + 4))

/-- The density `(3/π)(1-|w|)` on the unit ball of `ℝ³`. -/
def ballDensity (w : EuclideanSpace ℝ (Fin 3)) : ℝ := 3 / π * (1 - ‖w‖)

/-- Lemma 4.2, last claim: `|w|` has density `12 r²(1-r)` on `[0,1]`. -/
def BallRadialLaw : Prop :=
  ∀ g : ℝ → ℝ,
    ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ballDensity w * g ‖w‖ =
      ∫ r in (0 : ℝ)..1, 12 * r ^ 2 * (1 - r) * g r

/-- The moments `E|w|^t` (the closed form of Theorem 4.1, given (I1)). -/
def BallMoment : Prop :=
  ∀ t : ℝ, -3 < t →
    ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ballDensity w * ‖w‖ ^ t =
      12 / ((t + 3) * (t + 4))

/-- `ballDensity` is a probability density on the unit ball. -/
def BallTotalMass : Prop :=
  ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ballDensity w = 1

/-- The characteristic function of Lemma 4.3 at `|k| = κ`. -/
def cfValue (κ : ℝ) : ℝ := 12 * (2 - 2 * cos κ - κ * sin κ) / κ ^ 4

/-- Lemma 4.3, radial form: averaging the sphere average `sin(κr)/(κr)` against the law of `|w|`. -/
def CharFunRadial : Prop :=
  ∀ κ : ℝ, κ ≠ 0 →
    ∫ r in (0 : ℝ)..1, 12 * r ^ 2 * (1 - r) * (sin (κ * r) / (κ * r)) = cfValue κ

/-- Lemma 4.3, value at `k = 0` as a limit. -/
def CharFunLimit : Prop := Tendsto cfValue (𝓝[≠] 0) (𝓝 1)

/-- Lemma 4.3 in `ℝ³`: the characteristic function of the law `ballDensity`. -/
def CharFun3D : Prop :=
  ∀ k : EuclideanSpace ℝ (Fin 3), k ≠ 0 →
    ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (ballDensity w : ℂ) * Complex.exp (Complex.I * (⟪k, w⟫ : ℂ)) = (cfValue ‖k‖ : ℂ)

end NewEigenvalues
