import EntropyRates.Coefficient.Defs
import EntropyRates.Covariance.CovB
import EntropyRates.Covariance.CovCompScalar
import ExactEntropy.Tools.EulerMaclaurinKernel

/-!
# The Brownian closed forms of `Var Z` and `Cov(D̂,Z)`

Functions of a real `D` (`= d`) and `x` (`= ξ = τ/d`), with `a = e^x`, `b = e^{x/D}` (so `e^{τ/d²} = b`):
* `VBf D x` — `V_B` (Brownian `Var Z`): `(D+1)/(2D) e^{x(D−1)/D} + (D−1)/(2D) e^{−x(D+1)/D} − 1`;
* `KcovR`, `JcovR`, `E0covR`, `E1covR`: the pieces of `d²Cov_B = Kσ + E₀ᶜ + e^{−τ}E₁ᶜ` (`Covariance.covB_closed`) with
  real `D` (`Covariance.Kcov d τ = KcovR d (τ/d)` etc. by `rfl`: `Kcov_eq` …).
-/

open Real Finset

noncomputable section

namespace Coefficient

/-! ## The closed forms -/

/-- `V_B` as a function of `D = d`, `x = ξ`: `α = τ(d−1)/d² = x(D−1)/D`, `α′ = x(D+1)/D` -/
def VBf (D x : ℝ) : ℝ :=
  (D + 1) / (2 * D) * exp (x * (D - 1) / D) + (D - 1) / (2 * D) * exp (-(x * (D + 1) / D)) - 1

/-- `J = Dβ/(bA₁)` with real `D` (`Covariance.Jcov`) -/
def JcovR (D x : ℝ) : ℝ :=
  let a := exp x; let b := exp (x / D)
  D * (b - 1) / (b * (a - 1))

/-- `K = (D/(2ab))[−DA₁² + 2Daβ − A₁(a+1)]` with real `D` (`Covariance.Kcov`) -/
def KcovR (D x : ℝ) : ℝ :=
  let a := exp x; let b := exp (x / D)
  D / (2 * a * b) * (-D * (a - 1) ^ 2 + 2 * D * a * (b - 1) - (a - 1) * (a + 1))

/-- `E₀ᶜ` with real `D` (`Covariance.E0cov`) -/
def E0covR (D x : ℝ) : ℝ :=
  let a := exp x; let b := exp (x / D)
  let A1 := a - 1; let β := b - 1
  (D ^ 2 * A1 * (x * (3 * a + 1) - 3 * A1) - 2 * D ^ 2 * x * a * β + 4 * D ^ 2 * a * β
      + 2 * D * x * (A1 + a * β) - D * A1 ^ 2 - 3 * x * A1 * (a + 1) + 2) / (4 * a * b)
    - JcovR D x

/-- `E₁ᶜ` with real `D` (`Covariance.E1cov`) -/
def E1covR (D x : ℝ) : ℝ :=
  let a := exp x; let b := exp (x / D)
  JcovR D x - D * (a - 1) / (2 * a * b) - 1 / (2 * a * b)

theorem Kcov_eq (d : ℕ) (τ : ℝ) : Covariance.Kcov d τ = KcovR d (τ / d) := rfl

theorem E0cov_eq (d : ℕ) (τ : ℝ) : Covariance.E0cov d τ = E0covR d (τ / d) := rfl

theorem E1cov_eq (d : ℕ) (τ : ℝ) : Covariance.E1cov d τ = E1covR d (τ / d) := by
  unfold Covariance.E1cov E1covR JcovR Covariance.Jcov; rfl

end Coefficient
