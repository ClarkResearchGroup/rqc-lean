import EntropyRates.Coefficient.Defs
import EntropyRates.FirstOrderTerm.Defs

/-!
# The remainder of the second-order mean, for all `τ`: scalar definitions

`E S_t` is expanded to second order with the remainder `R₄(τ)/d³ + (P(τ)²(1+log d)²/2 + K̃(τ))/d⁴`. Definitions only
(namespace `AllTau`); `Coefficient.sT`, `FirstOrderTerm.Pt` and `EulerMaclaurin.Ktilde` are reused.

* `yT` (`y(τ) = s_τ(1 + 1.19τ)`): `√E ζ⁴ ≤ 1.455 y(τ)/d²`, `ζ = tr X_t/d − 1`;
* `R4`: the first summand collects the Brownian expansions of `Var Z` and `Cov(D̂,Z)` and the first-order mean, the second
  one the concentration of `S` and of `Z` (`AllTau.entropy_split`).
-/

open Real

noncomputable section

namespace AllTau

/-- `y(τ) = s_τ (1 + 1.19τ)` -/
def yT (τ : ℝ) : ℝ := Coefficient.sT τ * (1 + 1.19 * τ)

/-- `R₄(τ) = (3.3 + 0.34 log(1+τ))(1+τ)³ + y(τ)(1.66τ + 17.7√(τ(1+τ)))` -/
def R4 (τ : ℝ) : ℝ :=
  (3.3 + 0.34 * log (1 + τ)) * (1 + τ) ^ 3 + yT τ * (1.66 * τ + 17.7 * √(τ * (1 + τ)))

end AllTau
