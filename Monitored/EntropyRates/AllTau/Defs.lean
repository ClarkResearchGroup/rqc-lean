import EntropyRates.Coefficient.Defs
import EntropyRates.FirstOrderTerm.Defs

/-!
# Rate note 4 (`notes/rate_note4/rate_note4.tex`): scalar definitions

The expansion of rate note 3 with the remainder `R₄(τ)/d³ + (P(τ)²(1+log d)²/2 + K̃(τ))/d⁴` in place of
`R′(τ)/d³`. Definitions only (namespace `AllTau`); `Coefficient.sT`, `Coefficient.ellT`, `FirstOrderTerm.Pt` are reused.

* (`Jt` and `Ktilde` live in `ExactEntropy/EulerMaclaurinJ.lean`, namespace `EulerMaclaurin`);
* `yT` (`s_τ(1 + 1.19τ)`), `Lam` (Lean form of `Λ(τ)`), `Rc` (Lean form of `R_c`), `R4` (eq. (R4), l. 93).

**Deviations from the note (Lean forms, cruder constants, see `notes/rate4_formal_plan.md` §2):**
* `‖log Z‖₄ ≤ 0.63` (from `E(log Z)⁴ ≤ 0.15`) replaces `L(τ) ≤ 0.595`;
* the concave majorant `ψ` is replaced by `log(u + e³)` (`(log u)₊ ≤ log(u + e³)`, `u ↦ log(u + e³)⁴` concave
  on `[0,∞)`), with `E m̂₂ ≤ √ℳ ≤ e^{3/8}(1 + 1.19τ)` and `e^{3/8}(1 + 1.19τ) + e³ ≤ 21.6 + 1.74τ`;
* `e^{9/16} ≤ 1.76`.
So `Λ(τ) = 1 + 3·0.63 + log(21.6 + 1.74τ)`, `R_c(τ) = 1.76 (s_τ(1 + 1.19τ))^{3/2} Λ(τ)`.
-/

open Real

noncomputable section

namespace AllTau

/-- `y(τ) = s_τ (1 + 1.19τ)`, so that `s_τ^{3/2} M_τ^{3/4} = e^{9/16} y^{3/2}` -/
def yT (τ : ℝ) : ℝ := Coefficient.sT τ * (1 + 1.19 * τ)

/-- Lean form of `Λ(τ)`: `1 + 3·0.63 + log(21.6 + 1.74τ)` -/
def Lam (τ : ℝ) : ℝ := 2.89 + log (21.6 + 1.74 * τ)

/-- Lean form of `R_c(τ)`: `1.76 · y^{3/2} · Λ` (`y^{3/2} = y√y`) -/
def Rc (τ : ℝ) : ℝ := 1.76 * (yT τ * √(yT τ)) * Lam τ

/-- eq. (R4): `R₄ = 0.084T³ + [(0.635ℓ_τ + 3.840)T³ + τ³] + R_c` -/
def R4 (τ : ℝ) : ℝ :=
  0.084 * (1 + τ) ^ 3 + ((0.635 * Coefficient.ellT τ + 3.840) * (1 + τ) ^ 3 + τ ^ 3) + Rc τ

end AllTau
