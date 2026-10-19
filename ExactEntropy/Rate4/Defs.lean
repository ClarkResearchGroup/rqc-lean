import ExactEntropy.Rate2.Defs
import ExactEntropy.Rate3.Defs

/-!
# Rate note 4 (`notes/rate_note4/rate_note4.tex`): scalar definitions

The expansion of rate note 3 with the remainder `R₄(τ)/d³ + (P(τ)²(1+log d)²/2 + K̃(τ))/d⁴` in place of
`R′(τ)/d³`. Definitions only (namespace `Rate4`); `Rate2.sT`, `Rate2.ellT`, `Rate3.Pt` are reused.

* `Jt` (`J(τ) = ∫₀^τ s³(1 − e^{−s}) ds`, l. 89), `Ktilde` (`K̃`, l. 88);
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

namespace Rate4

/-- `J(τ) = τ⁴/4 − 6 + e^{−τ}(6 + 6τ + 3τ² + τ³)` (`= ∫₀^τ s³(1 − e^{−s}) ds = ∫₀¹ |g⁗|`) -/
def Jt (τ : ℝ) : ℝ := τ ^ 4 / 4 - 6 + exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)

/-- `K̃(τ) = (2J(τ) + (4/3)(1 − e^{−τ})τ³)/720` -/
def Ktilde (τ : ℝ) : ℝ := (2 * Jt τ + 4 / 3 * (1 - exp (-τ)) * τ ^ 3) / 720

/-- `y(τ) = s_τ (1 + 1.19τ)`, so that `s_τ^{3/2} M_τ^{3/4} = e^{9/16} y^{3/2}` -/
def yT (τ : ℝ) : ℝ := Rate2.sT τ * (1 + 1.19 * τ)

/-- Lean form of `Λ(τ)`: `1 + 3·0.63 + log(21.6 + 1.74τ)` -/
def Lam (τ : ℝ) : ℝ := 2.89 + log (21.6 + 1.74 * τ)

/-- Lean form of `R_c(τ)`: `1.76 · y^{3/2} · Λ` (`y^{3/2} = y√y`) -/
def Rc (τ : ℝ) : ℝ := 1.76 * (yT τ * √(yT τ)) * Lam τ

/-- eq. (R4): `R₄ = 0.084T³ + [(0.635ℓ_τ + 3.840)T³ + τ³] + R_c` -/
def R4 (τ : ℝ) : ℝ :=
  0.084 * (1 + τ) ^ 3 + ((0.635 * Rate2.ellT τ + 3.840) * (1 + τ) ^ 3 + τ ^ 3) + Rc τ

end Rate4
