import Designs.Constants.PairDefect
import Designs.Constants.PolynomialBounds
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.CountDefs

/-!
# Bounds of the constants by `q` and `k`

Bounds of the block scale `rsM`, of the static coefficient `pkA` and of the constants `rsC7k`, `rsBk` of the remainder
terms, for every path gap `Δ ≥ 1/5`. All these constants decrease in `Δ`, so `Δ = 1/5` is the worst case.

Notation of the comments: `ℓ = 1 + log q ≥ 1.69`, `λ = log (2k) ≥ log 4 ≥ 1.38`.

## Derivation

* `pfW q k = max 5 ⌈log_q (896 k²)⌉`. As `log₂ 896 ≤ 9.81`, `pfW ≤ 11 + 2 log₂ k ≤ 6 k`. Also `32 pfW ≤ 384 ℓ λ`:
  `⌈log_q (896 k²)⌉ ≤ 1 + (6.8 + 2 log k)/log q` and the worst case is `q = k = 2`, where `32 pfW = 384` and
  `ℓ λ = 2.34`.
* `arbK4 q k (1/5) = 10 log 4 + 80 k log q + 4 ≤ 80 k ℓ`; `lcF = 2 pfGamma · lcE (32 pfW) ≤ 6·10⁵ k² ℓ² pfW ≤ 3.6·10⁶ k³ ℓ²`.
* `rsCSk = 2⁹⁷ (3 + 8 k log q) + 128 k log q · 36 · 66 · 131/65 ≤ 9 · 2⁹⁷ k ℓ`.
* `rsP1 = 13200 k³ log q · rsCSk · lcF · 2700000 · 600 ≤ 2¹⁶⁷ k⁷ ℓ⁴`, so `⌈log₂ rsP1⌉ ≤ 168 + 7 log₂ k + 4 log₂ ℓ ≤ 384 ℓ λ`
  and `rsM ≤ 400 ℓ λ`; `b = 9 rsM + 1 ≤ 4000 ℓ λ`.
* `locC q (1/5) = 1600 (7/10 + 2 log q) + 8 = 1128 + 3200 log q ≤ 3200 ℓ`.
* `pkA = 3 locC k b ≤ 3 · 3200 · 4000 ℓ² k λ ≤ 4·10⁷ ℓ² k λ`.
* `rsC7k = 6 k² (10 + (104/5) k b log q) ≤ 504000 ℓ² λ k³` (`6 · 20.8 · 4000 = 499200`, and `60 k² ≤ 4800 ℓ² λ k³`).
* `rsBk = (6k + 6 + 2 (2⁹⁷ − 1) k) log q + 2 + 296 · 128 k log q ≤ 2⁹⁹ k ℓ`.

The cruder bounds of the statements below were compared with the exact values on a grid `2 ≤ q, k ≤ 10¹⁵`.

## Main results

* `pk_rsM_le`, `pk_locC_le`, `pkA_le`, `pk_rsC7k_le`, `pk_rsBk_le`; `five_le_pkA`. Positivity of `rsC7k`, `rsBk` is in
  `Designs/Constants/PairDefect.lean`.
-/

noncomputable section

namespace StrongKDesign

variable {q k : ℕ} {Δ : ℝ}

/-- The block scale: `rsM ≤ 400 (1 + log q) log (2k)`. -/
theorem pk_rsM_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 1 / 5 ≤ Δ) :
    (rsM q k Δ : ℝ) ≤ 400 * (1 + Real.log q) * Real.log (2 * k) := by
  sorry

/-- The cost per site of a connected block: `locC ≤ 3200 (1 + log q)`. -/
theorem pk_locC_le (hq : 2 ≤ q) (hΔ : 1 / 5 ≤ Δ) : locC q Δ ≤ 3200 * (1 + Real.log q) := by
  sorry

/-- The static coefficient: `a ≤ 4·10⁷ (1 + log q)² k log (2k)`. -/
theorem pkA_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 1 / 5 ≤ Δ) :
    pkA q k Δ ≤ 4 * 10 ^ 7 * (1 + Real.log q) ^ 2 * (k * Real.log (2 * k)) := by
  sorry

/-- `a ≥ 5`; no condition on `Δ`, because `locC ≥ 8`. -/
theorem five_le_pkA (hq : 2 ≤ q) (hk : 2 ≤ k) (Δ : ℝ) : 5 ≤ pkA q k Δ := by
  sorry

/-- `C₇ ≤ 504000 (1 + log q)² log (2k) k³`. -/
theorem pk_rsC7k_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 1 / 5 ≤ Δ) :
    rsC7k q k (rsM q k Δ) ≤ 504000 * (1 + Real.log q) ^ 2 * Real.log (2 * k) * (k : ℝ) ^ 3 := by
  sorry

/-- `B ≤ 2⁹⁹ (1 + log q) k`. -/
theorem pk_rsBk_le (hq : 2 ≤ q) (hk : 2 ≤ k) : rsBk q k ≤ 2 ^ 99 * (1 + Real.log q) * k := by
  sorry

end StrongKDesign

end
