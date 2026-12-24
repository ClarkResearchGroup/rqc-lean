import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Explicit constants of the middle theorem on `D`-dimensional brickwork: definitions

This file imports only Mathlib and is part of the audit surface: it holds the definitions of the constants `Nmid`
and `etaMid` that appear in the brickwork strong `k`-design headline (`Architectures/Brickwork/BrickworkGapStatement.lean`).
Their arithmetic properties are proved in `StrongKDesign/MiddleConst.lean`, which explains the role of each constant.
The box `{0, …, L − 1}^D` has `n = L^D` sites; `q` is the local dimension, `k` the moment order, `θ` the half-norm
target, and `Δ > 0` a lower bound on the path gap (`PathGapGe q k Δ`, `StrongKDesign/Middle/PathGap.lean`, for paths
of ALL lengths `b ≥ 2`, short paths included). All logarithms are natural.

## Definitions

* `midG D = 4D − 2`, `midJ k = k / 2`, `midT θ = 2θ²`, `midTmin k θ = midT θ / 4^{midJ k}`;
* `midEll L D q k θ = ⌈log_q (64 k² n / tmin)⌉₊`;
* `midKblk = (12 k ℓ log q + 3)/Δ + 4`, `midPsweep D q k = 4 (5 + (104/5) k log q) g²` (`g = midG D`);
* `midA0 = midKblk · midPsweep`, `midA = 2 midA0`, `midLam = log(4 k n log q / tmin)`;

The sweep constant `midPsweep` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum
Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for
`ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`).
-/

noncomputable section

namespace StrongKDesign

/-- Number of pair-removal levels of the induction on `min(p, p')`. -/
def midJ (k : ℕ) : ℕ := k / 2

/-- Entropy target `2θ²` corresponding to the half-norm target `θ` (Pinsker). -/
def midT (θ : ℝ) : ℝ := 2 * θ ^ 2

/-- Entropy target at the deepest level: `2θ² / 4^{k/2}` (the target shrinks by 4 per level). -/
def midTmin (k : ℕ) (θ : ℝ) : ℝ := midT θ / 4 ^ midJ k

/-- Tile length `ℓ = ⌈log_q (64 k² n / tmin)⌉₊`, `n = L^D`. -/
def midEll (L D q k : ℕ) (θ : ℝ) : ℕ := ⌈Real.logb q (64 * (k : ℝ) ^ 2 * (L : ℝ) ^ D / midTmin k θ)⌉₊

/-- Block coefficient for path blocks of at most `3ℓ` sites, with path gap `Δ` (for paths of all lengths). -/
def midKblk (L D q k : ℕ) (Δ θ : ℝ) : ℝ := (12 * (k : ℝ) * (midEll L D q k θ : ℝ) * Real.log q + 3) / Δ + 4

/-- `Λ = log(4 k n log q / tmin)`, `n = L^D`. -/
def midLam (L D q k : ℕ) (θ : ℝ) : ℝ := Real.log (4 * (k : ℝ) * (L : ℝ) ^ D * Real.log q / midTmin k θ)

/-- The bound `η(θ) = θ⁴ / (64 · 4^k k³ n log q)` on `m(ν_W)` in the middle theorem, `n = L^D`. -/
def etaMid (L D q k : ℕ) (θ : ℝ) : ℝ := θ ^ 4 / (64 * 4 ^ k * (k : ℝ) ^ 3 * (L : ℝ) ^ D * Real.log q)

end StrongKDesign
