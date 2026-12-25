import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Constants of the middle theorem: tile length, block coefficient, targets

This file imports only Mathlib and is part of the audit surface. It holds the constants on which those of the middle
theorem for arbitrary `g`-sweeps are built (`StrongKDesign/MiddleArbConstStatement.lean`). Their arithmetic properties
are proved in `StrongKDesign/MiddleConst.lean`, which explains the role of each constant. They are written for the box
`{0, …, L − 1}^D` with `n = L^D` sites; `q` is the local dimension, `k` the moment order, `θ` the half-norm target,
and `Δ > 0` a lower bound on the path gap (`PathGapGe q k Δ`, `StrongKDesign/Middle/PathGap.lean`, for paths of ALL
lengths `b ≥ 2`, short paths included). All logarithms are natural. The sweep count `Nmid` of brickwork is in
`Misc/Designs/StrongKDesign/MiddleConstStatement.lean`.

## Definitions

* `midJ k = k / 2`, `midT θ = 2θ²`, `midTmin k θ = midT θ / 4^{midJ k}`;
* `midEll L D q k θ = ⌈log_q (64 k² n / tmin)⌉₊`;
* `midKblk = (12 k ℓ log q + 3)/Δ + 4`, `midLam = log(4 k n log q / tmin)`;
* `etaMid L D q k θ = θ⁴ / (64 · 4^k k³ n log q)`.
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
