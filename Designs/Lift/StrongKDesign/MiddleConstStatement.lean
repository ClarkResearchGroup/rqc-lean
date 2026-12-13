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
* `midNord = ⌈(1 + midA) midLam⌉₊`, `midNq = ⌈(1 + midA0) midLam⌉₊`;
* **`Nmid L D q k Δ θ = midNord + midJ k · midNq`** and **`etaMid L D q k θ = θ⁴ / (64 · 4^k k³ n log q)`**.

The sweep constant `midPsweep` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum
Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for
`ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`).
-/

noncomputable section

namespace StrongKDesign

/-- Overlap of a brickwork sweep: each gate fails to commute with at most `4D − 2` others. -/
def midG (D : ℕ) : ℕ := 4 * D - 2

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

/-- Entropy produced per sweep, `4 (5 + (104/5) k ln q) g²` with `g = 4D − 2` (Eisert Lemma 4.2 via the quantum
Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for
`ρ ≤ c σ`, `Rqc.Drel_le_log_mul_qjs`, at the index constant `c = q^{4k}`, `ln c = 4 k ln q`). -/
def midPsweep (D q k : ℕ) : ℝ := 4 * (5 + 104 / 5 * (k : ℝ) * Real.log q) * (midG D : ℝ) ^ 2

/-- Rate of one level without gluing (small system, coherence blocks): `Kblk · Psweep`.
The factor `midPsweep` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum
Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for
`ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
def midA0 (L D q k : ℕ) (Δ θ : ℝ) : ℝ := midKblk L D q k Δ θ * midPsweep D q k

/-- Rate of the ordinary and `Q` sectors on a large system: `2 a0` (each path edge lies in at most two blocks).
The factor `midPsweep` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum
Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for
`ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
def midA (L D q k : ℕ) (Δ θ : ℝ) : ℝ := 2 * midA0 L D q k Δ θ

/-- `Λ = log(4 k n log q / tmin)`, `n = L^D`. -/
def midLam (L D q k : ℕ) (θ : ℝ) : ℝ := Real.log (4 * (k : ℝ) * (L : ℝ) ^ D * Real.log q / midTmin k θ)

/-- Sweeps for the ordinary sector: `⌈(1 + a) Λ⌉₊`. -/
def midNord (L D q k : ℕ) (Δ θ : ℝ) : ℕ := ⌈(1 + midA L D q k Δ θ) * midLam L D q k θ⌉₊

/-- Sweeps per pair-removal level: `⌈(1 + a0) Λ⌉₊`. -/
def midNq (L D q k : ℕ) (Δ θ : ℝ) : ℕ := ⌈(1 + midA0 L D q k Δ θ) * midLam L D q k θ⌉₊

/-- The number of sweeps `N(θ)` of the middle theorem on `D`-dimensional brickwork:
`⌈(1 + a) Λ⌉₊ + (k/2) ⌈(1 + a0) Λ⌉₊`. Here `Δ` is a lower bound on the path gap for paths of ALL lengths.
The sweep factor in `a0` and `a` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum
Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for
`ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
def Nmid (L D q k : ℕ) (Δ : ℝ) (θ : ℝ) : ℕ := midNord L D q k Δ θ + midJ k * midNq L D q k Δ θ

/-- The bound `η(θ) = θ⁴ / (64 · 4^k k³ n log q)` on `m(ν_W)` in the middle theorem, `n = L^D`. -/
def etaMid (L D q k : ℕ) (θ : ℝ) : ℝ := θ ^ 4 / (64 * 4 ^ k * (k : ℝ) ^ 3 * (L : ℝ) ^ D * Real.log q)

end StrongKDesign
