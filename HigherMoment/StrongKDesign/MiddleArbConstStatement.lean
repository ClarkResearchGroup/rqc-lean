import StrongKDesign.MiddleConstStatement

/-!
# Explicit constants of the middle theorem for arbitrary `g`-sweeps: definitions

This file imports only Mathlib (through the Statement file `StrongKDesign/MiddleConstStatement.lean`) and is part of
the audit surface: it holds the definitions of the constants `Narb` and `etaArb` of the middle theorem for arbitrary
`g`-sweep schedules (`MiddleGSweep`, `StrongKDesign/Hyp.lean`). Their arithmetic properties are proved in
`StrongKDesign/MiddleArbConst.lean`. There are `n` sites; `q` is the local dimension, `k` the moment order, `g` the
overlap of a sweep, `θ` the half-norm target, and `Δ > 0` a lower bound on the path gap (`PathGapGe q k Δ`,
`StrongKDesign/Middle/PathGap.lean`, for paths of all lengths `b ≥ 2`). All logarithms are natural.

## Definitions

* `arbEll n q k θ = ⌈log_q (64 k² n / tmin)⌉₊` (tile length `ℓ`; `tmin = midTmin k θ`);
* `arbKblk = (12 k ℓ log q + 3)/Δ + 4` (Lemma 4.3 on intervals of a virtual order of at most `3ℓ` sites);
* `arbK4 q k Δ = (2 log 4 + 16 k log q)/Δ + 4` (Lemma 4.3 on tree paths of at most 4 sites);
* `arbPsweep q k g = 4 (5 + (104/5) k log q) g²` (entropy produced per sweep, Eisert Lemma 4.2);
* `arbA0 = 2 arbKblk arbK4 arbPsweep` (congestion 2), `arbA = 2 arbA0`;
* `arbLam = log(4 k n log q / tmin)`, `arbNord = ⌈(1 + arbA) arbLam⌉₊`, `arbNq = ⌈(1 + arbA0) arbLam⌉₊`;
* **`Narb n q k g Δ θ = arbNord + midJ k · arbNq`** and **`etaArb n q k θ = θ⁴ / (64 · 4^k k³ n log q)`**.
-/

noncomputable section

namespace StrongKDesign

/-- Tile length `ℓ = ⌈log_q (64 k² n / tmin)⌉₊`. -/
def arbEll (n q k : ℕ) (θ : ℝ) : ℕ := ⌈Real.logb q (64 * (k : ℝ) ^ 2 * (n : ℝ) / midTmin k θ)⌉₊

/-- Block coefficient (Lemma 4.3 on `v`-intervals of at most `3ℓ` sites). -/
def arbKblk (n q k : ℕ) (Δ θ : ℝ) : ℝ := (12 * (k : ℝ) * (arbEll n q k θ : ℝ) * Real.log q + 3) / Δ + 4

/-- Comparison coefficient (Lemma 4.3 on tree paths of at most 4 sites). -/
def arbK4 (q k : ℕ) (Δ : ℝ) : ℝ := (2 * Real.log 4 + 16 * (k : ℝ) * Real.log q) / Δ + 4

/-- Entropy produced per sweep, `4 (5 + (104/5) k ln q) g²` (Eisert Lemma 4.2 via the quantum Jensen–Shannon
divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ`,
`Rqc.Drel_le_log_mul_qjs`, at the index constant `c = q^{4k}`, `ln c = 4 k ln q`). -/
def arbPsweep (q k g : ℕ) : ℝ := 4 * (5 + 104 / 5 * (k : ℝ) * Real.log q) * (g : ℝ) ^ 2

/-- Rate without gluing: `2 Kblk K4 Psweep` (congestion 2). -/
def arbA0 (n q k g : ℕ) (Δ θ : ℝ) : ℝ := 2 * arbKblk n q k Δ θ * arbK4 q k Δ * arbPsweep q k g

/-- Rate of the ordinary and `Q` sectors on a large system: `2 a0` (each virtual pair lies in at most two blocks). -/
def arbA (n q k g : ℕ) (Δ θ : ℝ) : ℝ := 2 * arbA0 n q k g Δ θ

/-- `Λ = log(4 k n log q / tmin)`. -/
def arbLam (n q k : ℕ) (θ : ℝ) : ℝ := Real.log (4 * (k : ℝ) * (n : ℝ) * Real.log q / midTmin k θ)

/-- Sweeps for the ordinary sector: `⌈(1 + a) Λ⌉₊`. -/
def arbNord (n q k g : ℕ) (Δ θ : ℝ) : ℕ := ⌈(1 + arbA n q k g Δ θ) * arbLam n q k θ⌉₊

/-- Sweeps per pair-removal level: `⌈(1 + a0) Λ⌉₊`. -/
def arbNq (n q k g : ℕ) (Δ θ : ℝ) : ℕ := ⌈(1 + arbA0 n q k g Δ θ) * arbLam n q k θ⌉₊

/-- The number of sweeps `N(θ)`: `arbNord + (k/2) arbNq`. -/
def Narb (n q k g : ℕ) (Δ θ : ℝ) : ℕ := arbNord n q k g Δ θ + midJ k * arbNq n q k g Δ θ

/-- The bound `η(θ) = θ⁴ / (64 · 4^k k³ n log q)` on `m(ν_W)`. -/
def etaArb (n q k : ℕ) (θ : ℝ) : ℝ := θ ^ 4 / (64 * 4 ^ k * (k : ℝ) ^ 3 * (n : ℝ) * Real.log q)

end StrongKDesign
