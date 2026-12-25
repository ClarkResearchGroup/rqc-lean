import Designs.Constants.BasicStatement
import Results.ConstantsInternal

/-!
# Explicit constants of the middle theorem for arbitrary `g`-sweeps: definitions

This file imports only Mathlib (through the Statement file `BasicStatement.lean`) and is part of
the audit surface: it holds the definition of the constant `Narb` of the middle theorem for arbitrary
`g`-sweep schedules (`MiddleGSweep`, `Designs/Model/MiddleStatement.lean`). Their arithmetic properties are proved in
`AnyGraph.lean`. There are `n` sites; `q` is the local dimension, `k` the moment order, `g` the
overlap of a sweep, `θ` the half-norm target, and `Δ > 0` a lower bound on the path gap (`PathGapGe q k Δ`,
`Designs/Model/PathGapStatement.lean`, for paths of all lengths `b ≥ 2`). All logarithms are natural.

## Definitions, here and in `Results/ConstantsInternal.lean`

* `arbEll n q k θ = ⌈log_q (64 k² n / tmin)⌉₊` (tile length `ℓ`; `tmin = midTmin k θ`);
* `arbKblk = (12 k ℓ log q + 3)/Δ + 4` (Lemma 4.3 on intervals of a virtual order of at most `3ℓ` sites);
* `arbA0 = 2 arbKblk arbK4 arbPsweep` (congestion 2), `arbA = 2 arbA0`;
* `arbLam = log(4 k n log q / tmin)`, `arbNord = ⌈(1 + arbA) arbLam⌉₊`, `arbNq = ⌈(1 + arbA0) arbLam⌉₊`;
* **`Narb n q k g Δ θ = arbNord + midJ k · arbNq`** and **`etaArb n q k θ = θ⁴ / (64 · 4^k k³ n log q)`**.
-/

noncomputable section

namespace StrongKDesign

/-- Rate without gluing: `2 Kblk K4 Psweep` (congestion 2). -/
def arbA0 (n q k g : ℕ) (Δ θ : ℝ) : ℝ := 2 * arbKblk n q k Δ θ * arbK4 q k Δ * arbPsweep q k g

/-- Rate of the ordinary and `Q` sectors on a large system: `2 a0` (each virtual pair lies in at most two blocks). -/
def arbA (n q k g : ℕ) (Δ θ : ℝ) : ℝ := 2 * arbA0 n q k g Δ θ

/-- Sweeps for the ordinary sector: `⌈(1 + a) Λ⌉₊`. -/
def arbNord (n q k g : ℕ) (Δ θ : ℝ) : ℕ := ⌈(1 + arbA n q k g Δ θ) * arbLam n q k θ⌉₊

/-- Sweeps per pair-removal level: `⌈(1 + a0) Λ⌉₊`. -/
def arbNq (n q k g : ℕ) (Δ θ : ℝ) : ℕ := ⌈(1 + arbA0 n q k g Δ θ) * arbLam n q k θ⌉₊

/-- The number of sweeps `N(θ)`: `arbNord + (k/2) arbNq`. -/
def Narb (n q k g : ℕ) (Δ θ : ℝ) : ℕ := arbNord n q k g Δ θ + midJ k * arbNq n q k g Δ θ

end StrongKDesign
