import StrongKDesign.MiddleArbConstStatement

/-!
# Explicit constants of the middle theorem for arbitrary `g`-sweeps, routed comparison: definitions

This file imports only Mathlib (through the Statement file `StrongKDesign/MiddleArbConstStatement.lean`) and is part of
the audit surface. It defines the counts `arbA0R`, `NarbR` of the middle theorem for arbitrary `g`-sweep schedules
in which the comparison of a virtual pair with the gates of its tree path is gap-free: a virtual gate is routed along
the tree path with swap gates (Lemma 3.1 of the bounded-degree notes), and the Jensen–Shannon divergence obeys
`JS(ρ, E_f ρ) ≤ 33 Σ_{e∈π(f)} JS(ρ, E_e ρ)` (`StrongKDesign/Middle/RouteSwap.lean`). The factor
`arbK4 q k Δ = (2 log 4 + 16 k log q)/Δ + 4` of `arbA0` becomes the number `33`; all other constants are those of
`MiddleArbConstStatement.lean` (`arbKblk`, `arbPsweep`, `arbLam`, `midJ`, `etaArb`).

## Definitions

* `arbA0R = 2 · arbKblk · 33 · arbPsweep` (congestion 2), `arbAR = 2 arbA0R`;
* `arbNordR = ⌈(1 + arbAR) arbLam⌉₊`, `arbNqR = ⌈(1 + arbA0R) arbLam⌉₊`;
* **`NarbR n q k g Δ θ = arbNordR + midJ k · arbNqR`**.

Since `pathGap q k ≤ 1`, `arbK4 q k Δ > 33` for `k ≥ 3`, `q ≥ 2`, `0 < Δ ≤ 1`, so `NarbR ≤ Narb` there
(`NarbR_le_Narb`, `StrongKDesign/MiddleArbRoute.lean`).
-/

noncomputable section

namespace StrongKDesign

/-- Rate without gluing, routed comparison: `2 Kblk · 33 · Psweep` (congestion 2). -/
def arbA0R (n q k g : ℕ) (Δ θ : ℝ) : ℝ := 2 * arbKblk n q k Δ θ * 33 * arbPsweep q k g

/-- Rate of the ordinary and `Q` sectors on a large system: `2 a0`. -/
def arbAR (n q k g : ℕ) (Δ θ : ℝ) : ℝ := 2 * arbA0R n q k g Δ θ

/-- Sweeps for the ordinary sector: `⌈(1 + a) Λ⌉₊`. -/
def arbNordR (n q k g : ℕ) (Δ θ : ℝ) : ℕ := ⌈(1 + arbAR n q k g Δ θ) * arbLam n q k θ⌉₊

/-- Sweeps per pair-removal level: `⌈(1 + a0) Λ⌉₊`. -/
def arbNqR (n q k g : ℕ) (Δ θ : ℝ) : ℕ := ⌈(1 + arbA0R n q k g Δ θ) * arbLam n q k θ⌉₊

/-- The number of sweeps `N(θ)` with the routed comparison: `arbNordR + (k/2) arbNqR`. -/
def NarbR (n q k g : ℕ) (Δ θ : ℝ) : ℕ := arbNordR n q k g Δ θ + midJ k * arbNqR n q k g Δ θ

end StrongKDesign
