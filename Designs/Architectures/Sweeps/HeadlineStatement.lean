import StrongKDesign.SweepStatement
import Architectures.Sweeps.DiamPathStatement
import Architectures.Sweeps.DiamStatement
import Architectures.Sweeps.ProfileStatement

/-!
# One fixed sweep repeated: strong `k`-designs, statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

`G` is a connected graph on `n` sites with maximum degree at most `Δ`, and `B₀` is a fixed sweep: every edge of `G`
exactly once, in at most `χ` layers of vertex-disjoint gates (`LayeredSweep`). A schedule that contains `R`
consecutive copies of `B₀` has strong `k`-error at most `ε`. `R` counts sweeps, so the depth is at most `χ R`.

* `PeriodicProfileDesign`: `R ≥ (256/3) W_G + C k log(2k) log(2nk/ε)`, `C = C(q, Δ, γ)`;
* `PeriodicDesign`: `R ≥ C (min (W_G, Φ) + k log(2k) log(2nk/ε))`, `C = C(q, Δ, χ, γ)`, where `Φ = diam G` for
  `Δ − 1 ≤ q²` and `Φ = D^α n^{1−α}`, `D = diam G`, above that degree;
* `PeriodicDesignFixedK`: the same count without the hypothesis on the path gap, with `C = C(q, Δ, χ, k)`.

In the first two, `γ > 0` is a lower bound on the path gap (`PathGapGe q k γ`), and `C` does not depend on `k` or `n`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- `Φ(G)`: the diameter for `Δ − 1 ≤ q²`, and `D^α n^{1−α}` with `α = log (q²) / log (Δ − 1)` above. -/
def sweepPhi (q Δ : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  if Δ ≤ q ^ 2 + 1 then (G.diam : ℝ)
  else (G.diam : ℝ) ^ pathAlpha q Δ * (n : ℝ) ^ (1 - pathAlpha q Δ)

/-- **Repeated sweep, count from the matching profile.** -/
def PeriodicProfileDesign : Prop :=
  ∀ (q Δ : ℕ) (γ : ℝ), 2 ≤ q → 0 < γ → ∃ C : ℝ, 0 < C ∧
    ∀ (k n χ : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B₀ →
      PathGapGe q k γ → HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      256 / 3 * profileW G + C * k * Real.log (2 * k) * Real.log (2 * n * k / ε) ≤ R →
      SErrLe (lawAvg (q := q) S) k ε

/-- **Repeated sweep.** -/
def PeriodicDesign : Prop :=
  ∀ (q Δ χ : ℕ) (γ : ℝ), 2 ≤ q → 0 < γ → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B₀ →
      PathGapGe q k γ → HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * (min (profileW G) (sweepPhi q Δ G) + k * Real.log (2 * k) * Real.log (2 * n * k / ε)) ≤ R →
      SErrLe (lawAvg (q := q) S) k ε

/-- **Repeated sweep, fixed `k`**, with no hypothesis on the path gap. -/
def PeriodicDesignFixedK : Prop :=
  ∀ (q Δ χ k : ℕ), 2 ≤ q → 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B₀ →
      HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * (min (profileW G) (sweepPhi q Δ G) + Real.log ((n : ℝ) / ε)) ≤ R →
      SErrLe (lawAvg (q := q) S) k ε

end StrongKDesign

end
