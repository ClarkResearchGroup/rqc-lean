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

* `PeriodicProfileDesign`: `R ≥ 48 Δ Σ_G + C k log(2k) log(2nk/ε)`, `C = C(q, Δ)`, where `Σ_G = boundarySum G` is
  the edge-boundary sum;
* `PeriodicDesign`: `R ≥ C (min (Σ_G, Φ) + k log(2k) log(2nk/ε))`, `C = C(q, Δ, χ)`, where `Φ = diam G` for
  `Δ − 1 ≤ q²` and `Φ = D^α n^{1−α}`, `D = diam G`, above that degree;
* `PeriodicDesignFixedK`: `R ≥ C (min (Σ_G, Φ) + log(n/ε))` for one `k`, `C = C(q, Δ, χ, k)`.

In the first two, `C` does not depend on `k` or `n`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- `Φ(G)`: the diameter for `Δ − 1 ≤ q²`, and `D^α n^{1−α}` with `α = log (q²) / log (Δ − 1)` above. -/
def sweepPhi (q Δ : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  if Δ ≤ q ^ 2 + 1 then (G.diam : ℝ)
  else (G.diam : ℝ) ^ pathAlpha q Δ * (n : ℝ) ^ (1 - pathAlpha q Δ)

/-- **Repeated sweep, count from the edge boundaries.** -/
def PeriodicProfileDesign : Prop :=
  ∀ (q Δ : ℕ), 2 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (k n χ : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B₀ →
      HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      48 * Δ * boundarySum G + C * k * Real.log (2 * k) * Real.log (2 * n * k / ε) ≤ R →
      SErrLe (lawAvg (q := q) S) k ε

/-- **Repeated sweep.** -/
def PeriodicDesign : Prop :=
  ∀ (q Δ χ : ℕ), 2 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B₀ →
      HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * (min (boundarySum G) (sweepPhi q Δ G) + k * Real.log (2 * k) * Real.log (2 * n * k / ε)) ≤ R →
      SErrLe (lawAvg (q := q) S) k ε

/-- **Repeated sweep, fixed `k`.** -/
def PeriodicDesignFixedK : Prop :=
  ∀ (q Δ χ k : ℕ), 2 ≤ q → 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B₀ →
      HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * (min (boundarySum G) (sweepPhi q Δ G) + Real.log ((n : ℝ) / ε)) ≤ R →
      SErrLe (lawAvg (q := q) S) k ε

end StrongKDesign

end
