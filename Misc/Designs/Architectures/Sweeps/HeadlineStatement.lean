import Designs.Model.SweepStatement
import Designs.Strong.Additive.SecondMoments.Sweeps.DiamPathStatement
import Designs.Strong.Additive.SecondMoments.Sweeps.DiamStatement
import Designs.Strong.Additive.SecondMoments.Sweeps.ProfileStatement
import Results.Definitions.Laws
import Results.Strong.Additive.HigherMoments.Sweeps.AnyGraph

/-!
# One fixed sweep repeated, one `k`: statement

This file imports only Mathlib (through the Statement files it imports).
The proof is in `Misc/Designs/Architectures/Sweeps/Headline.lean`.

* `PeriodicDesignFixedK`: `R ≥ C (min (Σ_G, Φ) + log(n/ε))` for one `k`, `C = C(q, Δ, χ, k)`.

Superseded: it follows from `PeriodicDesign`
(`Results/Strong/Additive/HigherMoments/Sweeps/AnyGraph.lean`), where the constant does not depend on `k`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign circuitLaw)

/-- **Repeated sweep, fixed `k`.** -/
def PeriodicDesignFixedK : Prop :=
  ∀ (q Δ χ k : ℕ), 2 ≤ q → 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B₀ →
      HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * (min (boundarySum G) (sweepPhi q Δ G) + Real.log ((n : ℝ) / ε)) ≤ R →
      IsStrongDesign (circuitLaw q S) k ε

end StrongKDesign

end
