import Designs.Model.SweepStatement
import Results.Definitions.Laws

/-!
# Strong `k`-designs from consecutive sweeps with cost `k log(2k)`: statement

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

Let `Pw` be a class of sweeps of a connected graph `G`, and suppose that `R₂ ε'` consecutive sweeps in `Pw` are a strong
`ε'`-approximate 2-design (`K2Tiled`). A schedule that contains `R` consecutive sweeps in `Pw` is split into a seed, a middle part, a
second middle part and a second seed. The two seeds use `⌈R₂ ε'⌉` sweeps each.

* `SweepSharpDesignPoly`: the same count with seed accuracy `(ε / (2nk))^A`. For two-copy
  counts that depend on the accuracy through `log (n/ε')` this gives the same depth up to the constant `C`.

"Strong `ε`-approximate `k`-design" is `ApproxDesign.IsStrongDesign` (`Results/Definitions/Designs.lean`) for the law
`circuitLaw q S` of the circuit.

The constants depend only on the local dimension `q` and the sweep parameter `g`. The dependence on `k` is explicit.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign circuitLaw)

/-- The same count with seed accuracy `(ε / (2nk))^A`. -/
def SweepSharpDesignPoly : Prop :=
  ∀ (q g : ℕ), 2 ≤ q → 1 ≤ g → ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
    ∀ (k n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) (Pw : List (Edge n) → Prop) (R₂ : ℝ → ℝ) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ B, Pw B → GraphSweep G g B) →
      K2Tiled n q Pw R₂ → HasWindows S 1 (Tiled R Pw) →
      2 * (⌈R₂ ((ε / (2 * n * k)) ^ A)⌉₊ : ℝ) + C * k * Real.log (2 * k) * Real.log (2 * n * k / ε) ≤ R →
      IsStrongDesign (circuitLaw q S) k ε

end StrongKDesign

end
