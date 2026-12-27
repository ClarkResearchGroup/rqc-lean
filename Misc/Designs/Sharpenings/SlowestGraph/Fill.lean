import Misc.Designs.Sharpenings.SlowestGraph.Counting
import Misc.Designs.Sharpenings.SlowestGraph.Potentials

/-!
# The voter chain on a graph is absorbed after `(ℓ / wallSpeed q + δ n) E` gates

`ℓ` is the number of sites of degree less than `δ n`. The two estimates of `Potentials.lean` hold for all times and all
sets with a small boundary at once, except with probability `exp (- c n)`; the rest is `small_count`.
-/

open Finset Rqc

noncomputable section

namespace StrongDesign.SlowestGraph

open StrongKDesign (reE reW)

theorem notAbs_le_exp {q : ℕ} (hq : 2 ≤ q) {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → ∀ (A : Finset (Fin n)) (T : ℕ),
      (((lowDegree G (δ * n)).card : ℝ) / wallSpeed q + δ * n) * reE G ≤ T →
        ∑ D, (annVoter q (reW G) ^ T) A D * Coins.notAbs D ≤ Real.exp (-(c * n)) := by
  sorry

end StrongDesign.SlowestGraph

end
