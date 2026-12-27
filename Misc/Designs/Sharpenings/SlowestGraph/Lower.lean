import Designs.CutBounds.LightCone
import Designs.Operational.TwoQuery
import Designs.TwoCopies.Criteria.CriteriaProof
import Misc.Designs.Sharpenings.SlowestGraph.Boundary

/-!
# The lower bound for lollipops

The voter chain starts at the free end of the path. Only one edge can move its largest site further along the path, so
the largest site moves with speed at most `wallSpeed q` per `E` gates. Before it reaches the complete graph, no site of
the complete graph is active, and by the influence criterion the circuit is not a strong 2-design.
-/

open Finset

noncomputable section

namespace StrongDesign.SlowestGraph

open StrongKDesign (reE reW)
open ApproxDesign (IsStrongDesign randomEdgeLaw)

/-- The probability that a site of the complete graph is active after `T` gates. -/
theorem clique_active_le {q n L : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ L) (hLn : L + 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (T : ℕ) (x : Fin n) (hx : x.1 = 0) :
    ∑ D ∈ univ.filter (fun D : Finset (Fin n) => ∃ y ∈ D, L ≤ y.1), (annVoter q (reW (lollipop n L)) ^ T) {x} D ≤
      Real.exp (r * (wallSpeed q + r) * T / reE (lollipop n L) - r * L) := by
  sorry

theorem not_isStrongDesign_lollipop {q : ℕ} (hq : 2 ≤ q) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ T : ℕ, (T : ℝ) ≤ (1 - δ) * (2 / 27) * (n : ℝ) ^ 3 / wallSpeed q →
      ∀ k : ℕ, 2 ≤ k → ¬ IsStrongDesign (randomEdgeLaw q (reW (lollipop n (n / 3))) T) k (1 - ε) := by
  sorry

end StrongDesign.SlowestGraph

end
