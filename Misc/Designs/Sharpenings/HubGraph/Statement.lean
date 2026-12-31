import Designs.Model.GraphWeightStatement
import Designs.Weak.Relative.SecondMoments.ArchitecturesStatement
import Results.Definitions.Designs
import Results.Definitions.ScheduleLaw

/-!
# Random edges of a hub graph, `k = 2`, strong additive error (statement)

This file imports only Mathlib (through the Statement files of `Designs` and `Results`).

`StrongDesignHubGraph`: there are graphs, one for every number `n` of sites, in which most sites are split into separate
cliques that are joined only through a small central clique (the hub), such that `(q² + 1)/(4 (q² - 1)) n log n` gates on
random edges of the graph form a strong 2-design with additive error tending to zero. For qubits this is `0.42 n log n`
gates. The same graphs serve every local dimension `q`. The circuit has no one-site gates.

By `RandomEdgeAdditiveLowerSharp` (`Results/LowerBounds/EveryCircuit`) no graph does better. By `TwoDesignPairsLower`
(`Results/LowerBounds/TwoDesignsSharp`) the complete graph needs `1.25 n log n` gates for qubits, three times as many.
-/

noncomputable section

namespace StrongDesign

open StrongKDesign
open ApproxDesign (IsStrongDesign scheduleLaw)

/-- `G` is connected, the sites of `hub` form a clique, the other sites are split into cliques, at least two, and no edge
joins two of these cliques. So the cliques are joined only through the hub. -/
structure IsHubGraph {n : ℕ} (G : SimpleGraph (Fin n)) (hub : Finset (Fin n)) : Prop where
  connected : G.Connected
  hub_clique : ∀ x ∈ hub, ∀ y ∈ hub, x ≠ y → G.Adj x y
  cliques : ∀ x y z, x ∉ hub → y ∉ hub → z ∉ hub → G.Adj x y → G.Adj y z → x ≠ z → G.Adj x z
  two_cliques : ∃ x y, x ∉ hub ∧ y ∉ hub ∧ x ≠ y ∧ ¬ G.Adj x y

/-- **Random edges of a hub graph, strong additive error.** There are hub graphs `G n` on `n` sites, with hubs of `o(n)`
sites, such that for `η, ε > 0` and all large `n`, `T ≥ (1 + η) (q² + 1)/(4 (q² - 1)) n log n` independent gates on
uniformly random edges of `G n` form a strong 2-design with additive error `ε`. -/
def StrongDesignHubGraph : Prop :=
  ∃ (G : ∀ n, SimpleGraph (Fin n)) (_ : ∀ n, DecidableRel (G n).Adj) (hub : ∀ n, Finset (Fin n)),
    (∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ((hub n).card : ℝ) ≤ η * n) ∧
    (∃ n₀ : ℕ, ∀ n, n₀ ≤ n → IsHubGraph (G n) (hub n)) ∧
    ∀ (q : ℕ) (η ε : ℝ), 2 ≤ q → 0 < η → 0 < ε → ∃ n₀ : ℕ, ∀ (n T : ℕ) (h0 : ∀ e, 0 ≤ reW (G n) e)
      (h1 : ∑ e, reW (G n) e = 1), n₀ ≤ n →
      (1 + η) * (((q : ℝ) ^ 2 + 1) / (4 * ((q : ℝ) ^ 2 - 1)) * n * Real.log n) ≤ T →
        IsStrongDesign (scheduleLaw q (randomEdges (reW (G n)) h0 h1 T)) 2 ε

end StrongDesign

end
