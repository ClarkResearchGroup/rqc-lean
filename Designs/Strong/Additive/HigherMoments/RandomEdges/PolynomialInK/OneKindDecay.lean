import Designs.Graphs.PackingFamily
import Designs.KCopies.Step3RegionsToAll.Chain
import Designs.Strong.Additive.HigherMoments.RandomEdges.AllToAll.Middle
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step3RegionsToAll.OneState
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.Mixed
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.BlockCost
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.CountDefs

/-!
# Entropy decay in the sectors with one kind of copy

In the sectors `p = 0` or `p' = 0` no Bell weights occur. The Haar average on all sites is compared with interval blocks
along the virtual paths of a packing of spanning trees (`Drel_regionCE_univ_le_two_mul_blocks`), and the blocks with the
gates by `sum_regionCE_blocks_le`: `D(σ‖E σ) ≤ 2 a (E/rcSigma c) · gAvgW σ` with `a = pkA q k Δ`. One gate lowers the
relative entropy by at least `gAvgW`.

## Main results

* **`Drel_oneKind_le`**: `pkDecay` random edges bring every state of such a sector within relative entropy `t` of Haar.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ : ℝ}

/-- **Entropy decay in the sectors `(p, 0)` and `(0, p')`**, for every state; `p = p' = 0` is included. -/
theorem Drel_oneKind_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) {c : ℕ} (hc : G.IsEdgeConnected c) {t : ℝ}
    (ht : 0 < t) (hL : pkL n q k Δ t ≤ n) {p p' : ℕ} (h0 : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) {α : Type}
    [Fintype α] [DecidableEq α] {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α)) {s : ℕ} (hs : pkDecay n q k (reE G) c Δ t ≤ s) :
    Rqc.Drel (annChanW p p' α (reW G) s ρ) (haarCE p p' α (annChanW p p' α (reW G) s ρ)) ≤ t := by
  sorry

end StrongKDesign

end
