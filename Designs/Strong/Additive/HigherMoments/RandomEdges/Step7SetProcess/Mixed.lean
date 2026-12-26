import Designs.Graphs.GraphPacking
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.RemainderTerms
import Designs.Graphs.PackingFamily

/-!
# The time scale of a `c`-edge-connected graph

Gates are Haar on a uniformly random edge of a connected graph `G` with `E = reE G` edges that is `c`-edge-connected.
With `σ = rcSigma c = max 1 (c/2)`, the time scale of the entropy decay is `E/σ` gates.

## Main results

* `rcSigma_le_reE`, `one_le_reE_div_rcSigma`: `σ ≤ E`, so `1 ≤ E/σ`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n q k : ℕ} {Δ θ : ℝ}

/-- `σ ≤ E` on a connected `c`-edge-connected graph: a single site has at least `σ` crossing edges. -/
theorem rcSigma_le_reE {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hn : 2 ≤ n) (hconn : G.Connected)
    {c : ℕ} (hc : G.IsEdgeConnected c) : rcSigma c ≤ (reE G : ℝ) := by
  obtain ⟨x0⟩ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h1 := rcSigma_le_card_bd hconn hc ({x0} : Finset (Fin n)) (by simp) (by simp; omega)
  have h2 : ((SetChain.bd G {x0}).card : ℝ) ≤ (reE G : ℝ) := by
    rw [reE_eq_card_edgeFinset]
    exact_mod_cast SetChain.card_bd_le G {x0}
  linarith

/-- `1 ≤ E/σ`. -/
theorem one_le_reE_div_rcSigma {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hn : 2 ≤ n)
    (hconn : G.Connected) {c : ℕ} (hc : G.IsEdgeConnected c) : 1 ≤ (reE G : ℝ) / rcSigma c := by
  rw [le_div_iff₀ (rcSigma_pos c), one_mul]
  exact rcSigma_le_reE hn hconn hc

end StrongKDesign

end
