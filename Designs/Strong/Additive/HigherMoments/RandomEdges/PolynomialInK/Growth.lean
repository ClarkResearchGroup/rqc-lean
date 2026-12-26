import Designs.Graphs.GraphPacking
import Designs.KCopies.Averages.RandomEdge
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.EdgeSums
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step4PairsAreRare.Growth
import Designs.Strong.Additive.HigherMoments.Sweeps.SeedFilter

/-!
# Bell weights under random edges: from `D₀ α^|A|` to twice the random value

A traceless state `σ` whose Bell weights are at most `D₀ α^|A|`, `α = colourAlpha q k`, is subjected to `s` uniformly
random edges of a connected, `c`-edge-connected graph with `E` edges. After `s ≥ (25 k/9) (E/rcSigma c) (log D₀ + 2 L log q)`
gates every Bell weight on at most `L` sites is at most twice its value `u_S = q^(−2|S|)` in a random state.

As in `Sweeps/ColouringBurnIn.lean`, the function `q^(−|A|) + D₀ μ^t (q α)^|A|` (the second term `0` on `∅` and on all
sites) dominates `q^|A| tr(Ω_A Φ^t σ)`. A random edge crosses a nontrivial set with probability at least
`rcSigma c / E`, so one gate multiplies the second term by at most `1 − (9/(25 k)) rcSigma c / E`.

## Main results

* **`latPair_annChanW_le_two_bellU`**: the bound `2 u_S` for one label `(i, j)`;
* **`bellK_annChanW_mixId_le`**: the bound `3 u_S` for the average over the labels, when the start state is mixed with
  a weight `δ ≤ 1` of the maximally mixed state.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign SweepColour

variable {n q r r' k : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- **Bell weights after `s` random edges**: at most `2 u_S` for `|S| ≤ L`. -/
theorem latPair_annChanW_le_two_bellU (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hconn : G.Connected) {c : ℕ} (hc : G.IsEdgeConnected c)
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hσ : σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hh : harmProj n q (r + 1) (r' + 1) α * σ = σ) {D₀ : ℝ} (hD : 1 ≤ D₀)
    (hcap : CapH n q (fun A => D₀ * colourAlpha q k ^ A.card) (r + 1) (r' + 1) α σ) {L s : ℕ}
    (hs : 25 * (k : ℝ) / 9 * ((reE G : ℝ) / rcSigma c) * (Real.log D₀ + 2 * (L : ℝ) * Real.log q) ≤ s)
    (S : Finset (Fin n)) (hS : S.card ≤ L) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    (latPair α S i j * annChanW (r + 1) (r' + 1) α (reW G) s σ).trace.re ≤ 2 * bellU q S := by
  sorry

/-- **Averaged Bell weights after `s` random edges, regularised start state**: at most `3 u_S` for `|S| ≤ L`. -/
theorem bellK_annChanW_mixId_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hconn : G.Connected) {c : ℕ} (hc : G.IsEdgeConnected c)
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hσ : σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hh : harmProj n q (r + 1) (r' + 1) α * σ = σ) {D₀ : ℝ} (hD : 1 ≤ D₀)
    (hcap : CapH n q (fun A => D₀ * colourAlpha q k ^ A.card) (r + 1) (r' + 1) α σ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) {L s : ℕ}
    (hs : 25 * (k : ℝ) / 9 * ((reE G : ℝ) / rcSigma c) * (Real.log D₀ + 2 * (L : ℝ) * Real.log q) ≤ s)
    (S : Finset (Fin n)) (hS : S.card ≤ L) :
    (bellK α S * annChanW (r + 1) (r' + 1) α (reW G) s (Rqc.mixId δ σ)).trace.re ≤ 3 * bellU q S := by
  sorry

end StrongKDesign

end
