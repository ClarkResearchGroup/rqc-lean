import Designs.KCopies.Step3RegionsToAll.WeightedFamily
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.Mixed
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.BlockCost
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.CountDefs

/-!
# Entropy decay in the sectors with both kinds of copies, at a rate linear in `k`

The argument of `Step7SetProcess/MixedDecay.lean` and `Step7SetProcess/Mixed.lean` with two sharper inputs: the static
bound of a block is linear in `k` (`sum_latIndepCE_blocks_le`, coefficient `a = pkA q k Δ`), and the Haar average on all
sites is compared with the blocks at constant `2` (`haarCE_le_family_mix_sharp`).

## Main results

* **`Drel_mixed_le_of_cap`**: a positive definite state whose Bell weights on at most `pkL` sites stay below `3 u_S` is
  within relative entropy `t` of Haar after `pkDecay` random edges.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ : ℝ}

/-- **Entropy decay from a cap on the Bell weights**, sectors `(r + 1, r' + 1)` with `r + r' + 2 ≤ k`. -/
theorem Drel_mixed_le_of_cap (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) {c : ℕ} (hc : G.IsEdgeConnected c) {t : ℝ}
    (ht : 0 < t) (hL : pkL n q k Δ t ≤ n) {r r' : ℕ} (hrk : r + r' + 2 ≤ k) {α : Type} [Fintype α] [DecidableEq α]
    {σ₀ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hσ₀ : σ₀.PosDef)
    (htr₀ : σ₀.trace.re = 1)
    (hcap : ∀ (u : ℕ) (S : Finset (Fin n)), 1 ≤ S.card → S.card ≤ pkL n q k Δ t →
      (bellK α S * annChanW (r + 1) (r' + 1) α (reW G) u σ₀).trace.re ≤ 3 * bellU q S)
    {s : ℕ} (hs : pkDecay n q k (reE G) c Δ t ≤ s) :
    Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) s σ₀)
      (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) s σ₀)) ≤ t := by
  sorry

end StrongKDesign

end
