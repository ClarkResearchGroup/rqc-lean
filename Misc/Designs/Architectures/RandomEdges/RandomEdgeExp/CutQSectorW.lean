import Misc.Designs.Architectures.RandomEdges.RandomEdgeExp.SingleQSectorW
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.Mixed

/-!
# The `Q` sectors on a `c`-edge-connected graph

This file holds the part of `Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/Mixed.lean` that only
superseded results use.

Gates are Haar on `U(q²)` on an ordered edge of a connected graph `G`, drawn uniformly (`reW G`), and `G` is
`c`-edge-connected. With `σ = rcSigma c = max 1 (c/2)` and `E = reE G`, the abstract decay theorem
`qsec_decay_of_family_cap` (`Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/MixedDecay.lean`) is
applied on the time scale `Es = E/σ` to the block family of a fractional packing of spanning trees
(`Designs/Graphs/PackingFamily.lean`): the interval blocks of a virtual path of each tree, with the tree's probability
as weight, and one block per edge of `G` with weight `1/(σ · 25 M²)`, `M = rsM q k Δ`. Every edge lies in blocks of
total weight at most `6/σ`
(`graphPacking_rcSigma`, `pblk_mult_le`), and every set of sites with `1 ≤ |A| < n` has at least `σ` crossing edges
(`rcSigma_le_card_bd`). The constants are those of `qsecLeW_single` with `E` replaced by `Es`. Write-up:
`Notes/14_12_tree_packing_lift.tex`, Sections 2–4.

## Main results

* **`qsecLeW_cut`**: if `rsL ≤ n` and the first `a` gates have `(1,1)` error at most `rsEta`, then every
  `Q`-supported state of the sector `(r + 1, r' + 1)` (`r + r' + 2 ≤ k`) satisfies
  `D(Φ^{a+s}ρ‖EΦ^{a+s}ρ) ≤ midTmin k θ` for `s ≥ rcNQ`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n q k : ℕ} {Δ θ : ℝ}

/-- **The `Q` sectors on a `c`-edge-connected graph.** If `rsL ≤ n` and the first `a` i.i.d. random edges of a
connected `c`-edge-connected graph `G` have `(1,1)` error at most `rsEta`, every state of the sector
`(r + 1, r' + 1)` (`r + r' + 2 ≤ k`) supported on `Q = 1 − pairProj` satisfies `D(Φ^{a+s}ρ‖EΦ^{a+s}ρ) ≤ midTmin k θ`
for `s ≥ rcNQ`. -/
theorem qsecLeW_cut (hq : 2 ≤ q) (hk : 2 ≤ k) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected)
    {c : ℕ} (hc : G.IsEdgeConnected c)
    (hL : rsL n q k Δ θ ≤ n) {r r' : ℕ} (hrk : r + r' + 2 ≤ k) {a : ℕ}
    (hW : ParErrLe (iidLawW n q (reW G) a) 1 1 (rsEta n q k Δ θ)) {s : ℕ}
    (hs : rcNQ n q k (reE G) c Δ θ ≤ s) : QSecLeW n q (reW G) r r' (a + s) (midTmin k θ) := by
  intro α _ _ ρ₀ hρ₀ hQ
  have hn2 : 2 ≤ n := by
    have := sixteen_le_rsM q k Δ
    have := amax_lt_rsL n q k Δ θ
    omega
  have hw0 : ∀ e, 0 ≤ reW G e := reW_nonneg G
  have hw1 : ∑ e, reW G e = 1 := sum_reW (reE_pos hn2 hconn)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  set δ₀ := min (1 / 2) (1 / (q : ℝ) ^ (2 * rsL n q k Δ θ)) with hδ₀def
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  refine le_of_tendsto
    ((annW_continuousWithinAt hw0 hw1 (a + s) α hρ₀).tendsto.comp (Rqc.tendsto_mixId hρ₀)) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  have hδ1 : δ ≤ 1 / 2 := hδ.2.le.trans (min_le_left _ _)
  have hδL : δ ≤ 1 / (q : ℝ) ^ (2 * rsL n q k Δ θ) := hδ.2.le.trans (min_le_right _ _)
  have htr₀ : (annChanW (r + 1) (r' + 1) α (reW G) a (Rqc.mixId δ ρ₀)).trace.re = 1 := by
    rw [trace_annChanW _ _ α _ hw1]
    exact Rqc.re_trace_mixId hρ₀.2 δ
  have h := qsec_cut_of_cap hq hk hθ hΔ hgap hconn hc hL hrk
    (posDef_annChanW _ _ α _ hw0 hw1 a (Rqc.posDef_mixId hρ₀.1 hρ₀.2 hδ.1 (by linarith))) htr₀
    (fun t S _ hS => by
      rw [← annChanW_add]
      exact re_trace_bellK_seed_le hq hw0 hw1 hW t hρ₀ hQ hδ.1 hδ1 le_rfl hδL S hS) hs
  show Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) (a + s) (Rqc.mixId δ ρ₀))
    (haarCE (r + 1) (r' + 1) α (annChanW (r + 1) (r' + 1) α (reW G) (a + s) (Rqc.mixId δ ρ₀))) ≤ _
  rw [annChanW_add, haarCE_annChanW _ _ α _ hw1 s]
  exact h

end StrongKDesign

end
