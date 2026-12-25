import Misc.Designs.StrongKDesign.RandomEdge.ExpanderStatement
import Designs.Graphs.GraphWindow
import Misc.Designs.StrongKDesign.Graph.Cells.TheoremM
import Designs.Graphs.EdgeWeight
import Misc.Designs.StrongKDesign.Graph.Cells.BlocksToGates
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogConst
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.EdgeSums

/-!
# Static inequalities for random edges of a graph

The static (single-state) inequalities of the random-edge argument, with the gate sums over `gEdges G` turned
into the averaged gate deficit `g_{w_G}(ρ) = Σ_e reW G e · D(ρ‖E_e ρ)` by Lemma A (`sum_gEdges_Drel_eq`).
Blueprint: section 5.ST of `Notes/wip/witness/random_edge_blueprint.md`, section 2 M3, M4, M5.

## Main results

* `two_mul_sum_qjs_le_reW`: `2 Σ_{e ∈ gEdges G} JS(ρ, E_e ρ) ≤ E · g_{w_G}(ρ)` for `ρ ≻ 0`.
* `Drel_haarCE_le_reAord` (ordinary sectors, M3): for `p = 0 ∨ p' = 0`, a connected `G` and a state `ρ ≻ 0`,
  `D(ρ‖Eρ) ≤ reAord q k E Δ · g_{w_G}(ρ)`.
* `vEdgeSum_le_reW` (virtual order to gates, M4): `vEdgeSum_v(ρ) ≤ 33 κ_J E · g_{w_G}(ρ)`.
* `staticM_reW` (**Theorem M per averaged gate**, M5): in a mixed sector, under `SleLarge`,
  `D(ρ‖Eρ) ≤ reAQ q k d E h Δ · g_{w_G}(ρ) + tr(Bad ρ)`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n q k : ℕ} {Δ θ : ℝ}

/-- Jensen–Shannon form of Lemma A: `2 Σ_{e ∈ gEdges G} JS(ρ, E_e ρ) ≤ E · g_{w_G}(ρ)`. -/
theorem two_mul_sum_qjs_le_reW {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (p p' : ℕ) (α : Type*)
    [Fintype α] [DecidableEq α] {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) :
    2 * ∑ e ∈ gEdges G, Rqc.qjs ρ (gateCE p p' α e ρ) ≤ (reE G : ℝ) * gAvgW p p' α (reW G) ρ := by
  rw [← sum_gEdges_Drel_eq G p p' α ρ, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  have hE := isCondExp_gateCE (q := q) p p' α e
  exact Rqc.two_mul_qjs_le_Drel hρ (hE.posDef hρ) (by rw [hE.trace])

/-- Ordinary sectors (M3): `D(ρ‖Eρ) ≤ E · randTreeC · g_{w_G}(ρ)`. -/
theorem Drel_haarCE_le_reAord (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) {p p' : ℕ}
    (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (α : Type*) [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤ reAord q k (reE G) Δ * gAvgW p p' α (reW G) ρ := by
  have h := Drel_haarCE_le_tree p p' α hq hΔ hgap hs hpk hn (isWindow_gEdges hconn) hρ htr
  have hsum : ∑ i : Fin (gEdges G).toList.length, Rqc.Drel ρ (gateCE p p' α (gEdges G).toList[i] ρ) =
      ∑ e ∈ gEdges G, Rqc.Drel ρ (gateCE p p' α e ρ) := by
    rw [← Finset.sum_map_toList (gEdges G) (fun e => Rqc.Drel ρ (gateCE p p' α e ρ)),
      ← Fin.sum_univ_fun_getElem]
    rfl
  rw [hsum, sum_gEdges_Drel_eq] at h
  calc Rqc.Drel ρ (haarCE p p' α ρ) ≤ _ := h
    _ = reAord q k (reE G) Δ * gAvgW p p' α (reW G) ρ := by
      unfold reAord randTreeC
      rw [randEdgeCpath_eq]
      ring

/-- Virtual order to gates (M4): `vEdgeSum_v(ρ) ≤ 33 κ_J E · g_{w_G}(ρ)`. -/
theorem vEdgeSum_le_reW (hq : 1 ≤ q) {p p' : ℕ} (hpk : p + p' ≤ k) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (VP : VPath (gEdges G).toList) (α : Type*) [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) :
    vEdgeSum p p' α VP.v ρ ≤ 33 * sleKJ q k * (reE G : ℝ) * gAvgW p p' α (reW G) ρ := by
  have h1 : vEdgeSum p p' α VP.v ρ ≤
      66 * sleKJ q k * ∑ e ∈ gEdges G, Rqc.qjs ρ (gateCE p p' α e ρ) :=
    vEdgeSum_le_gEdges p p' α hq hpk VP hρ
  have h2 := two_mul_sum_qjs_le_reW (G := G) p p' α hρ
  have hK := ten_le_sleKJ (q := q) (k := k)
  calc vEdgeSum p p' α VP.v ρ ≤ 66 * sleKJ q k * ∑ e ∈ gEdges G, Rqc.qjs ρ (gateCE p p' α e ρ) := h1
    _ = 33 * sleKJ q k * (2 * ∑ e ∈ gEdges G, Rqc.qjs ρ (gateCE p p' α e ρ)) := by ring
    _ ≤ 33 * sleKJ q k * ((reE G : ℝ) * gAvgW p p' α (reW G) ρ) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = 33 * sleKJ q k * (reE G : ℝ) * gAvgW p p' α (reW G) ρ := by ring

section Cell

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- **Theorem M per averaged gate** (M5): `D(ρ‖Eρ) ≤ (E C_M / 2) · g_{w_G}(ρ) + tr(Bad ρ)`. -/
theorem staticM_reW (hq : 2 ≤ q) {d : ℕ} (hd : 1 ≤ d) {h : ℝ} (hh : 0 < h) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hdeg : MaxDegLe G d)
    (hexp : EdgeExpansionGe G h) (hL : SleLarge n q k d Δ θ) (VP : VPath (gEdges G).toList)
    (hrk : r + r' + 2 ≤ k) {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE (r + 1) (r' + 1) α ρ) ≤
      reAQ q k d (reE G) h Δ * gAvgW (r + 1) (r' + 1) α (reW G) ρ +
        (sleBadOp G VP.v q k d Δ θ r r' α * ρ).trace.re := by
  have h1 := staticM hq hd hh hΔ hgap hdeg hexp hL VP hrk hρ htr
  have h2 := two_mul_sum_qjs_le_reW (G := G) (r + 1) (r' + 1) α hρ
  have hC := sleCM_pos (k := k) (d := d) hq hh hΔ
  have h3 := mul_le_mul_of_nonneg_left h2 hC.le
  unfold reAQ
  linarith only [h1, h3]

end Cell

end StrongKDesign

end
