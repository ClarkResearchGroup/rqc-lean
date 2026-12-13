import StrongKDesign.RandomEdge.Exp.ArbWeightW
import StrongKDesign.RandomEdge.Exp.Static
import StrongKDesign.RandomEdge.Exp.Const
import StrongKDesign.RandomEdge.Exp.LevelsW
import StrongKDesign.RandomEdge.Annealed.Ordinary

/-!
# Small systems and region levels for random edges

Theorem RE′ only. Notation of `StrongKDesign/RandomEdgeExp/Base.lean`: gates on an ordered edge of a connected
graph `G` drawn from `w_G = reW G`, `Φ^T = annChanW p p' α w_G T`, `E = haarCE`, `x(σ) = D(σ‖Eσ)`,
`g(σ) = gAvgW p p' α w_G σ`, `tmin = midTmin k θ`, `ℓ = arbEll n q k θ`. `v = VP.v` is a virtual order of the
sites routed along the edges of `G` (`vPath_exists`), and `vEdgeSum_v ≤ 33 κ_J E g` (`vEdgeSum_le_reW`).

* Small system (`n < 2ℓ`): Lemma 4.3 on all `n` sites of `v` gives `x ≤ arbKblk vEdgeSum_v ≤ reAreg g`, and the
  engine `annEngineW` with `β = 0` and `reAreg ≤ reAarb` gives `x ≤ tmin/2` after `reNarbQ` gates.
* Region level (`2ℓ ≤ n`): with `F` the twirl of the first `2ℓ` sites of `v` and `Z = pinch (pairProj r r' α)`,
  `x(σ) ≤ D(σ‖Fσ) + D(Fσ‖Z Fσ) + D(Zσ‖E Zσ)` (`Rqc.Drel_le_add_pinch`), `D(σ‖Fσ) ≤ arbKblk vEdgeSum_v ≤ reAreg g`
  and `D(Fσ‖Z Fσ) ≤ tmin` (`cohLeRW_arb`, seed accuracy `etaArb`).

## Main results

* `secLeW_small_reW`: every sector on a small system, after `a + s` gates, `s ≥ reNarbQ`, is within `tmin / 2`;
* `lvlStepW_region`: the level step at rate `reAreg` on a large system (seed accuracy `etaArb`);
* **`lvlStepW_reAlvlArb`**: the level step at rate `reAlvlArb` (the better of Lemma C, when the cells fit, and
  the region step), seed accuracy `etaArbP`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n q k : ℕ} {Δ θ : ℝ}

/-- **Small system, every sector** (`n < 2ℓ`): after any `a` gates and `s ≥ reNarbQ` further gates drawn from
`reW G`, `D(Φ^{a+s}ρ‖E Φ^{a+s}ρ) ≤ tmin / 2`. -/
theorem secLeW_small_reW (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hn : n < 2 * arbEll n q k θ) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) {p p' : ℕ} (hpk : p + p' ≤ k) (a : ℕ) {s : ℕ}
    (hs : reNarbQ n q k (reE G) Δ θ ≤ s) : SecLeW n q (reW G) p p' (a + s) (midTmin k θ / 2) := by
  intro α _ _ ρ0 hρ0 hpd0
  obtain ⟨VP⟩ := vPath_exists hn2 (isWindow_gEdges hconn)
  have hw0 : ∀ e, 0 ≤ reW G e := reW_nonneg G
  have hw1 : ∑ e, reW G e = 1 := sum_reW (reE_pos hn2 hconn)
  have hρpd := posDef_annChanW p p' α (reW G) hw0 hw1 a hpd0
  have hρtr : (annChanW p p' α (reW G) a ρ0).trace.re = 1 := by
    rw [trace_annChanW p p' α (reW G) hw1]; exact hρ0.2
  have hK4 := arbKblk_ge_four (n := n) (k := k) (θ := θ) hq hΔ
  have hstat : ∀ t < s,
      Rqc.Drel (annChanW p p' α (reW G) t (annChanW p p' α (reW G) a ρ0))
        (haarCE p p' α (annChanW p p' α (reW G) t (annChanW p p' α (reW G) a ρ0))) ≤
      reAreg n q k (reE G) Δ θ *
        gAvgW p p' α (reW G) (annChanW p p' α (reW G) t (annChanW p p' α (reW G) a ρ0)) + 0 := by
    intro t _
    rw [add_zero]
    set σ := annChanW p p' α (reW G) t (annChanW p p' α (reW G) a ρ0) with hσdef
    have hσpd : σ.PosDef := posDef_annChanW p p' α (reW G) hw0 hw1 t hρpd
    have hσtr : σ.trace.re = 1 := by rw [hσdef, trace_annChanW p p' α (reW G) hw1]; exact hρtr
    have h1 := Drel_pathSitesV_le_prefix hq hΔ hgap hpk VP.v hn2 (by omega : n ≤ 3 * arbEll n q k θ) le_rfl
      hσpd hσtr
    rw [pathSitesV_zero_full, ← haarCE_eq_regionCE_univ p p' α, ← vEdgeSum_eq_sum_range] at h1
    have h2 := vEdgeSum_le_reW (by omega) hpk VP α hσpd
    calc Rqc.Drel σ (haarCE p p' α σ) ≤ arbKblk n q k Δ θ * vEdgeSum p p' α VP.v σ := h1
      _ ≤ arbKblk n q k Δ θ * (33 * sleKJ q k * (reE G : ℝ) * gAvgW p p' α (reW G) σ) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = reAreg n q k (reE G) Δ θ * gAvgW p p' α (reW G) σ := by unfold reAreg; ring
  have hs' : (1 + reAarb n q k (reE G) Δ θ) * arbLam n q k θ ≤ s :=
    le_reNarbQ.trans (by exact_mod_cast hs)
  have heng := annEngineW (β := 0) hq hk hn2 hθ hθ2 hw0 hw1 hpk (reAreg_nonneg hq hΔ)
    (reAreg_le_reAarb hq hΔ) le_rfl hρpd hρtr hs' hstat
  rw [annChanW_add]
  linarith

section Lattice

variable {r r' : ℕ}

/-- **The region level step** (`2ℓ ≤ n`): if the first `a` gates drawn from `reW G` have `(1,1)` error `etaArb`,
the level step holds after `a + s` gates at rate `reAreg n q k (reE G) Δ θ` with slack `midTmin k θ`. -/
theorem lvlStepW_region (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hn : 2 * arbEll n q k θ ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (hrk : r + r' + 2 ≤ k) {a : ℕ}
    (hW : ParErrLe (iidLawW n q (reW G) a) 1 1 (etaArb n q k θ)) (s : ℕ) :
    LvlStepW n q (reW G) r r' (reAreg n q k (reE G) Δ θ) (a + s) (midTmin k θ) := by
  intro β _ _ ρ0 hρ0 hpd0
  obtain ⟨VP⟩ := vPath_exists hn2 (isWindow_gEdges hconn)
  have hpk : r + 1 + (r' + 1) ≤ k := by omega
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (reE_pos hn2 hconn)
  have hℓ := one_le_arbEll hq hk hn2 hθ hθ2
  have hK4 := arbKblk_ge_four (n := n) (k := k) (θ := θ) hq hΔ
  set σ := annChanW (r + 1) (r' + 1) β (reW G) (a + s) ρ0 with hσdef
  have hσ : σ.PosDef := posDef_annChanW _ _ β _ hw0 hw1 _ hpd0
  have hσtr : σ.trace.re = 1 := by rw [hσdef, trace_annChanW _ _ β _ hw1]; exact hρ0.2
  set B := pathSitesV VP.v 0 (2 * arbEll n q k θ) with hBdef
  have hcard : B.card = 2 * arbEll n q k θ := by rw [hBdef, card_pathSitesV VP.v hn]; omega
  set F := regionCE (q := q) (r + 1) (r' + 1) β B with hFdef
  -- the chain `x(σ) ≤ D(σ‖Fσ) + D(Fσ‖Z Fσ) + D(Zσ‖E Zσ)`
  have hE := isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) β
  have hF : Rqc.IsCondExp F := isCondExp_regionCE (r + 1) (r' + 1) β _
  have hFP : F (pairProj r r' β) = pairProj r r' β := regionCE_pairProj β _
  have hFZ : ∀ X, Rqc.pinch (pairProj r r' β) (F X) = F (Rqc.pinch (pairProj r r' β) X) := fun X =>
    Rqc.pinch_map_of_fixed hF hFP X
  have hPh := conjTranspose_pairProj (n := n) (q := q) (r := r) (r' := r') β
  have hPP := pairProj_mul_self (n := n) (q := q) (r := r) (r' := r') β
  have hPc := inRepCommutant_pairProj (n := n) (q := q) (r := r) (r' := r') β
  have hZ := Rqc.isCondExp_pinch hPh hPP
  have hEZ : ∀ X, haarCE (r + 1) (r' + 1) β (Rqc.pinch (pairProj r r' β) X) = haarCE (r + 1) (r' + 1) β X :=
    fun X => haarCE_pinch hPP hPc (pairCentral n q r r' β) X
  have hdec := Rqc.Drel_le_add_pinch hE hF hZ hFZ hEZ hσ hσtr
  -- the region term
  have h1 : Rqc.Drel σ (F σ) ≤
      arbKblk n q k Δ θ * ∑ j ∈ Finset.range (2 * arbEll n q k θ - 1), vEdgeDrel (r + 1) (r' + 1) β VP.v σ j :=
    Drel_pathSitesV_le_prefix hq hΔ hgap hpk VP.v (by omega) (by omega) hn hσ hσtr
  have hsub : ∑ j ∈ Finset.range (2 * arbEll n q k θ - 1), vEdgeDrel (r + 1) (r' + 1) β VP.v σ j ≤
      vEdgeSum (r + 1) (r' + 1) β VP.v σ := by
    rw [vEdgeSum_eq_sum_range]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      fun j _ _ => vEdgeDrel_nonneg _ _ β VP.v hσ hσtr j
  have h5 := vEdgeSum_le_reW (by omega) hpk VP β hσ
  have hreg : Rqc.Drel σ (F σ) ≤ reAreg n q k (reE G) Δ θ * gAvgW (r + 1) (r' + 1) β (reW G) σ := by
    calc Rqc.Drel σ (F σ) ≤ arbKblk n q k Δ θ *
          (33 * sleKJ q k * (reE G : ℝ) * gAvgW (r + 1) (r' + 1) β (reW G) σ) :=
        h1.trans (mul_le_mul_of_nonneg_left (hsub.trans h5) (by linarith))
      _ = _ := by unfold reAreg; ring
  -- the coherence term
  have hc : Rqc.Drel (F σ) (Rqc.pinch (pairProj r r' β) (F σ)) ≤ midTmin k θ :=
    cohLeRW_arb hq hk hn2 hθ hθ2 hw0 hw1 hcard hW s hrk β ρ0 hρ0 hpd0
  linarith only [hdec, hreg, hc]

/-- **The level step at rate `reAlvlArb`** (`2ℓ ≤ n`): if the first `a` gates drawn from `reW G` have `(1,1)`
error `etaArbP`, the level step holds after `a + s` gates at rate `reAlvlArb n q k (reE G) Δ θ` (Lemma C when the
cells fit and its rate is smaller, the region step otherwise) with slack `midTmin k θ`. -/
theorem lvlStepW_reAlvlArb (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hn : 2 * arbEll n q k θ ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (hrk : r + r' + 2 ≤ k) {a : ℕ}
    (hW : ParErrLe (iidLawW n q (reW G) a) 1 1 (etaArbP n q k θ)) (s : ℕ) :
    LvlStepW n q (reW G) r r' (reAlvlArb n q k (reE G) Δ θ) (a + s) (midTmin k θ) := by
  have hreg := lvlStepW_region hq hk hn2 hθ hθ2 hΔ hgap hn hconn hrk (parErrLe_mono hW etaArbP_le_etaArb) s
  by_cases hsm : lvlS k θ * lvlM q k ≤ n
  · rw [reAlvlArb_of_fit hsm]
    rcases min_choice (reAlvl n q k (reE G) Δ θ) (reAreg n q k (reE G) Δ θ) with h | h
    · rw [h]
      exact lvlStepW_cells hq hn2 hθ hθ2 hΔ hgap hsm hconn hrk (parErrLe_mono hW etaArbP_le_etaLvl) s
    · rw [h]
      exact hreg
  · rw [reAlvlArb_of_not_fit hsm]
    exact hreg

end Lattice

end StrongKDesign

end
