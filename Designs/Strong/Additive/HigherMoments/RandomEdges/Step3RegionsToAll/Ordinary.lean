import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.PathConstants
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step3RegionsToAll.OneState

/-!
# Ordinary sectors for random edges of a `c`-edge-connected graph

## Main results

* `secLeW_ordinary_cut`: for `p = 0` or `p' = 0`, after any `a` gates and `s ≥ (1 + A) Λ` further gates drawn from
  `reW G` with `A ≥ rcAord q k E c Δ`, `D(Φ^{a+s}ρ‖E Φ^{a+s}ρ) ≤ tmin`. It is `secLeW_ordinary_reW`
  (`Misc/Designs/Architectures/Expander/RandomEdgeExp/QSectorW.lean`) with the rate `reAord`
  (`Misc/Designs/StrongKDesign/RandomEdge/ExpanderStatement.lean`) replaced by `rcAord`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n q k : ℕ} {Δ θ : ℝ}

/-- **Ordinary sectors for random edges of a `c`-edge-connected graph.** -/
theorem secLeW_ordinary_cut (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c : ℕ} (hconn : G.Connected)
    (hc : G.IsEdgeConnected c) {p p' : ℕ} (hs0 : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) {A : ℝ}
    (hA : rcAord q k (reE G) c Δ ≤ A) (a : ℕ) {s : ℕ} (hs : (1 + A) * arbLam n q k θ ≤ s) :
    SecLeW n q (reW G) p p' (a + s) (midTmin k θ) := by
  intro α _ _ ρ0 hρ0 hpd0
  have hw0 : ∀ e, 0 ≤ reW G e := reW_nonneg G
  have hw1 : ∑ e, reW G e = 1 := sum_reW (reE_pos hn hconn)
  have hρpd := posDef_annChanW p p' α (reW G) hw0 hw1 a hpd0
  have hρtr : (annChanW p p' α (reW G) a ρ0).trace.re = 1 := by
    rw [trace_annChanW p p' α (reW G) hw1]; exact hρ0.2
  have hstat : ∀ t < s,
      Rqc.Drel (annChanW p p' α (reW G) t (annChanW p p' α (reW G) a ρ0))
        (haarCE p p' α (annChanW p p' α (reW G) t (annChanW p p' α (reW G) a ρ0))) ≤
      rcAord q k (reE G) c Δ *
        gAvgW p p' α (reW G) (annChanW p p' α (reW G) t (annChanW p p' α (reW G) a ρ0)) + 0 := by
    intro t _
    rw [add_zero]
    refine Drel_haarCE_le_rcAord hq hΔ hgap hs0 hpk hn hconn hc α
      (posDef_annChanW p p' α (reW G) hw0 hw1 t hρpd) ?_
    rw [trace_annChanW p p' α (reW G) hw1]; exact hρtr
  have heng := annEngineW (β := 0) hq hk hn hθ hθ2 hw0 hw1 hpk (rcAord_nonneg hq hΔ _ c) hA le_rfl hρpd hρtr hs
    hstat
  have ht := midTmin_pos (k := k) hθ
  rw [annChanW_add]
  linarith

end StrongKDesign

end
