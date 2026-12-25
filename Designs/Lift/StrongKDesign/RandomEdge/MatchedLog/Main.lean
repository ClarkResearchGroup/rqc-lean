import StrongKDesign.Bridge2
import StrongKDesign.Hyp
import RqcLean.Channel.StrategyDuality
import RqcLean.Channel.TesterPerturb
import RqcLean.Channel.LinkAvg
import RqcLean.Channel.Index
import RqcLean.Channel.CoStrategyConj
import StrongKDesign.Mono
import RqcLean.Channel.Link
import StrongKDesign.Defs
import RqcLean.Channel.EffectFactor
import RqcLean.Channel.TesterRealize
import StrongKDesign.LargeQAdaptive
import RqcLean.Channel.TesterRepresent
import StrongKDesign.ArbProof
import StrongKDesign.RandomEdge.Annealed.Chan
import StrongKDesign.RandomEdge.Exp.SchedW
import StrongKDesign.RandomEdge.MatchedLog.Arith
import StrongKDesign.RandomEdge.MatchedLog.CutOrdinary
import StrongKDesign.RandomEdge.MatchedLog.CutQSector
import StrongKDesign.RandomEdge.Cuts
import StrongKDesign.RandomEdge.Matched.Convert
import StrongKDesign.RandomEdge.Matched.CouponLower
import StrongKDesign.RandomEdge.Matched.CutLower
import StrongKDesign.RandomEdge.MatchedLog.Filter
import StrongKDesign.RandomEdge.MatchedLog.SectorStep
import StrongKDesign.RandomEdge.MatchedLog.SmallN
import StrongKDesign.RandomEdge.MatchedLog.TwoSites
import StrongKDesign.Middle.PathGapPos

/-!
# Random edges of any connected graph: inputs without global pairs

The step of the matched middle (`matchedLog_middleK`, `StrongKDesign/RandomEdge/MatchedLog/MiddleAt.lean`) for the mixed
sectors.

## Main results

* `ml_qblk`: on inputs without global pairs, a seed of accuracy `η`, the growth step and the entropy decay give error
  `3 δ` on states and effects.

## Proof

The seed makes the law of the Bell pattern of every label close to a product law (`patClose_annChanW`). The filter
(`flat_state`) replaces the seeded state by a close state whose Bell weights decay geometrically in the size of
the region. For this state the growth step (`bellK_annChanW_cap_of_weight`) and the entropy decay (`qsec_cut_of_cap`)
apply.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ : ℝ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c : ℕ}

/-- `√(midTmin k δ / 2) ≤ δ`. -/
theorem ml_sqrt_midTmin_le {δ : ℝ} (hδ : 0 < δ) : √(midTmin k δ / 2) ≤ δ := by
  refine Real.sqrt_le_iff.mpr ⟨hδ.le, ?_⟩
  have h := midTmin_le_midT (k := k) hδ
  unfold midT at h
  linarith

/-- **Inputs without global pairs.** Let `T₁` gates have `(1, 1)`-error at most `η`, where `η` is an accuracy at which
the filter gives a `δ`-close state with Bell weights at most `C₀ κ^|A|`. After `T₀ + s` more gates, `T₀` for the growth
step and `s ≥ rcNQ` for the entropy decay, the error on states and effects is at most `3 δ`. -/
theorem ml_qblk (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 ≤ n) (hconn : G.Connected)
    (hc : G.IsEdgeConnected c) {δ η κ C₀ : ℝ} (hδ : 0 < δ) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hC : 1 ≤ C₀)
    {r r' : ℕ} (hrk : r + r' + 2 ≤ k) {α : Type} [Fintype α] [DecidableEq α]
    (hflat : ∀ σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ,
      σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → PatClose q η σ →
      ∃ σ' : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ,
        σ'.PosDef ∧ σ'.trace.re = 1 ∧ EffClose δ σ σ' ∧
        ∀ (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
          (latPair α A i j * σ').trace.re ≤ C₀ * κ ^ A.card)
    {T₁ T₀ s K : ℕ} (hS : ParErrLe (iidLawW n q (reW G) T₁) 1 1 η) (hL : rsL n q k Δ δ ≤ n) (hK : K ≤ n)
    (hKℓ : C₀ * κ ^ K ≤ 1 / (q : ℝ) ^ (2 * rsL n q k Δ δ))
    (hT₀ : (reE G : ℝ) / rcSigma c * ((K + 2 * rsL n q k Δ δ : ℕ) : ℝ) * Real.log q /
      (1 - 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ≤ T₀) (hs : rcNQ n q k (reE G) c Δ δ ≤ s)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ)
    {M : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    |(M * annChanW (r + 1) (r' + 1) α (reW G) (T₁ + (T₀ + s)) ρ).trace.re -
      (M * haarCE (r + 1) (r' + 1) α ρ).trace.re| ≤ 3 * δ := by
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (G := G) (reE_pos hn hconn)
  have hE := isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) α
  set σ := annChanW (r + 1) (r' + 1) α (reW G) T₁ ρ with hσdef
  have hσ : σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) :=
    ⟨posSemidef_annChanW _ _ α _ hw0 T₁ hρ.1, by rw [hσdef, trace_annChanW _ _ α _ hw1]; exact hρ.2⟩
  obtain ⟨σ', hpd, htr, hclose, hwt⟩ := hflat σ hσ (patClose_annChanW hq hw1 hS hρ hQ)
  -- the entropy decay for the flat state
  have hD := qsec_cut_of_cap hq hk hδ hΔ hgap hconn hc hL hrk
    (posDef_annChanW _ _ α _ hw0 hw1 T₀ hpd) (by rw [trace_annChanW _ _ α _ hw1]; exact htr)
    (bellK_annChanW_cap_of_weight hq hn hconn hc (by linarith) hκ0.le hκ1.le ⟨hpd.posSemidef, htr⟩ hwt hK hKℓ hT₀) hs
  rw [← annChanW_add, haarCE_annChanW _ _ α _ hw1] at hD
  have hst : annChanW (r + 1) (r' + 1) α (reW G) (T₀ + s) σ' ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) :=
    ⟨posSemidef_annChanW _ _ α _ hw0 _ hpd.posSemidef, by rw [trace_annChanW _ _ α _ hw1]; exact htr⟩
  have h2 : |(M * annChanW (r + 1) (r' + 1) α (reW G) (T₀ + s) σ').trace.re -
      (M * haarCE (r + 1) (r' + 1) α σ').trace.re| ≤ δ :=
    ((Rqc.abs_re_trace_mul_sub_le_sqrt_Drel hst (hE.posDef hpd) (by rw [hE.trace]; exact htr) hM hM1).trans
      (Real.sqrt_le_sqrt (by linarith))).trans (ml_sqrt_midTmin_le (k := k) hδ)
  -- the distance of the two states does not grow
  have h1 := hclose (annChanW (r + 1) (r' + 1) α (reW G) (T₀ + s) M) (posSemidef_annChanW _ _ α _ hw0 _ hM) (by
    have h := posSemidef_annChanW (r + 1) (r' + 1) α (reW G) hw0 (T₀ + s) hM1
    rwa [map_sub, annChanW_one _ _ α _ hw1] at h)
  rw [trace_annChanW_mul, trace_annChanW_mul] at h1
  have h3 := hclose (haarCE (r + 1) (r' + 1) α M) (hE.posSemidef _ hM) (by
    have h := hE.posSemidef _ hM1
    rwa [map_sub, hE.map_one] at h)
  rw [hE.trace_mul, hE.trace_mul] at h3
  rw [annChanW_add, ← haarCE_annChanW (r + 1) (r' + 1) α (reW G) hw1 T₁ ρ, ← hσdef]
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end StrongKDesign

end
