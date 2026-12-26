import Designs.Strong.Additive.HigherMoments.RandomEdges.NoGlobalPair

/-!
# The seed step with the entropy decay as a hypothesis

## Main result

* `ml_qblk_of_decay`: on inputs without global pairs, a seed of `T₁` gates of accuracy `η` followed by `N` gates gives
  error at most `3 δ` on states and effects, if `N` gates bring the relative entropy to the global Haar twirl below
  `midTmin k δ` from every positive definite state with Bell weights at most `C₀ κ^|A|`.

This is `ml_qblk` (`Designs/Strong/Additive/HigherMoments/RandomEdges/NoGlobalPair.lean`) with the growth step and the
entropy decay replaced by the hypothesis `hdec`. In the proof of `RandomEdgeMatchedLogLog` the hypothesis comes from
`engine_decay_explicit`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- `ml_qblk` with the entropy decay as a hypothesis. -/
theorem ml_qblk_of_decay (hq : 2 ≤ q) (hn : 2 ≤ n) (hconn : G.Connected) {δ η κ C₀ : ℝ} (hδ : 0 < δ)
    {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (hflat : ∀ σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ,
      σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → PatClose q η σ →
      ∃ σ' : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ,
        σ'.PosDef ∧ σ'.trace.re = 1 ∧ EffClose σ σ' δ ∧
        ∀ (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
          (latPair α A i j * σ').trace.re ≤ C₀ * κ ^ A.card)
    {T₁ N : ℕ} (hS : ParErrLe (iidLawW n q (reW G) T₁) 1 1 η)
    (hdec : ∀ σ' : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ,
      σ'.PosDef → σ'.trace.re = 1 →
      (∀ (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
        (latPair α A i j * σ').trace.re ≤ C₀ * κ ^ A.card) →
      Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) N σ') (haarCE (r + 1) (r' + 1) α σ') ≤ midTmin k δ)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ)
    {M : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    |(M * annChanW (r + 1) (r' + 1) α (reW G) (T₁ + N) ρ).trace.re -
      (M * haarCE (r + 1) (r' + 1) α ρ).trace.re| ≤ 3 * δ := by
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (G := G) (reE_pos hn hconn)
  have hE := isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) α
  set σ := annChanW (r + 1) (r' + 1) α (reW G) T₁ ρ with hσdef
  have hσ : σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) :=
    ⟨posSemidef_annChanW _ _ α _ hw0 T₁ hρ.1, by rw [hσdef, trace_annChanW _ _ α _ hw1]; exact hρ.2⟩
  obtain ⟨σ', hpd, htr, hclose, hwt⟩ := hflat σ hσ (patClose_annChanW hq hw1 hS hρ hQ)
  -- the entropy decay for the flat state
  have hD := hdec σ' hpd htr hwt
  have hst : annChanW (r + 1) (r' + 1) α (reW G) N σ' ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) :=
    ⟨posSemidef_annChanW _ _ α _ hw0 _ hpd.posSemidef, by rw [trace_annChanW _ _ α _ hw1]; exact htr⟩
  have h2 : |(M * annChanW (r + 1) (r' + 1) α (reW G) N σ').trace.re -
      (M * haarCE (r + 1) (r' + 1) α σ').trace.re| ≤ δ :=
    ((Rqc.abs_re_trace_mul_sub_le_sqrt_Drel hst (hE.posDef hpd) (by rw [hE.trace]; exact htr) hM hM1).trans
      (Real.sqrt_le_sqrt (by linarith))).trans (ml_sqrt_midTmin_le (k := k) hδ)
  -- the distance of the two states does not grow
  have h1 := hclose (annChanW (r + 1) (r' + 1) α (reW G) N M) (posSemidef_annChanW _ _ α _ hw0 _ hM) (by
    have h := posSemidef_annChanW (r + 1) (r' + 1) α (reW G) hw0 N hM1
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
