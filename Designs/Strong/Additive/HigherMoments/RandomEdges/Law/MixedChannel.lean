import Designs.KCopies.Averages.EntropyToError
import Designs.KCopies.Averages.RandomEdge
import Designs.KCopies.Step8PairsBack.Definitions

/-!
# The averaged channel of random gates as a mixture

* `mixChan_schedWeight`, `isMixWeight_sched`: the averaged channel `annChanW` of `T` independent gates is the mixture of the
  channels of the fixed gate sequences.
* `Drel_annChanW_le_of_mixId`: an entropy bound after `T` gates for the regularised states `mixId δ ρ`, `δ` small, holds for `ρ`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q p p' : ℕ}

theorem mixChan_schedWeight (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (w : Edge n → ℝ) (T : ℕ) :
    mixChan p p' α (fun S : Fin T → Edge n => schedWeight w S) (fun S => List.ofFn S) =
      annChanW (q := q) p p' α w T := by
  refine LinearMap.ext fun X => ?_
  rw [annChanW_eq_sum]
  simp only [mixChan, LinearMap.sum_apply, LinearMap.smul_apply]

theorem isMixWeight_sched {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T : ℕ) :
    IsMixWeight fun S : Fin T → Edge n => schedWeight w S :=
  ⟨fun S => schedWeight_nonneg w hw0 S, sum_schedWeight w T hw1⟩

/-- A bound on the entropy of `Φ^T σ` for all regularised states `σ = mixId δ ρ`, `δ` small, holds at `ρ`. -/
theorem Drel_annChanW_le_of_mixId {α : Type} [Fintype α] [DecidableEq α] {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) (T : ℕ) {t δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α))
    (h : ∀ δ, 0 < δ → δ ≤ 1 → δ ≤ δ₀ →
      Rqc.Drel (annChanW p p' α w T (Rqc.mixId δ ρ)) (haarCE p p' α (annChanW p p' α w T (Rqc.mixId δ ρ))) ≤ t) :
    Rqc.Drel (annChanW p p' α w T ρ) (haarCE p p' α (annChanW p p' α w T ρ)) ≤ t := by
  have hcont : ContinuousWithinAt (fun σ => Rqc.Drel (annChanW p p' α w T σ)
      (haarCE p p' α (annChanW p p' α w T σ))) (Rqc.stateSet (PReg n q p p' × α)) ρ := by
    have h1 := continuousWithinAt_Drel_chanList (p := p) (p' := p') ([] : List (Edge n)) α
      (mem_stateSet_annChanW p p' α w hw0 hw1 T hρ)
    have h2 := (annChanW (q := q) p p' α w T).continuous_of_finiteDimensional
    have h3 := h1.comp h2.continuousWithinAt fun σ hσ => mem_stateSet_annChanW p p' α w hw0 hw1 T hσ
    simpa only [Function.comp_def, chanList_nil, LinearMap.id_apply] using h3
  have hmin : (0 : ℝ) < min 1 δ₀ := lt_min one_pos hδ₀
  refine le_of_tendsto (hcont.tendsto.comp (Rqc.tendsto_mixId hρ)) ?_
  filter_upwards [Ioo_mem_nhdsGT hmin] with δ hδ
  exact h δ hδ.1 (hδ.2.le.trans (min_le_left _ _)) (hδ.2.le.trans (min_le_right _ _))

end StrongKDesign

end
