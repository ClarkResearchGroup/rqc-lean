import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# i.i.d. path measures

`Measure.pi fun _ : Fin t => μ` is the law of `t` independent draws from `μ`.  This file holds the
Fubini steps for it, stated once for an arbitrary probability measure `μ`:

* `integral_pi_cons`: peel the first coordinate (`Fin.cons`):
  `∫ f ∂μ^{t+1} = ∫ V, ∫ u, f (Fin.cons u V) ∂μ ∂μ^t`;
* `integral_pi_snoc`: peel the last coordinate (`Fin.snoc`);
* `splitPath`, `measurePreserving_splitPath`: split a path of length `m + k` into its first `m` and
  last `k` steps, measure-preservingly onto the product of the two path measures.

No `pathMeasure` definition is introduced here: downstream developments that need a named path measure
define their own and use these lemmas after `unfold`.
-/

open MeasureTheory

noncomputable section

namespace Rqc

section Peel

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- **Fubini on the path measure, first coordinate.** -/
theorem integral_pi_cons (t : ℕ) {f : (Fin (t + 1) → α) → E}
    (hf : Integrable f (Measure.pi fun _ : Fin (t + 1) => μ)) :
    ∫ U, f U ∂(Measure.pi fun _ : Fin (t + 1) => μ)
      = ∫ V, ∫ u, f (Fin.cons u V) ∂μ ∂(Measure.pi fun _ : Fin t => μ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) => α) 0
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (t + 1) => μ)
      (μ.prod (Measure.pi fun _ : Fin t => μ)) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) 0
  let F : α × (Fin t → α) → E := fun p => f (Fin.cons p.1 p.2)
  have hF : ∀ U, f U = F (e U) := by
    intro U
    have hU : U = e.symm (e U) := (e.symm_apply_apply U).symm
    conv_lhs => rw [hU]
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp only [F, Fin.insertNthEquiv, Equiv.coe_fn_mk]
    rw [Fin.insertNth_zero']
  have hFi : Integrable F (μ.prod (Measure.pi fun _ : Fin t => μ)) := by
    have hcomp : Integrable (F ∘ e) (Measure.pi fun _ : Fin (t + 1) => μ) := by
      have h : (F ∘ e) = f := funext fun U => (hF U).symm
      rw [h]; exact hf
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mp hcomp
  calc ∫ U, f U ∂(Measure.pi fun _ : Fin (t + 1) => μ)
      = ∫ U, F (e U) ∂(Measure.pi fun _ : Fin (t + 1) => μ) := by simp_rw [hF]
    _ = ∫ p, F p ∂(μ.prod (Measure.pi fun _ : Fin t => μ)) :=
        hmp.integral_comp e.measurableEmbedding F
    _ = ∫ V, ∫ u, F (u, V) ∂μ ∂(Measure.pi fun _ : Fin t => μ) := integral_prod_symm F hFi

omit [CompleteSpace E] in
/-- **Fubini on the path measure, last coordinate.**  (Optional in wave 2: nothing depends on it yet;
delete it if it does not compile at the first attempt.) -/
theorem integral_pi_snoc (t : ℕ) {f : (Fin (t + 1) → α) → E}
    (hf : Integrable f (Measure.pi fun _ : Fin (t + 1) => μ)) :
    ∫ U, f U ∂(Measure.pi fun _ : Fin (t + 1) => μ)
      = ∫ V, ∫ u, f (Fin.snoc V u) ∂μ ∂(Measure.pi fun _ : Fin t => μ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) => α) (Fin.last t)
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (t + 1) => μ)
      (μ.prod (Measure.pi fun _ : Fin t => μ)) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) (Fin.last t)
  let F : α × (Fin t → α) → E := fun p => f (Fin.snoc p.2 p.1)
  have hF : ∀ U, f U = F (e U) := by
    intro U
    have h1 : (e U).1 = U (Fin.last t) := rfl
    have h2 : (e U).2 = Fin.init U := by
      funext j
      show U ((Fin.last t).succAbove j) = U (Fin.castSucc j)
      rw [Fin.succAbove_last]
    show f U = f (Fin.snoc (e U).2 (e U).1)
    rw [h1, h2, Fin.snoc_init_self]
  have hFi : Integrable F (μ.prod (Measure.pi fun _ : Fin t => μ)) := by
    have hcomp : Integrable (F ∘ e) (Measure.pi fun _ : Fin (t + 1) => μ) := by
      have h : (F ∘ e) = f := funext fun U => (hF U).symm
      rw [h]; exact hf
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mp hcomp
  calc ∫ U, f U ∂(Measure.pi fun _ : Fin (t + 1) => μ)
      = ∫ U, F (e U) ∂(Measure.pi fun _ : Fin (t + 1) => μ) := by simp_rw [hF]
    _ = ∫ p, F p ∂(μ.prod (Measure.pi fun _ : Fin t => μ)) :=
        hmp.integral_comp e.measurableEmbedding F
    _ = ∫ V, ∫ u, F (u, V) ∂μ ∂(Measure.pi fun _ : Fin t => μ) := integral_prod_symm F hFi

end Peel

/-! ## Splitting a path -/

/-- the split map `V ↦ (V ∘ castAdd, V ∘ natAdd)` -/
def splitPath {α : Type*} (m k : ℕ) (V : Fin (m + k) → α) : (Fin m → α) × (Fin k → α) :=
  (fun i => V (Fin.castAdd k i), fun j => V (Fin.natAdd m j))

theorem measurePreserving_splitPath {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (m k : ℕ) :
    MeasurePreserving (splitPath (α := α) m k) (Measure.pi fun _ : Fin (m + k) => μ)
      ((Measure.pi fun _ : Fin m => μ).prod (Measure.pi fun _ : Fin k => μ)) := by
  have h1 := (measurePreserving_piCongrLeft (fun _ : Fin (m + k) => μ) finSumFinEquiv).symm
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin k => μ)
  have h3 := h2.comp h1
  have e : (⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : Fin m ⊕ Fin k => α)
      ∘ ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (m + k) => α) finSumFinEquiv).symm)
      = splitPath (α := α) m k := by
    funext V
    rfl
  rw [e] at h3
  exact h3

end Rqc
