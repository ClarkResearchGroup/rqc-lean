import RqcLean.Haar.Basic
import RqcLean.Probability.Integrable
import Designs.Model.TwoQueries.Statement

/-!
# Strong designs: measure-theory plumbing

Facts about the measures `haar ι` and `gateMeasure q L` of `Designs.Model.TwoQueries.Statement` that the later files
use.

* `haar_eq_haarι`: `haar ι = Rqc.haarι ι` (`rfl`); instances `IsProbabilityMeasure (haar ι)` and
  `IsProbabilityMeasure (gateMeasure q L)`;
* `continuous_embedGate`, `continuous_circuit`: `embedGate e` and `g ↦ circuit S g` are continuous;
* `integrable_gate_of_continuous`, `integrable_haar_of_continuous`: continuous functions on the compact spaces
  `Fin L → UG (Fin q × Fin q)` and `UG ι` are integrable;
* `integral_re_trace_mul`: the integral of `Re tr (E F(g))` is `Re tr (E ∫F)` for a matrix valued `F` with
  integrable entries (the integral `∫F` being taken entrywise).
-/

open MeasureTheory Matrix
open scoped Kronecker

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

/-! ## The measures -/

theorem haar_eq_haarι (ι : Type*) [Fintype ι] [DecidableEq ι] : haar ι = Rqc.haarι ι := rfl

instance instIsProbabilityMeasureHaar (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsProbabilityMeasure (haar ι) := by
  rw [haar_eq_haarι]; infer_instance

instance instIsProbabilityMeasureGateMeasure (q L : ℕ) : IsProbabilityMeasure (gateMeasure q L) := by
  unfold gateMeasure; infer_instance

/-! ## Continuity -/

theorem continuous_embedGate {n q : ℕ} (e : Edge n) :
    Continuous fun u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ => embedGate (n := n) e u := by
  refine continuous_matrix fun x y => ?_
  show Continuous fun u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ =>
    if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k then u (x e.1.1, x e.1.2) (y e.1.1, y e.1.2) else 0
  exact Continuous.if_const _ (continuous_id.matrix_elem _ _) continuous_const

theorem continuous_circuit {L : ℕ} (S : Fin L → Edge n) :
    Continuous fun g : Fin L → UG (Fin q × Fin q) => circuit S g := by
  have : ∀ g : Fin L → UG (Fin q × Fin q), circuit S g =
      (((List.finRange L).reverse).map fun k =>
        embedGate (S k) (g k : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)).prod := by
    intro g
    unfold circuit
    rw [List.ofFn_eq_map, List.map_reverse]
  simp_rw [this]
  refine continuous_list_prod _ fun k _ => ?_
  exact (continuous_embedGate (S k)).comp ((continuous_subtype_val).comp (continuous_apply k))

/-! ## Integrability -/

theorem integrable_gate_of_continuous {L : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : (Fin L → UG (Fin q × Fin q)) → E} (hf : Continuous f) : Integrable f (gateMeasure q L) :=
  Rqc.integrable_of_continuous _ hf

theorem integrable_haar_of_continuous {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] {f : UG ι → E} (hf : Continuous f) : Integrable f (haar ι) :=
  Rqc.integrable_of_continuous _ hf

/-! ## Integrals of matrix valued functions -/

/-- `Re tr (E ∫F) = ∫ Re tr (E F)` for `F` with integrable entries (`∫F` entrywise). -/
theorem integral_re_trace_mul {G B : Type*} [MeasurableSpace G] [Fintype B] [DecidableEq B]
    (μ : Measure G) (E : Matrix B B ℂ) (F : G → Matrix B B ℂ) (hF : ∀ i j, Integrable (fun g => F g i j) μ) :
    ∫ g, (E * F g).trace.re ∂μ = (E * Matrix.of fun i j => ∫ g, F g i j ∂μ).trace.re := by
  have h1 : ∀ g, (E * F g).trace = ∑ i, ∑ j, E i j * F g j i := by
    intro g; simp [Matrix.trace, Matrix.mul_apply]
  have hint : ∀ i j, Integrable (fun g => E i j * F g j i) μ := fun i j => (hF j i).const_mul _
  have hint' : ∀ i, Integrable (fun g => ∑ j, E i j * F g j i) μ :=
    fun i => integrable_finsetSum _ fun j _ => hint i j
  have hint'' : Integrable (fun g => (E * F g).trace) μ := by
    simp_rw [h1]; exact integrable_finsetSum _ fun i _ => hint' i
  rw [show (∫ g, (E * F g).trace.re ∂μ) = (∫ g, (E * F g).trace ∂μ).re from integral_re hint'']
  congr 1
  simp_rw [h1]
  rw [integral_finsetSum _ fun i _ => hint' i]
  simp [Matrix.trace, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]

end StrongDesign
