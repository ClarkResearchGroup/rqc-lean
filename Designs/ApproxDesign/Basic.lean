import Designs.ApproxDesign.EquivalenceStatement
import Designs.TwoCopies.VoterReduction.SameTypes

/-!
# Operational designs: basic facts about experiments

* `Experiment.run_posSemidef`, `Experiment.run_trace`, `Experiment.continuous_run`: the final state is a state and
  depends continuously on the black box.
* `Experiment.prob_nonneg`, `Experiment.sum_prob`: the outcome probabilities form a distribution.
* `Experiment.integrable_prob`: the integrand of `prob` is integrable for a finite measure.

The final state is a fold over the queries, so its properties follow step by step (`foldl_induction`,
`continuous_foldl`): Kraus channels (`trace_sum_kraus`) and queries preserve positivity and the trace.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign (UG haar)

/-- A property that every step of a fold preserves holds at the end. -/
theorem foldl_induction {α : Type*} {P : α → Prop} {n : ℕ} {f : α → Fin n → α} (hf : ∀ a k, P a → P (f a k))
    {a : α} (ha : P a) : P (Fin.foldl n f a) := by
  induction n generalizing a with
  | zero => simpa using ha
  | succ n ih =>
    rw [Fin.foldl_succ]
    exact ih (fun a k => hf a k.succ) (hf a 0 ha)

/-- A fold whose steps depend continuously on a parameter and on the state depends continuously on the parameter. -/
theorem continuous_foldl {X α : Type*} [TopologicalSpace X] [TopologicalSpace α] {n : ℕ} {f : X → α → Fin n → α}
    (hf : ∀ k, Continuous fun p : X × α => f p.1 p.2 k) {a : X → α} (ha : Continuous a) :
    Continuous fun x => Fin.foldl n (f x) (a x) := by
  induction n generalizing a with
  | zero => simpa using ha
  | succ n ih =>
    simp only [Fin.foldl_succ]
    exact ih (f := fun x b k => f x b k.succ) (fun k => hf k.succ) ((hf 0).comp (continuous_id.prodMk ha))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}

/-- A channel given by Kraus operators preserves the trace. -/
theorem trace_sum_kraus {β κ : Type*} [Fintype β] [DecidableEq β] [Fintype κ] {K : κ → Matrix β β ℂ}
    (hK : ∑ j, (K j)ᴴ * K j = 1) (σ : Matrix β β ℂ) : (∑ j, K j * σ * (K j)ᴴ).trace = σ.trace := by
  rw [Matrix.trace_sum, Finset.sum_congr rfl fun j _ => Matrix.trace_mul_cycle (K j) σ (K j)ᴴ, ← Matrix.trace_sum,
    ← Matrix.sum_mul, hK, Matrix.one_mul]

namespace Experiment

/-- The final state is positive semidefinite. -/
theorem run_posSemidef (x : Experiment ι t) (U : Matrix ι ι ℂ) : (x.run U).PosSemidef :=
  foldl_induction (P := Matrix.PosSemidef)
    (fun _ _ hσ => (posSemidef_sum _ fun _ _ => hσ.mul_mul_conjTranspose_same _).mul_mul_conjTranspose_same _) x.ρ_psd

/-- The final state has trace one. -/
theorem run_trace (x : Experiment ι t) (U : UG ι) : (x.run (U : Matrix ι ι ℂ)).trace = 1 := by
  refine foldl_induction (P := fun σ : Matrix (ι × x.Memory) (ι × x.Memory) ℂ => σ.trace = 1) (fun σ k hσ => ?_)
    x.ρ_trace
  have hQ : ((x.query k).apply (U : Matrix ι ι ℂ))ᴴ * (x.query k).apply (U : Matrix ι ι ℂ) = 1 :=
    (Unitary.mem_iff.mp ((x.query k).apply_mem_unitary U.2)).1
  simp only
  rw [Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hQ,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul, trace_sum_kraus (x.K_sum k), hσ]

/-- The final state depends continuously on the black box. -/
theorem continuous_run (x : Experiment ι t) : Continuous fun U : UG ι => x.run (U : Matrix ι ι ℂ) := by
  refine continuous_foldl (fun k => ?_) continuous_const
  have hA : Continuous fun p : UG ι × Matrix (ι × x.Memory) (ι × x.Memory) ℂ =>
      (x.query k).apply (p.1 : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix x.Memory x.Memory ℂ) :=
    continuous_matrix fun _ _ => (((x.query k).continuous_apply.comp
      (continuous_subtype_val.comp continuous_fst)).matrix_elem _ _).mul continuous_const
  have hK : Continuous fun p : UG ι × Matrix (ι × x.Memory) (ι × x.Memory) ℂ =>
      ∑ j, x.K k j * p.2 * (x.K k j)ᴴ :=
    continuous_finsetSum _ fun _ _ => (continuous_const.matrix_mul continuous_snd).matrix_mul continuous_const
  exact (hA.matrix_mul hK).matrix_mul hA.matrix_conjTranspose

/-- The probability of an outcome, as a function of the black box, is integrable. -/
theorem integrable_prob (x : Experiment ι t) (ν : Measure (UG ι)) [IsFiniteMeasure ν] (o : x.Outcome) :
    Integrable (fun U : UG ι => (x.M o * x.run (U : Matrix ι ι ℂ)).trace.re) ν :=
  Rqc.integrable_of_continuous ν
    (Complex.continuous_re.comp (continuous_const.matrix_mul x.continuous_run).matrix_trace)

/-- Probabilities are nonnegative. -/
theorem prob_nonneg (x : Experiment ι t) (ν : Measure (UG ι)) (o : x.Outcome) : 0 ≤ x.prob ν o :=
  integral_nonneg fun U => StrongDesign.re_trace_mul_nonneg (x.M_psd o) (x.run_posSemidef U)

/-- The probabilities of all outcomes sum to one. -/
theorem sum_prob (x : Experiment ι t) (ν : Measure (UG ι)) [IsProbabilityMeasure ν] : ∑ o, x.prob ν o = 1 := by
  have h (U : UG ι) : ∑ o, (x.M o * x.run (U : Matrix ι ι ℂ)).trace.re = 1 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, x.M_sum, Matrix.one_mul, x.run_trace, Complex.one_re]
  simp only [prob]
  rw [← integral_finsetSum _ fun o _ => x.integrable_prob ν o]
  simp [h]

end Experiment

end ApproxDesign
