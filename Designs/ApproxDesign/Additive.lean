import Designs.ApproxDesign.Equivalence
import Designs.ApproxDesign.Parallel
import Designs.ApproxDesign.ProductInvariance
import Designs.ApproxDesign.Teleport
import Designs.ApproxDesign.TraceNorm
import Results.Definitions.AdditiveEquivalence
import RqcLean.Haar.MatrixIntegral

/-!
# Strong designs and additive error: proofs

Proofs of the statements in `Results/Definitions/AdditiveEquivalence.lean`: `additiveOfStrong`, `strongIffAdditive`,
`strongIffAdditiveCircuit`.

* A strong design has small additive error: the effect that attains the trace norm of the difference of the outputs is
  a measurement after parallel queries, and that is one of Bob's experiments (`exists_parallel_types`).
* Conversely, for two queries and an ensemble that is invariant under products of single-site unitaries, Bob can make
  his queries in parallel (`exists_parallel_of_two`), and then the trace norm bounds the total variation distance.

Both use that the outcome probabilities after parallel queries are linear in the averaged output
(`trace_mul_queryMoment`).
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign (UG haar Query Reg tv)

section QueryMoment

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ} {R : Type} [Fintype R] [DecidableEq R]

/-- The output of the parallel queries when the black box is `U`. -/
def queryOutput (w : Fin t → Query) (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) (U : Matrix ι ι ℂ) :
    Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ :=
  (queryPow w U ⊗ₖ (1 : Matrix R R ℂ)) * X * (queryPow w U ⊗ₖ (1 : Matrix R R ℂ))ᴴ

/-- The output depends continuously on the black box. -/
theorem continuous_queryOutput (w : Fin t → Query) (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) :
    Continuous fun U : UG ι => queryOutput w X (U : Matrix ι ι ℂ) := by
  have hT : Continuous fun U : UG ι => queryPow w (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix R R ℂ) := by
    refine continuous_matrix fun i j => ?_
    simp only [kroneckerMap_apply, queryPow, Matrix.of_apply]
    exact (continuous_finsetProd _ fun k _ =>
      ((w k).continuous_apply.comp continuous_subtype_val).matrix_elem _ _).mul continuous_const
  exact (hT.matrix_mul continuous_const).matrix_mul hT.matrix_conjTranspose

/-- Parallel queries to a unitary preserve the trace. -/
theorem trace_queryOutput (w : Fin t → Query) (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) (U : UG ι) :
    (queryOutput w X (U : Matrix ι ι ℂ)).trace = X.trace := by
  have hW : (queryPow w (U : Matrix ι ι ℂ))ᴴ * queryPow w (U : Matrix ι ι ℂ) = 1 := by
    have h : (queryPow w (U : Matrix ι ι ℂ))ᴴ = piTensor fun k => ((w k).apply (U : Matrix ι ι ℂ))ᴴ := by
      ext a b
      simp [queryPow, piTensor]
    have hk : ∀ k, ((w k).apply (U : Matrix ι ι ℂ))ᴴ * (w k).apply (U : Matrix ι ι ℂ) = 1 := fun k =>
      (Unitary.mem_iff.mp ((w k).apply_mem_unitary U.2)).1
    rw [h, show queryPow w (U : Matrix ι ι ℂ) = piTensor fun k => (w k).apply (U : Matrix ι ι ℂ) from rfl,
      piTensor_mul]
    simp only [hk, piTensor_one]
  rw [queryOutput, Matrix.trace_mul_cycle, conjTranspose_kronecker, ← mul_kronecker_mul, hW, conjTranspose_one,
    Matrix.one_mul, one_kronecker_one, Matrix.one_mul]

/-- The trace against the averaged output is the average of the traces. -/
theorem trace_mul_queryMoment (ν : Measure (UG ι)) [IsProbabilityMeasure ν] (w : Fin t → Query)
    (M X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) :
    (M * queryMoment ν w X).trace = ∫ U : UG ι, (M * queryOutput w X (U : Matrix ι ι ℂ)).trace ∂ν := by
  have hF := continuous_queryOutput (R := R) w X
  exact (congrArg trace (Rqc.mul_integral_entrywise M hF)).trans
    (Rqc.trace_integral_entrywise (continuous_const.matrix_mul hF))

/-- The same for real parts, which are the outcome probabilities. -/
theorem re_trace_mul_queryMoment (ν : Measure (UG ι)) [IsProbabilityMeasure ν] (w : Fin t → Query)
    (M X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) :
    (M * queryMoment ν w X).trace.re = ∫ U : UG ι, (M * queryOutput w X (U : Matrix ι ι ℂ)).trace.re ∂ν := by
  rw [trace_mul_queryMoment]
  exact (integral_re (Rqc.integrable_of_continuous ν
    (continuous_const.matrix_mul (continuous_queryOutput w X)).matrix_trace)).symm

/-- The averaged output has the trace of the input. -/
theorem trace_queryMoment (ν : Measure (UG ι)) [IsProbabilityMeasure ν] (w : Fin t → Query)
    (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) : (queryMoment ν w X).trace = X.trace := by
  simpa [trace_queryOutput] using trace_mul_queryMoment ν w 1 X

/-- The averaged output of a Hermitian input is Hermitian. -/
theorem queryMoment_isHermitian (ν : Measure (UG ι)) (w : Fin t → Query)
    {X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ} (hX : X.IsHermitian) : (queryMoment ν w X).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, queryMoment, Matrix.of_apply, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun U => ?_)
  exact (isHermitian_mul_mul_conjTranspose (queryPow w (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix R R ℂ)) hX).apply i j

/-- Parallel queries to `U` only: `queryMoment` is the `t`-copy channel `moment`. -/
theorem queryMoment_fwd (ν : Measure (UG ι)) (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) :
    queryMoment ν (fun _ : Fin t => .fwd) X = moment ν t X := rfl

/-- Every measurement after `t` parallel queries of types `w` is an experiment with `t` queries. -/
theorem exists_parallel_types [Nonempty ι] {t : ℕ} (w : Fin t → Query) {R Ω : Type} [Fintype R] [DecidableEq R]
    [Fintype Ω] (ρ : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (M : Ω → Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) (hM : ∀ o, (M o).PosSemidef) (hM1 : ∑ o, M o = 1) :
    ∃ (x : Experiment ι t) (e : x.Outcome ≃ Ω), ∀ (U : Matrix ι ι ℂ) (o : x.Outcome),
      (x.M o * x.run U).trace =
        (M (e o) * ((queryPow w U ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (queryPow w U ⊗ₖ (1 : Matrix R R ℂ))ᴴ)).trace := by
  obtain ⟨x, e, -, h⟩ := exists_parallel_piTensor w ρ hρ hρ1 M hM hM1
  exact ⟨x, e, h⟩

end QueryMoment

/-- **A strong `ε`-design has additive error at most `2ε`.** -/
theorem additiveOfStrong : AdditiveOfStrong := by
  intro ι _ _ _ ν t ε h w R _ _ X hX hX1
  have := h.1
  set Δ := queryMoment ν w X - queryMoment (haar ι) w X with hΔ
  have hH : Δ.IsHermitian := (queryMoment_isHermitian ν w hX.1).sub (queryMoment_isHermitian (haar ι) w hX.1)
  have h0 : Δ.trace = 0 := by rw [hΔ, trace_sub, trace_queryMoment, trace_queryMoment, sub_self]
  obtain ⟨E, hE, hE1, hEΔ⟩ := exists_effect_eq_traceNorm hH h0
  obtain ⟨x, e, hx⟩ := exists_parallel_types w X hX hX1 (fun o : Bool => if o then E else 1 - E)
    (fun o => by cases o <;> simpa) (by simp)
  have hp (μ : Measure (UG ι)) [IsProbabilityMeasure μ] (o : x.Outcome) :
      x.prob μ o = ((if e o then E else 1 - E) * queryMoment μ w X).trace.re := by
    rw [re_trace_mul_queryMoment]
    exact integral_congr_ae (.of_forall fun U => congrArg Complex.re (hx U o))
  have htv := (strongIffTV ι ν t ε).1 h x
  have hsum : ∑ o, |x.prob ν o - x.prob (haar ι) o| = |traceNorm Δ / 2| + |traceNorm Δ / 2| := by
    simp only [hp, ← Complex.sub_re, ← trace_sub, ← Matrix.mul_sub, ← hΔ]
    rw [e.sum_comp fun o : Bool => |((if o then E else 1 - E) * Δ).trace.re|, Fintype.sum_bool]
    simp [Matrix.sub_mul, h0, hEΔ]
  rw [tv, hsum] at htv
  linarith [le_abs_self (traceNorm Δ / 2)]

/-- **For two queries and an ensemble that is invariant under products of single-site unitaries, a strong `ε`-design is
the same as additive error at most `2ε`.** -/
theorem strongIffAdditive : StrongIffAdditive := by
  intro n q ν _ ε hq hν
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  refine ⟨fun h => additiveOfStrong _ ν 2 ε h, fun h => (strongIffTV _ ν 2 ε).2 fun x => ?_⟩
  obtain ⟨κ, _, _, v, V, hv, hV⟩ := exists_local_oneDesign (n := n) hq
  obtain ⟨w, R, _, _, X, M, hX, hX1, hM, hM1, hp⟩ := exists_parallel_of_two V hV x
  have hd (o : x.Outcome) : x.prob ν o - x.prob (haar (Reg n q)) o =
      (M o * (queryMoment ν w X - queryMoment (haar (Reg n q)) w X)).trace.re := by
    rw [hp ν inferInstance (fun j => hν (v j) (V j) (hv j)) o,
      hp (haar (Reg n q)) inferInstance (fun j => productInvariant_haar (v j) (V j) (hv j)) o,
      Matrix.mul_sub, trace_sub, Complex.sub_re, re_trace_mul_queryMoment, re_trace_mul_queryMoment]
    rfl
  have hle := sum_abs_trace_le_traceNorm
    ((queryMoment_isHermitian ν w hX.1).sub (queryMoment_isHermitian (haar (Reg n q)) w hX.1)) hM hM1
  simp only [tv, hd]
  linarith [h w R X hX hX1]

/-- **The equivalence for circuits** of Haar-random gates in which every site is touched. -/
theorem strongIffAdditiveCircuit : StrongIffAdditiveCircuit := by
  intro n q L S ε hq hS
  exact strongIffAdditive n q _ ε hq (productInvariant_circuitLaw hS)

end ApproxDesign
