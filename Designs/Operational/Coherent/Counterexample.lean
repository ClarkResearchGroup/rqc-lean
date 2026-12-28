import Designs.KCopies.TwoHalves.Proof
import Designs.Operational.Coherent.Basic
import Designs.Model.TwoQueries.CircuitMeasure
import Results.Definitions.CoherentDesigns
import RqcLean.Haar.Index

/-!
# Coherent queries can be stronger than prescribed ones

On every nonempty finite register there is a law of unitaries with two properties:

* no experiment whose query types are fixed in advance tells it from Haar, for any number of queries;
* one query whose type is chosen in superposition (query `U`, or do not query) tells it from Haar with total variation
  distance at least `1/(2d)`, where `d` is the dimension.

`coherentSeparation` proves this; the statement is `CoherentSeparation` in `Results/Definitions/CoherentDesigns.lean`.

## Method

Fix a basis state `i0`. The law is that of `θ(U) • U` with `U` Haar, where the phase `θ(U)` makes the entry `(i0, i0)`
real and nonnegative. A global phase is invisible to prescribed queries, so every outcome has its Haar probability.
The coherent experiment prepares `|i0⟩ (|0⟩ + |1⟩)/√2`, queries `U` only in the branch `1`, and measures the projector
on the input state. It sees `|1 + U i0 i0|² / 4`. The two laws differ in the average of `Re (U i0 i0)`: it is
`E |U i0 i0| ≥ E |U i0 i0|² = 1/d` for the new law and `0` for Haar.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign hiding Experiment

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## The phase -/

/-- The phase that turns `u` into `|u|`. -/
def unphase (u : ℂ) : ℂ := if u = 0 then 1 else star u / (‖u‖ : ℂ)

theorem unphase_mul (u : ℂ) : unphase u * u = (‖u‖ : ℂ) := by
  unfold unphase
  split_ifs with h
  · rw [h, norm_zero, mul_zero, Complex.ofReal_zero]
  · have hn : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
    have hc : star u * u = (‖u‖ : ℂ) ^ 2 := Complex.conj_mul' u
    rw [div_mul_eq_mul_div, hc, sq, mul_div_assoc, div_self hn, mul_one]

theorem unphase_mul_star (u : ℂ) : unphase u * star (unphase u) = 1 := by
  unfold unphase
  split_ifs with h
  · rw [star_one, mul_one]
  · have hn : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
    have hc : star u * u = (‖u‖ : ℂ) ^ 2 := Complex.conj_mul' u
    have hs : star (star u / (‖u‖ : ℂ)) = u / (‖u‖ : ℂ) := by
      rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal]
    rw [hs, div_mul_div_comm, hc, sq, div_self (mul_ne_zero hn hn)]

theorem measurable_unphase : Measurable unphase := by
  unfold unphase
  exact Measurable.ite (measurableSet_singleton (0 : ℂ)) measurable_const
    (continuous_star.measurable.div (Complex.measurable_ofReal.comp measurable_norm))

/-- `U` with the global phase that makes the entry `(i0, i0)` nonnegative. -/
def phaseFix (i0 : ι) (U : UG ι) : UG ι :=
  ⟨unphase ((U : Matrix ι ι ℂ) i0 i0) • (U : Matrix ι ι ℂ), by
    have hU : (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
    rw [Matrix.mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, unphase_mul_star,
      one_smul, hU]⟩

theorem coe_phaseFix (i0 : ι) (U : UG ι) :
    (phaseFix i0 U : Matrix ι ι ℂ) = unphase ((U : Matrix ι ι ℂ) i0 i0) • (U : Matrix ι ι ℂ) := rfl

theorem phaseFix_entry (i0 : ι) (U : UG ι) :
    (phaseFix i0 U : Matrix ι ι ℂ) i0 i0 = (‖(U : Matrix ι ι ℂ) i0 i0‖ : ℂ) := by
  rw [coe_phaseFix, Matrix.smul_apply, smul_eq_mul, unphase_mul]

theorem continuous_entry (i0 : ι) : Continuous fun U : UG ι => (U : Matrix ι ι ℂ) i0 i0 :=
  continuous_subtype_val.matrix_elem i0 i0

theorem measurable_phaseFix (i0 : ι) : Measurable (phaseFix i0) := by
  let g : {z : ℂ // z * star z = 1} × UG ι → UG ι := fun p =>
    ⟨(p.1 : ℂ) • (p.2 : Matrix ι ι ℂ), by
      have hU : (p.2 : Matrix ι ι ℂ) * star (p.2 : Matrix ι ι ℂ) = 1 := Matrix.mem_unitaryGroup_iff.mp p.2.2
      rw [Matrix.mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, p.1.2, one_smul,
        hU]⟩
  have hg : Continuous g :=
    Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)) _
  have hθ : Measurable fun U : UG ι =>
      (⟨unphase ((U : Matrix ι ι ℂ) i0 i0), unphase_mul_star _⟩ : {z : ℂ // z * star z = 1}) :=
    (measurable_unphase.comp (continuous_entry i0).measurable).subtype_mk
  exact hg.measurable.comp (hθ.prodMk measurable_id)

/-! ## Prescribed queries do not see the phase -/

theorem Experiment.run_smul_phase {t : ℕ} (x : ApproxDesign.Experiment ι t) {ζ : ℂ} (hζ : star ζ * ζ = 1)
    (U : Matrix ι ι ℂ) : x.run (ζ • U) = x.run U := by
  unfold Experiment.run
  congr 1
  funext σ k
  obtain ⟨d, hd, e⟩ := StrongKDesign.Query.apply_smul_phase (x.query k) hζ U
  have hd' : d * star d = 1 := by rw [mul_comm, hd]
  simp only [e, smul_kronecker, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hd, hd', one_smul]

/-! ## The coherent experiment -/

/-- Query `U` in the memory state `true`, do not query in the state `false`. -/
def testQuery : Bool → Option Query := fun a => cond a (some Query.fwd) none

/-- The state `|i0⟩ (|0⟩ + |1⟩)/√2`. -/
def testVec (i0 : ι) : ι × Bool → ℂ := fun p => if p.1 = i0 then (((√2)⁻¹ : ℝ) : ℂ) else 0

/-- The projector on `testVec`. -/
def testProj (i0 : ι) : Matrix (ι × Bool) (ι × Bool) ℂ := vecMulVec (testVec i0) (star (testVec i0))

private theorem test_amp_mul_self : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem test_amp_star : star (((√2)⁻¹ : ℝ) : ℂ) = (((√2)⁻¹ : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

theorem testVec_norm (i0 : ι) : ∑ p, testVec i0 p * star (testVec i0 p) = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i0]
  · have h : ∀ b : Bool, testVec i0 (i0, b) = (((√2)⁻¹ : ℝ) : ℂ) := fun b => ite_eq_left rfl
    rw [Fintype.sum_bool, h, h, test_amp_star, test_amp_mul_self]
    norm_num
  · intro i _ hi
    refine Finset.sum_eq_zero fun b _ => ?_
    have h : testVec i0 (i, b) = 0 := ite_eq_right hi
    rw [h, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i0) h

theorem testProj_mul_self (i0 : ι) : testProj i0 * testProj i0 = testProj i0 := by
  have h1 : ∑ p, star (testVec i0 p) * testVec i0 p = 1 :=
    (Finset.sum_congr rfl fun p _ => mul_comm _ _).trans (testVec_norm i0)
  ext a b
  simp only [testProj, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
  calc ∑ p, testVec i0 a * star (testVec i0 p) * (testVec i0 p * star (testVec i0 b))
      = testVec i0 a * (∑ p, star (testVec i0 p) * testVec i0 p) * star (testVec i0 b) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ => by ring
    _ = testVec i0 a * star (testVec i0 b) := by rw [h1, mul_one]

theorem testProj_psd (i0 : ι) : (testProj i0).PosSemidef := posSemidef_vecMulVec_self_star _

theorem testProj_compl_psd (i0 : ι) : (1 - testProj i0).PosSemidef := by
  have hh : (testProj i0)ᴴ = testProj i0 := (testProj_psd i0).1
  have h : (1 - testProj i0)ᴴ * (1 - testProj i0) = 1 - testProj i0 := by
    rw [conjTranspose_sub, conjTranspose_one, hh, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      testProj_mul_self, sub_self, sub_zero]
  rw [← h]
  exact posSemidef_conjTranspose_mul_self _

/-- One coherent query on `testVec`, followed by the measurement of `testProj`. -/
abbrev coherentTest (i0 : ι) : CoherentExperiment ι 1 where
  Memory := Bool
  Kraus := Unit
  Outcome := Bool
  query _ := testQuery
  ρ := testProj i0
  ρ_psd := testProj_psd i0
  ρ_trace := by
    rw [testProj, Matrix.trace_vecMulVec]
    exact testVec_norm i0
  K _ _ := 1
  K_sum _ := by simp
  M o := cond o (testProj i0) (1 - testProj i0)
  M_psd o := by
    cases o
    · exact testProj_compl_psd i0
    · exact testProj_psd i0
  M_sum := by
    rw [Fintype.sum_bool]
    exact add_sub_cancel (testProj i0) 1

theorem coherentTest_run (i0 : ι) (U : Matrix ι ι ℂ) :
    (coherentTest i0).run U = oracle testQuery U * testProj i0 * (oracle testQuery U)ᴴ := by
  unfold CoherentExperiment.run
  rw [Fin.foldl_succ, Fin.foldl_zero]
  show oracle testQuery U *
      (∑ _j : Unit, (1 : Matrix (ι × Bool) (ι × Bool) ℂ) * testProj i0 * (1 : Matrix (ι × Bool) (ι × Bool) ℂ)ᴴ) *
      (oracle testQuery U)ᴴ = _
  rw [Fintype.sum_unique, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

private theorem trace_rankOne_mul {β : Type*} [Fintype β] (v w : β → ℂ) :
    (vecMulVec v (star v) * vecMulVec w (star w)).trace = (star v ⬝ᵥ w) * star (star v ⬝ᵥ w) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct, Pi.star_apply,
    star_sum, star_mul', star_star]
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem test_overlap (i0 : ι) (U : Matrix ι ι ℂ) :
    star (testVec i0) ⬝ᵥ (oracle testQuery U *ᵥ testVec i0) = ((1 / 2 : ℝ) : ℂ) * (U i0 i0 + 1) := by
  have hv : ∀ b : Bool, testVec i0 (i0, b) = (((√2)⁻¹ : ℝ) : ℂ) := fun b => ite_eq_left rfl
  have hv0 : ∀ (i : ι) (b : Bool), i ≠ i0 → testVec i0 (i, b) = 0 := fun i b hi => ite_eq_right hi
  have h11 : ∀ i j : ι, oracle testQuery U (i, true) (j, true) = U i j := fun _ _ => rfl
  have h00 : ∀ i j : ι, oracle testQuery U (i, false) (j, false) = (1 : Matrix ι ι ℂ) i j := fun _ _ => rfl
  have h10 : ∀ i j : ι, oracle testQuery U (i, true) (j, false) = 0 := fun _ _ => rfl
  have h01 : ∀ i j : ι, oracle testQuery U (i, false) (j, true) = 0 := fun _ _ => rfl
  have hin : ∀ (i : ι) (a : Bool), (oracle testQuery U *ᵥ testVec i0) (i, a) =
      oracle testQuery U (i, a) (i0, a) * (((√2)⁻¹ : ℝ) : ℂ) := by
    intro i a
    show ∑ p, oracle testQuery U (i, a) p * testVec i0 p = _
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i0]
    · rw [Fintype.sum_bool, hv, hv]
      cases a
      · rw [h01, zero_mul, zero_add]
      · rw [h10, zero_mul, add_zero]
    · intro j _ hj
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [hv0 j b hj, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i0) h
  show ∑ p, star (testVec i0 p) * (oracle testQuery U *ᵥ testVec i0) p = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i0]
  · rw [Fintype.sum_bool, hin, hin, hv, hv, h11, h00, Matrix.one_apply_eq, test_amp_star]
    have hhalf : ((1 / 2 : ℝ) : ℂ) = (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) := by
      rw [test_amp_mul_self]
      norm_num
    rw [hhalf]
    ring
  · intro i _ hi
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [hv0 i b hi, star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i0) h

theorem coherentTest_outcome (i0 : ι) (U : Matrix ι ι ℂ) :
    ((coherentTest i0).M true * (coherentTest i0).run U).trace.re =
      Complex.normSq (((1 / 2 : ℝ) : ℂ) * (U i0 i0 + 1)) := by
  rw [coherentTest_run]
  show (testProj i0 * (oracle testQuery U * testProj i0 * (oracle testQuery U)ᴴ)).trace.re = _
  have h : oracle testQuery U * testProj i0 * (oracle testQuery U)ᴴ =
      vecMulVec (oracle testQuery U *ᵥ testVec i0) (star (oracle testQuery U *ᵥ testVec i0)) := by
    rw [testProj, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  rw [h, testProj, trace_rankOne_mul, test_overlap, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

private theorem normSq_half_add_one (v : ℂ) :
    Complex.normSq (((1 / 2 : ℝ) : ℂ) * (v + 1)) = 1 / 4 * (Complex.normSq v + 2 * v.re + 1) := by
  rw [Complex.normSq_mul, Complex.normSq_ofReal]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
  ring

/-! ## Two Haar averages -/

private theorem integral_re_entry (i0 : ι) : ∫ U : UG ι, ((U : Matrix ι ι ℂ) i0 i0).re ∂haar ι = 0 := by
  have : Measure.IsMulLeftInvariant (haar ι) := by
    rw [haar_eq_haarι]
    infer_instance
  let z : UG ι := ⟨-1, by rw [Matrix.mem_unitaryGroup_iff, star_neg, star_one, neg_mul_neg, one_mul]⟩
  have h := integral_mul_left_eq_self (μ := haar ι) (fun U : UG ι => ((U : Matrix ι ι ℂ) i0 i0).re) z
  have e : (fun U : UG ι => (((z * U : UG ι) : Matrix ι ι ℂ) i0 i0).re) =
      fun U : UG ι => -((U : Matrix ι ι ℂ) i0 i0).re := by
    funext U
    have hz : ((z * U : UG ι) : Matrix ι ι ℂ) = -(U : Matrix ι ι ℂ) := by
      show (-1 : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = -(U : Matrix ι ι ℂ)
      rw [Matrix.neg_mul, Matrix.one_mul]
    rw [hz, Matrix.neg_apply, Complex.neg_re]
  have h' : ∫ U : UG ι, -((U : Matrix ι ι ℂ) i0 i0).re ∂haar ι = ∫ U : UG ι, ((U : Matrix ι ι ℂ) i0 i0).re ∂haar ι :=
    (congrArg (fun F : UG ι → ℝ => ∫ U, F U ∂haar ι) e).symm.trans h
  rw [integral_neg] at h'
  linarith only [h']

private theorem integral_normSq_entry (i0 : ι) :
    ∫ U : UG ι, Complex.normSq ((U : Matrix ι ι ℂ) i0 i0) ∂haar ι = 1 / (Fintype.card ι : ℝ) := by
  have ht := congrFun (congrFun (Rqc.twirlι_eq (Matrix.single i0 i0 (1 : ℂ))) i0) i0
  have hent : ∀ M : Matrix ι ι ℂ, (M * Matrix.single i0 i0 (1 : ℂ) * Mᴴ) i0 i0 = (Complex.normSq (M i0 i0) : ℂ) := by
    intro M
    have hm : ∀ k, (M * Matrix.single i0 i0 (1 : ℂ)) i0 k = if k = i0 then M i0 i0 else 0 := by
      intro k
      rw [Matrix.mul_apply]
      split_ifs with hk
      · rw [hk, Finset.sum_eq_single i0]
        · simp [Matrix.single_apply]
        · intro j _ hj
          simp [Matrix.single_apply, Ne.symm hj]
        · intro h
          exact absurd (Finset.mem_univ i0) h
      · refine Finset.sum_eq_zero fun j _ => ?_
        simp [Matrix.single_apply, Ne.symm hk]
    rw [Matrix.mul_apply]
    simp only [hm, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj]
  have hl : Rqc.twirlι ι (Matrix.single i0 i0 (1 : ℂ)) i0 i0 =
      ((∫ U : UG ι, Complex.normSq ((U : Matrix ι ι ℂ) i0 i0) ∂haar ι : ℝ) : ℂ) := by
    have h1 : Rqc.twirlι ι (Matrix.single i0 i0 (1 : ℂ)) i0 i0 =
        ∫ U : UG ι, (Complex.normSq ((U : Matrix ι ι ℂ) i0 i0) : ℂ) ∂haar ι := by
      show ∫ U : UG ι, ((U : Matrix ι ι ℂ) * Matrix.single i0 i0 (1 : ℂ) * (U : Matrix ι ι ℂ)ᴴ) i0 i0 ∂haar ι = _
      simp only [hent]
    rw [h1]
    first
      | exact integral_ofReal
      | exact integral_complex_ofReal
  rw [hl, Matrix.trace_single_eq_same, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at ht
  apply Complex.ofReal_injective
  rw [ht]
  norm_num

private theorem inv_card_le_integral_norm_entry (i0 : ι) :
    1 / (Fintype.card ι : ℝ) ≤ ∫ U : UG ι, ‖(U : Matrix ι ι ℂ) i0 i0‖ ∂haar ι := by
  rw [← integral_normSq_entry i0]
  refine integral_mono (integrable_haar_of_continuous (Complex.continuous_normSq.comp (continuous_entry i0)))
    (integrable_haar_of_continuous (continuous_entry i0).norm) fun U => ?_
  have h1 : ‖(U : Matrix ι ι ℂ) i0 i0‖ ≤ 1 := entry_norm_bound_of_unitary U.2 i0 i0
  have h0 : 0 ≤ ‖(U : Matrix ι ι ℂ) i0 i0‖ := norm_nonneg _
  show Complex.normSq ((U : Matrix ι ι ℂ) i0 i0) ≤ ‖(U : Matrix ι ι ℂ) i0 i0‖
  rw [Complex.normSq_eq_norm_sq]
  nlinarith only [h0, h1]

/-! ## The theorem -/

/-- **Coherent queries can be stronger** (`CoherentSeparation`). -/
theorem coherentSeparation : CoherentSeparation := by
  intro ι _ _ _
  obtain ⟨i0⟩ := (inferInstance : Nonempty ι)
  have hm : Measurable (phaseFix i0) := measurable_phaseFix i0
  set ν : Measure (UG ι) := (haar ι).map (phaseFix i0) with hν
  have hprob : IsProbabilityMeasure ν := by
    constructor
    rw [hν, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hmap : ∀ F : UG ι → ℝ, Continuous F → ∫ U, F U ∂ν = ∫ U, F (phaseFix i0 U) ∂haar ι := fun F hF => by
    rw [hν]
    exact integral_map hm.aemeasurable hF.aestronglyMeasurable
  refine ⟨ν, fun t => ?_, fun ε hε h => ?_⟩
  · -- prescribed queries
    have hp : ∀ (x : ApproxDesign.Experiment ι t) (o : x.Outcome), x.prob ν o = x.prob (haar ι) o := by
      intro x o
      have hF : Continuous fun U : UG ι => (x.M o * x.run (U : Matrix ι ι ℂ)).trace.re :=
        Complex.continuous_re.comp (continuous_const.matrix_mul x.continuous_run).matrix_trace
      refine (hmap _ hF).trans (integral_congr_ae (Filter.Eventually.of_forall fun U => ?_))
      show (x.M o * x.run (phaseFix i0 U : Matrix ι ι ℂ)).trace.re = (x.M o * x.run (U : Matrix ι ι ℂ)).trace.re
      have hζ : star (unphase ((U : Matrix ι ι ℂ) i0 i0)) * unphase ((U : Matrix ι ι ℂ) i0 i0) = 1 := by
        rw [mul_comm, unphase_mul_star]
      rw [coe_phaseFix, Experiment.run_smul_phase x hζ]
    exact (strongIffTV ι ν t 0).2 fun x => by simp [tv, hp x]
  · -- one coherent query
    have hF : Continuous fun U : UG ι =>
        ((coherentTest i0).M true * (coherentTest i0).run (U : Matrix ι ι ℂ)).trace.re :=
      ((coherentTest i0).continuous_outcome true).comp continuous_subtype_val
    have hre : Continuous fun U : UG ι => ((U : Matrix ι ι ℂ) i0 i0).re :=
      Complex.continuous_re.comp (continuous_entry i0)
    have hnorm : Continuous fun U : UG ι => ‖(U : Matrix ι ι ℂ) i0 i0‖ := (continuous_entry i0).norm
    have hdiff : (coherentTest i0).prob ν true - (coherentTest i0).prob (haar ι) true =
        1 / 2 * ∫ U : UG ι, ‖(U : Matrix ι ι ℂ) i0 i0‖ ∂haar ι := by
      have hFθ : Continuous fun U : UG ι => 1 / 4 * (‖(U : Matrix ι ι ℂ) i0 i0‖ ^ 2 +
          2 * ‖(U : Matrix ι ι ℂ) i0 i0‖ + 1) :=
        continuous_const.mul (((hnorm.pow 2).add (continuous_const.mul hnorm)).add continuous_const)
      have h1 : (coherentTest i0).prob ν true = ∫ U : UG ι, 1 / 4 * (‖(U : Matrix ι ι ℂ) i0 i0‖ ^ 2 +
          2 * ‖(U : Matrix ι ι ℂ) i0 i0‖ + 1) ∂haar ι := by
        refine (hmap _ hF).trans (integral_congr_ae (Filter.Eventually.of_forall fun U => ?_))
        show ((coherentTest i0).M true * (coherentTest i0).run (phaseFix i0 U : Matrix ι ι ℂ)).trace.re =
          1 / 4 * (‖(U : Matrix ι ι ℂ) i0 i0‖ ^ 2 + 2 * ‖(U : Matrix ι ι ℂ) i0 i0‖ + 1)
        rw [coherentTest_outcome, phaseFix_entry, normSq_half_add_one, Complex.normSq_ofReal, Complex.ofReal_re]
        ring
      have h2 : (coherentTest i0).prob (haar ι) true = ∫ U : UG ι, (1 / 4 * (‖(U : Matrix ι ι ℂ) i0 i0‖ ^ 2 +
          2 * ‖(U : Matrix ι ι ℂ) i0 i0‖ + 1) -
          (1 / 2 * ‖(U : Matrix ι ι ℂ) i0 i0‖ - 1 / 2 * ((U : Matrix ι ι ℂ) i0 i0).re)) ∂haar ι := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
        show ((coherentTest i0).M true * (coherentTest i0).run (U : Matrix ι ι ℂ)).trace.re =
          1 / 4 * (‖(U : Matrix ι ι ℂ) i0 i0‖ ^ 2 + 2 * ‖(U : Matrix ι ι ℂ) i0 i0‖ + 1) -
            (1 / 2 * ‖(U : Matrix ι ι ℂ) i0 i0‖ - 1 / 2 * ((U : Matrix ι ι ℂ) i0 i0).re)
        rw [coherentTest_outcome, normSq_half_add_one, Complex.normSq_eq_norm_sq]
        ring
      have hA : Continuous fun U : UG ι => 1 / 2 * ‖(U : Matrix ι ι ℂ) i0 i0‖ := continuous_const.mul hnorm
      have hB : Continuous fun U : UG ι => 1 / 2 * ((U : Matrix ι ι ℂ) i0 i0).re := continuous_const.mul hre
      have hAB : Continuous fun U : UG ι =>
          1 / 2 * ‖(U : Matrix ι ι ℂ) i0 i0‖ - 1 / 2 * ((U : Matrix ι ι ℂ) i0 i0).re := hA.sub hB
      rw [h1, h2, integral_sub (integrable_haar_of_continuous hFθ) (integrable_haar_of_continuous hAB),
        integral_sub (integrable_haar_of_continuous hA) (integrable_haar_of_continuous hB)]
      simp only [integral_const_mul]
      rw [integral_re_entry]
      ring
    have hs := (coherentTest i0).successProb_eq ν fun o => o
    have hsum : (∑ o : Bool, if o = true then
          (coherentTest i0).prob ν o - (coherentTest i0).prob (haar ι) o else 0) =
        (coherentTest i0).prob ν true - (coherentTest i0).prob (haar ι) true := by
      rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, add_zero]
    have hle := h.2 (coherentTest i0) fun o => o
    rw [hs] at hle
    have hle' : 1 / 2 + 1 / 2 * ((coherentTest i0).prob ν true - (coherentTest i0).prob (haar ι) true) ≤
        1 / 2 + ε / 2 := by
      rw [← hsum]
      exact hle
    rw [hdiff] at hle'
    have hlow := inv_card_le_integral_norm_entry i0
    have he : 1 / (2 * (Fintype.card ι : ℝ)) = 1 / 2 * (1 / (Fintype.card ι : ℝ)) := by
      rw [one_div_mul_one_div]
    rw [he] at hε
    linarith only [hle', hlow, hε]

end ApproxDesign
