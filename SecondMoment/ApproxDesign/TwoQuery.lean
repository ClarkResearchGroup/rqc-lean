import ApproxDesign.CircuitStatement
import ApproxDesign.Equivalence
import ApproxDesign.Parallel
import StrongDesign.Annealed
import StrongDesign.BridgeBE
import StrongDesign.ProofMeasurable

/-!
# Two queries to a random circuit

The operational definitions for `t = 2` queries and the ensembles `circuitLaw q S`, `randomEdgeLaw q w T` say the same
as the definitions of `StrongDesign` and `BlockEquilibration`.

* `integral_circuitLaw`, `integral_randomEdgeLaw`: averages over the two laws are averages over the gates (and the
  edges); both laws are probability measures.
* `Experiment.toComb`, `Experiment.prob_eq_comb`: a two-query experiment is a `StrongDesign.Comb`.
* `isStrongDesign_circuitLaw_iff`: `IsStrongDesign (circuitLaw q S) 2 ε ↔ MeasErrLe S ε`.
* `isRelativeDesign_circuitLaw_iff`: `IsRelativeDesign (circuitLaw q S) 2 ε ↔ RelErr S ε`.
* `prob_between_iff_momentBetween`: all outcome probabilities under the circuit are between `a` and `b` times those
  under Haar iff `MomentBetween (gateList S) a b`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign hiding Experiment
open BlockEquilibration (twoCopyConj circuitMoment haarMoment MomentBetween)

variable {n q L : ℕ}

/-! ## The law of a circuit -/

/-- The circuit as an element of the unitary group. -/
def circuitUnitary (S : Fin L → Edge n) (g : Fin L → UG (Fin q × Fin q)) : UG (Reg n q) :=
  ⟨circuit S g, circuit_mem_unitary S g⟩

theorem continuous_circuitUnitary (S : Fin L → Edge n) : Continuous (circuitUnitary (q := q) S) :=
  (continuous_circuit S).subtype_mk _

theorem circuitLaw_eq_map (S : Fin L → Edge n) :
    circuitLaw q S = (gateMeasure q L).map (circuitUnitary S) := by
  have he : MeasurableEmbedding (Subtype.val : UG (Reg n q) → Matrix (Reg n q) (Reg n q) ℂ) :=
    MeasurableEmbedding.subtype_coe (isClosed_unitary (R := Matrix (Reg n q) (Reg n q) ℂ)).measurableSet
  have h : (gateMeasure q L).map (circuit S) = ((gateMeasure q L).map (circuitUnitary S)).map Subtype.val := by
    rw [Measure.map_map measurable_subtype_coe (continuous_circuitUnitary S).measurable]
    rfl
  rw [circuitLaw, h, he.comap_map]

instance instIsProbabilityMeasureCircuitLaw (S : Fin L → Edge n) : IsProbabilityMeasure (circuitLaw q S) := by
  rw [circuitLaw_eq_map]
  constructor
  rw [Measure.map_apply (continuous_circuitUnitary S).measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- An average over `circuitLaw q S` is an average over the gates. -/
theorem integral_circuitLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Fin L → Edge n)
    {f : Matrix (Reg n q) (Reg n q) ℂ → E} (hf : Continuous f) :
    ∫ U, f (U : Matrix (Reg n q) (Reg n q) ℂ) ∂circuitLaw q S = ∫ g, f (circuit S g) ∂gateMeasure q L := by
  rw [circuitLaw_eq_map]
  exact integral_map (continuous_circuitUnitary S).measurable.aemeasurable
    (hf.comp continuous_subtype_val).aestronglyMeasurable

theorem isProbabilityMeasure_randomEdgeLaw {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T : ℕ) :
    IsProbabilityMeasure (randomEdgeLaw q w T) := by
  constructor
  simp only [randomEdgeLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun S _ => schedWeight_nonneg w hw S, sum_schedWeight w T hw1, ENNReal.ofReal_one]

/-- An average over `randomEdgeLaw q w T` is an average over the edges and the gates. -/
theorem integral_randomEdgeLaw {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) (T : ℕ)
    {f : Matrix (Reg n q) (Reg n q) ℂ → ℝ} (hf : Continuous f) :
    ∫ U, f (U : Matrix (Reg n q) (Reg n q) ℂ) ∂randomEdgeLaw q w T =
      ∑ S : Fin T → Edge n, schedWeight w S * ∫ g, f (circuit S g) ∂gateMeasure q T := by
  have hint : ∀ S : Fin T → Edge n, Integrable (fun U : UG (Reg n q) => f (U : Matrix (Reg n q) (Reg n q) ℂ))
      (circuitLaw q S) := fun S => Rqc.integrable_of_continuous _ (hf.comp continuous_subtype_val)
  rw [randomEdgeLaw, integral_finsetSum_measure fun S _ => (hint S).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (schedWeight_nonneg w hw S), smul_eq_mul, integral_circuitLaw S hf]

/-! ## Two-query experiments and combs -/

/-- A two-query experiment as a comb: the channel before the first query is absorbed in the state. -/
def Experiment.toComb (x : Experiment (Reg n q) 2) : Comb n q x.Memory x.Kraus x.Outcome where
  ρ := ∑ j, x.K 0 j * x.ρ * (x.K 0 j)ᴴ
  ρ_psd := posSemidef_sum _ fun _ _ => x.ρ_psd.mul_mul_conjTranspose_same _
  ρ_trace := by
    rw [Matrix.trace_sum, Finset.sum_congr rfl fun j _ => Matrix.trace_mul_cycle (x.K 0 j) x.ρ (x.K 0 j)ᴴ,
      ← Matrix.trace_sum, ← Finset.sum_mul, x.K_sum, Matrix.one_mul, x.ρ_trace]
  K := x.K 1
  K_tp := x.K_sum 1
  M := x.M
  M_psd := x.M_psd
  M_sum := x.M_sum

theorem Experiment.run_eq_comb (x : Experiment (Reg n q) 2) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    x.run U = combOutput (x.query 0) (x.query 1) x.toComb U := by
  simp only [Experiment.run, Fin.foldl_succ, Fin.foldl_zero, combOutput]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Experiment.toComb, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rfl

theorem Experiment.prob_eq_comb (x : Experiment (Reg n q) 2) (ν : Measure (UG (Reg n q))) (o : x.Outcome) :
    x.prob ν o = ∫ U, combProb (x.query 0) (x.query 1) x.toComb (U : Matrix (Reg n q) (Reg n q) ℂ) o ∂ν := by
  simp only [Experiment.prob, Experiment.run_eq_comb]
  rfl

theorem continuous_combProb {α κ Ω : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [Fintype Ω] (Q₁ Q₂ : Query)
    (c : Comb n q α κ Ω) (o : Ω) : Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => combProb Q₁ Q₂ c U o := by
  classical
  simp_rw [combProb_eq_accept]
  exact continuous_accept Q₁ Q₂ _ continuous_id

/-- An experiment of `StrongDesign` (a unitary between the queries, two outcomes) as an `Experiment`. -/
abbrev ofExp {α : Type} [Fintype α] [DecidableEq α] (Q₁ Q₂ : Query) (x : StrongDesign.Experiment n q α) :
    Experiment (Reg n q) 2 where
  Memory := α
  Kraus := Unit
  Outcome := Bool
  query := ![Q₁, Q₂]
  ρ := x.ρ
  ρ_psd := x.ρ_psd
  ρ_trace := x.ρ_trace
  K := fun k _ => if k = 0 then 1 else x.V
  K_sum := fun k => by
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk, (Rqc.mem_unitary_iff_conjTranspose.mp x.V_unitary).1]
  M := fun b => if b then x.E else 1 - x.E
  M_psd := fun b => by cases b <;> simp [x.E_psd, x.E_le_one]
  M_sum := by simp

theorem prob_ofExp {α : Type} [Fintype α] [DecidableEq α] (Q₁ Q₂ : Query) (x : StrongDesign.Experiment n q α)
    (ν : Measure (UG (Reg n q))) (b : Bool) : (ofExp Q₁ Q₂ x).prob ν b =
      ∫ U, (if b then accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) else
        accept Q₁ Q₂ x.compl (U : Matrix (Reg n q) (Reg n q) ℂ)) ∂ν := by
  rw [Experiment.prob_eq_comb]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  cases b <;> simp [combProb, combOutput, accept, output, Experiment.toComb, ofExp, StrongDesign.Experiment.compl]

/-! ## Strong designs -/

/-- The operational strong design is the measurable error of `StrongDesign`. -/
theorem isStrongDesign_circuitLaw_iff (S : Fin L → Edge n) (ε : ℝ) :
    IsStrongDesign (circuitLaw q S) 2 ε ↔ MeasErrLe (q := q) S ε := by
  classical
  constructor
  · rintro ⟨-, h⟩
    refine measErrLe_of_advantage fun Q₁ Q₂ α _ _ x => ?_
    have h1 := h (ofExp Q₁ Q₂ x) id
    have h2 := h (ofExp Q₁ Q₂ x) not
    have hc : ∀ y : StrongDesign.Experiment n q α, ∫ U, accept Q₁ Q₂ y (U : Matrix (Reg n q) (Reg n q) ℂ)
        ∂circuitLaw q S = ∫ g, accept Q₁ Q₂ y (circuit S g) ∂gateMeasure q L :=
      fun y => integral_circuitLaw S (continuous_accept Q₁ Q₂ y continuous_id)
    have hs : ∀ guess : Bool → Bool, (ofExp Q₁ Q₂ x).successProb (circuitLaw q S) guess =
        1 / 2 * ((if guess true then (ofExp Q₁ Q₂ x).prob (circuitLaw q S) true
          else (ofExp Q₁ Q₂ x).prob (haar (Reg n q)) true) +
        (if guess false then (ofExp Q₁ Q₂ x).prob (circuitLaw q S) false
          else (ofExp Q₁ Q₂ x).prob (haar (Reg n q)) false)) :=
      fun guess => congrArg (1 / 2 * ·) (Fintype.sum_bool _)
    rw [hs] at h1 h2
    simp only [prob_ofExp, id, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, hc,
      integral_accept_compl_circuit, integral_accept_compl_haar] at h1 h2
    unfold advantage
    rw [abs_le]
    constructor <;> linarith
  · refine fun h => (strongIffTV _ _ _ _).2 fun x => ?_
    have h' := h (x.query 0) (x.query 1) _ _ _ x.toComb
    simp only [measErr, ← integral_circuitLaw S (continuous_combProb _ _ x.toComb _), ← x.prob_eq_comb] at h'
    exact h'

/-! ## Relative error: from the Choi matrix to experiments -/

/-- The Choi matrix `E_ν[vec(U ⊗ U) vec(U ⊗ U)†]` of the two-copy channel. -/
def choi (ν : Measure (UG (Reg n q))) :
    Matrix ((Reg n q × Reg n q) × (Reg n q × Reg n q)) ((Reg n q × Reg n q) × (Reg n q × Reg n q)) ℂ :=
  choi2 (n := n) (q := q) fun F => ∫ U, F (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ν

theorem integral_accept_eq_choi {α : Type} [Fintype α] [DecidableEq α] (y : StrongDesign.Experiment n q α)
    (ν : Measure (UG (Reg n q))) [IsProbabilityMeasure ν] :
    ∫ U, accept .fwd .fwd y (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ν =
      (y.E * Phi (Nfam y.V) y.ρ (Pm true (kap .fwd .fwd) (choi ν))).trace.re := by
  have h := avg_output ν .fwd .fwd rfl y continuous_subtype_val
  have h' := integral_re_trace_mul ν y.E (fun U => output .fwd .fwd y (U : Matrix (Reg n q) (Reg n q) ℂ)) fun i j =>
    Rqc.integrable_of_continuous ν (continuous_output_entry .fwd .fwd y continuous_subtype_val i j)
  rw [h] at h'
  exact h'

/-- Loewner bounds on the Choi matrix bound the outcome probabilities of every experiment that queries only `U`. -/
theorem prob_between_of_choi {ν : Measure (UG (Reg n q))} [IsProbabilityMeasure ν] {a b : ℝ}
    (ha : (choi ν - (a : ℂ) • choi (haar (Reg n q))).PosSemidef)
    (hb : ((b : ℂ) • choi (haar (Reg n q)) - choi ν).PosSemidef) (x : Experiment (Reg n q) 2) (hx : x.QueriesOnlyU)
    (o : x.Outcome) :
    a * x.prob (haar (Reg n q)) o ≤ x.prob ν o ∧ x.prob ν o ≤ b * x.prob (haar (Reg n q)) o := by
  classical
  set y := dilExp x.toComb {o}
  have hp : ∀ (μ : Measure (UG (Reg n q))) [IsProbabilityMeasure μ],
      x.prob μ o = (y.E * Phi (Nfam y.V) y.ρ (Pm true (kap .fwd .fwd) (choi μ))).trace.re := by
    intro μ _
    simp_rw [x.prob_eq_comb, hx 0, hx 1, combProb_eq_accept]
    exact integral_accept_eq_choi y μ
  have hA := re_trace_mul_nonneg y.E_psd (Phi_posSemidef (Nfam y.V) y.ρ_psd (Pm_posSemidef true (kap .fwd .fwd) ha))
  have hB := re_trace_mul_nonneg y.E_psd (Phi_posSemidef (Nfam y.V) y.ρ_psd (Pm_posSemidef true (kap .fwd .fwd) hb))
  rw [← Pm_sub_smul, Phi_sub, Phi_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, ← hp, ← hp] at hA
  rw [← Pm_smul_sub, Phi_sub, Phi_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, ← hp, ← hp] at hB
  constructor <;> linarith

/-! ## Relative error: from experiments to the two-copy channel -/

/-- A Hermitian matrix is positive semidefinite if its trace against every effect `0 ≤ E ≤ 1` is nonnegative. -/
theorem posSemidef_of_effects {B : Type*} [Fintype B] [DecidableEq B] {A : Matrix B B ℂ} (hA : A.IsHermitian)
    (h : ∀ E : Matrix B B ℂ, E.PosSemidef → (1 - E).PosSemidef → 0 ≤ (E * A).trace.re) : A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA fun v => ?_
  refine Complex.nonneg_iff.mpr ⟨?_, (hA.im_star_dotProduct_mulVec_self v).symm⟩
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨h0, him⟩ := Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)
  set r := (star v ⬝ᵥ v).re
  have hr : star v ⬝ᵥ v = (r : ℂ) := Complex.ext rfl (by simpa using him.symm)
  have hr0 : r ≠ 0 := fun h0 => hv (dotProduct_star_self_eq_zero.mp (by rw [hr, h0, Complex.ofReal_zero]))
  have hrp : 0 < r⁻¹ := inv_pos.mpr (lt_of_le_of_ne h0 (Ne.symm hr0))
  set P := ((r⁻¹ : ℝ) : ℂ) • vecMulVec v (star v) with hP
  have hPpsd : P.PosSemidef := (posSemidef_vecMulVec_self_star v).smul (Complex.zero_le_real.mpr hrp.le)
  have hPP : P * P = P := by
    rw [hP, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, hr, vecMulVec_smul, smul_smul _ (r : ℂ),
      ← Complex.ofReal_mul, inv_mul_cancel₀ hr0, Complex.ofReal_one, one_smul]
  have h1P : 1 - P = (1 - P)ᴴ * (1 - P) := by
    rw [conjTranspose_sub, conjTranspose_one, hPpsd.1.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP]
    simp
  have h2 := h P hPpsd (h1P ▸ posSemidef_conjTranspose_mul_self _)
  rw [hP, Matrix.smul_mul, Matrix.trace_smul, vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec,
    smul_eq_mul, Complex.re_ofReal_mul] at h2
  exact nonneg_of_mul_nonneg_right h2 hrp

section Moment

variable {R : Type} [Fintype R] [DecidableEq R]

/-- The two-copy channel of the ensemble `ν` with a reference system. -/
def twoCopy (ν : Measure (UG (Reg n q))) (X : Matrix ((Reg n q × Reg n q) × R) ((Reg n q × Reg n q) × R) ℂ) :
    Matrix ((Reg n q × Reg n q) × R) ((Reg n q × Reg n q) × R) ℂ :=
  Matrix.of fun i j => ∫ U, twoCopyConj (n := n) (q := q) (U : Matrix (Reg n q) (Reg n q) ℂ) X i j ∂ν

theorem continuous_twoCopyConj (X : Matrix ((Reg n q × Reg n q) × R) ((Reg n q × Reg n q) × R) ℂ) (i j) :
    Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => twoCopyConj (n := n) (q := q) U X i j := by
  have h : Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => (U ⊗ₖ U) ⊗ₖ (1 : Matrix R R ℂ) :=
    continuous_matrix fun i j => ((continuous_id.matrix_elem _ _).mul (continuous_id.matrix_elem _ _)).mul
      continuous_const
  exact ((h.matrix_mul continuous_const).matrix_mul h.matrix_conjTranspose).matrix_elem i j

theorem twoCopy_isHermitian (ν : Measure (UG (Reg n q)))
    {X : Matrix ((Reg n q × Reg n q) × R) ((Reg n q × Reg n q) × R) ℂ} (hX : X.PosSemidef) :
    (twoCopy ν X).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, twoCopy, of_apply]
  rw [Complex.star_def, ← integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => (hX.mul_mul_conjTranspose_same _).1.apply i j)

theorem twoCopy_Xchoi (ν : Measure (UG (Reg n q))) : twoCopy ν Xchoi = choi ν := by
  ext i j
  simp only [twoCopy, choi, choi2, of_apply, twoCopyConj_Xchoi]

/-- Every measurement on the output of the two-copy channel is an experiment with two queries to `U`. -/
theorem exists_experiment_twoCopy [Nonempty (Reg n q)]
    {X : Matrix ((Reg n q × Reg n q) × R) ((Reg n q × Reg n q) × R) ℂ} (hX : X.PosSemidef) (hX0 : X.trace ≠ 0)
    {E : Matrix ((Reg n q × Reg n q) × R) ((Reg n q × Reg n q) × R) ℂ} (hE : E.PosSemidef)
    (hE1 : (1 - E).PosSemidef) :
    ∃ (x : Experiment (Reg n q) 2) (o : x.Outcome) (c : ℝ), x.QueriesOnlyU ∧ 0 < c ∧
      ∀ (ν : Measure (UG (Reg n q))) [IsProbabilityMeasure ν], x.prob ν o = c * (E * twoCopy ν X).trace.re := by
  obtain ⟨h0, him⟩ := Complex.nonneg_iff.mp hX.trace_nonneg
  set r := X.trace.re
  have hr : X.trace = (r : ℂ) := Complex.ext rfl (by simpa using him.symm)
  have hr0 : r ≠ 0 := fun h => hX0 (by rw [hr, h, Complex.ofReal_zero])
  have hrp : 0 < r⁻¹ := inv_pos.mpr (lt_of_le_of_ne h0 (Ne.symm hr0))
  let f : (Fin 2 → Reg n q) × R ≃ (Reg n q × Reg n q) × R := (finTwoArrowEquiv _).prodCongr (Equiv.refl R)
  have hf : ∀ U : Matrix (Reg n q) (Reg n q) ℂ,
      tensorPow 2 U ⊗ₖ (1 : Matrix R R ℂ) = ((U ⊗ₖ U) ⊗ₖ (1 : Matrix R R ℂ)).submatrix f f := fun U => by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [tensorPow, f, Fin.prod_univ_two, kroneckerMap_apply]
  obtain ⟨x, e, hx, h⟩ := exists_parallel 2 ((((r⁻¹ : ℝ) : ℂ) • X).submatrix f f)
    ((hX.smul (Complex.zero_le_real.mpr hrp.le)).submatrix f)
    (by rw [Rqc.trace_submatrix_equiv, trace_smul, hr, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr0,
      Complex.ofReal_one])
    (fun b : Bool => (if b then E else 1 - E).submatrix f f)
    (fun b => by cases b <;> simp [hE.submatrix, hE1.submatrix])
    (by rw [Fintype.sum_bool]; ext i j; simp [Matrix.one_apply])
  refine ⟨x, e.symm true, r⁻¹, hx, hrp, fun ν _ => ?_⟩
  have hp : ∀ U : UG (Reg n q), (x.M (e.symm true) * x.run (U : Matrix (Reg n q) (Reg n q) ℂ)).trace.re =
      r⁻¹ * (E * twoCopyConj (n := n) (q := q) (U : Matrix (Reg n q) (Reg n q) ℂ) X).trace.re := fun U => by
    rw [h, e.apply_symm_apply, hf, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, ite_eq_left rfl,
      submatrix_mul_equiv, Rqc.trace_submatrix_equiv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
      smul_eq_mul, Complex.re_ofReal_mul]
    rfl
  simp only [Experiment.prob, hp]
  rw [integral_const_mul, integral_re_trace_mul ν E
    (fun U => twoCopyConj (n := n) (q := q) (U : Matrix (Reg n q) (Reg n q) ℂ) X) fun i j =>
      Rqc.integrable_of_continuous ν ((continuous_twoCopyConj X i j).comp continuous_subtype_val)]
  rfl

/-- Bounds on the outcome probabilities give the completely positive order of the two-copy channels. -/
theorem twoCopy_between_of_prob {ν : Measure (UG (Reg n q))} [IsProbabilityMeasure ν] {a b : ℝ}
    (h : ∀ x : Experiment (Reg n q) 2, x.QueriesOnlyU → ∀ o,
      a * x.prob (haar (Reg n q)) o ≤ x.prob ν o ∧ x.prob ν o ≤ b * x.prob (haar (Reg n q)) o)
    {X : Matrix ((Reg n q × Reg n q) × R) ((Reg n q × Reg n q) × R) ℂ} (hX : X.PosSemidef) :
    (twoCopy ν X - (a : ℂ) • twoCopy (haar (Reg n q)) X).PosSemidef ∧
      ((b : ℂ) • twoCopy (haar (Reg n q)) X - twoCopy ν X).PosSemidef := by
  by_cases hX0 : X.trace = 0
  · have h0 : ∀ μ : Measure (UG (Reg n q)), twoCopy μ X = 0 := fun μ => by
      ext i j
      simp [twoCopy, twoCopyConj, hX.trace_eq_zero_iff.mp hX0]
    simp [h0, PosSemidef.zero]
  have : Nonempty (Reg n q) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hX0 (by simp [Matrix.trace])
  have hsmul : ∀ c : ℝ, ((c : ℂ) • twoCopy (haar (Reg n q)) X).IsHermitian := fun c => by
    rw [IsHermitian, conjTranspose_smul, (twoCopy_isHermitian _ hX).eq, Complex.star_def, Complex.conj_ofReal]
  have key : ∀ E : Matrix ((Reg n q × Reg n q) × R) ((Reg n q × Reg n q) × R) ℂ, E.PosSemidef →
      (1 - E).PosSemidef →
      a * (E * twoCopy (haar (Reg n q)) X).trace.re ≤ (E * twoCopy ν X).trace.re ∧
        (E * twoCopy ν X).trace.re ≤ b * (E * twoCopy (haar (Reg n q)) X).trace.re := fun E hE hE1 => by
    obtain ⟨x, o, c, hx, hc, hp⟩ := exists_experiment_twoCopy hX hX0 hE hE1
    have := h x hx o
    rw [hp, hp, mul_left_comm, mul_left_comm b] at this
    exact ⟨le_of_mul_le_mul_left this.1 hc, le_of_mul_le_mul_left this.2 hc⟩
  constructor
  · refine posSemidef_of_effects ((twoCopy_isHermitian ν hX).sub (hsmul a)) fun E hE hE1 => ?_
    rw [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]
    linarith [(key E hE hE1).1]
  · refine posSemidef_of_effects ((hsmul b).sub (twoCopy_isHermitian ν hX)) fun E hE hE1 => ?_
    rw [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]
    linarith [(key E hE hE1).2]

theorem circuitMoment_gateList (S : Fin L → Edge n)
    (X : Matrix ((Reg n q × Reg n q) × R) ((Reg n q × Reg n q) × R) ℂ) :
    circuitMoment (q := q) (gateList S) X = twoCopy (circuitLaw q S) X := by
  ext i j
  simp only [twoCopy, of_apply]
  rw [integral_circuitLaw S (continuous_twoCopyConj X i j)]
  exact integral_circuit_toGateList S fun C => twoCopyConj (n := n) (q := q) C X i j

theorem haarMoment_eq_twoCopy (X : Matrix ((Reg n q × Reg n q) × R) ((Reg n q × Reg n q) × R) ℂ) :
    haarMoment (n := n) (q := q) X = twoCopy (haar (Reg n q)) X := by
  ext i j
  exact integral_globalUnitary fun C => twoCopyConj (n := n) (q := q) C X i j

end Moment

/-! ## Relative error: the equivalences -/

/-- Every outcome probability under the circuit is between `a` and `b` times the one under Haar iff the second moments
are ordered in the same way in the completely positive order. -/
theorem prob_between_iff_momentBetween (S : Fin L → Edge n) (a b : ℝ) :
    (∀ x : Experiment (Reg n q) 2, x.QueriesOnlyU → ∀ o, a * x.prob (haar (Reg n q)) o ≤ x.prob (circuitLaw q S) o ∧
      x.prob (circuitLaw q S) o ≤ b * x.prob (haar (Reg n q)) o) ↔ MomentBetween (q := q) (gateList S) a b := by
  constructor
  · intro h R _ _ X hX
    rw [circuitMoment_gateList, haarMoment_eq_twoCopy]
    exact twoCopy_between_of_prob h hX
  · intro h
    obtain ⟨ha, hb⟩ := h _ Xchoi Xchoi_posSemidef
    rw [circuitMoment_gateList, haarMoment_eq_twoCopy, twoCopy_Xchoi, twoCopy_Xchoi] at ha hb
    exact prob_between_of_choi ha hb

theorem isRelativeDesign_iff_between {ι : Type} [Fintype ι] [DecidableEq ι] (ν : Measure (UG ι))
    [IsProbabilityMeasure ν] (t : ℕ) (ε : ℝ) :
    IsRelativeDesign ν t ε ↔ ∀ x : Experiment ι t, x.QueriesOnlyU → ∀ o,
      (1 - ε) * x.prob (haar ι) o ≤ x.prob ν o ∧ x.prob ν o ≤ (1 + ε) * x.prob (haar ι) o := by
  refine (and_iff_right ‹_›).trans (forall₃_congr fun x _ o => ?_)
  rw [abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The operational relative-error design is the completely positive order of the second moments. -/
theorem isRelativeDesign_circuitLaw_iff_momentBetween (S : Fin L → Edge n) (ε : ℝ) :
    IsRelativeDesign (circuitLaw q S) 2 ε ↔ MomentBetween (q := q) (gateList S) (1 - ε) (1 + ε) :=
  (isRelativeDesign_iff_between _ 2 ε).trans (prob_between_iff_momentBetween S _ _)

/-- The operational relative-error design is the relative error of `StrongDesign`. -/
theorem isRelativeDesign_circuitLaw_iff (S : Fin L → Edge n) (ε : ℝ) :
    IsRelativeDesign (circuitLaw q S) 2 ε ↔ RelErr (q := q) S ε := by
  refine ⟨fun h => relErr_of_momentBetween ((isRelativeDesign_circuitLaw_iff_momentBetween S ε).1 h), fun h => ?_⟩
  have hc : choi (circuitLaw q S) = choi2 (n := n) (q := q) fun F => ∫ g, F (circuit S g) ∂gateMeasure q L := by
    rw [← circuitMoment_Xchoi S, ← twoCopy_Xchoi]
    exact (circuitMoment_gateList S Xchoi).symm
  obtain ⟨ha, hb⟩ := h
  rw [← hc] at ha hb
  exact (isRelativeDesign_iff_between _ 2 ε).2 (prob_between_of_choi ha hb)

end ApproxDesign
