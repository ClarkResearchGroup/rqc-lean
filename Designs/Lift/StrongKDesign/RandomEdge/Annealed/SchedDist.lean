import StrongKDesign.RandomEdge.Annealed.Chan
import StrongKDesign.Bridge2

/-!
# The law of `T` i.i.d. random gates as an integral

The law `iidLaw n q T` (`StrongKDesign/AllToAllStatement.lean`) is a finite mixture of the fixed-schedule laws
`lawAvg S`. The sandwich core (`Sandwich/Assembly2.lean`) takes laws of continuous families of unitaries on compact
probability spaces. This file realizes `iidLaw n q T` as such a law: the sample space `IidSpace n q T` is a schedule
together with its gates, with the product of the i.i.d. schedule law and the Haar gate measure, and `IidMeas.circ x` is
the circuit. The two agree on continuous test functions, and every test function in the error notions is
continuous (`continuous_kProb`, `continuous_parProb`), so the error notions agree (the congruence lemmas).

Since the law of an i.i.d. block depends only on its length, concatenation adds lengths (`law_add_eq_integral`)
and the inverse law is the law (`law_conjTranspose`); no general schedule distributions are needed.

## Main definitions

* `IidSpace n q T`, `IidMeas.schedMeasure n T`, `IidMeas.measure n q T`, `IidMeas.circ`.

## Main results

* `IidMeas.isProbabilityMeasure`, `IidMeas.continuous_circ`, `IidMeas.circ_mem_unitary`.
* `IidMeas.integral_measure`: integrals against `IidMeas.measure` as finite mixtures.
* `IidMeas.law_eq_integral`: `iidLaw n q T f = ∫ f (circ x)` for continuous `f`.
* `IidMeas.law_add_eq_integral`: the law of `v + a` gates (`v` fire first) as an iterated integral.
* `IidMeas.law_conjTranspose`: `iidLaw n q T` is invariant under `U ↦ U†`.
* `IidMeas.unitarySupp_law`.
* `IidMeas.wordErrLe_congr`, `IidMeas.parErrLe_congr`, `IidMeas.sErrLe_congr`, `IidMeas.aFwdLe_congr`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The sample space of `T` i.i.d. random gates: the schedule and the gates. -/
abbrev IidSpace (n q T : ℕ) := (Fin T → Edge n) × (Fin T → UG (Fin q × Fin q))

namespace IidMeas

/-! ## Schedule weights (copies of `sum_append`, `schedWeight_append` of `RandomLayer/Product.lean` and of
`sum_schedWeight`, `schedWeight_nonneg` of `StrongDesign/Annealed.lean`) -/

private theorem sd_schedWeight_append (w : Edge n → ℝ) {a b : ℕ} (x : Fin a → Edge n) (y : Fin b → Edge n) :
    schedWeight w (Fin.append x y) = schedWeight w x * schedWeight w y := by
  unfold schedWeight
  rw [Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

private theorem sd_sum_append {a b : ℕ} (G : (Fin (a + b) → Edge n) → ℝ) :
    ∑ S : Fin (a + b) → Edge n, G S = ∑ x : Fin a → Edge n, ∑ y : Fin b → Edge n, G (Fin.append x y) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv a b) _ _ fun p => rfl).symm

private theorem sd_sum_schedWeight (w : Edge n → ℝ) (T : ℕ) (hw : ∑ e, w e = 1) :
    ∑ S : Fin T → Edge n, schedWeight w S = 1 := by
  unfold schedWeight
  have := Finset.prod_univ_sum (fun (_ : Fin T) => (Finset.univ : Finset (Edge n))) (fun _ e => w e)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp [hw]

private theorem sd_schedWeight_nonneg {T : ℕ} (S : Fin T → Edge n) : 0 ≤ schedWeight (unifW n) S :=
  Finset.prod_nonneg fun _ _ => unifW_nonneg _

/-! ## The sample space and its measure -/

/-- The law of a schedule of `T` i.i.d. uniformly random ordered pairs. -/
def schedMeasure (n T : ℕ) : Measure (Fin T → Edge n) :=
  ∑ S : Fin T → Edge n, ENNReal.ofReal (schedWeight (unifW n) S) • Measure.dirac S

/-- The law of `T` i.i.d. random gates: schedule and Haar gates, independent. -/
def measure (n q T : ℕ) : Measure (IidSpace n q T) := (schedMeasure n T).prod (gateMeasure q T)

/-- The circuit of a sample. -/
def circ {T : ℕ} (x : IidSpace n q T) : Matrix (Reg n q) (Reg n q) ℂ := circuit x.1 x.2

theorem isProbabilityMeasure_schedMeasure (hn : 2 ≤ n) (T : ℕ) : IsProbabilityMeasure (schedMeasure n T) := by
  constructor
  simp only [schedMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ => sd_schedWeight_nonneg S),
    sd_sum_schedWeight _ _ (sum_unifW hn), ENNReal.ofReal_one]

instance secondCountableTopology (n q T : ℕ) : SecondCountableTopology (IidSpace n q T) := inferInstance

instance borelSpace (n q T : ℕ) : BorelSpace (IidSpace n q T) := inferInstance

theorem isProbabilityMeasure (hn : 2 ≤ n) (T : ℕ) : IsProbabilityMeasure (measure n q T) := by
  have := isProbabilityMeasure_schedMeasure hn T
  unfold measure
  infer_instance

theorem continuous_circ {T : ℕ} : Continuous (circ (n := n) (q := q) (T := T)) :=
  continuous_prod_of_discrete_left.2 fun S => continuous_circuit S

theorem circ_mem_unitary {T : ℕ} (x : IidSpace n q T) : circ x ∈ unitaryGroup (Reg n q) ℂ :=
  circuit_mem_unitary x.1 x.2

/-- Integrals against the schedule law are finite mixtures. -/
theorem integral_schedMeasure (T : ℕ) (h : (Fin T → Edge n) → ℝ) :
    ∫ S, h S ∂schedMeasure n T = ∑ S, schedWeight (unifW n) S * h S := by
  unfold schedMeasure
  rw [integral_finsetSum_measure fun S _ => (Integrable.of_finite).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sd_schedWeight_nonneg S),
    smul_eq_mul]

/-- Integrals against the law of `T` i.i.d. random gates are finite mixtures of integrals over the gates. -/
theorem integral_measure {T : ℕ} (G : IidSpace n q T → ℝ) (hG : Integrable G (measure n q T)) :
    ∫ x, G x ∂measure n q T = ∑ S, schedWeight (unifW n) S * ∫ g, G (S, g) ∂gateMeasure q T := by
  unfold measure at hG ⊢
  rw [integral_prod _ hG, integral_schedMeasure]

/-- **The i.i.d. law as an integral** on continuous test functions. -/
theorem law_eq_integral (hn : 2 ≤ n) {T : ℕ} {f : Matrix (Reg n q) (Reg n q) ℂ → ℝ} (hf : Continuous f) :
    iidLaw n q T f = ∫ x, f (circ x) ∂measure n q T := by
  have := isProbabilityMeasure (q := q) hn T
  exact (integral_measure (fun x => f (circ x)) (Rqc.integrable_of_continuous _ (hf.comp continuous_circ))).symm

/-- The law of `v + a` i.i.d. gates as a finite double mixture of the laws of concatenated schedules. -/
private theorem law_add_eq_sum {v a : ℕ} (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ) :
    iidLaw n q (v + a) f = ∑ V : Fin v → Edge n, ∑ A : Fin a → Edge n,
      schedWeight (unifW n) V * (schedWeight (unifW n) A *
        ∫ p, f (circuit A p.2 * circuit V p.1) ∂(gateMeasure q v).prod (gateMeasure q a)) := by
  show ∑ S : Fin (v + a) → Edge n, schedWeight (unifW n) S * lawAvg (q := q) S f = _
  rw [sd_sum_append (n := n) (a := v) (b := a)]
  refine Finset.sum_congr rfl fun V _ => Finset.sum_congr rfl fun A _ => ?_
  rw [sd_schedWeight_append, show Fin.append V A = cat V A from rfl, lawAvg_cat, mul_assoc]

/-- **Concatenation of i.i.d. blocks.** The law of `v + a` i.i.d. gates (the first `v` fire first) is the iterated
integral over the first block (outside) and the second block (inside). -/
theorem law_add_eq_integral (hn : 2 ≤ n) {v a : ℕ} {f : Matrix (Reg n q) (Reg n q) ℂ → ℝ} (hf : Continuous f) :
    iidLaw n q (v + a) f = ∫ xv, ∫ xa, f (circ xa * circ xv) ∂measure n q a ∂measure n q v := by
  have := isProbabilityMeasure (q := q) hn v
  have := isProbabilityMeasure (q := q) hn a
  have hF : Continuous fun z : IidSpace n q v × IidSpace n q a => f (circ z.2 * circ z.1) :=
    hf.comp ((continuous_circ.comp continuous_snd).matrix_mul (continuous_circ.comp continuous_fst))
  have hH := (Rqc.integrable_of_continuous ((measure n q v).prod (measure n q a)) hF).integral_prod_left
  rw [integral_measure _ hH, law_add_eq_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have inner : ∀ gv : Fin v → UG (Fin q × Fin q), ∫ xa, f (circ xa * circ (V, gv)) ∂measure n q a =
      ∑ A : Fin a → Edge n, schedWeight (unifW n) A * ∫ ga, f (circuit A ga * circuit V gv) ∂gateMeasure q a :=
    fun gv => integral_measure _
      (Rqc.integrable_of_continuous _ (hf.comp (continuous_circ.matrix_mul continuous_const)))
  have hG : ∀ A : Fin a → Edge n, Continuous fun z : (Fin v → UG (Fin q × Fin q)) × (Fin a → UG (Fin q × Fin q)) =>
      f (circuit A z.2 * circuit V z.1) := fun A =>
    hf.comp (((continuous_circuit A).comp continuous_snd).matrix_mul ((continuous_circuit V).comp continuous_fst))
  simp only [inner]
  rw [integral_finsetSum _ fun A _ =>
    ((Rqc.integrable_of_continuous ((gateMeasure q v).prod (gateMeasure q a)) (hG A)).integral_prod_left).const_mul
      _]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [integral_const_mul, integral_prod _ (Rqc.integrable_of_continuous _ (hG A))]

/-- **The inverse law is the law.** `iidLaw n q T` is invariant under `U ↦ U†` (reverse the schedule). -/
theorem law_conjTranspose {T : ℕ} (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ) :
    iidLaw n q T (fun U => f Uᴴ) = iidLaw n q T f := by
  show ∑ S : Fin T → Edge n, schedWeight (unifW n) S * lawAvg (q := q) S (fun U => f Uᴴ) =
    ∑ S : Fin T → Edge n, schedWeight (unifW n) S * lawAvg (q := q) S f
  have h1 : ∀ S : Fin T → Edge n, lawAvg (q := q) S (fun U => f Uᴴ) = lawAvg (q := q) (rev S) f :=
    fun S => congrFun (lawInvAvg_eq_lawAvg_rev (q := q) S) f
  simp only [h1]
  have h2 : ∀ S : Fin T → Edge n, schedWeight (unifW n) S = schedWeight (unifW n) (rev S) := fun S => by
    unfold schedWeight rev
    exact (Fintype.prod_equiv Fin.revPerm _ _ fun k => rfl).symm
  have h3 : ∀ S : Fin T → Edge n, schedWeight (unifW n) S * lawAvg (q := q) (rev S) f =
      schedWeight (unifW n) (rev S) * lawAvg (q := q) (rev S) f := fun S => by rw [← h2]
  rw [Finset.sum_congr rfl fun S _ => h3 S]
  have hrev : Function.Involutive (rev : (Fin T → Edge n) → Fin T → Edge n) := fun S => by
    funext k
    simp [rev]
  exact Fintype.sum_equiv hrev.toPerm _ _ fun S => rfl

theorem unitarySupp_law (T : ℕ) : UnitarySupp (iidLaw n q T) := fun f g h =>
  Finset.sum_congr rfl fun S _ => by rw [unitarySupp_lawAvg S f g h]

/-! ## Congruence of the error notions -/

theorem wordErrLe_congr {μ μ' : Avg n q} (h : ∀ f, Continuous f → μ f = μ' f) {r : ℕ} (w : Word r) {ε : ℝ} :
    WordErrLe μ w ε ↔ WordErrLe μ' w ε := by
  have key : ∀ (α κ Ω : Type) [Fintype α] [DecidableEq α] [Fintype κ] [Fintype Ω]
      (c : KComb n q r α κ Ω), wordErr μ w c = wordErr μ' w c := by
    intro α κ Ω _ _ _ _ c
    unfold wordErr
    congr 1
    funext o
    exact h _ (continuous_kProb w c continuous_id o)
  constructor
  · intro H α κ Ω _ _ _ _ _ c
    rw [← key]
    exact H α κ Ω c
  · intro H α κ Ω _ _ _ _ _ c
    rw [key]
    exact H α κ Ω c

theorem parErrLe_congr {μ μ' : Avg n q} (h : ∀ f, Continuous f → μ f = μ' f) {p p' : ℕ} {ε : ℝ} :
    ParErrLe μ p p' ε ↔ ParErrLe μ' p p' ε := by
  have key : ∀ (α Ω : Type) [Fintype α] [DecidableEq α] [Fintype Ω] (t : ParTest n q p p' α Ω),
      parErr μ t = parErr μ' t := by
    intro α Ω _ _ _ t
    unfold parErr
    congr 1
    funext o
    exact h _ (continuous_parProb t continuous_id o)
  constructor
  · intro H α Ω _ _ _ t
    rw [← key]
    exact H α Ω t
  · intro H α Ω _ _ _ t
    rw [key]
    exact H α Ω t

theorem sErrLe_congr {μ μ' : Avg n q} (h : ∀ f, Continuous f → μ f = μ' f) {k : ℕ} {ε : ℝ} :
    SErrLe μ k ε ↔ SErrLe μ' k ε :=
  ⟨fun H r hr w => (wordErrLe_congr h w).1 (H r hr w), fun H r hr w => (wordErrLe_congr h w).2 (H r hr w)⟩

theorem aFwdLe_congr {μ μ' : Avg n q} (h : ∀ f, Continuous f → μ f = μ' f) {k : ℕ} {ε : ℝ} :
    AFwdLe μ k ε ↔ AFwdLe μ' k ε :=
  ⟨fun H p p' hp => (parErrLe_congr h).1 (H p p' hp), fun H p p' hp => (parErrLe_congr h).2 (H p p' hp)⟩

end IidMeas

end StrongKDesign
