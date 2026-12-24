import StrongKDesign.Bridge2
import StrongKDesign.RandomEdge.Annealed.SchedDist
import StrongKDesign.RandomEdge.WeakStatement

/-!
# The law of random gates drawn from `w` as an integral

The law `iidLawW n q w T` (`StrongKDesign/RandomEdge/WeakStatement.lean`) of `T` gates on i.i.d. ordered pairs drawn
from a probability vector `w : Edge n → ℝ` is a finite mixture of the fixed-schedule laws `lawAvg S` with weights
`schedWeight w S`. This file realizes it as the law of a continuous family of unitaries on a compact probability
space, as `Annealed/SchedDist.lean` does for `w = unifW n`: the sample space is `IidSpace n q T` (a schedule and its
gates), with the product of the schedule law `IidMeasW.schedMeasure n w T` and the Haar gate measure, and the circuit
is `IidMeas.circ`. The sample space, the circuit and the congruence lemmas `IidMeas.wordErrLe_congr`,
`IidMeas.parErrLe_congr`, `IidMeas.sErrLe_congr`, `IidMeas.aFwdLe_congr` do not mention the weight and are reused.

## Main definitions

* `IidMeasW.schedMeasure n w T`, `IidMeasW.measure n q w T`;
* `IidLevelW n q w`: one level of the sandwich recursion for blocks of random gates drawn from `w`.

## Main results

* `IidMeasW.isProbabilityMeasure_schedMeasure`, `IidMeasW.isProbabilityMeasure`;
* `IidMeasW.integral_schedMeasure`, `IidMeasW.integral_measure`: integrals as finite mixtures;
* `IidMeasW.law_eq_integral`: `iidLawW n q w T f = ∫ f (circ x)` for continuous `f`;
* `IidMeasW.law_add_eq_integral`: the law of `v + a` gates (`v` fire first) as an iterated integral;
* `IidMeasW.law_conjTranspose`: `iidLawW n q w T` is invariant under `U ↦ U†`, for every `w`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

namespace IidMeasW

variable {n q : ℕ}

/-! ## Schedule weights -/

private theorem sw_schedWeight_append (w : Edge n → ℝ) {a b : ℕ} (x : Fin a → Edge n) (y : Fin b → Edge n) :
    schedWeight w (Fin.append x y) = schedWeight w x * schedWeight w y := by
  unfold schedWeight
  rw [Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

private theorem sw_sum_append {a b : ℕ} (G : (Fin (a + b) → Edge n) → ℝ) :
    ∑ S : Fin (a + b) → Edge n, G S = ∑ x : Fin a → Edge n, ∑ y : Fin b → Edge n, G (Fin.append x y) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv a b) _ _ fun p => rfl).symm

private theorem sw_sum_schedWeight (w : Edge n → ℝ) (T : ℕ) (hw : ∑ e, w e = 1) :
    ∑ S : Fin T → Edge n, schedWeight w S = 1 := by
  unfold schedWeight
  have := Finset.prod_univ_sum (fun (_ : Fin T) => (Finset.univ : Finset (Edge n))) (fun _ e => w e)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp [hw]

private theorem sw_schedWeight_nonneg {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) {T : ℕ} (S : Fin T → Edge n) :
    0 ≤ schedWeight w S :=
  Finset.prod_nonneg fun _ _ => hw0 _

/-! ## The sample space and its measure -/

/-- The law of a schedule of `T` i.i.d. ordered pairs drawn from `w`. -/
def schedMeasure (n : ℕ) (w : Edge n → ℝ) (T : ℕ) : Measure (Fin T → Edge n) :=
  ∑ S : Fin T → Edge n, ENNReal.ofReal (schedWeight w S) • Measure.dirac S

/-- The law of `T` i.i.d. random gates on edges drawn from `w`: schedule and Haar gates, independent. -/
def measure (n q : ℕ) (w : Edge n → ℝ) (T : ℕ) : Measure (IidSpace n q T) :=
  (schedMeasure n w T).prod (gateMeasure q T)

variable {w : Edge n → ℝ}

theorem isProbabilityMeasure_schedMeasure (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T : ℕ) :
    IsProbabilityMeasure (schedMeasure n w T) := by
  constructor
  simp only [schedMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ => sw_schedWeight_nonneg hw0 S),
    sw_sum_schedWeight _ _ hw1, ENNReal.ofReal_one]

theorem isProbabilityMeasure (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T : ℕ) :
    IsProbabilityMeasure (measure n q w T) := by
  have := isProbabilityMeasure_schedMeasure hw0 hw1 T
  unfold measure
  infer_instance

/-- Integrals against the schedule law are finite mixtures. -/
theorem integral_schedMeasure (hw0 : ∀ e, 0 ≤ w e) (T : ℕ) (h : (Fin T → Edge n) → ℝ) :
    ∫ S, h S ∂schedMeasure n w T = ∑ S, schedWeight w S * h S := by
  unfold schedMeasure
  rw [integral_finsetSum_measure fun S _ => (Integrable.of_finite).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sw_schedWeight_nonneg hw0 S),
    smul_eq_mul]

/-- Integrals against the law of `T` i.i.d. random gates drawn from `w` are finite mixtures of integrals over the
gates. -/
theorem integral_measure (hw0 : ∀ e, 0 ≤ w e) {T : ℕ} (G : IidSpace n q T → ℝ)
    (hG : Integrable G (measure n q w T)) :
    ∫ x, G x ∂measure n q w T = ∑ S, schedWeight w S * ∫ g, G (S, g) ∂gateMeasure q T := by
  unfold measure at hG ⊢
  rw [integral_prod _ hG, integral_schedMeasure hw0]

/-- **The law as an integral** on continuous test functions. -/
theorem law_eq_integral (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T : ℕ}
    {f : Matrix (Reg n q) (Reg n q) ℂ → ℝ} (hf : Continuous f) :
    iidLawW n q w T f = ∫ x, f (IidMeas.circ x) ∂measure n q w T := by
  have := isProbabilityMeasure (q := q) hw0 hw1 T
  exact (integral_measure hw0 (fun x => f (IidMeas.circ x))
    (Rqc.integrable_of_continuous _ (hf.comp IidMeas.continuous_circ))).symm

/-- The law of `v + a` gates as a finite double mixture of the laws of concatenated schedules. -/
private theorem law_add_eq_sum (w : Edge n → ℝ) {v a : ℕ} (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ) :
    iidLawW n q w (v + a) f = ∑ V : Fin v → Edge n, ∑ A : Fin a → Edge n,
      schedWeight w V * (schedWeight w A *
        ∫ p, f (circuit A p.2 * circuit V p.1) ∂(gateMeasure q v).prod (gateMeasure q a)) := by
  show ∑ S : Fin (v + a) → Edge n, schedWeight w S * lawAvg (q := q) S f = _
  rw [sw_sum_append (n := n) (a := v) (b := a)]
  refine Finset.sum_congr rfl fun V _ => Finset.sum_congr rfl fun A _ => ?_
  rw [sw_schedWeight_append, show Fin.append V A = cat V A from rfl, lawAvg_cat, mul_assoc]

/-- **Concatenation of i.i.d. blocks.** The law of `v + a` gates drawn from `w` (the first `v` fire first) is the
iterated integral over the first block (outside) and the second block (inside). -/
theorem law_add_eq_integral (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {v a : ℕ}
    {f : Matrix (Reg n q) (Reg n q) ℂ → ℝ} (hf : Continuous f) :
    iidLawW n q w (v + a) f =
      ∫ xv, ∫ xa, f (IidMeas.circ xa * IidMeas.circ xv) ∂measure n q w a ∂measure n q w v := by
  have := isProbabilityMeasure (q := q) hw0 hw1 v
  have := isProbabilityMeasure (q := q) hw0 hw1 a
  have hF : Continuous fun z : IidSpace n q v × IidSpace n q a => f (IidMeas.circ z.2 * IidMeas.circ z.1) :=
    hf.comp ((IidMeas.continuous_circ.comp continuous_snd).matrix_mul
      (IidMeas.continuous_circ.comp continuous_fst))
  have hH := (Rqc.integrable_of_continuous ((measure n q w v).prod (measure n q w a)) hF).integral_prod_left
  rw [integral_measure hw0 _ hH, law_add_eq_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have inner : ∀ gv : Fin v → UG (Fin q × Fin q),
      ∫ xa, f (IidMeas.circ xa * IidMeas.circ (V, gv)) ∂measure n q w a =
        ∑ A : Fin a → Edge n, schedWeight w A * ∫ ga, f (circuit A ga * circuit V gv) ∂gateMeasure q a :=
    fun gv => integral_measure hw0 _
      (Rqc.integrable_of_continuous _ (hf.comp (IidMeas.continuous_circ.matrix_mul continuous_const)))
  have hG : ∀ A : Fin a → Edge n, Continuous fun z : (Fin v → UG (Fin q × Fin q)) × (Fin a → UG (Fin q × Fin q)) =>
      f (circuit A z.2 * circuit V z.1) := fun A =>
    hf.comp (((continuous_circuit A).comp continuous_snd).matrix_mul ((continuous_circuit V).comp continuous_fst))
  simp only [inner]
  rw [integral_finsetSum _ fun A _ =>
    ((Rqc.integrable_of_continuous ((gateMeasure q v).prod (gateMeasure q a)) (hG A)).integral_prod_left).const_mul
      _]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [integral_const_mul, integral_prod _ (Rqc.integrable_of_continuous _ (hG A))]

/-- **The inverse law is the law.** `iidLawW n q w T` is invariant under `U ↦ U†` (reverse the schedule; the
schedule weight is a product over the times, so reversal keeps it). -/
theorem law_conjTranspose (w : Edge n → ℝ) {T : ℕ} (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ) :
    iidLawW n q w T (fun U => f Uᴴ) = iidLawW n q w T f := by
  show ∑ S : Fin T → Edge n, schedWeight w S * lawAvg (q := q) S (fun U => f Uᴴ) =
    ∑ S : Fin T → Edge n, schedWeight w S * lawAvg (q := q) S f
  have h1 : ∀ S : Fin T → Edge n, lawAvg (q := q) S (fun U => f Uᴴ) = lawAvg (q := q) (rev S) f :=
    fun S => congrFun (lawInvAvg_eq_lawAvg_rev (q := q) S) f
  simp only [h1]
  have h2 : ∀ S : Fin T → Edge n, schedWeight w S = schedWeight w (rev S) := fun S => by
    unfold schedWeight rev
    exact (Fintype.prod_equiv Fin.revPerm _ _ fun k => rfl).symm
  have h3 : ∀ S : Fin T → Edge n, schedWeight w S * lawAvg (q := q) (rev S) f =
      schedWeight w (rev S) * lawAvg (q := q) (rev S) f := fun S => by rw [← h2]
  rw [Finset.sum_congr rfl fun S _ => h3 S]
  have hrev : Function.Involutive (rev : (Fin T → Edge n) → Fin T → Edge n) := fun S => by
    funext k
    simp [rev]
  exact Fintype.sum_equiv hrev.toPerm _ _ fun S => rfl

end IidMeasW

/-- One level of the recursion for blocks of random gates drawn from `w`. It is `IidLevel`
(`Misc/StrongKDesign/RandomEdge/Annealed/Chan.lean`) for general weights and without the premise `2 ≤ n` (the weight
hypotheses are arguments of the theorem that proves it). -/
def IidLevelW (n q : ℕ) (w : Edge n → ℝ) : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (δ η : ℝ) (a v₁ b v₂ : ℕ), v₁ + a = b + v₂ →
    SErrLe (iidLawW n q w a) (k - 1) δ → AFwdLe (iidLawW n q w v₁) k η →
    SErrLe (iidLawW n q w b) (k - 1) δ → AFwdLe (iidLawW n q w v₂) k η →
    SErrLe (iidLawW n q w (v₁ + a)) k (η + 2 * δ + 4 * Real.sqrt (2 * δ))

end StrongKDesign
