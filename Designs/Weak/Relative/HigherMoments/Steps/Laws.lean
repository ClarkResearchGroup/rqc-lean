import Designs.Model.StepScheduleStatement
import Designs.Operational.Strong
import Designs.Strong.Additive.SecondMoments.RandomEdges.CutBoundary

/-!
# The laws of circuits with independent steps

A fixed circuit and a circuit of random gates are circuits with independent steps (`stepSchedule`,
`Designs/Model/StepScheduleStatement.lean`).

## Main results

* `scheduleLaw_congr`: two random schedules with the same averages have the same law of circuits.
* `mean_stepSchedule_succ`: the average over the steps, one step at a time.
* `scheduleLaw_stepSchedule_single`: steps with one certain gate each give the law of the fixed circuit.
* `scheduleLaw_stepSchedule_const`: steps with the same distribution `w` of total weight `1` give the law of random
  gates.
-/

open MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.RandomSchedule
open ApproxDesign (circuitLaw randomEdgeLaw scheduleLaw)

variable {n q : ℕ}

/-- The law of the circuits of a random schedule depends only on the averages over the schedule. -/
theorem scheduleLaw_congr {X Y : RandomSchedule n} (h : ∀ f, X.mean f = Y.mean f) :
    scheduleLaw q X = scheduleLaw q Y := by
  have key : ∀ (Z : RandomSchedule n) (s : Set (UG (Reg n q))),
      scheduleLaw q Z s = ENNReal.ofReal (Z.mean fun S => (circuitLaw q S.get s).toReal) := by
    intro Z s
    unfold RandomSchedule.mean
    rw [ENNReal.ofReal_sum_of_nonneg fun ω _ => mul_nonneg (Z.prob_nonneg ω) ENNReal.toReal_nonneg]
    simp only [scheduleLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [ENNReal.ofReal_mul (Z.prob_nonneg ω), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine Measure.ext fun s _ => ?_
  rw [key, key, h]

/-- The average over one step. -/
theorem mean_gateStep (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e ≤ 1) (f : List (Edge n) → ℝ) :
    (gateStep w h0 h1).mean f = (1 - ∑ e, w e) * f [] + ∑ e, w e * f [e] :=
  Fintype.sum_option _

/-- The average over the steps of a circuit, with the first step separated. -/
theorem mean_stepSchedule_succ {T : ℕ} (w : Fin (T + 1) → Edge n → ℝ) (h0 : ∀ i e, 0 ≤ w i e)
    (h1 : ∀ i, ∑ e, w i e ≤ 1) (f : List (Edge n) → ℝ) :
    (stepSchedule w h0 h1).mean f =
      (1 - ∑ e, w 0 e) * (stepSchedule (fun i => w i.succ) (fun i => h0 i.succ) fun i => h1 i.succ).mean f +
      ∑ e, w 0 e * (stepSchedule (fun i => w i.succ) (fun i => h0 i.succ) fun i => h1 i.succ).mean
        fun S => f (e :: S) := by
  unfold stepSchedule
  rw [List.ofFn_succ, mean_concat_cons, mean_gateStep]
  rfl

theorem mean_stepSchedule_zero (w : Fin 0 → Edge n → ℝ) (h0 : ∀ i e, 0 ≤ w i e) (h1 : ∀ i, ∑ e, w i e ≤ 1)
    (f : List (Edge n) → ℝ) : (stepSchedule w h0 h1).mean f = f [] := by
  unfold stepSchedule
  rw [List.ofFn_zero, mean_concat_nil]

/-! ## Fixed circuits -/

/-- The distribution that is concentrated on the pair `e`. -/
def pointStep (e : Edge n) : Edge n → ℝ := Pi.single e 1

theorem pointStep_nonneg (e f : Edge n) : 0 ≤ pointStep e f := by
  unfold pointStep
  rw [Pi.single_apply]
  split_ifs
  exacts [zero_le_one, le_rfl]

theorem sum_pointStep (e : Edge n) : ∑ f, pointStep e f = 1 := by
  unfold pointStep
  rw [Finset.sum_pi_single']
  exact ite_eq_left (Finset.mem_univ e)

theorem sum_pointStep_mul (e : Edge n) (g : Edge n → ℝ) : ∑ f, pointStep e f * g f = g e := by
  unfold pointStep
  simp [Pi.single_apply]

/-- The average over steps with one certain gate each. -/
theorem mean_stepSchedule_single {L : ℕ} (S : Fin L → Edge n) (h0 : ∀ i e, 0 ≤ pointStep (S i) e)
    (h1 : ∀ i, ∑ e, pointStep (S i) e ≤ 1) (f : List (Edge n) → ℝ) :
    (stepSchedule (fun i => pointStep (S i)) h0 h1).mean f = f (List.ofFn S) := by
  induction L generalizing f with
  | zero => rw [mean_stepSchedule_zero, List.ofFn_zero]
  | succ L ih =>
    rw [mean_stepSchedule_succ, sum_pointStep, sub_self, zero_mul, zero_add, sum_pointStep_mul, List.ofFn_succ]
    exact ih (fun i => S i.succ) (fun i => h0 i.succ) (fun i => h1 i.succ) fun T => f (S 0 :: T)

/-- **Fixed circuits**: steps with one certain gate each give the law of the fixed circuit. -/
theorem scheduleLaw_stepSchedule_single {L : ℕ} (S : Fin L → Edge n) (h0 : ∀ i e, 0 ≤ pointStep (S i) e)
    (h1 : ∀ i, ∑ e, pointStep (S i) e ≤ 1) :
    scheduleLaw q (stepSchedule (fun i => pointStep (S i)) h0 h1) = circuitLaw q S := by
  rw [← ApproxDesign.scheduleLaw_fixed S]
  refine scheduleLaw_congr fun f => ?_
  rw [mean_stepSchedule_single, mean_fixed]

/-! ## Random gates -/

/-- The average over steps with the same distribution of total weight `1`. -/
theorem mean_stepSchedule_const {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ)
    (h0' : ∀ (_ : Fin T) e, 0 ≤ w e) (h1' : ∀ _ : Fin T, ∑ e, w e ≤ 1) (f : List (Edge n) → ℝ) :
    (stepSchedule (fun _ : Fin T => w) h0' h1').mean f =
      (concat (List.replicate T (edgeBlock w h0 h1))).mean f := by
  induction T generalizing f with
  | zero => rw [mean_stepSchedule_zero, List.replicate_zero, mean_concat_nil]
  | succ T ih =>
    rw [mean_stepSchedule_succ, h1, sub_self, zero_mul, zero_add, List.replicate_succ, mean_concat_cons]
    exact Finset.sum_congr rfl fun e _ => congrArg _ (ih (fun _ => h0) (fun _ => h1.le) fun S => f (e :: S))

/-- **Random gates**: steps with the same distribution `w` of total weight `1` give the law of random gates. -/
theorem scheduleLaw_stepSchedule_const {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ)
    (h0' : ∀ (_ : Fin T) e, 0 ≤ w e) (h1' : ∀ _ : Fin T, ∑ e, w e ≤ 1) :
    scheduleLaw q (stepSchedule (fun _ : Fin T => w) h0' h1') = randomEdgeLaw q w T := by
  rw [← ApproxDesign.scheduleLaw_iidSchedule w h0 h1 T]
  refine scheduleLaw_congr fun f => ?_
  rw [mean_stepSchedule_const h0 h1, StrongDesign.Boundary.mean_concat_edgeBlock]
  rfl

end StrongKDesign

end
