import Designs.Operational.Strong
import Designs.Operational.TwoQuery
import Designs.TwoCopies.Criteria.CriteriaProof

/-!
# A random schedule most of whose values are good

If the circuits with the schedules outside a set of probability `ε₂` are strong 2-designs with error `ε₁`, then the circuit with
the random schedule is a strong 2-design with error `ε₁ + ε₂`.

## Main results

* `advantage_le_sum`: the advantage for a random schedule is at most the mean of the advantages.
* `isStrongDesign_scheduleLaw_of_most`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongDesign

namespace HubCircuitSmall

open ApproxDesign (IsStrongDesign circuitLaw scheduleLaw)

/-- The distance of a mean from `H` is at most the mean of the distances. -/
theorem RandomLaw.abs_mean_sub_le {n : ℕ} (X : RandomSchedule n) (F : X.Ω → ℝ) (H : ℝ) :
    |∑ ω, X.prob ω * F ω - H| ≤ ∑ ω, X.prob ω * |F ω - H| := by
  have e : ∑ ω, X.prob ω * H = H := by rw [← Finset.sum_mul, X.sum_prob, one_mul]
  have h : ∑ ω, X.prob ω * F ω - H = ∑ ω, X.prob ω * (F ω - H) := by
    have h1 : ∑ ω, X.prob ω * (F ω - H) = ∑ ω, X.prob ω * F ω - ∑ ω, X.prob ω * H := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ω _ => mul_sub _ _ _
    rw [h1, e]
  rw [h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
  have h2 : |X.prob ω * (F ω - H)| = X.prob ω * |F ω - H| := by rw [abs_mul, abs_of_nonneg (X.prob_nonneg ω)]
  exact h2.le

section Advantage

variable {n q : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- The advantage for a random schedule is at most the mean of the advantages. -/
theorem advantage_le_sum (X : RandomSchedule n) (Q₁ Q₂ : Query) (x : Experiment n q α) :
    X.advantage Q₁ Q₂ x ≤ ∑ ω, X.prob ω * StrongDesign.advantage (X.sched ω).get Q₁ Q₂ x :=
  RandomLaw.abs_mean_sub_le X
    (fun ω => ∫ g, accept Q₁ Q₂ x (circuit (X.sched ω).get g) ∂gateMeasure q (X.sched ω).length)
    (∫ U, accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q))

/-- An advantage is a difference of two probabilities. -/
theorem RandomLaw.advantage_le_one {L : ℕ} (S : Fin L → Edge n) (Q₁ Q₂ : Query) (x : Experiment n q α) :
    StrongDesign.advantage S Q₁ Q₂ x ≤ 1 := by
  have hS := integral_accept_circuit_mem Q₁ Q₂ x S
  have hH := integral_accept_haar_mem Q₁ Q₂ x
  unfold StrongDesign.advantage
  exact abs_le.2 ⟨by linarith only [hS.1, hH.2], by linarith only [hS.2, hH.1]⟩

end Advantage

theorem RandomLaw.sum_mul_add_ite {ι : Type} [Fintype ι] [DecidableEq ι] (B : Finset ι) (p : ι → ℝ) (ε : ℝ)
    (hp : ∑ i, p i = 1) : ∑ i, (p i * ε + if i ∈ B then p i else 0) = ε + ∑ i ∈ B, p i := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul, Finset.sum_ite_mem, Finset.univ_inter]

/-- **A mixture of circuits most of which are good.** -/
theorem isStrongDesign_scheduleLaw_of_most {n q : ℕ} [NeZero q] (X : RandomSchedule n) (B : Finset X.Ω) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hB : ∑ ω ∈ B, X.prob ω ≤ ε₂)
    (hg : ∀ ω, ω ∉ B → IsStrongDesign (circuitLaw q (X.sched ω).get) 2 ε₁) :
    IsStrongDesign (scheduleLaw q X) 2 (ε₁ + ε₂) := by
  classical
  refine (ApproxDesign.isStrongDesign_scheduleLaw_iff X 2 (ε₁ + ε₂)).2 ?_
  refine StrongKDesign.sErrLe_randLaw_two_iff.2 fun Q₁ Q₂ α _ _ x => ?_
  have hterm : ∀ ω, X.prob ω * StrongDesign.advantage (X.sched ω).get Q₁ Q₂ x ≤
      X.prob ω * ε₁ + if ω ∈ B then X.prob ω else 0 := by
    intro ω
    have hp := X.prob_nonneg ω
    by_cases hω : ω ∈ B
    · have h1 := mul_le_mul_of_nonneg_left (RandomLaw.advantage_le_one (X.sched ω).get Q₁ Q₂ x) hp
      have h2 := mul_nonneg hp hε₁
      rw [ite_eq_left hω]
      linarith only [h1, h2]
    · have h1 : StrongDesign.advantage (X.sched ω).get Q₁ Q₂ x ≤ ε₁ :=
        StrongKDesign.sErrLe_lawAvg_two_iff.1
          ((ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe (X.sched ω).get 2 ε₁).1 (hg ω hω)) Q₁ Q₂ α x
      rw [ite_eq_right hω, add_zero]
      exact mul_le_mul_of_nonneg_left h1 hp
  refine (advantage_le_sum X Q₁ Q₂ x).trans ((Finset.sum_le_sum fun ω _ => hterm ω).trans ?_)
  have hsum := RandomLaw.sum_mul_add_ite B X.prob ε₁ X.sum_prob
  exact (le_of_eq hsum).trans (add_le_add le_rfl hB)

end HubCircuitSmall

end StrongDesign

end
