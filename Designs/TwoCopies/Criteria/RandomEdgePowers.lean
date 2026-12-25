import Designs.TwoCopies.WeightFunction.CutConstants
import Designs.TwoCopies.Criteria.RandomEdgeLyapunov
import Designs.Model.TwoQueries.SameTypeTimeStatement

/-!
# Monotonicity and powers of the annealed voter model

The gate `Coins.step V e β` is monotone in `V` for a fixed edge and coin. The restart argument that turns a fill time into
a 2-design bound (`strongDesignRandomEdgeFill`) is in `Misc/Designs/StrongDesign/RandomEdge/Restart.lean`.

## Main results (namespace `StrongDesign`)

* `Coins.step_mono`: `V ⊆ V' → Coins.step V e β ⊆ Coins.step V' e β`.
* `annVoter_apply_sum_step`, `annVoter_pow_add_apply_sum`, `annVoter_pow_row_sum`: one step, `a + b` steps, and row sums
  of powers of `annVoter q w`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n q : ℕ} {w : Edge n → ℝ}

/-! ## Monotone coupling -/

/-- One gate with a fixed coin is monotone in the set. -/
theorem Coins.step_mono {V V' : Finset (Fin n)} (h : V ⊆ V') (e : Edge n) (β : Bool) :
    Coins.step V e β ⊆ Coins.step V' e β := by
  have hab : e.1.1 ≠ e.1.2 := e.2
  have hba : e.1.2 ≠ e.1.1 := e.2.symm
  have ha : e.1.1 ∈ V → e.1.1 ∈ V' := fun hy => h hy
  have hb : e.1.2 ∈ V → e.1.2 ∈ V' := fun hy => h hy
  intro x hx
  have hxV : x ∈ V → x ∈ V' := fun hy => h hy
  by_cases hc : IsConflict V e <;> by_cases hc' : IsConflict V' e <;> cases β <;>
    simp only [Coins.step_true, Coins.step_false, Coins.step_of_not_conflict, hc, hc', not_false_eq_true]
      at hx ⊢ <;>
    unfold IsConflict at hc hc' <;>
    (try simp only [Finset.mem_insert, Finset.mem_erase, ne_eq] at hx ⊢) <;>
    rcases eq_or_ne x e.1.1 with rfl | hxa <;>
    (try rcases eq_or_ne x e.1.2 with rfl | hxb) <;>
    simp_all <;> tauto

/-- One step of the annealed voter applied to a function, through the coin form of the gate. -/
theorem annVoter_apply_sum_step (q : ℕ) (w : Edge n → ℝ) (V : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    ∑ D, annVoter q w V D * F D =
      ∑ e, w e * (coefP q * F (Coins.step V e true) + (1 - coefP q) * F (Coins.step V e false)) := by
  calc ∑ D, annVoter q w V D * F D
      = ∑ D, ∑ e, w e * (voterGate q e V D * F D) := by
        refine Finset.sum_congr rfl fun D _ => ?_
        rw [annVoter_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ => by ring
    _ = ∑ e, w e * ∑ D, voterGate q e V D * F D := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => by rw [Finset.mul_sum]
    _ = _ := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Coins.voterGate_sum]

/-- Chapman–Kolmogorov for the annealed voter. -/
theorem annVoter_pow_add_apply_sum (q : ℕ) (w : Edge n → ℝ) (a b : ℕ) (V : Finset (Fin n))
    (F : Finset (Fin n) → ℝ) :
    ∑ D, (annVoter q w ^ (a + b)) V D * F D =
      ∑ D', (annVoter q w ^ a) V D' * ∑ D, (annVoter q w ^ b) D' D * F D := by
  simp_rw [pow_add, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-! ## Row sums of powers -/

theorem annVoter_pow_row_sum (hw1 : ∑ e, w e = 1) (T : ℕ) (V : Finset (Fin n)) :
    ∑ D, (annVoter q w ^ T) V D = 1 := by
  induction T generalizing V with
  | zero => simp [Matrix.one_apply]
  | succ T ih =>
    rw [pow_succ']
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih, mul_one]
    exact annVoter_row_sum hw1 V

end StrongDesign

end
