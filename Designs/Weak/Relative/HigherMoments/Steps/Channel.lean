import Designs.Model.StepScheduleStatement
import Designs.Weak.Relative.HigherMoments.Merging.CappedRecursion
import Designs.Weak.Relative.HigherMoments.RandomEdges.UntouchedSites

/-!
# The averaged channel of a circuit with independent steps

In step `i` there is a gate on the pair `e` of sites with probability `w i e`, and no gate with the remaining
probability.

## Main definitions

* `siteLoad w x`: the probability that a step with the distribution `w` has a gate at the site `x`.
* `stepAvg t α w`: the average over one step of the twirls of its gate, on `t` copies with the reference `α`.
* `stepChan t α w s`: the composition of the steps `w 0, …, w (s - 1)`, the step `w 0` first.

## Main results

* `dropChan_stepChan`: these channels are positive, are absorbed by the global twirl, and commute with the removal of
  copies.
* `hsN_partCE_stepAvg_le`: the squared norm after one step is at most the average of the squared norms.
* `hsN_stepChan_le_singles`: the cost of leaving out the twirls of the single sites at the end of the circuit.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The probability that a step with the distribution `w` has a gate at the site `x`. -/
def siteLoad (w : Edge n → ℝ) (x : Fin n) : ℝ := ∑ e with e.1.1 = x ∨ e.1.2 = x, w e

section Defs

variable (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The average over one step: the twirl of the gate `e` with probability `w e`, and the identity otherwise. -/
def stepAvg (w : Edge n → ℝ) : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ →ₗ[ℂ]
    Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ :=
  ((1 - ∑ e, w e : ℝ) : ℂ) • LinearMap.id + ∑ e, ((w e : ℝ) : ℂ) • gateCE t 0 α e

/-- The averaged channel of the first `s` steps `w 0, …, w (s - 1)`, the step `w 0` first. -/
def stepChan (w : ℕ → Edge n → ℝ) : ℕ → Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ →ₗ[ℂ]
    Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ
  | 0 => LinearMap.id
  | s + 1 => stepAvg t α (w s) ∘ₗ stepChan w s

theorem stepAvg_apply (w : Edge n → ℝ) (V : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    stepAvg t α w V = ((1 - ∑ e, w e : ℝ) : ℂ) • V + ∑ e, ((w e : ℝ) : ℂ) • gateCE t 0 α e V := by
  simp [stepAvg, LinearMap.sum_apply]

theorem stepChan_zero (w : ℕ → Edge n → ℝ) (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    stepChan t α w 0 Y = Y := rfl

theorem stepChan_succ (w : ℕ → Edge n → ℝ) (s : ℕ) (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    stepChan t α w (s + 1) Y = stepAvg t α (w s) (stepChan t α w s Y) := rfl

end Defs

/-- **The channels of the steps** are positive, are absorbed by the global twirl, and commute with the removal of
copies. -/
theorem dropChan_stepChan {w : ℕ → Edge n → ℝ} (h0 : ∀ i e, 0 ≤ w i e) (h1 : ∀ i, ∑ e, w i e ≤ 1) (s : ℕ) :
    DropChan (n := n) (q := q) fun t α _ _ => stepChan t α w s := by
  sorry

/-- **One step**: the squared norm after the twirls of the blocks of `P` is at most the average over the gate of the
step. -/
theorem hsN_partCE_stepAvg_le (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e ≤ 1) (P : List (Finset (Fin n))) (V : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    hsN (partCE t α P (stepAvg t α w V)) ≤ (1 - ∑ e, w e) * hsN (partCE t α P V) +
      ∑ e, w e * hsN (partCE t α P (gateCE t 0 α e V)) := by
  sorry

/-- **Leaving out the twirls of the single sites.** The last `s` of `b + s` steps replace these twirls, at the cost of
the factor `∏ x, (1 + q^(2k) ∏ i, (1 - d i x / 2))` in the squared norm, where `d i x` is the probability that the
step `b + i` has a gate at the site `x`. -/
theorem hsN_stepChan_le_singles {k t : ℕ} (α : Type) [Fintype α] [DecidableEq α] (hq : 2 ≤ q) (ht : t ≤ k)
    {w : ℕ → Edge n → ℝ} (h0 : ∀ i e, 0 ≤ w i e) (h1 : ∀ i, ∑ e, w i e ≤ 1)
    {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hY : Y.PosSemidef) (b s : ℕ) :
    hsN (stepChan t α w (b + s) Y) ≤
      (∏ x, (1 + (q : ℝ) ^ (2 * k) * ∏ i ∈ Finset.range s, (1 - siteLoad (w (b + i)) x / 2))) *
        hsN (partCE t α (singlesP n) (stepChan t α w b Y)) := by
  sorry

end StrongKDesign

end
