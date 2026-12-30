import Designs.Model.GraphWeightStatement
import Designs.Model.TwoQueries.CriteriaStatement
import Designs.Model.TwoQueries.RandomEdgeStatement

/-!
# Circuits with independent steps

A circuit with `T` independent steps: step `i` has one Haar gate on the pair `e` of sites with probability `w i e`, and
no gate with the remaining probability. Different steps may have different distributions. A fixed circuit is the case of
distributions that are concentrated on one pair, and random gates are the case of equal distributions of total weight
`1`.

This file contains definitions only, imports only Mathlib (through the Statement files it imports) and is part of the
audit surface.

## Main definitions

* `gateStep w`: one step, as a random list with at most one gate.
* `stepSchedule w`: the independent steps `w 0, w 1, …, w (T - 1)`, one after the other.
* `IsCrossingRun k c h w J`: the condition on a run `J` of steps in `RelIndependentSteps`
  (`Results/Weak/Relative/HigherMoments.lean`): enough gates of the run lead out of every set of sites.
-/

noncomputable section

namespace StrongDesign

variable {n : ℕ}

/-- One step: a gate on the pair `e` of sites with probability `w e`, and no gate with probability `1 - ∑ e, w e`. -/
def gateStep (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e ≤ 1) : RandomSchedule n where
  Ω := Option (Edge n)
  prob o := o.elim (1 - ∑ e, w e) w
  prob_nonneg o := by
    cases o
    exacts [sub_nonneg.2 h1, h0 _]
  sum_prob := by
    rw [Fintype.sum_option]
    exact sub_add_cancel _ _
  sched o := o.toList

/-- The circuit with the independent steps `w 0, w 1, …, w (T - 1)`, the step `w 0` first: step `i` has a gate on the
pair `e` of sites with probability `w i e`, and no gate with probability `1 - ∑ e, w i e`. -/
def stepSchedule {T : ℕ} (w : Fin T → Edge n → ℝ) (h0 : ∀ i e, 0 ≤ w i e) (h1 : ∀ i, ∑ e, w i e ≤ 1) :
    RandomSchedule n :=
  RandomSchedule.concat (List.ofFn fun i => gateStep (w i) (h0 i) (h1 i))

end StrongDesign

namespace StrongKDesign

open StrongDesign

/-- The steps in `J`, with the gate probabilities `w i e`, cross every nonempty proper set `A` of sites often enough:
one can select parts `y i e ≤ w i e` of the probabilities such that the selected gates have total weight at most `1` at
every site, and the selected gates with exactly one end in `A` have total weight at least `c` and at least
`h · min(|A|, |Aᶜ|, log (2k))`. The selection may depend on `A`. -/
def IsCrossingRun {n : ℕ} {ι : Type*} (k : ℕ) (c h : ℝ) (w : ι → Edge n → ℝ) (J : Finset ι) : Prop :=
  ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → ∃ y : ι → Edge n → ℝ,
    (∀ i e, 0 ≤ y i e ∧ y i e ≤ w i e) ∧
    (∀ x : Fin n, ∑ i ∈ J, ∑ e with e.1.1 = x ∨ e.1.2 = x, y i e ≤ 1) ∧
    max c (h * cutCap k A) ≤ ∑ i ∈ J, ∑ e with IsConflict A e, y i e

end StrongKDesign

end
