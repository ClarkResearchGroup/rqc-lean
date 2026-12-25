import Designs.TwoCopies.ConnectedBlocks.SetPartitions
import Designs.TwoCopies.VoterReduction.Coins
import Designs.Model.TwoQueries.CriteriaStatement

/-!
# Tools for the influence and connectivity criteria

Expectations over random schedules, and the two auxiliary quantities through which the theorems of
`Designs/Model/TwoQueries/CriteriaStatement.lean` are proved.

## Main definitions

* `RandomSchedule.rev`: the reversed random schedule.
* `RandomSchedule.voterInfluence q X x y = P[x ∈ D_end | D_0 = {y}]` for the biased voter model.
* `sameVal θ S t`: expected number of classes minus one when the partition `t` is run through the gates of `S`. A gate
  merges the classes of its two sites with probability `1 - θ`; with probability `θ` one of the two sites, chosen
  uniformly, moves to the class of the other.

## Main results

* `mean_append`, `mean_concat_cons`: expectation over independent blocks.
-/

noncomputable section

namespace StrongDesign

variable {n : ℕ}

namespace RandomSchedule

theorem mean_mono (X : RandomSchedule n) {f g : List (Edge n) → ℝ} (h : ∀ S, f S ≤ g S) : X.mean f ≤ X.mean g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h _) (X.prob_nonneg ω)

theorem mean_const (X : RandomSchedule n) (c : ℝ) : X.mean (fun _ => c) = c := by
  simp [mean, ← Finset.sum_mul, X.sum_prob]

theorem mean_add (X : RandomSchedule n) (f g : List (Edge n) → ℝ) :
    X.mean (fun S => f S + g S) = X.mean f + X.mean g := by
  simp [mean, mul_add, Finset.sum_add_distrib]

theorem mean_sub (X : RandomSchedule n) (f g : List (Edge n) → ℝ) :
    X.mean (fun S => f S - g S) = X.mean f - X.mean g := by
  simp [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_const_mul (X : RandomSchedule n) (c : ℝ) (f : List (Edge n) → ℝ) :
    X.mean (fun S => c * f S) = c * X.mean f := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

theorem mean_sum {ι : Type*} (X : RandomSchedule n) (s : Finset ι) (f : ι → List (Edge n) → ℝ) :
    X.mean (fun S => ∑ i ∈ s, f i S) = ∑ i ∈ s, X.mean (f i) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

theorem mean_nonneg (X : RandomSchedule n) {f : List (Edge n) → ℝ} (h : ∀ S, 0 ≤ f S) : 0 ≤ X.mean f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (X.prob_nonneg ω) (h _)

theorem mean_fixed (S : List (Edge n)) (f : List (Edge n) → ℝ) : (fixed S).mean f = f S := by
  change ∑ _ω : Unit, (1 : ℝ) * f S = f S
  simp

theorem mean_append (X Y : RandomSchedule n) (f : List (Edge n) → ℝ) :
    (X.append Y).mean f = X.mean fun S => Y.mean fun T => f (S ++ T) := by
  change ∑ ω : X.Ω × Y.Ω, X.prob ω.1 * Y.prob ω.2 * f (X.sched ω.1 ++ Y.sched ω.2) = _
  rw [Fintype.sum_prod_type]
  simp only [mean, Finset.mul_sum, mul_assoc]

theorem mean_concat_nil (f : List (Edge n) → ℝ) : (concat ([] : List (RandomSchedule n))).mean f = f [] :=
  mean_fixed _ _

theorem mean_concat_cons (B : RandomSchedule n) (Bs : List (RandomSchedule n)) (f : List (Edge n) → ℝ) :
    (concat (B :: Bs)).mean f = B.mean fun S => (concat Bs).mean fun T => f (S ++ T) :=
  mean_append _ _ _

/-- The reversed random schedule. -/
def rev (X : RandomSchedule n) : RandomSchedule n where
  Ω := X.Ω
  prob := X.prob
  prob_nonneg := X.prob_nonneg
  sum_prob := X.sum_prob
  sched ω := (X.sched ω).reverse

theorem mean_rev (X : RandomSchedule n) (f : List (Edge n) → ℝ) : X.rev.mean f = X.mean fun S => f S.reverse := rfl

/-- `P[x ∈ D_end | D_0 = {y}]` for the biased voter model run along the random schedule. -/
def voterInfluence (q : ℕ) (X : RandomSchedule n) (x y : Fin n) : ℝ :=
  X.mean fun S => Coins.ex q S {y} fun D => if x ∈ D then 1 else 0

end RandomSchedule

open BlockEquilibration in
/-- Expected number of classes minus one after running the partition `t` through the gates of `S`. -/
def sameVal (th : ℝ) : List (Edge n) → Setoid (Fin n) → ℝ
  | [], t => (numClasses t : ℝ) - 1
  | e :: S, t => (1 - th) * sameVal th S (t ⊔ pairS e.1.1 e.1.2) +
      th * ((sameVal th S (moveS t e.1.1 e.1.2) + sameVal th S (moveS t e.1.2 e.1.1)) / 2)

end StrongDesign
