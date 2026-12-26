import Designs.Model.RandomScheduleStatement
import Designs.Model.RandomEdgeStatement
import Designs.Model.MatchingStatement
import Designs.TwoCopies.Criteria.RandomEdgeReduction
import Designs.Model.Segments

/-!
# Fixed schedules, i.i.d. edges and random matchings as random schedules

* `randLaw_fixed`: the law of a fixed schedule `S`.
* `iidSchedule`, `randLaw_iidSchedule`: `T` i.i.d. edges drawn from `w`; the law is `iidLawW n q w T`.
* `randLaw_matchingSchedule`: the law of `T` independent random matchings (`matchingSchedule n T`,
  `Designs/Model/MatchingStatement.lean`) is `matchLaw n q T`.
* `RandomSchedule.exists_prob_ne_zero`, `RandomSchedule.mean_eq_const`, `RandomSchedule.exp_neg_mean_mul_log_le`:
  facts about means.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- Some schedule has nonzero probability. -/
theorem RandomSchedule.exists_prob_ne_zero (X : RandomSchedule n) : ∃ ω, X.prob ω ≠ 0 := by
  by_contra h
  push Not at h
  have h1 := X.sum_prob
  simp only [h, Finset.sum_const_zero] at h1
  exact zero_ne_one h1

/-- The mean of a function that equals `c` on every schedule of nonzero probability. -/
theorem RandomSchedule.mean_eq_const (X : RandomSchedule n) {f : List (Edge n) → ℝ} {c : ℝ}
    (h : ∀ ω, X.prob ω ≠ 0 → f (X.sched ω) = c) : X.mean f = c := by
  have h1 : ∀ ω, X.prob ω * f (X.sched ω) = X.prob ω * c := fun ω => by
    by_cases h0 : X.prob ω = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [h ω h0]
  simp only [StrongDesign.RandomSchedule.mean, h1]
  rw [← Finset.sum_mul, X.sum_prob, one_mul]

/-- **Jensen's inequality** for the exponential: `x^(−𝔼 f) ≤ 𝔼 x^(−f)` for a function `f` with values in `ℕ`. -/
theorem RandomSchedule.exp_neg_mean_mul_log_le (X : RandomSchedule n) (f : List (Edge n) → ℕ) {x : ℝ} (hx : 0 < x) :
    Real.exp (-((X.mean fun S => (f S : ℝ)) * Real.log x)) ≤ X.mean fun S => (x ^ f S)⁻¹ := by
  have hj := convexOn_exp.map_sum_le (t := Finset.univ) (w := X.prob)
    (p := fun ω => -((f (X.sched ω) : ℝ) * Real.log x))
    (fun ω _ => X.prob_nonneg ω) X.sum_prob fun _ _ => Set.mem_univ _
  simp only [smul_eq_mul] at hj
  have h1 : ∑ ω, X.prob ω * -((f (X.sched ω) : ℝ) * Real.log x)
      = -((X.mean fun S => (f S : ℝ)) * Real.log x) := by
    rw [StrongDesign.RandomSchedule.mean, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have h2 : ∀ m : ℕ, Real.exp (-((m : ℝ) * Real.log x)) = (x ^ m)⁻¹ := by
    intro m
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hx]
  rw [h1] at hj
  simp only [h2] at hj
  exact hj

theorem randLaw_fixed {L : ℕ} (S : Fin L → Edge n) :
    randLaw q (RandomSchedule.fixed (List.ofFn S)) = lawAvg (q := q) S := by
  funext f
  have h : randLaw q (RandomSchedule.fixed (List.ofFn S)) f = lawAvg (q := q) (List.ofFn S).get f :=
    RandomSchedule.mean_eq_const _ fun _ _ => rfl
  rw [h, lawAvg_get_ofFn]

/-- `T` independent edges drawn from the probability vector `w`. -/
def iidSchedule (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ) : RandomSchedule n where
  Ω := Fin T → Edge n
  prob S := schedWeight w S
  prob_nonneg _ := Finset.prod_nonneg fun _ _ => h0 _
  sum_prob := sum_schedWeight w T h1
  sched S := List.ofFn S

theorem randLaw_iidSchedule (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ) :
    randLaw q (iidSchedule w h0 h1 T) = iidLawW n q w T := by
  funext f
  show ∑ S : Fin T → Edge n, schedWeight w S * lawAvg (q := q) (List.ofFn S).get f = _
  simp only [lawAvg_get_ofFn]
  rfl

theorem randLaw_matchingSchedule (T : ℕ) : randLaw q (matchingSchedule n T) = matchLaw n q T := rfl

end StrongKDesign

end
