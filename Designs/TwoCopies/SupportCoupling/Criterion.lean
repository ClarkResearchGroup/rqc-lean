import Designs.TwoCopies.SupportCoupling.Rows
import Designs.TwoCopies.SupportCoupling.Coupling
import Designs.TwoCopies.Criteria.CriteriaProof

/-!
# Two queries in opposite directions: the support-coupling criterion

For one forward and one backward query, against any random circuit, the advantage is at most twice the largest
probability, over the starting site `u`, that the support chains started from `u` and from all sites are still different
at the end, plus the probability that the circuit leaves a site untouched. The average over schedules is taken before
the largest site. Which of the two time directions matters depends on the last query, so the bound has to hold for the
schedule and for its reversal. Compared with `InfluenceUpper`, a sum over all starting sites is replaced by a maximum.

## Main results

* `RandomSchedule.advantage_opposite_le`: the bound for the orientation seen by the last query.
* `RandomSchedule.advantage_opposite_le_siteLag`: the bound with the maximum over a law and its reversal.
* `RandomSchedule.advantage_opposite_le_siteGap`: the same with the difference of the mean sizes of the supports, which
  bounds the probability because the smaller support is contained in the larger one.
* `advantage_opposite_le_of_touched`: a fixed schedule that touches every site.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

theorem suppKernel_get_ofFn (q : ℕ) {L : ℕ} (S : Fin L → Edge n) :
    suppKernel q S = suppKernel q (List.ofFn S).get := by
  have h : ∀ {L : ℕ} (S : Fin L → Edge n), suppKernel q S = ((List.ofFn S).map (suppGate q)).reverse.prod := by
    intro L S
    rw [List.map_ofFn]
    rfl
  rw [h, h, List.ofFn_get]

open Classical in
/-- `1` if some site is touched by no gate of `S`, and `0` otherwise. -/
def untouchedInd (S : List (Edge n)) : ℝ := if EveryTouched S.get then 0 else 1

theorem untouchedInd_nonneg (S : List (Edge n)) : 0 ≤ untouchedInd S := by
  unfold untouchedInd
  split_ifs <;> norm_num

/-- The bound for one schedule, with weights that do not depend on the schedule. -/
theorem exists_weights_advantage_le [NeZero q] (hq : 2 ≤ q) (hn : 1 ≤ n) {Q₁ Q₂ : Query}
    (hQ : Q₁.forward ≠ Q₂.forward) {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    ∃ p : PString n q → ℝ, (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 ∧ ∀ S : List (Edge n),
      advantage S.get Q₁ Q₂ x ≤ (∑ s, p s * (siteLag q (lastSched Q₂ S) (pickSite hn (supp s)) +
        ∑ A, pihat q n A * siteLag q (lastSched Q₂ S) (pickSite hn A))) + untouchedInd S := by
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  obtain ⟨p, hp0, hp1, hp⟩ := oppositeRows hq hn hQ α x
  refine ⟨p, hp0, hp1, fun S => ?_⟩
  have hnn : ∀ s, 0 ≤ p s * (siteLag q (lastSched Q₂ S) (pickSite hn (supp s)) +
      ∑ A, pihat q n A * siteLag q (lastSched Q₂ S) (pickSite hn A)) := fun s =>
    mul_nonneg (hp0 s) (add_nonneg (siteLag_nonneg hq1 _ _)
      (sum_nonneg fun A _ => mul_nonneg (Graphical.pihat_nonneg hq hn A) (siteLag_nonneg hq1 _ _)))
  by_cases hS : EveryTouched S.get
  · refine (hp _ S.get hS).trans (le_add_of_le_of_nonneg (sum_le_sum fun s _ => ?_) (untouchedInd_nonneg S))
    split_ifs with hs
    · exact hnn s
    · refine mul_le_mul_of_nonneg_left ?_ (hp0 s)
      rw [tv_eq hq _ (everyTouched_schedFor hS Q₂) s hs, suppKernel_get_ofFn, ofFn_schedFor]
      exact tv_suppKernel_le_siteLag hq hn _ (nonempty_iff_ne_empty.2 fun h => hs ((supp_eq_empty_iff s).1 h))
  · have h1 : untouchedInd S = 1 := by
      unfold untouchedInd
      rw [ite_eq_right hS]
    have h2 : advantage S.get Q₁ Q₂ x ≤ 1 := by
      have h := integral_accept_circuit_mem Q₁ Q₂ x S.get
      have hH := integral_accept_haar_mem (q := q) Q₁ Q₂ x
      unfold advantage
      rw [abs_le]
      constructor <;> linarith only [h.1, h.2, hH.1, hH.2]
    rw [h1]
    linarith only [h2, sum_nonneg fun s (_ : s ∈ univ) => hnn s]

namespace RandomSchedule

/-- **Support-coupling criterion**, for the orientation of the schedule that the last query sees. -/
theorem advantage_opposite_le [NeZero q] (hq : 2 ≤ q) (hn : 1 ≤ n) (X : RandomSchedule n) {Q₁ Q₂ : Query}
    (hQ : Q₁.forward ≠ Q₂.forward) {d : ℝ} (hd : ∀ u, (X.orient Q₂).mean (fun S => siteLag q S u) ≤ d)
    {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    X.advantage Q₁ Q₂ x ≤ 2 * d + X.mean untouchedInd := by
  obtain ⟨p, hp0, hp1, hp⟩ := exists_weights_advantage_le hq hn hQ x
  refine (X.advantage_le_mean Q₁ Q₂ x).trans ((X.mean_mono hp).trans ?_)
  rw [mean_add, mean_sum]
  refine add_le_add_left ?_ _
  have hd' : ∀ u, X.mean (fun S => siteLag q (lastSched Q₂ S) u) ≤ d := fun u => by
    rw [X.mean_lastSched Q₂ fun S => siteLag q S u]
    exact hd u
  have h2 : ∑ A, pihat q n A * X.mean (fun S => siteLag q (lastSched Q₂ S) (pickSite hn A)) ≤ d := by
    refine (sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (hd' (pickSite hn A))
      (Graphical.pihat_nonneg hq hn A)).trans_eq ?_
    rw [← sum_mul, Graphical.sum_pihat hq hn, one_mul]
  calc ∑ s, X.mean (fun S => p s * (siteLag q (lastSched Q₂ S) (pickSite hn (supp s)) +
        ∑ A, pihat q n A * siteLag q (lastSched Q₂ S) (pickSite hn A)))
      ≤ ∑ s, p s * (2 * d) := sum_le_sum fun s _ => by
        simp only [mean_const_mul, mean_add, mean_sum]
        exact mul_le_mul_of_nonneg_left (by linarith only [hd' (pickSite hn (supp s)), h2]) (hp0 s)
    _ = 2 * d := by rw [← sum_mul, hp1, one_mul]

/-- **Support-coupling criterion.** `d` bounds, for every site `u`, the probability that the support chains from `u` and
from all sites are different at the end, for the law of the schedule and for the reversed law. Then every experiment
with one forward and one backward query has advantage at most `2 d + P(some site is untouched)`. -/
theorem advantage_opposite_le_siteLag [NeZero q] (hq : 2 ≤ q) (hn : 1 ≤ n) (X : RandomSchedule n) {Q₁ Q₂ : Query}
    (hQ : Q₁.forward ≠ Q₂.forward) {d : ℝ} (hd : ∀ u, X.mean (fun S => siteLag q S u) ≤ d)
    (hd' : ∀ u, X.rev.mean (fun S => siteLag q S u) ≤ d) {α : Type} [Fintype α] [DecidableEq α]
    (x : Experiment n q α) : X.advantage Q₁ Q₂ x ≤ 2 * d + X.mean untouchedInd := by
  refine X.advantage_opposite_le hq hn hQ (fun u => ?_) x
  cases Q₂
  · exact hd' u
  · exact hd u
  · exact hd u
  · exact hd' u

/-- `advantage_opposite_le_siteLag` with the difference of the mean sizes of the two supports. -/
theorem advantage_opposite_le_siteGap [NeZero q] (hq : 2 ≤ q) (hn : 1 ≤ n) (X : RandomSchedule n) {Q₁ Q₂ : Query}
    (hQ : Q₁.forward ≠ Q₂.forward) {d : ℝ} (hd : ∀ u, X.mean (fun S => siteGap q S u) ≤ d)
    (hd' : ∀ u, X.rev.mean (fun S => siteGap q S u) ≤ d) {α : Type} [Fintype α] [DecidableEq α]
    (x : Experiment n q α) : X.advantage Q₁ Q₂ x ≤ 2 * d + X.mean untouchedInd :=
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  X.advantage_opposite_le_siteLag hq hn hQ
    (fun u => (X.mean_mono fun S => siteLag_le_siteGap hq1 S u).trans (hd u))
    (fun u => (X.rev.mean_mono fun S => siteLag_le_siteGap hq1 S u).trans (hd' u)) x

end RandomSchedule

/-- The criterion for a fixed schedule that touches every site: the advantage is at most twice the largest probability
that the support chains from one site and from all sites are different at the end. -/
theorem advantage_opposite_le_of_touched [NeZero q] (hq : 2 ≤ q) (hn : 1 ≤ n) {S : List (Edge n)}
    (hS : EveryTouched S.get) {Q₁ Q₂ : Query} (hQ : Q₁.forward ≠ Q₂.forward) {d : ℝ}
    (hd : ∀ u, siteLag q (lastSched Q₂ S) u ≤ d) {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    advantage S.get Q₁ Q₂ x ≤ 2 * d := by
  have h := (RandomSchedule.fixed S).advantage_opposite_le hq hn hQ (d := d) (fun u => by
    rw [← RandomSchedule.mean_lastSched _ Q₂ fun S => siteLag q S u, RandomSchedule.mean_fixed]
    exact hd u) x
  have h0 : untouchedInd S = 0 := by
    unfold untouchedInd
    rw [ite_eq_left hS]
  unfold RandomSchedule.advantage at h
  rw [RandomSchedule.mean_fixed, RandomSchedule.mean_fixed, h0, add_zero] at h
  exact h

end StrongDesign

end
