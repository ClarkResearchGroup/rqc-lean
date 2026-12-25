import StrongKDesign.RandomSchedule.LawStatement
import StrongKDesign.RandomEdge.WeakStatement
import StrongKDesign.Matching.Law
import StrongDesign.RandomEdge.Annealed

/-!
# Fixed schedules, i.i.d. edges and random matchings as random schedules

* `randLaw_fixed`: the law of a fixed schedule `S`.
* `iidSchedule`, `randLaw_iidSchedule`: `T` i.i.d. edges drawn from `w`; the law is `iidLawW n q w T`.
* `matchingSchedule`, `randLaw_matchingSchedule`: `T` independent random matchings; the law is `matchLaw n q T`.
* `RandomSchedule.exists_prob_ne_zero`, `RandomSchedule.mean_eq_const`: two facts about means.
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

/-- `T` independent uniform maximum matchings of the complete graph. -/
def matchingSchedule (n T : ℕ) : RandomSchedule n where
  Ω := Fin T → Equiv.Perm (Fin n)
  prob _ := (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹
  prob_nonneg _ := by positivity
  sum_prob := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  sched σ := matchSched σ

theorem randLaw_matchingSchedule (T : ℕ) : randLaw q (matchingSchedule n T) = matchLaw n q T := rfl

end StrongKDesign

end
