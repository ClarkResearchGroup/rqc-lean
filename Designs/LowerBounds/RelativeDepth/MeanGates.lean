import Designs.LowerBounds.RelativeDepth.Proof
import Designs.Model.RandomSchedule

/-!
# Mean number of gates at a site of a layered random schedule

If every schedule that `X` takes with nonzero probability consists of `T` layers of disjoint gates, then the expected
number of gates at every site is at most `T`.

## Main results

* `mean_le_of_prob_ne_zero`: a function that is at most `c` on every schedule of nonzero probability has mean at most
  `c`.
* `mean_siteGates_le_of_isLayered`: the bound on the gates at a site.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- The mean of a function that is at most `c` on every schedule of nonzero probability. -/
theorem mean_le_of_prob_ne_zero (X : RandomSchedule n) {f : List (Edge n) → ℝ} {c : ℝ}
    (h : ∀ ω, X.prob ω ≠ 0 → f (X.sched ω) ≤ c) : X.mean f ≤ c := by
  have h1 : ∀ ω, X.prob ω * f (X.sched ω) ≤ X.prob ω * c := fun ω => by
    by_cases h0 : X.prob ω = 0
    · rw [h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (h ω h0) (X.prob_nonneg ω)
  calc X.mean f = ∑ ω, X.prob ω * f (X.sched ω) := rfl
    _ ≤ ∑ ω, X.prob ω * c := Finset.sum_le_sum fun ω _ => h1 ω
    _ = c := by rw [← Finset.sum_mul, X.sum_prob, one_mul]

/-- A random schedule of `T` layers of disjoint gates has on average at most `T` gates at each site. -/
theorem mean_siteGates_le_of_isLayered (X : RandomSchedule n) {T : ℕ}
    (h : ∀ ω, X.prob ω ≠ 0 → IsLayered (X.sched ω).get T) (v : Fin n) :
    X.mean (fun S => (siteGates v S : ℝ)) ≤ T :=
  mean_le_of_prob_ne_zero X fun ω h0 => Nat.cast_le.2 (siteGates_le_of_isLayered v (h ω h0))

end StrongKDesign

end
