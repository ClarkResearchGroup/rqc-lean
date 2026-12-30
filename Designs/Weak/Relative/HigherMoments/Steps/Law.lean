import Designs.Operational.Relative
import Designs.Weak.Relative.HigherMoments.Steps.Channel
import Results.Definitions.DesignVariants
import Results.Definitions.ScheduleLaw

/-!
# From norm bounds for two halves of the circuit to a weak design with relative error

## Main results

* **`isRelativeDesign_stepSchedule_of`**: if the first `a` steps, and the last `b` steps in reversed order, bring the
  squared norm of every positive semidefinite matrix within the factor `1 + ε` of its value after the global twirl,
  then the circuit with the `a + b` independent steps is a weak `k`-design with relative error `ε`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign scheduleLaw)

variable {n q : ℕ}

/-- **Two halves of a circuit with independent steps.** `W` is any sequence that begins with the distributions `w` of
the `T = a + b` steps. If the first `a` steps, and the last `b` steps in reversed order, bring the squared norm of
every positive semidefinite matrix on `t ≤ k` copies within the factor `1 + ε` of its value after the global twirl,
then the circuit is a weak `k`-design with relative error `ε`. -/
theorem isRelativeDesign_stepSchedule_of (hq : 1 ≤ q) {T a b k : ℕ} (hT : T = a + b) {w : Fin T → Edge n → ℝ}
    (h0 : ∀ i e, 0 ≤ w i e) (h1 : ∀ i, ∑ e, w i e ≤ 1) {W : ℕ → Edge n → ℝ} (hW : ∀ i : Fin T, W i = w i) {ε : ℝ}
    (hε : 0 ≤ ε)
    (h : ∀ t ≤ k, ∀ (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
      Y.PosSemidef → hsN (stepChan t α W a Y) ≤ (1 + ε) * hsN (haarCE t 0 α Y))
    (h' : ∀ t ≤ k, ∀ (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
      Y.PosSemidef → hsN (stepChan t α (fun i => W (T - 1 - i)) b Y) ≤ (1 + ε) * hsN (haarCE t 0 α Y)) :
    IsRelativeDesign (scheduleLaw q (stepSchedule w h0 h1)) k ε := by
  sorry

end StrongKDesign

end
