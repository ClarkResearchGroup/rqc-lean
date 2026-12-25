import StrongKDesign.Hyp
import Mathlib.Basic.Real.Basic

/-!
# Strong `k`-designs on arbitrary architectures: the `k = 2` input

This file imports only Mathlib (through `StrongKDesign/Hyp.lean`, `StrongKDesign/Defs.lean` and the Statement files of
`StrongDesign`) and is part of the audit surface.

An architecture enters the strong `k`-design theorem for fixed circuits, `WindowsKDesign`
(`StrongKDesign/ArbGapPinchStatement.lean`), only through its window type and its `k = 2` input. TEX Theorem 9
(`Notes/02_12_strong_designs_brickwork_arbitrary.tex`) in its interval form is in
`Misc/Designs/StrongKDesign/ArbStatement.lean`.

## Main definitions

* `K2Windows n q P R₂`: the `k = 2` input of an architecture, as a guarantee per block: every schedule containing
  `R ≥ R₂ ε'` disjoint consecutive windows satisfying `P` has strong 2-error `≤ ε'`, in the half norm. This also bounds
  the `(1,1)` error `MErrLe` (`mErrLe_of_sErrLe_two`, `StrongKDesign/RandomSchedule/TwoQuery.lean`).
  An example is `ProfileK2` (`Architectures/Sweeps/ProfileStatement.lean`), for any connected graph.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The `k = 2` input of an architecture: every schedule with at least `R₂ ε'` disjoint consecutive windows
satisfying `P` (extra gates allowed before, between and after them) has strong 2-error `≤ ε'`, for every
`0 < ε' ≤ 1`. -/
def K2Windows (n q : ℕ) (P : List (Edge n) → Prop) (R₂ : ℝ → ℝ) : Prop :=
  ∀ ε' : ℝ, 0 < ε' → ε' ≤ 1 → ∀ (R M : ℕ) (S : Fin M → Edge n), HasWindows S R P → R₂ ε' ≤ R →
    SErrLe (lawAvg (q := q) S) 2 ε'

end StrongKDesign
