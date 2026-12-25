import Designs.Model.AllToAllStatement
import Designs.Model.WeakStatement

/-!
# Random-edge circuits: definitions

This file imports only Mathlib (through `AllToAllStatement.lean`,
`Designs/Model/WeakStatement.lean` and the Statement files they import) and is part of the audit surface. It has
definitions only. The additive weak-design statements with explicit constants (`WeakRandomEdgeCutGap`,
`WeakRandomEdgeTreeGap`) are in `Misc/Designs/StrongKDesign/WeakRandomEdgeStatement.lean`.

## Main definitions

* `iidLawW n q w T`: the law of the circuit of `T` gates on i.i.d. random ordered pairs of distinct sites drawn from
  the probability vector `w : Edge n → ℝ`, with i.i.d. Haar gates on `U(q²)`: the mixture
  `∑_S w(S) ν_S` over all schedules `S : Fin T → Edge n` (`schedWeight w S = ∏_t w (S t)`). For `w = unifW n` it is
  `iidLaw n q T` (`AllToAllStatement.lean`).
* `IsCutBoundE w c`: `w` is a probability vector on ordered pairs and every nonempty proper subset `A` of the sites
  has cut weight at least `c`, where the cut weight is the total weight of the ordered pairs with exactly one
  endpoint in `A` (both orientations counted). This is the normalization of the k = 2 `IsCutBound`
  (`Misc/Designs/BlockEquilibration/RandomEdgeStatement.lean`), stated on `Edge n` instead of `Gate n`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The law of the circuit of `T` gates on i.i.d. ordered pairs drawn from `w`, with i.i.d. Haar gates on `U(q²)`:
the mixture of the fixed-schedule laws `lawAvg S` with weights `schedWeight w S`. -/
def iidLawW (n q : ℕ) (w : Edge n → ℝ) (T : ℕ) : Avg n q :=
  fun f => ∑ S : Fin T → Edge n, schedWeight w S * lawAvg (q := q) S f

/-- `w` is a probability vector on ordered pairs of distinct sites whose cut weight is at least `c` on every
nonempty proper subset `A` of the sites (the cut weight of `A` is the total weight of the pairs with exactly one
endpoint in `A`). -/
def IsCutBoundE {n : ℕ} (w : Edge n → ℝ) (c : ℝ) : Prop :=
  (∀ e, 0 ≤ w e) ∧ ∑ e, w e = 1 ∧ 0 ≤ c ∧
    ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ →
      c ≤ ∑ e : Edge n, if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then 0 else w e

end StrongKDesign
