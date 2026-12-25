import Designs.Model.ErrorStatement
import Designs.Model.TwoQueries.CriteriaStatement
import Designs.TwoCopies.WeightFunction.WeightRandomBlocksStatement

/-!
# Independent random matchings on the complete graph: statements

Each layer is the matching `StrongDesign.matchLayer σ` of a uniformly random permutation `σ` (a uniform maximum
matching of the complete graph on `n` sites; one site is idle when `n` is odd), independently of the other layers,
with independent Haar gates on its `n / 2` edges. This file imports only Mathlib (through the Statement files it
imports) and is part of the audit surface.

## Main definitions

* `matchSched σ`: the gate list of the layers `σ 0, σ 1, …`, in firing order.
* `matchingSchedule n T`: the `T` random matching layers as a `RandomSchedule`.
* `matchAvg n T F`: the average of `F (matchSched σ)` over uniform `σ : Fin T → Perm (Fin n)`.
* `matchLaw n q T`: the law of the circuit of `T` random matching layers; `matchInvLaw n q T`: its inverse law.

## Statements

* `MatchLawSelfInverse`: the two laws coincide.
* `MatchingSeed`: after `C_q log (2n/z)` layers the averaged law has strong 2-error and `(1,1)` error at most `z`.
* `MiddleMatching`: after a seed with small `(1,1)` error, `C k log(2k) log(2nk/θ)` further layers bring every sector
  `p + p' ≤ k` within half-norm `θ` of Haar. The constant depends only on `q`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The gate list of the matching layers `σ 0, σ 1, …, σ (T - 1)`, in firing order. -/
def matchSched {n T : ℕ} (σ : Fin T → Equiv.Perm (Fin n)) : List (Edge n) :=
  (List.ofFn fun t => matchLayer (σ t)).flatten

/-- `T` independent uniform maximum matchings of the complete graph. -/
def matchingSchedule (n T : ℕ) : RandomSchedule n where
  Ω := Fin T → Equiv.Perm (Fin n)
  prob _ := (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹
  prob_nonneg _ := by positivity
  sum_prob := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  sched σ := matchSched σ

/-- The average of a function of the gate list over `T` independent uniform matching layers. -/
def matchAvg (n T : ℕ) (F : List (Edge n) → ℝ) : ℝ :=
  ∑ σ : Fin T → Equiv.Perm (Fin n), (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹ * F (matchSched σ)

/-- `T` independent uniform maximum matchings with independent Haar gates. -/
def matchLaw (n q T : ℕ) : Avg n q :=
  fun f => matchAvg n T fun l => lawAvg (q := q) l.get f

/-- The inverse law of `matchLaw`: the law of the adjoint of the circuit. -/
def matchInvLaw (n q T : ℕ) : Avg n q :=
  fun f => matchAvg n T fun l => lawInvAvg (q := q) l.get f

/-- `matchLaw` is its own inverse law. -/
def MatchLawSelfInverse : Prop := ∀ n q T : ℕ, matchInvLaw n q T = matchLaw n q T

/-- **The two-copy seed for random matchings.** After `C_q log (2n/z)` layers the averaged law has strong 2-error at
most `z` and `(1,1)` parallel error at most `z`. -/
def MatchingSeed : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (z : ℝ), 2 ≤ n → 0 < z → z ≤ 1 → ∀ T : ℕ, C * Real.log (2 * n / z) ≤ T →
      SErrLe (matchLaw n q T) 2 z ∧ ParErrLe (matchLaw n q T) 1 1 z

/-- **Middle theorem for random matchings with cost `k log(2k) log(2nk/θ)`.** -/
def MiddleMatching : Prop :=
  ∀ (q : ℕ), 2 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (θ : ℝ), 2 ≤ k → 2 ≤ n → 0 < θ → θ ≤ 1 / 2 →
      ∃ (N : ℕ) (η : ℝ), (N : ℝ) ≤ C * k * Real.log (2 * k) * Real.log (2 * n * k / θ) ∧
        0 < η ∧ Real.log (1 / η) ≤ C * Real.log (2 * n * k / θ) ∧
        ∀ a T : ℕ, ParErrLe (matchLaw n q a) 1 1 η → N ≤ T → AFwdLe (matchLaw n q (a + T)) k θ

end StrongKDesign

end
