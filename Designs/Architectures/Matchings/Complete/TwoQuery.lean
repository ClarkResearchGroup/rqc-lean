import Architectures.TwoDesignStatement
import StrongDesign.Core.Basic
import StrongKDesign.Matching.StaticAvg
import StrongKDesign.RandomSchedule.TwoQuery

/-!
# Independent random matchings as a random schedule

`T` independent copies of the block `matchingBlock n` (`Architectures/TwoDesignStatement.lean`) have the law
`matchLaw n q T` (`StrongKDesign/Matching/Statement.lean`). So the strong 2-error of `matchLaw` is the largest two-query
advantage of these blocks.

## Main results

* `mean_concat_matchingBlock`, `randLaw_concat_matchingBlock`: the two descriptions of `T` random matchings agree.
* `sErrLe_matchLaw_two_iff`: `SErrLe (matchLaw n q T) 2 ε` iff every two-query experiment has advantage at most `ε`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The mean over `T` independent matching blocks is the average over `T` matching layers. -/
theorem mean_concat_matchingBlock (T : ℕ) (f : List (Edge n) → ℝ) :
    (RandomSchedule.concat (List.replicate T (matchingBlock n))).mean f = matchAvg n T f := by
  induction T generalizing f with
  | zero => rw [List.replicate_zero, RandomSchedule.mean_concat_nil, matchAvg_zero]
  | succ T ih =>
    have e : matchAvg n (T + 1) f = matchAvg n (1 + T) f := by rw [Nat.add_comm T 1]
    rw [List.replicate_succ, RandomSchedule.mean_concat_cons, e, matchAvg_append, matchAvg_one]
    unfold permAvg
    rw [Finset.mul_sum]
    change ∑ σ : Equiv.Perm (Fin n), 1 / (n.factorial : ℝ) *
      (RandomSchedule.concat (List.replicate T (matchingBlock n))).mean (fun l => f (matchLayer σ ++ l)) = _
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [ih, one_div]

/-- `T` independent matching blocks with independent Haar gates have the law `matchLaw n q T`. -/
theorem randLaw_concat_matchingBlock (T : ℕ) :
    randLaw q (RandomSchedule.concat (List.replicate T (matchingBlock n))) = matchLaw n q T :=
  funext fun f => mean_concat_matchingBlock (n := n) T fun l => lawAvg (q := q) l.get f

/-- **Independent random matchings**: the strong error at `k = 2` is the largest two-query advantage. -/
theorem sErrLe_matchLaw_two_iff {T : ℕ} {ε : ℝ} :
    SErrLe (matchLaw n q T) 2 ε ↔
      ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
        (RandomSchedule.concat (List.replicate T (matchingBlock n))).advantage Q₁ Q₂ x ≤ ε := by
  rw [← randLaw_concat_matchingBlock]
  exact sErrLe_randLaw_two_iff

end StrongKDesign

end
