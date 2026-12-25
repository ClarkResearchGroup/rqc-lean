import Designs.Model.ErrorStatement
import Designs.Model.GraphWeightStatement
import Designs.Model.RandomEdgeStatement
import Designs.Model.RandomScheduleStatement
import Designs.Model.RelativeErrorStatement
import Designs.Model.TwoQueries.CriteriaStatement
import Designs.Model.TwoQueries.Statement

/-!
# Lower bounds for relative error

The hypothesis `SecRelUpper μ p p' C` says that the channel `X ↦ E R(U) X R(U)†` with `R(U) = U^{⊗p} ⊗ Ū^{⊗p'}`,
averaged over the circuit, is at most `C` times the same channel averaged over Haar measure, in the completely
positive order. This is the upper one of the two inequalities that define relative error `ε`, with `C = 1 + ε`.

* `MixedRandomBound`, `MixedFixedBound`: one copy of `U` and one of `Ū`. Every site needs at least
  `mixedGateBound n q C` gates, which is of order `n` for fixed `q` and `C` (on average, if the schedule is random).
  The hypothesis holds for strong `k`-designs with relative error, `k ≥ 2` (`ApproxDesign.IsStrongRelativeDesign`). It
  does not follow from relative error for queries to `U` only, and the bounds are false for such weak designs, which
  exist in depth of order `log n`.
* `RelRandomEdgeOrderLower`: `k` copies of `U`, uniformly random edges of a graph. The number of gates grows linearly
  in `k`. The hypothesis holds for weak and for strong `k`-designs with relative error.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- The number of gates of the list `S` that act on the site `v`. -/
def siteGates (v : Fin n) (S : List (Edge n)) : ℕ := S.countP fun e => decide (e.1.1 = v ∨ e.1.2 = v)

/-- The lower bound on the number of gates at each site in the two theorems below: `((n−1) log q² − log C)/log(q²+1)`.
-/
def mixedGateBound (n q : ℕ) (C : ℝ) : ℝ :=
  (((n : ℝ) - 1) * Real.log ((q : ℝ) ^ 2) - Real.log C) / Real.log ((q : ℝ) ^ 2 + 1)

/-- **Random schedules.** If, for a circuit with random schedule `X`, the channel of one copy of `U` and one of `Ū` is
at most `C` times that of Haar, then the expected number of gates at every site is at least
`((n−1) log q² − log C)/log(q²+1)`, and the expected total number of gates is at least `n/2` times this. A strong
`k`-design with relative error `ε`, `k ≥ 2`, satisfies the hypothesis with `C = 1 + ε`. -/
def MixedRandomBound : Prop :=
  ∀ (n q : ℕ), 2 ≤ q → 2 ≤ n → ∀ (X : RandomSchedule n) (C : ℝ), SecRelUpper (randLaw q X) 1 1 C →
    (∀ v : Fin n, mixedGateBound n q C ≤ X.mean fun S => (siteGates v S : ℝ)) ∧
      (n : ℝ) / 2 * mixedGateBound n q C ≤ X.mean fun S => (S.length : ℝ)

/-- **Fixed schedules.** The same for a schedule `S` of `L` gates fixed in advance: every site carries at least
`((n−1) log q² − log C)/log(q²+1)` gates, and `L` is at least `n/2` times this number. -/
def MixedFixedBound : Prop :=
  ∀ (n q L : ℕ), 2 ≤ q → 2 ≤ n → ∀ (S : Fin L → Edge n) (C : ℝ), SecRelUpper (lawAvg (q := q) S) 1 1 C →
    (∀ v : Fin n, mixedGateBound n q C ≤ siteGates v (List.ofFn S)) ∧ (n : ℝ) / 2 * mixedGateBound n q C ≤ L

/-- The number of edges of `G` from `A` to its complement. -/
def cutEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) : ℕ :=
  ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card

/-- **Random edges of a graph: the number of gates grows linearly in `k`.** Let `G` have `E = reE G ≥ 1` edges,
`m = cutEdges G A` of them between the nonempty proper set `A` of sites and its complement, and let `1 ≤ k ≤ q^n`. If,
for `T` uniformly random edges of `G`, the channel of `k` copies of `U` is at most `C` times that of Haar, then
`(E − m) ((k−1) log(16/15) − log C) ≤ m T`. A weak `k`-design with relative error `ε` satisfies the hypothesis with
`C = 1 + ε`. The bound says something only if `C < (16/15)^(k−1)` and some edge does not cross the cut. -/
def RelRandomEdgeOrderLower : Prop :=
  ∀ (n q k T : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) (C : ℝ), 2 ≤ q → 1 ≤ k →
    k ≤ q ^ n → A.Nonempty → A ≠ Finset.univ → 1 ≤ reE G → SecRelUpper (iidLawW n q (reW G) T) k 0 C →
      ((reE G : ℝ) - cutEdges G A) * (((k : ℝ) - 1) * Real.log (16 / 15) - Real.log C) ≤ cutEdges G A * T

end StrongKDesign

end
