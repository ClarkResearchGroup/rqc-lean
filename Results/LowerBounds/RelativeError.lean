import Designs.Model.ErrorStatement
import Designs.Model.GraphWeightStatement
import Designs.Model.RandomEdgeStatement
import Designs.Model.RandomScheduleStatement
import Designs.Model.RelativeErrorStatement
import Designs.Model.TwoQueries.CriteriaStatement
import Designs.Model.TwoQueries.Statement

/-!
# Lower bounds for relative error

The hypothesis `SecRelUpper μ p p' C` says that the moment operator of `p` copies of `U` and `p'` copies of `Ū` is at
most `C` times that of Haar. It is one half of relative error `C − 1`, so the bounds hold for relative-error designs.

* `MixedRandomBound`, `MixedFixedBound`: one copy of `U` and one of `Ū`. Every site needs of order `n` gates
  (`mixedGateBound`), on average for a random schedule.
* `RelRandomEdgeOrderLower`: `k` copies of `U`, random edges of a graph. The number of gates grows linearly in `k`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- The number of gates of the list `S` that act on the site `v`. -/
def siteGates (v : Fin n) (S : List (Edge n)) : ℕ := S.countP fun e => decide (e.1.1 = v ∨ e.1.2 = v)

/-- The number of gates per site that the bounds require: `((n−1) log q² − log C)/log(q²+1)`. -/
def mixedGateBound (n q : ℕ) (C : ℝ) : ℝ :=
  (((n : ℝ) - 1) * Real.log ((q : ℝ) ^ 2) - Real.log C) / Real.log ((q : ℝ) ^ 2 + 1)

/-- **Random circuits.** The expected number of gates at every site is at least
`((n−1) log q² − log C)/log(q²+1)`, and the expected number of gates is at least `n/2` times this. -/
def MixedRandomBound : Prop :=
  ∀ (n q : ℕ), 2 ≤ q → 2 ≤ n → ∀ (X : RandomSchedule n) (C : ℝ), SecRelUpper (randLaw q X) 1 1 C →
    (∀ v : Fin n, mixedGateBound n q C ≤ X.mean fun S => (siteGates v S : ℝ)) ∧
      (n : ℝ) / 2 * mixedGateBound n q C ≤ X.mean fun S => (S.length : ℝ)

/-- **Fixed circuits.** Every site carries at least `((n−1) log q² − log C)/log(q²+1)` gates, and the circuit has at
least `n/2` times this number of gates. -/
def MixedFixedBound : Prop :=
  ∀ (n q L : ℕ), 2 ≤ q → 2 ≤ n → ∀ (S : Fin L → Edge n) (C : ℝ), SecRelUpper (lawAvg (q := q) S) 1 1 C →
    (∀ v : Fin n, mixedGateBound n q C ≤ siteGates v (List.ofFn S)) ∧ (n : ℝ) / 2 * mixedGateBound n q C ≤ L

/-- The number of edges of `G` from `A` to its complement. -/
def cutEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) : ℕ :=
  ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card

/-- **Uniformly random edges of a graph.** `G` has `E = reE G ≥ 1` edges, `m = cutEdges G A` of them across the
nonempty proper set `A`, and `1 ≤ k ≤ q^n`. Then `(E − m) ((k−1) log(16/15) − log C) ≤ m T`. -/
def RelRandomEdgeOrderLower : Prop :=
  ∀ (n q k T : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) (C : ℝ), 2 ≤ q → 1 ≤ k →
    k ≤ q ^ n → A.Nonempty → A ≠ Finset.univ → 1 ≤ reE G → SecRelUpper (iidLawW n q (reW G) T) k 0 C →
      ((reE G : ℝ) - cutEdges G A) * (((k : ℝ) - 1) * Real.log (16 / 15) - Real.log C) ≤ cutEdges G A * T

end StrongKDesign

end
