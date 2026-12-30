import Designs.Model.ErrorStatement
import Designs.Model.GraphWeightStatement
import Designs.Model.MatchingStatement
import Designs.Model.RandomEdgeStatement
import Designs.Model.RandomScheduleStatement
import Designs.Model.RelativeErrorStatement
import Designs.Model.TwoQueries.CriteriaStatement
import Designs.Model.TwoQueries.RandomEdgeStatement
import Designs.Model.TwoQueries.Statement
import Results.Definitions.DesignVariants
import Results.Definitions.Laws
import Results.Definitions.ScheduleLaw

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
* `RelRandomEdgeBoundaryLower`: the same with the size of the set, for random gates with any distribution of the pairs:
  a set `A` that is crossed with probability `p` needs `p T ≥ c k min(|A|, |Aᶜ|, log (2k))`. The consequence is that the
  count in `RelRandomEdgeBoundary` has the right order: `RelRandomEdgeOrder`
  (`Results/Weak/Relative/HigherMomentsBoundary.lean`).
* `RelCutSizeOrderLower`: every fixed or random circuit. The mean number of gates across `A` is at least of order
  `k min(|A|, |Aᶜ|, log (2k)) / log k` for fixed `q`.
* `RelCutOrderLower`: fixed circuits. In a weak `k`-design with relative error the number of gates across every cut
  grows linearly in `k`, as long as both sides of the cut have at least `log_q k` sites. The consequence for
  one-dimensional brickwork is `RelBrickworkOrderLower` (`Results/LowerBounds/RelativeErrorBrickwork.lean`).
* `RelSiteOrderLower`, `RelMatchingOrderLower`: in a weak `k`-design with relative error every site has order
  `k / log k` gates, on average if the schedule is random. Random matchings need order `k / log (1 + min(n, k))` layers;
  order `k + log n` layers suffice if `k⁸ ≤ qⁿ` (`RelMatchingLinear`, `Results/Weak/Relative/HigherMoments.lean`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw randomEdgeLaw scheduleLaw)

variable {n : ℕ}

/-- The number of gates of the list `S` that act on the site `v`. -/
def siteGates (v : Fin n) (S : List (Edge n)) : ℕ := S.countP fun e => decide (e.1.1 = v ∨ e.1.2 = v)

/-- The number of gates of the list `S` with exactly one end in `A`. -/
def cutGates (A : Finset (Fin n)) (S : List (Edge n)) : ℕ := S.countP fun e => decide (¬(e.1.1 ∈ A ↔ e.1.2 ∈ A))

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

/-- **Random edges of a graph: the number of gates grows linearly in `k`.** Let `G` have `E = reE G ≥ 1` edges,
`m = cutEdges G A` of them between the nonempty proper set `A` of sites and its complement, and let `1 ≤ k ≤ q^n`. If,
for `T` uniformly random edges of `G`, the channel of `k` copies of `U` is at most `C` times that of Haar, then
`(E − m) ((k−1) log(16/15) − log C) ≤ m T`. A weak `k`-design with relative error `ε` satisfies the hypothesis with
`C = 1 + ε`. The bound says something only if `C < (16/15)^(k−1)` and some edge does not cross the cut. -/
def RelRandomEdgeOrderLower : Prop :=
  ∀ (n q k T : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) (C : ℝ), 2 ≤ q → 1 ≤ k →
    k ≤ q ^ n → A.Nonempty → A ≠ Finset.univ → 1 ≤ reE G → SecRelUpper (iidLawW n q (reW G) T) k 0 C →
      ((reE G : ℝ) - cutEdges G A) * (((k : ℝ) - 1) * Real.log (16 / 15) - Real.log C) ≤ cutEdges G A * T

/-- **Random gates: the size of the set counts.** There are absolute constants `c > 0` and `k₀` with the following
property. Let `T` gates on independent pairs of `n ≥ 3` sites with distribution `w` form a weak `k`-design with relative
error `ε ≤ 1`, `k₀ ≤ k` and `k² ≤ q^n`. Then for every set `A` the mean number `cutW w A · T` of gates across `A` is at
least `c k min(|A|, |Aᶜ|, log (2k))`. For `n = 2` this is false: one gate is Haar. -/
def RelRandomEdgeBoundaryLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ (n q k T : ℕ) (w : Edge n → ℝ) (A : Finset (Fin n)) (ε : ℝ),
    2 ≤ q → 3 ≤ n → k₀ ≤ k → k ^ 2 ≤ q ^ n → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 → 0 < ε → ε ≤ 1 →
    IsRelativeDesign (randomEdgeLaw q w T) k ε → c * (k * cutCap k A) ≤ cutW w A * T

/-- **Every fixed or random schedule: the size of the set counts.** There are absolute constants `c > 0` and `k₀` with
the following property. Let the circuit with random schedule `X` be a weak `k`-design with relative error `ε ≤ 1`,
`k₀ ≤ k` and `k² ≤ q^n`. Then for every set `A` of sites the mean number `m` of gates with exactly one end in `A`
satisfies `c k min(|A|, |Aᶜ|, log (2k)) ≤ (q⁴ − 1) log (k + 1) m`. -/
def RelCutSizeOrderLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ (n q k : ℕ) (X : RandomSchedule n) (A : Finset (Fin n)) (ε : ℝ),
    2 ≤ q → k₀ ≤ k → k ^ 2 ≤ q ^ n → 0 < ε → ε ≤ 1 → IsRelativeDesign (scheduleLaw q X) k ε →
      c * (k * cutCap k A) ≤ ((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1) * X.mean fun S => (cutGates A S : ℝ)

/-- **Fixed circuits: the number of gates across a cut grows linearly in `k`.** Let the circuit with the fixed schedule
`S` be a weak `k`-design with relative error `ε`, and let `A` be a set of sites with `1 ≤ k ≤ q^|A|` and
`k ≤ q^(n−|A|)`. Then the number `m` of gates with exactly one end in `A` satisfies
`k log (k/(4e)) − log (1 + ε) ≤ (q⁴ − 1) log (k + 1) m`. If moreover `k ≥ 120` and `ε ≤ 1`, then
`m ≥ (k − 1) / (2 (q⁴ − 1))`. -/
def RelCutOrderLower : Prop :=
  ∀ (n q k L : ℕ) (S : Fin L → Edge n) (A : Finset (Fin n)) (ε : ℝ), 2 ≤ q → 1 ≤ k → k ≤ q ^ A.card →
    k ≤ q ^ (n - A.card) → IsRelativeDesign (circuitLaw q S) k ε →
      (k * Real.log (k / (4 * Real.exp 1)) - Real.log (1 + ε) ≤
        ((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1) * (Finset.univ.filter fun t => IsConflict A (S t)).card) ∧
      (120 ≤ k → ε ≤ 1 →
        ((k : ℝ) - 1) / (2 * ((q : ℝ) ^ 4 - 1)) ≤ (Finset.univ.filter fun t => IsConflict A (S t)).card)

/-- **Gates at every site: growth with `k`**, order `k / log k` for fixed `q`, for every fixed or random schedule. Let
the circuit with random schedule `X` on `n ≥ 2` sites be a weak `k`-design, `1 ≤ k ≤ q^n`, with relative error `ε`. Then
the number `t_v` of gates at the site `v` satisfies `(k − 1) log(16/15) − log(1 + ε) ≤ (q⁴ − 1) log(k + 1) 𝔼 t_v`, for
every `v`. -/
def RelSiteOrderLower : Prop :=
  ∀ (n q k : ℕ) (X : RandomSchedule n) (ε : ℝ), 2 ≤ q → 2 ≤ n → 1 ≤ k → k ≤ q ^ n →
    IsRelativeDesign (scheduleLaw q X) k ε → ∀ v : Fin n,
      ((k : ℝ) - 1) * Real.log (16 / 15) - Real.log (1 + ε) ≤
        ((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1) * X.mean fun S => (siteGates v S : ℝ)

/-- **Random matchings: growth with `k`**, order `k / log (1 + min(n, k))` layers for fixed `q`. If `T` independent
uniformly random maximum matchings of the complete graph on `n ≥ 2` sites form a weak `k`-design, `1 ≤ k ≤ q^n`, with
relative error `ε`, then `(k − 1) log(16/15) − log(1 + ε)` is at most `(q⁴ − 1) log(k + 1) T`, and for `n ≥ 3` also at
most `2 T log n`. -/
def RelMatchingOrderLower : Prop :=
  ∀ (n q k T : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ n → 1 ≤ k → k ≤ q ^ n →
    IsRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε →
      ((k : ℝ) - 1) * Real.log (16 / 15) - Real.log (1 + ε) ≤ ((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1) * T ∧
      (3 ≤ n → ((k : ℝ) - 1) * Real.log (16 / 15) - Real.log (1 + ε) ≤ 2 * Real.log n * T)

end StrongKDesign

end
