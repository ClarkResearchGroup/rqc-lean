import Designs.Model.AllToAllStatement
import Designs.Model.GraphWeightStatement
import Designs.Model.MinCutDefsStatement
import Designs.Model.TwoQueries.CriteriaStatement
import Designs.Model.TwoQueries.LightConeStatement
import Designs.Model.TwoQueries.RandomEdgeStatement
import Designs.Model.TwoQueries.Statement
import Results.Definitions.DesignVariants
import Results.Definitions.Laws
import Results.Definitions.ScheduleLaw
import Results.LowerBounds.RelativeError

/-!
# Strong relative-error designs: gate count and depth of order `n k / log k`

A strong `t`-design with relative error `ε` controls the average of `R(U) X R(U)†`, `R(U) = U^{⊗p} ⊗ Ū^{⊗p'}`, for all
`p + p' ≤ t`. The bounds here come from the sector `p = p' = k` with `2k ≤ t`. They hold for every such `k`, so for a
given `t` one may take the best `k ≤ t/2`.

* `StrongRelFixedOrder`: in a fixed circuit every site carries at least `strongOrderBound n q k (1 + ε)` gates, and the
  total number of gates is at least `n/2` times this number.
* `StrongRelDepthOrder`: a fixed or random circuit of `T` layers of disjoint gates needs
  `T ≥ strongOrderBound n q k (1 + ε)`. This covers uniformly random perfect matchings and brickwork in any dimension.
* `StrongRelRandomPairsOrder`: gates on independent uniformly random pairs of sites. The number of gates is at least
  about `n k (n − 1) log q`, without the factor `1 / log k`.
* `StrongRelCutOrder`: gates on independent random edges with any distribution. Every cut is crossed by at least of order
  `n t` gates on average, for `t` up to `q^((n−1)/2) / 2`.
* `StrongRelMinCutOrder`: its corollary for gates on uniformly random edges of a connected graph with `E` edges and
  smallest cut `c`. The number of gates is at least of order `(E / c) n t`, for `t` up to
  `q^((n−1)/2) / 2`.

For fixed `q` and `ε` and `4k ≤ q^(n−1)`, `strongOrderBound n q k (1 + ε)` is at least of order `n k / log (k + 1)`
(`le_strongOrderBound` in `Designs/LowerBounds/StrongRelativeOrder/Proof.lean`). The versions that assume only the upper
half of the relative error in the sector `(k, k)` are in `Designs/LowerBounds/StrongRelativeOrder/Statement.lean`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongRelativeDesign circuitLaw randomEdgeLaw scheduleLaw)

/-- The lower bound on the number of gates at each site:
`(k (2 (n−1) log q − log (4k)) − log C) / (2 (q⁴ − 1) log (k + 1))`. -/
def strongOrderBound (n q k : ℕ) (C : ℝ) : ℝ :=
  (k * (2 * ((n : ℝ) - 1) * Real.log q - Real.log (4 * k)) - Real.log C) /
    (2 * ((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1))

/-- **Fixed circuits.** Let the circuit with the fixed schedule `S` of `L` gates be a strong `t`-design with relative
error `ε`, and let `1 ≤ k`, `2k ≤ t`. Then every site carries at least `strongOrderBound n q k (1 + ε)` gates, and `L`
is at least `n/2` times this number. -/
def StrongRelFixedOrder : Prop :=
  ∀ (n q k t L : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ q → 1 ≤ k → 2 * k ≤ t →
    IsStrongRelativeDesign (circuitLaw q S) t ε →
      (∀ v : Fin n, strongOrderBound n q k (1 + ε) ≤ siteGates v (List.ofFn S)) ∧
        (n : ℝ) / 2 * strongOrderBound n q k (1 + ε) ≤ L

/-- **Depth.** Let every schedule that the random schedule `X` takes with nonzero probability consist of `T` layers of
disjoint gates. If the circuit is a strong `t`-design with relative error `ε`, and `1 ≤ k`, `2k ≤ t`, then
`T ≥ strongOrderBound n q k (1 + ε)`. A fixed schedule is a random schedule with one value. -/
def StrongRelDepthOrder : Prop :=
  ∀ (n q k t T : ℕ) (X : RandomSchedule n) (ε : ℝ), 2 ≤ q → 1 ≤ n → 1 ≤ k → 2 * k ≤ t →
    (∀ ω, X.prob ω ≠ 0 → IsLayered (X.sched ω).get T) →
      IsStrongRelativeDesign (scheduleLaw q X) t ε → strongOrderBound n q k (1 + ε) ≤ T

/-- **Random pairs of sites.** If `T` gates on independent uniformly random pairs of `n ≥ 2` sites form a strong
`t`-design with relative error `ε`, and `1 ≤ k`, `2k ≤ t`, then
`(n − 2) (k (2 (n−1) log q − log (4k)) − log (1 + ε)) ≤ 2 T`. -/
def StrongRelRandomPairsOrder : Prop :=
  ∀ (n q k t T : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ n → 1 ≤ k → 2 * k ≤ t →
    IsStrongRelativeDesign (randomEdgeLaw q (unifW n) T) t ε →
      ((n : ℝ) - 2) * (k * (2 * ((n : ℝ) - 1) * Real.log q - Real.log (4 * k)) - Real.log (1 + ε)) ≤ 2 * T

/-- **Independent random edges, for every cut.** Let `T` gates act on independent pairs of sites with law `w`, and let
`c = cutW w A` be the probability that a gate has exactly one site in the nonempty proper set `A`. If the circuit is a
strong `t`-design with relative error `ε`, then `(1 − c) (k ((n−1) log q − log (4k)) − log (1 + ε)) ≤ c T` for every `k`
with `2k ≤ t`. If moreover `n ≥ 3`, `2 ≤ t`, `4t² ≤ q^(n−1)` and `ε ≤ 1`, then `c T ≥ (log q / 54) n t`: on average at
least `(log q / 54) n t` gates cross every cut. -/
def StrongRelCutOrder : Prop :=
  ∀ (n q t T : ℕ) (w : Edge n → ℝ) (A : Finset (Fin n)) (ε : ℝ),
    2 ≤ q → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 → A.Nonempty → A ≠ Finset.univ →
      IsStrongRelativeDesign (randomEdgeLaw q w T) t ε →
      (∀ k : ℕ, 2 * k ≤ t →
        (1 - cutW w A) * (k * (((n : ℝ) - 1) * Real.log q - Real.log (4 * k)) - Real.log (1 + ε)) ≤
          cutW w A * T) ∧
      (3 ≤ n → 2 ≤ t → 4 * t ^ 2 ≤ q ^ (n - 1) → ε ≤ 1 → Real.log q / 54 * (n * t) ≤ cutW w A * T)

/-- **Random edges of a connected graph, in terms of the smallest cut**, a special case of
`StrongRelCutOrder`. Let `G` be a connected
graph on `n ≥ 2` sites with `E = reE G` edges, `c` of them in a smallest cut (`IsMinCut G c`). If
`T` gates on independent uniformly random edges of `G` form a strong `t`-design with relative error
`ε`, then `(E − c) (k ((n−1) log q − log (4k)) − log (1 + ε)) ≤ c T` for every `k` with `2k ≤ t`. If
moreover `n ≥ 3`, `2 ≤ t`, `4t² ≤ q^(n−1)` and `ε ≤ 1`, then `T ≥ (log q / 54) (E / c) n t`. -/
def StrongRelMinCutOrder : Prop :=
  ∀ (n q t T c : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ),
    2 ≤ q → 2 ≤ n → G.Connected → IsMinCut G c →
      IsStrongRelativeDesign (randomEdgeLaw q (reW G) T) t ε →
      (∀ k : ℕ, 2 * k ≤ t →
        ((reE G : ℝ) - c) * (k * (((n : ℝ) - 1) * Real.log q - Real.log (4 * k)) -
          Real.log (1 + ε)) ≤ c * T) ∧
      (3 ≤ n → 2 ≤ t → 4 * t ^ 2 ≤ q ^ (n - 1) → ε ≤ 1 →
        Real.log q / 54 * ((reE G : ℝ) / c) * (n * t) ≤ T)

end StrongKDesign

end
