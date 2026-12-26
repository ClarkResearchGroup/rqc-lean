import Designs.LowerBounds.AdditiveInK.Statement
import Designs.Model.GraphWeightStatement
import Designs.Model.RandomEdgeStatement
import Designs.Model.RandomScheduleStatement
import Designs.Model.RelativeErrorStatement
import Designs.Model.TwoQueries.CriteriaStatement
import Designs.Model.TwoQueries.RandomEdgeStatement
import Results.LowerBounds.RelativeError
import Results.LowerBounds.StrongRelativeOrder

/-!
# Strong relative error, order `k`: statements for one sector

This file imports only Mathlib (through the Statement files it imports). The proofs are in `Proof.lean`.

Only the upper half of the relative error is assumed, for `k` copies of `U` and `k` copies of `Ū`
(`SecRelUpper _ k k C`). A strong `t`-design with relative error `ε` satisfies this with `C = 1 + ε` for every `k` with
`2k ≤ t`. `siteGates v S` is the number of gates of `S` at the site `v`, and `orderRank q k = binom(k + q⁴ − 1, k)`.

## Main statements

* `StrongRelStayBound`: `𝔼 orderRank(q, k)^(−2 siteGates v) ≤ C · 4^k k! / q^(2k(n−1))` for every random schedule. No
  condition on `k`.
* `StrongRelOrderMean`: the expected number of gates at every site is at least `strongOrderBound n q k C`.
* `StrongRelIidOrder`, `StrongRelRandomEdgeOrder`: independent random edges. Here the schedules without a gate at `v`
  are enough, and the bound has no factor `1 / log k`.

The statements for designs are in `Results/LowerBounds/StrongRelativeOrder.lean`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Every site is touched.** If, for the circuit with random schedule `X`, the channel of `k` copies of `U` and `k` of
`Ū` is at most `C` times that of Haar, then `𝔼_X orderRank(q, k)^(−2 T_v) ≤ C · 4^k k! / q^(2k(n−1))` for every site
`v`, where `T_v` is the number of gates at `v`. -/
def StrongRelStayBound : Prop :=
  ∀ (n q k : ℕ) (X : RandomSchedule n) (v : Fin n) (C : ℝ), 2 ≤ q →
    SecRelUpper (randLaw q X) k k C →
      X.mean (fun S => (((orderRank q k : ℝ) ^ 2) ^ siteGates v S)⁻¹) ≤
        C * (4 ^ k * (k.factorial : ℝ) / ((q : ℝ) ^ (n - 1)) ^ (2 * k))

/-- **The expected number of gates at every site is of order `n k / log k`.** Under the same hypothesis, for `k ≥ 1`,
it is at least `strongOrderBound n q k C`, and the expected total number of gates is at least `n/2` times this. -/
def StrongRelOrderMean : Prop :=
  ∀ (n q k : ℕ) (X : RandomSchedule n) (C : ℝ), 2 ≤ q → 1 ≤ k → SecRelUpper (randLaw q X) k k C →
    (∀ v : Fin n, strongOrderBound n q k C ≤ X.mean fun S => (siteGates v S : ℝ)) ∧
      (n : ℝ) / 2 * strongOrderBound n q k C ≤ X.mean fun S => (S.length : ℝ)

/-- **Independent random edges.** Let `T` gates act on independent edges with law `w`, and let `c = cutW w {v}` be the
probability that a gate acts on the site `v`. If the channel of `k` copies of `U` and `k` of `Ū` is at most `C` times
that of Haar, then `(1 − c) (k (2 (n−1) log q − log (4k)) − log C) ≤ c T`. -/
def StrongRelIidOrder : Prop :=
  ∀ (n q k T : ℕ) (w : Edge n → ℝ) (v : Fin n) (C : ℝ), 2 ≤ q → 1 ≤ k → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 →
    SecRelUpper (iidLawW n q w T) k k C →
      (1 - cutW w {v}) * (k * (2 * ((n : ℝ) - 1) * Real.log q - Real.log (4 * k)) - Real.log C) ≤ cutW w {v} * T

/-- **Random edges of a graph.** The same for `T` uniformly random edges of a graph `G` with `E = reE G ≥ 1` edges,
`d = cutEdges G {v}` of them at the site `v`: `(E − d) (k (2 (n−1) log q − log (4k)) − log C) ≤ d T`. -/
def StrongRelRandomEdgeOrder : Prop :=
  ∀ (n q k T : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) (C : ℝ), 2 ≤ q → 1 ≤ k → 1 ≤ reE G →
    SecRelUpper (iidLawW n q (reW G) T) k k C →
      ((reE G : ℝ) - cutEdges G {v}) * (k * (2 * ((n : ℝ) - 1) * Real.log q - Real.log (4 * k)) - Real.log C)
        ≤ cutEdges G {v} * T

end StrongKDesign

end
