import Designs.Model.GraphWeightStatement
import Designs.Model.MatchingStatement
import Designs.Model.RandomEdgeStatement
import Designs.Model.RandomScheduleStatement
import Designs.Model.TwoQueries.LightConeStatement
import Designs.Model.WeakStatement
import Results.Definitions.DesignVariants
import Results.Definitions.Laws
import Results.Definitions.ScheduleLaw

/-!
# Lower bounds in the order `k`, for fixed and random schedules: statements

A circuit of two-site Haar gates that is a weak `k`-design at error `ε < 1` needs many gates when `k` is large. The bounds
hold for `k ≤ q^n` and for any random schedule; a fixed schedule is a random schedule with one value. For fixed `q`
and `ε` they give order `k / log(2k)` layers for fixed schedules, order `n k / log(k E)` gates for random edges of
a graph with `E` edges, and order `k / log(k n)` layers for random matchings. This file imports only Mathlib (through
the Statement files it imports). The proofs are in `Proof.lean`.

The argument is a rank count. Feed the `k` parallel calls halves of maximally entangled pairs and keep the other
halves. The output of one circuit is the pure state with vector `vec(U^{⊗k}) / q^{nk/2}`. Over all gate choices of one
schedule of at most `L` gates these vectors span at most `orderRank q k ^ L` dimensions, where
`orderRank q k = binom(k + q⁴ − 1, k)` is the dimension of the symmetric `k`-tensors on `q⁴` coordinates. Over `N`
schedules they span at most `N · orderRank q k ^ L` dimensions. The projector onto that span accepts the circuit with
probability `1` and Haar with probability at most `√(N · orderRank q k ^ L · k!) / q^{nk}`, because the averaged Haar
state has purity at most `k! / q^{2nk}`.

The hypothesis is `ApproxDesign.IsWeakDesign`: with `k` adaptive queries to `U` the circuit is distinguished from Haar with
probability at most `1/2 + ε/2`. The proofs use only parallel queries (`WeakErrLe`); the proof file has every bound
under this weaker hypothesis (names ending in `_of_weakErrLe`). `ε < 1` here is `ε < 2` in the full diamond norm.

## Main statements

`𝒮` is a finite set of schedules that contains every schedule of nonzero probability; each has at most `L` gates.

* `OrderRankBound`: `(1 − ε)² q^{2nk} ≤ |𝒮| · orderRank q k ^ L · k!`.
* `OrderGateLower`: for `k ≤ q^n`, `n k log q + 2 log(1 − ε) ≤ L (q⁴ − 1) log(k + 1) + log |𝒮|`.
* `OrderIidLower`: for `T` i.i.d. pairs from a set `F`: `n k log q + 2 log(1 − ε) ≤ T ((q⁴ − 1) log(k + 1) + log |F|)`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsWeakDesign circuitLaw randomEdgeLaw scheduleLaw)

/-- The dimension `binom(k + q⁴ − 1, k)` of the symmetric `k`-tensors on `q⁴` coordinates. -/
def orderRank (q k : ℕ) : ℕ := (q ^ 4).multichoose k

/-- **Rank bound.** Let `X` be a random schedule whose values of nonzero probability lie in the finite set `𝒮`, each
with at most `L` gates. If the circuit is a weak `ε`-approximate `k`-design with `ε < 1`, then
`(1 − ε)² q^{2nk} ≤ |𝒮| · orderRank q k ^ L · k!`. -/
def OrderRankBound : Prop :=
  ∀ (n q L k : ℕ) (X : RandomSchedule n) (𝒮 : Finset (List (Edge n))) (ε : ℝ), 1 ≤ q → ε < 1 →
    (∀ ω, X.prob ω ≠ 0 → X.sched ω ∈ 𝒮) → (∀ S ∈ 𝒮, S.length ≤ L) → IsWeakDesign (scheduleLaw q X) k ε →
      (1 - ε) ^ 2 * (q : ℝ) ^ (2 * n * k) ≤ 𝒮.card * (orderRank q k : ℝ) ^ L * (k.factorial : ℝ)

/-- **Number of gates needed.** With `X`, `𝒮`, `L` as in `OrderRankBound` and `k ≤ q^n`,
`n k log q + 2 log(1 − ε) ≤ L (q⁴ − 1) log(k + 1) + log |𝒮|`. For a fixed schedule `|𝒮| = 1`. -/
def OrderGateLower : Prop :=
  ∀ (n q L k : ℕ) (X : RandomSchedule n) (𝒮 : Finset (List (Edge n))) (ε : ℝ), 1 ≤ q → k ≤ q ^ n → ε < 1 →
    (∀ ω, X.prob ω ≠ 0 → X.sched ω ∈ 𝒮) → (∀ S ∈ 𝒮, S.length ≤ L) → IsWeakDesign (scheduleLaw q X) k ε →
      (n : ℝ) * k * Real.log q + 2 * Real.log (1 - ε)
        ≤ L * ((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1) + Real.log 𝒮.card

/-- **I.i.d. random gates**, order `n k / log(k |F|)` of them. If the pairs are drawn from a probability vector `w` that
vanishes outside `F`, and `T` gates form a weak `ε`-approximate `k`-design, `ε < 1`, `k ≤ q^n`, then
`n k log q + 2 log(1 − ε) ≤ T ((q⁴ − 1) log(k + 1) + log |F|)`. -/
def OrderIidLower : Prop :=
  ∀ (n q T k : ℕ) (w : Edge n → ℝ) (F : Finset (Edge n)) (ε : ℝ), 1 ≤ q → k ≤ q ^ n → ε < 1 →
    (∀ e, 0 ≤ w e) → ∑ e, w e = 1 → (∀ e, w e ≠ 0 → e ∈ F) → IsWeakDesign (randomEdgeLaw q w T) k ε →
      (n : ℝ) * k * Real.log q + 2 * Real.log (1 - ε)
        ≤ T * (((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1) + Real.log F.card)

end StrongKDesign
