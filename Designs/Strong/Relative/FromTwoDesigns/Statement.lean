import Results.Definitions.AdditiveError
import Results.Definitions.DesignVariants
import Results.Definitions.ScheduleLaw

/-!
# Strong `k`-designs from approximate 2-designs: statements

This file has definitions only. It imports files of `Results/`, and is an audit surface; the proofs are in
`StrongProof.lean` and `AdditiveProof.lean`.

Take independent random circuits of two-site Haar gates, each of which is an approximate 2-design, and run them one
after the other. How many of them form a `k`-design with relative error `ε` for all queries to `U, Uᵀ, U†, Ū`?

* `StrongRelOfStrongTwoDesigns`: if each one is a strong 2-design with relative error `1/2`, then
  `4.8 (1 + log_q n / n) (k + log_q (1/ε) / (2n))` of them. For constant `ε` and large `n` this is about `4.8 k`. So
  for a circuit that is repeated with fresh gates, the number of repetitions for a strong `k`-design is at most about
  `4.8 k` times the number for a strong 2-design.
* `StrongRelOfStrongTwoDesignsGeneral`: the same for any relative error `a` of the 2-designs.
* `StrongRelOfTwoDesigns`: if each one is only a 2-design with an additive error `a < 1`, in the weakest sense (the
  diamond norm for two parallel queries to `U`), then `(6.8 n k log q + 2.4 log (1/ε)) / log (1/a)` of them.

Nothing else about the circuits enters: no graph, no order of the gates, no distribution.

The gates must be Haar random. Random Clifford gates have the same averages on two copies, and they never form a
`k`-design for large `k`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (DiamondLe IsStrongRelativeDesign scheduleLaw)

/-- **About `4.8 k` strong 2-designs form a strong `k`-design.** Let `Bs` be a list of independent random circuits of
two-site Haar gates on `n ≥ 2` sites of dimension `q ≥ 2`, run one after the other. Each of them is a random list of
gates, with any distribution. Suppose that each one is a strong 2-design with relative error `1/2`. If their number is
at least `4.8 (1 + log_q n / n) (k + log_q (1/ε) / (2n))`, then the whole circuit is a strong `k`-design with
relative error `ε ≤ 1`. The factor `1 + log_q n / n` tends to `1` for large `n` and is at most `1.53`. -/
def StrongRelOfStrongTwoDesigns : Prop :=
  ∀ (q n k : ℕ) (Bs : List (RandomSchedule n)) (ε : ℝ), 2 ≤ q → 2 ≤ n → 1 ≤ k → 0 < ε → ε ≤ 1 →
    (∀ B ∈ Bs, IsStrongRelativeDesign (scheduleLaw q B) 2 (1 / 2)) →
    4.8 * (1 + Real.logb q n / n) * (k + Real.logb q (1 / ε) / (2 * n)) ≤ Bs.length →
    IsStrongRelativeDesign (scheduleLaw q (RandomSchedule.concat Bs)) k ε

/-- **Strong 2-designs with any relative error.** The same circuits, each one a strong 2-design with relative error `a`,
where `n a < q^n + 1 - n`. If their number is at least `2.4 (2 n k log q + log (1/ε)) / log ((q^n + 1 - n)/(n a))`,
then the whole circuit is a strong `k`-design with relative error `ε ≤ 1`. For constant `a` and `ε` and large `n` this
is about `4.8 k`. -/
def StrongRelOfStrongTwoDesignsGeneral : Prop :=
  ∀ (q n k : ℕ) (Bs : List (RandomSchedule n)) (a ε : ℝ), 2 ≤ q → 2 ≤ n → 1 ≤ k → 0 < a → n * a < (q : ℝ) ^ n + 1 - n →
    0 < ε → ε ≤ 1 → (∀ B ∈ Bs, IsStrongRelativeDesign (scheduleLaw q B) 2 a) →
    2.4 * (2 * (n * k * Real.log q) + Real.log (1 / ε)) / Real.log (((q : ℝ) ^ n + 1 - n) / (n * a)) ≤ Bs.length →
    IsStrongRelativeDesign (scheduleLaw q (RandomSchedule.concat Bs)) k ε

/-- **2-designs with an additive error form a strong `k`-design with relative error.** Let `Bs` be a list of independent
random circuits of two-site Haar gates on `n ≥ 2` sites of dimension `q ≥ 2`, run one after the other. Each of them is a
random list of gates, with any distribution. Suppose that each one is a 2-design with additive error at most `a < 1`:
for two parallel queries to `U`, the diamond norm of the difference to Haar is at most `a`. If their number is at least
`(6.8 n k log q + 2.4 log (1/ε)) / log (1/a)`, then the whole circuit is a strong `k`-design with relative error
`ε ≤ 1`.

For one circuit (`Bs = [B]`) the condition is `a ≤ ε^2.4 q^(-6.8 n k)`. For `a = 1/2` and qubits,
`6.8 n k + 3.5 log (1/ε)` circuits are enough. -/
def StrongRelOfTwoDesigns : Prop :=
  ∀ (q n k : ℕ) (Bs : List (RandomSchedule n)) (a ε : ℝ), 2 ≤ q → 2 ≤ n → 1 ≤ k → 0 < a → a < 1 → 0 < ε → ε ≤ 1 →
    (∀ B ∈ Bs, DiamondLe (scheduleLaw q B) (fun _ : Fin 2 => .fwd) a) →
    (6.8 * (n * k * Real.log q) + 2.4 * Real.log (1 / ε)) / Real.log (1 / a) ≤ Bs.length →
    IsStrongRelativeDesign (scheduleLaw q (RandomSchedule.concat Bs)) k ε

end StrongKDesign

end
