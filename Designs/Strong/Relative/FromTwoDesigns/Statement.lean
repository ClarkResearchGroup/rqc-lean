import Results.Definitions.AdditiveError
import Results.Definitions.DesignVariants
import Results.Definitions.ScheduleLaw

/-!
# Strong `k`-designs from approximate 2-designs: statement

This file has definitions only. It imports files of `Results/`, and is an audit surface; the proof is in `Proof.lean`.

`StrongRelOfTwoDesigns`: take independent random circuits of two-site Haar gates, each of which is a 2-design with an
additive error of at most `a < 1`, in the weakest sense: the diamond norm for two parallel queries to `U`. Run one after
the other, about `(8 n k log q + 3 log (1/ε)) / log (1/a)` of them form a `k`-design with relative error `ε` for all
queries to `U, Uᵀ, U†, Ū`. Nothing else about the circuits enters: no graph, no order of the gates, no distribution.

The gates must be Haar random. Random Clifford gates have the same averages on two copies, and they never form a
`k`-design for large `k`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (DiamondLe IsStrongRelativeDesign scheduleLaw)

/-- **Approximate 2-designs form a strong `k`-design with relative error.** Let `Bs` be a list of independent random
circuits of two-site Haar gates on `n ≥ 2` sites of dimension `q ≥ 2`, run one after the other. Each of them is a random
list of gates, with any distribution. Suppose that each one is a 2-design with additive error at most `a < 1`: for two
parallel queries to `U`, the diamond norm of the difference to Haar is at most `a`. If their number is at least
`(8 n k log q + 3 log (1/ε)) / log (1/a)`, then the whole circuit is a strong `k`-design with relative error `ε ≤ 1`.

For one circuit (`Bs = [B]`) the condition is `a ≤ ε³ q^(-8nk)`. For `a = 1/2` and qubits, `8 n k + 5 log (1/ε)`
circuits are enough. -/
def StrongRelOfTwoDesigns : Prop :=
  ∀ (q n k : ℕ) (Bs : List (RandomSchedule n)) (a ε : ℝ), 2 ≤ q → 2 ≤ n → 1 ≤ k → 0 < a → a < 1 → 0 < ε → ε ≤ 1 →
    (∀ B ∈ Bs, DiamondLe (scheduleLaw q B) (fun _ : Fin 2 => .fwd) a) →
    (8 * (n * k * Real.log q) + 3 * Real.log (1 / ε)) / Real.log (1 / a) ≤ Bs.length →
    IsStrongRelativeDesign (scheduleLaw q (RandomSchedule.concat Bs)) k ε

end StrongKDesign

end
