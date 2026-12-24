import StrongKDesign.WeakStatement
import StrongDesign.LightconeStatement

/-!
# Depth lower bound in the order `k`: statements

A circuit of two-site Haar gates with a fixed schedule that is a weak `k`-design at error `ε < 1` needs
`Ω(k / log(2k))` layers, for `k ≤ q^n`. This file imports only Mathlib (through `StrongKDesign/WeakStatement.lean`,
`StrongDesign/LightconeStatement.lean` and the Statement files they import). The proofs are in
`StrongKDesign/OrderLower/Proof.lean`.

The argument is a rank count. Feed the `k` parallel calls halves of maximally entangled pairs and keep the other
halves. The output of one circuit is the pure state with vector `vec(U^{⊗k}) / q^{nk/2}`. Over all gate choices of a
schedule of `L` gates these vectors span at most `orderRank q k ^ L` dimensions, where
`orderRank q k = binom(k + q⁴ − 1, k)` is the dimension of the symmetric `k`-tensors on `q⁴` coordinates. The
projector onto that span accepts the circuit with probability `1` and Haar with probability at most
`√(orderRank q k ^ L · k!) / q^{nk}`, because the averaged Haar state has purity at most `k! / q^{2nk}`.

Errors are half norms (`WeakErrLe`); `ε < 1` here is `ε < 2` in the full diamond norm.

## Main statements

* `OrderRankBound`: `(1 − ε)² q^{2nk} ≤ orderRank q k ^ L · k!`, for any schedule of `L` gates.
* `OrderGateLower`: for `k ≤ q^n`, `n k log q + 2 log(1 − ε) ≤ L (q⁴ − 1) log(k + 1)`.
* `OrderDepthLower`: for a schedule of `t` layers of disjoint gates, `n ≥ 1`, `1 ≤ k ≤ q^n` and
  `q^{−nk} ≤ (1 − ε)⁴`: `k log q / ((q⁴ − 1) log(2k)) ≤ t`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The dimension `binom(k + q⁴ − 1, k)` of the symmetric `k`-tensors on `q⁴` coordinates. -/
def orderRank (q k : ℕ) : ℕ := (q ^ 4).multichoose k

/-- **Rank bound.** If the circuit law of a schedule of `L` gates has weak `k`-error at most `ε < 1`, then
`(1 − ε)² q^{2nk} ≤ orderRank q k ^ L · k!`. -/
def OrderRankBound : Prop :=
  ∀ (n q L k : ℕ) (S : Fin L → Edge n) (ε : ℝ), 1 ≤ q → ε < 1 → WeakErrLe (lawAvg (q := q) S) k ε →
    (1 - ε) ^ 2 * (q : ℝ) ^ (2 * n * k) ≤ (orderRank q k : ℝ) ^ L * (k.factorial : ℝ)

/-- **Number of gates needed.** For `k ≤ q^n`, `n k log q + 2 log(1 − ε) ≤ L (q⁴ − 1) log(k + 1)`. -/
def OrderGateLower : Prop :=
  ∀ (n q L k : ℕ) (S : Fin L → Edge n) (ε : ℝ), 1 ≤ q → k ≤ q ^ n → ε < 1 →
    WeakErrLe (lawAvg (q := q) S) k ε →
      (n : ℝ) * k * Real.log q + 2 * Real.log (1 - ε) ≤ L * ((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1)

/-- **Depth needed**, `Ω(k / log(2k))`. A schedule of `t` layers of pairwise disjoint gates with weak `k`-error at
most `ε < 1`, where `1 ≤ k ≤ q^n` and `1 ≤ (1 − ε)⁴ q^{nk}`, has `k log q / ((q⁴ − 1) log(2k)) ≤ t`. -/
def OrderDepthLower : Prop :=
  ∀ (n q L t k : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ q → 1 ≤ n → 1 ≤ k → k ≤ q ^ n → IsLayered S t → ε < 1 →
    1 ≤ (1 - ε) ^ 4 * (q : ℝ) ^ (n * k) → WeakErrLe (lawAvg (q := q) S) k ε →
      (k : ℝ) * Real.log q / (((q : ℝ) ^ 4 - 1) * Real.log (2 * k)) ≤ t

end StrongKDesign
