import Misc.Designs.Sharpenings.SlowestGraph.Statement

/-!
# The slowest graph for weak 2-designs with relative error (statement)

This file imports only Mathlib (through the Statement files it imports).

Each of `T` gates is an independent Haar gate on an independent uniformly random edge of a connected graph with `n`
sites and `E` edges (`randomEdgeLaw q (reW G) T`). There are no other gates, and `q` is fixed.
`weakGap q = (q - 1)² / (q² + 1)`, which is `1/5` for qubits.

* `MeanCollisionConnected`: `(1 + δ) E log n / weakGap q` gates bring the mean collision probability of the output on
  every basis input to at most `1 + M` times its value for a Haar unitary.
* `WeakRelConnected`: as many gates give a weak 2-design with relative error `ε`. In `Proof.lean` this is proved under
  the hypothesis `AnticoncentrationToRelative` (`Hypothesis.lean`).
* `LollipopWeakLower`: on a complete graph with a path of `n / log₂ n` sites attached,
  `(1 - δ) n² log n / (2 weakGap q)` gates do not give a weak `k`-design with relative error `ε`, for any `k ≥ 2`.
* `SlowestGraphWeak`: both bounds together. To leading order this lollipop is the slowest graph. Its upper half is
  proved under the same hypothesis.
-/

open MeasureTheory

noncomputable section

namespace StrongDesign

open ApproxDesign (IsRelativeDesign randomEdgeLaw)
open StrongKDesign (reE reW)

/-- `(q - 1)² / (q² + 1)`. A gate with exactly one end in a set of sites multiplies the weight of the set by
`1 - weakGap q = 2 q / (q² + 1)`. -/
def weakGap (q : ℕ) : ℝ := ((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)

/-- The mean collision probability of a random unitary `U` with law `μ` on the basis input `x`: measure `U |x⟩` twice
in the computational basis; this is the probability that both outcomes agree, averaged over `U`. For Haar measure it is
`2 / (q ^ n + 1)`. -/
def meanCollision {n q : ℕ} (μ : Measure (UG (Reg n q))) (x : Reg n q) : ℝ :=
  ∫ U, ∑ y, ‖(U : Matrix (Reg n q) (Reg n q) ℂ) y x‖ ^ 4 ∂μ

/-- **Random edges of a connected graph anticoncentrate.** For fixed `q`, `δ > 0` and `M > 0`, once `n` is large: on
every connected graph with `n` sites and `E` edges, after `(1 + δ) E log n / weakGap q` gates the mean collision
probability is at most `1 + M` times the value of Haar. How large `n` must be does not depend on the graph and is not
explicit. -/
def MeanCollisionConnected : Prop :=
  ∀ (q : ℕ) (δ M : ℝ), 2 ≤ q → 0 < δ → 0 < M → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → ∀ T : ℕ,
      (1 + δ) * ((reE G : ℝ) * Real.log n / weakGap q) ≤ T →
        ∀ x : Reg n q, meanCollision (randomEdgeLaw q (reW G) T) x ≤ (1 + M) * (2 / ((q : ℝ) ^ n + 1))

/-- **Weak 2-designs with relative error on every connected graph.** For fixed `q`, `ε ≤ 1` and `δ > 0`, once `n` is
large: on every connected graph with `n` sites and `E` edges, `(1 + δ) E log n / weakGap q` gates give a weak 2-design
with relative error `ε`. How large `n` must be does not depend on the graph and is not explicit.

The theorem `weakRelConnected` of `Proof.lean` proves this from the hypothesis `AnticoncentrationToRelative`. -/
def WeakRelConnected : Prop :=
  ∀ (q : ℕ) (ε δ : ℝ), 2 ≤ q → 0 < ε → ε ≤ 1 → 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → ∀ T : ℕ,
      (1 + δ) * ((reE G : ℝ) * Real.log n / weakGap q) ≤ T → IsRelativeDesign (randomEdgeLaw q (reW G) T) 2 ε

/-- **On a lollipop fewer than `(1 - δ) n² log n / (2 weakGap q)` gates are not enough** for weak relative error `ε`,
for any number `k ≥ 2` of queries. The path of the lollipop has `⌊n / log₂ n⌋` sites. `ε` may be larger than `1`. How
large `n` must be is not explicit. -/
def LollipopWeakLower : Prop :=
  ∀ (q : ℕ) (ε δ : ℝ), 2 ≤ q → 0 < ε → 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (lollipop n (n / Nat.log 2 n)).Connected ∧
    ∀ T : ℕ, (T : ℝ) ≤ (1 - δ) * ((n : ℝ) ^ 2 * Real.log n / (2 * weakGap q)) →
      ∀ k : ℕ, 2 ≤ k → ¬ IsRelativeDesign (randomEdgeLaw q (reW (lollipop n (n / Nat.log 2 n))) T) k ε

/-- **The lollipop is the slowest graph for weak relative error, to leading order.** For fixed `q`, `ε ≤ 1` and
`δ > 0`, once `n` is large: `(1 + δ) n² log n / (2 weakGap q)` gates on random edges give a weak 2-design with relative
error `ε` on every connected graph with `n` sites; on the lollipop whose path has `⌊n / log₂ n⌋` sites, `(1 - δ)` times
`n² log n / (2 weakGap q)` gates do not give one, for any number `k ≥ 2` of queries.

The theorem `slowestGraphWeak` of `Proof.lean` proves this from the hypothesis `AnticoncentrationToRelative`; the second
half does not need it. -/
def SlowestGraphWeak : Prop :=
  ∀ (q : ℕ) (ε δ : ℝ), 2 ≤ q → 0 < ε → ε ≤ 1 → 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → ∀ T : ℕ,
      (1 + δ) * ((n : ℝ) ^ 2 * Real.log n / (2 * weakGap q)) ≤ T →
        IsRelativeDesign (randomEdgeLaw q (reW G) T) 2 ε) ∧
    ((lollipop n (n / Nat.log 2 n)).Connected ∧
      ∀ T : ℕ, (T : ℝ) ≤ (1 - δ) * ((n : ℝ) ^ 2 * Real.log n / (2 * weakGap q)) →
        ∀ k : ℕ, 2 ≤ k → ¬ IsRelativeDesign (randomEdgeLaw q (reW (lollipop n (n / Nat.log 2 n))) T) k ε)

end StrongDesign

end
