import Misc.Designs.Sharpenings.SlowestGraph.Statement

/-!
# The slowest graph for weak 2-designs with relative error (statement)

This file imports only Mathlib (through the Statement files it imports).

Each of `T` gates is an independent Haar gate on an independent uniformly random edge of a connected graph with `n`
sites and `E` edges (`randomEdgeLaw q (reW G) T`). There are no other gates, and `q` is fixed.
`weakGap q = (q - 1)² / (q² + 1)`, which is `1/5` for qubits.

* `WeakRelConnected`: on every connected graph, `(1 + δ) E log (n/ε) / weakGap q` gates give a weak 2-design with
  relative error `ε`.
* `LollipopWeakLower`: on a complete graph with a path of `n / log₂ n` sites attached,
  `(1 - δ) n² log n / (2 weakGap q)` gates do not give a weak `k`-design with relative error `ε`, for any `k ≥ 2`.
* `SlowestGraphWeak`: both bounds together. A graph has at most `n²/2` edges, so to leading order this lollipop is the
  slowest graph.
-/

noncomputable section

namespace StrongDesign

open ApproxDesign (IsRelativeDesign randomEdgeLaw)
open StrongKDesign (reE reW)

/-- `(q - 1)² / (q² + 1)`. A gate with exactly one end in a set of sites multiplies the weight of the set by
`1 - weakGap q = 2 q / (q² + 1)`. -/
def weakGap (q : ℕ) : ℝ := ((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)

/-- **Weak 2-designs with relative error on every connected graph.** For fixed `q` and `δ > 0`, once `n` is large: on
every connected graph with `n` sites and `E` edges and for every `ε ≤ 1`, `(1 + δ) E log (n/ε) / weakGap q` gates on
random edges give a weak 2-design with relative error `ε`. How large `n` must be depends on `q` and `δ` only, not on the
graph or on `ε`, and is not explicit. -/
def WeakRelConnected : Prop :=
  ∀ (q : ℕ) (δ : ℝ), 2 ≤ q → 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ T : ℕ,
      (1 + δ) * ((reE G : ℝ) * Real.log ((n : ℝ) / ε) / weakGap q) ≤ T →
        IsRelativeDesign (randomEdgeLaw q (reW G) T) 2 ε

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
`n² log n / (2 weakGap q)` gates do not give one, for any number `k ≥ 2` of queries. How large `n` must be is not
explicit. -/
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
