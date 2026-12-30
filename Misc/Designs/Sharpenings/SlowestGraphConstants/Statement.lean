import Designs.Model.AllToAllStatement
import Misc.Designs.Sharpenings.SlowestGraphWeak.Statement
import Results.Definitions.AdditiveError
import Results.Definitions.DesignVariants

/-!
# Constants for the slowest graph, and for random pairs with strong relative error (statement)

This file imports only Mathlib (through the Statement files it imports).

Each of `T` gates is an independent Haar gate on an independent uniformly random edge of a connected graph with `n`
sites and `E` edges (`randomEdgeLaw q (reW G) T`). There are no other gates, and `q` is fixed.
`weakGap q = (q - 1)² / (q² + 1)`, which is `1/5` for qubits. In all statements it is not explicit how large `n` must be.

**Weak additive error.** `DiamondLe ν (fun _ : Fin 2 => .fwd) (2 ε)` is the additive error `ε` for two queries to `U` made
in parallel: the diamond norm is twice the largest difference of probabilities.

* `WeakAddConnected`: on every connected graph, `(1 + δ) E log (n/ε²) / (2 weakGap q)` gates are enough.
* `LollipopWeakAddLower`: on a complete graph with a path of `n / log₂ n` sites attached,
  `(1 - δ) n² log n / (4 weakGap q)` gates are not enough, for any error below `1`.
* `SlowestGraphWeakAdditive`: both. For qubits `n² log n / (4 weakGap q) = 1.25 n² log n`.

**Strong relative error.**

* `StrongRelConnected`: on every connected graph, `(1 + δ) E (2 n log q + log (1/ε)) / weakGap q` gates give a strong
  2-design with relative error `ε`.
* `LollipopStrongRelLower`: on a lollipop whose path has at least `L₀` and at most `a n` sites,
  `(1 - δ) n³ log q / weakGap q` gates do not. Here `L₀` and `a` do not depend on `n`, so this covers every length `L`
  with `1 ≪ L ≪ n`.
* `SlowestGraphStrongRel`: both. For qubits `n³ log q / weakGap q = 5 log 2 · n³ = 3.47 n³`.

**Uniformly random pairs of qubits.**

* `PairsStrongRelLower`: a strong `k`-design with relative error `ε` takes at least `0.31 k n²` gates, for every `k ≥ 3`.
-/

noncomputable section

namespace StrongDesign

open ApproxDesign (DiamondLe IsStrongRelativeDesign IsWeakDesign randomEdgeLaw)
open StrongKDesign (reE reW unifW)

/-- **Weak additive 2-designs on every connected graph.** For fixed `q` and `δ > 0`, once `n` is large: on every
connected graph with `n` sites and `E` edges and for every `ε ≤ 1`, after `(1 + δ) E log (n/ε²) / (2 weakGap q)` gates on
random edges the diamond norm of the difference from Haar is at most `ε`, for two parallel queries to `U`. How large `n`
must be depends on `q` and `δ` only. -/
def WeakAddConnected : Prop :=
  ∀ (q : ℕ) (δ : ℝ), 2 ≤ q → 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ T : ℕ,
      (1 + δ) * ((reE G : ℝ) * Real.log ((n : ℝ) / ε ^ 2) / (2 * weakGap q)) ≤ T →
        DiamondLe (randomEdgeLaw q (reW G) T) (fun _ : Fin 2 => .fwd) ε

/-- **On a lollipop fewer than `(1 - δ) n² log n / (4 weakGap q)` gates are not enough** for weak additive error `ε < 1`,
neither for two parallel queries to `U` nor for a weak `k`-design with `k ≥ 2`. The path of the lollipop has
`⌊n / log₂ n⌋` sites. -/
def LollipopWeakAddLower : Prop :=
  ∀ (q : ℕ) (ε δ : ℝ), 2 ≤ q → 0 < ε → ε < 1 → 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (lollipop n (n / Nat.log 2 n)).Connected ∧
    ∀ T : ℕ, (T : ℝ) ≤ (1 - δ) * ((n : ℝ) ^ 2 * Real.log n / (4 * weakGap q)) →
      ¬ DiamondLe (randomEdgeLaw q (reW (lollipop n (n / Nat.log 2 n))) T) (fun _ : Fin 2 => .fwd) (2 * ε) ∧
      ∀ k : ℕ, 2 ≤ k → ¬ IsWeakDesign (randomEdgeLaw q (reW (lollipop n (n / Nat.log 2 n))) T) k ε

/-- **The lollipop is the slowest graph for weak additive error, to leading order.** For fixed `q`, `ε < 1` and `δ > 0`,
once `n` is large: `(1 + δ) n² log n / (4 weakGap q)` gates on random edges give additive error `ε` for two parallel
queries to `U` on every connected graph with `n` sites; on the lollipop whose path has `⌊n / log₂ n⌋` sites, `(1 - δ)`
times this number do not, and they do not give a weak `k`-design with error `ε` for any `k ≥ 2`. -/
def SlowestGraphWeakAdditive : Prop :=
  ∀ (q : ℕ) (ε δ : ℝ), 2 ≤ q → 0 < ε → ε < 1 → 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → ∀ T : ℕ,
      (1 + δ) * ((n : ℝ) ^ 2 * Real.log n / (4 * weakGap q)) ≤ T →
        DiamondLe (randomEdgeLaw q (reW G) T) (fun _ : Fin 2 => .fwd) (2 * ε)) ∧
    ((lollipop n (n / Nat.log 2 n)).Connected ∧
      ∀ T : ℕ, (T : ℝ) ≤ (1 - δ) * ((n : ℝ) ^ 2 * Real.log n / (4 * weakGap q)) →
        ¬ DiamondLe (randomEdgeLaw q (reW (lollipop n (n / Nat.log 2 n))) T) (fun _ : Fin 2 => .fwd) (2 * ε) ∧
        ∀ k : ℕ, 2 ≤ k → ¬ IsWeakDesign (randomEdgeLaw q (reW (lollipop n (n / Nat.log 2 n))) T) k ε)

/-- **Strong 2-designs with relative error on every connected graph.** For fixed `q` and `δ > 0`, once `n` is large: on
every connected graph with `n` sites and `E` edges and for every `ε ≤ 1`,
`(1 + δ) E (2 n log q + log (1/ε)) / weakGap q` gates on random edges give a strong 2-design with relative error `ε`. How
large `n` must be depends on `q` and `δ` only. -/
def StrongRelConnected : Prop :=
  ∀ (q : ℕ) (δ : ℝ), 2 ≤ q → 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ T : ℕ,
      (1 + δ) * ((reE G : ℝ) * (2 * n * Real.log q + Real.log (1 / ε)) / weakGap q) ≤ T →
        IsStrongRelativeDesign (randomEdgeLaw q (reW G) T) 2 ε

/-- **On a lollipop fewer than `(1 - δ) n³ log q / weakGap q` gates are not enough** for strong relative error `ε`, for
any number `k ≥ 2` of queries. The path of the lollipop has `L` sites, `L₀ ≤ L ≤ a n`, where `L₀` and `a > 0` depend on
`q`, `ε` and `δ` only. `ε` may be larger than `1`. -/
def LollipopStrongRelLower : Prop :=
  ∀ (q : ℕ) (ε δ : ℝ), 2 ≤ q → 0 < ε → 0 < δ → ∃ (n₀ L₀ : ℕ) (a : ℝ), 0 < a ∧ ∀ n L : ℕ, n₀ ≤ n → L₀ ≤ L →
    (L : ℝ) ≤ a * n →
      (lollipop n L).Connected ∧
      ∀ T : ℕ, (T : ℝ) ≤ (1 - δ) * ((n : ℝ) ^ 3 * Real.log q / weakGap q) →
        ∀ k : ℕ, 2 ≤ k → ¬ IsStrongRelativeDesign (randomEdgeLaw q (reW (lollipop n L)) T) k ε

/-- **The lollipop is the slowest graph for strong relative error, to leading order.** For fixed `q`, `ε ≤ 1` and
`δ > 0`, once `n` is large: `(1 + δ) n³ log q / weakGap q` gates on random edges give a strong 2-design with relative
error `ε` on every connected graph with `n` sites; on the lollipop whose path has `⌊n / log₂ n⌋` sites, `(1 - δ)` times
this number do not give one, for any number `k ≥ 2` of queries. -/
def SlowestGraphStrongRel : Prop :=
  ∀ (q : ℕ) (ε δ : ℝ), 2 ≤ q → 0 < ε → ε ≤ 1 → 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → ∀ T : ℕ,
      (1 + δ) * ((n : ℝ) ^ 3 * Real.log q / weakGap q) ≤ T →
        IsStrongRelativeDesign (randomEdgeLaw q (reW G) T) 2 ε) ∧
    ((lollipop n (n / Nat.log 2 n)).Connected ∧
      ∀ T : ℕ, (T : ℝ) ≤ (1 - δ) * ((n : ℝ) ^ 3 * Real.log q / weakGap q) →
        ∀ k : ℕ, 2 ≤ k → ¬ IsStrongRelativeDesign (randomEdgeLaw q (reW (lollipop n (n / Nat.log 2 n))) T) k ε)

/-- **Random pairs of qubits, strong relative error.** For fixed `k ≥ 3` and `ε`, once `n` is large: if `T` gates on
independent uniformly random pairs of `n` qubits form a strong `k`-design with relative error `ε`, then
`T ≥ 0.31 k n²`. How large `n` must be depends on `k` and `ε` and is not explicit. -/
def PairsStrongRelLower : Prop :=
  ∀ (k : ℕ) (ε : ℝ), 3 ≤ k → 0 ≤ ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ T : ℕ,
    IsStrongRelativeDesign (randomEdgeLaw 2 (unifW n) T) k ε → 0.31 * k * (n : ℝ) ^ 2 ≤ T

end StrongDesign

end
