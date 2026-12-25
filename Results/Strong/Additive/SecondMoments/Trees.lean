import Designs.Graphs.CompleteTreeStatement
import Designs.Model.TwoQueries.RandomEdgeStatement
import Designs.Model.TwoQueries.Statement
import Designs.Strong.Additive.SecondMoments.Trees.FillStatement
import Designs.Strong.Additive.SecondMoments.Trees.SlowSweeps.Statement
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# Strong 2-designs on complete trees

On a complete `d`-ary tree the number of gates depends on the degree: up to a threshold it is almost linear in the
number of sites, above it is much larger.

* `StrongDesignTreeModerate`: random edges, moderate degree, for example `q = 2` and `d ≤ 22`: `n log n` gates up to
  powers of the height `H` and its logarithm.
* `StrongDesignTree`: random edges, large degree, upper bound (`treeTau`).
* `TreeDesignLower`: random edges, `d ≥ 8 q⁴`, lower bound. The experiments make one forward and one backward query.
* `TreeSlowDesign`: a repeated sweep of the `b`-ary qubit tree, `b ≥ 17`, needs more than `exp(c √(log n))` sweeps.
-/

noncomputable section

namespace StrongDesign

open ApproxDesign (IsStrongDesign randomEdgeLaw)

/-- Strong 2-design from i.i.d. uniform edges of the complete `d`-ary tree of moderate degree. -/
def StrongDesignTreeModerate : Prop :=
  ∀ q d : ℕ, 2 ≤ q → 2 ≤ d → (q = 2 ∧ d ≤ 22) ∨ (q ^ 2 + 1 + d) ^ 2 < d * q ^ 4 →
    ∃ C : ℝ, 0 < C ∧ ∃ a : ℕ,
      ∀ (n H : ℕ) [NeZero q] (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ), IsDaryTree d H root par ht → 1 ≤ H →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ T : ℕ, C * n * H * Real.log (H + 2) ^ a * Real.log (n / ε) ≤ T →
          IsStrongDesign (randomEdgeLaw q (treeW root par) T) 2 ε

/-- The fill time of the complete `d`-ary tree of height `H`, in gates:
`100 · n · H · log(100 n) · V_H` with `V = treeV (treeD q d) (10 d) (106 (H + 2))`. -/
def treeTau (q n d H : ℕ) : ℝ :=
  100 * n * H * Real.log (100 * n) * treeV (treeD q d) (10 * d) (106 * (H + 2)) H

/-- Strong 2-design from i.i.d. uniform edges of the complete `d`-ary tree: for `d ≥ 200 (q² + 1) H log d`,
`T ≥ 100 · treeTau q n d H · log(n/ε)` gates give a strong `ε`-approximate 2-design. -/
def StrongDesignTree : Prop :=
  ∀ (n q d H : ℕ) [NeZero q] (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ),
    IsDaryTree d H root par ht → 2 ≤ q → 1 ≤ H → 2 ≤ d →
    200 * ((q : ℝ) ^ 2 + 1) * H * Real.log d ≤ d →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ T : ℕ,
    100 * treeTau q n d H * Real.log (n / ε) ≤ T →
    IsStrongDesign (randomEdgeLaw q (treeW root par) T) 2 ε

/-- Random edges on the complete `d`-ary tree with `d ≥ 8 q⁴`: after at most `2^ℓ ⌊(n-1)/(2 p q²)⌋` gates, where
`ℓ(ℓ+1)/2 + m ≤ H`, each mixed pair of query types has a two-query experiment with advantage at least
`1 - 2 / q^(2m)`. -/
def TreeDesignLower : Prop :=
  ∀ (n q d H : ℕ) [NeZero q] (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ),
    IsDaryTree d H root par ht → 2 ≤ q → 8 * q ^ 4 ≤ d →
    ∀ (ℓ m : ℕ), 1 ≤ m → ℓ * (ℓ + 1) / 2 + m ≤ H →
    ∀ T : ℕ, T ≤ 2 ^ ℓ * ⌊((n : ℝ) - 1) / (2 * coefP q * (q : ℝ) ^ 2)⌋₊ →
    ∀ Q₁ Q₂ : Query, Q₁.forward ≠ Q₂.forward →
      ∃ x : Experiment n q (Reg n q),
        1 - 2 / (q : ℝ) ^ (2 * m) ≤ annAdvantage (q := q) (treeW root par) T Q₁ Q₂ x

end StrongDesign

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign circuitLaw)

/-- **Fixed sweeps of the `b`-ary qubit tree, `b ≥ 17`, need more than `exp(c √(log n))` sweeps.** -/
def TreeSlowDesign : Prop :=
  ∀ b : ℕ, 17 ≤ b → ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, ε < 1 → ∃ H₀ : ℕ,
    ∀ (n H : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ), IsDaryTree b H root par ht → H₀ ≤ H →
    ∀ B : List (Edge n), IsTreeSweep root par B →
    ∀ (N L : ℕ) (S : Fin L → Edge n), List.ofFn S <:+: (List.replicate N B).flatten →
      (N : ℝ) ≤ Real.exp (c * Real.sqrt (Real.log n)) →
    ∀ k : ℕ, 2 ≤ k → ¬ IsStrongDesign (circuitLaw 2 S) k ε

end StrongKDesign

end
