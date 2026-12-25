import Designs.Graphs.CompleteTreeStatement
import Designs.Model.TwoQueries.RandomEdgeStatement
import Designs.Model.TwoQueries.Statement
import Designs.Strong.Additive.SecondMoments.Trees.FillStatement
import Designs.Strong.Additive.SecondMoments.Trees.SlowSweeps.Statement
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# Strong 2-designs on complete trees

The complete `d`-ary tree of height `H` has `n = 1 + d + ⋯ + d^H` sites. For random edges the number of gates of a
strong 2-design depends on the degree: below about `q⁴` it is at most `n` times a power of `log n`, and for `d ≥ 8 q⁴`
it is at least `n · exp(c √(log n))`, with `c > 0` for fixed `d`.

* `StrongDesignTreeModerate`: random edges, upper bound for `d` below about `q⁴`, for example `q = 2` and `d ≤ 22`:
  `C n H (log (H + 2))^a log (n/ε)` gates.
* `StrongDesignTree`: random edges, upper bound `100 treeTau q n d H · log (n/ε)` for `d ≥ 200 (q² + 1) H log d`. For
  a fixed degree this allows only finitely many heights.
* `TreeDesignLower`: random edges, `d ≥ 8 q⁴`, lower bound. The experiments make one forward query (`U` or `Uᵀ`) and
  one backward query (`U†` or `Ū`).
* `TreeSlowDesign`: a repeated sweep of the `b`-ary tree of qubits, `b ≥ 17`, needs more than `exp(c √(log n))`
  sweeps.
-/

noncomputable section

namespace StrongDesign

open ApproxDesign (IsStrongDesign randomEdgeLaw)

/-- **Random edges of a tree of moderate degree.** Let `q = 2` and `2 ≤ d ≤ 22`, or `(q² + 1 + d)² < d q⁴`, which
allows `d` up to about `q⁴`. Then `T ≥ C n H (log (H + 2))^a log (n/ε)` uniformly random edges of the complete `d`-ary
tree of height `H ≥ 1` form a strong `ε`-approximate 2-design. `C` and `a` depend only on `q` and `d`. -/
def StrongDesignTreeModerate : Prop :=
  ∀ q d : ℕ, 2 ≤ q → 2 ≤ d → (q = 2 ∧ d ≤ 22) ∨ (q ^ 2 + 1 + d) ^ 2 < d * q ^ 4 →
    ∃ C : ℝ, 0 < C ∧ ∃ a : ℕ,
      ∀ (n H : ℕ) [NeZero q] (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ), IsDaryTree d H root par ht → 1 ≤ H →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ T : ℕ, C * n * H * Real.log (H + 2) ^ a * Real.log (n / ε) ≤ T →
          IsStrongDesign (randomEdgeLaw q (treeW root par) T) 2 ε

/-- The number of gates in the bound of `StrongDesignTree`, up to the factor `100 log (n/ε)`:
`100 · n · H · log(100 n) · V_H` with `V = treeV (treeD q d) (10 d) (106 (H + 2))`. The numbers `V_k` are defined by a
recursion over the height `k` (`Designs/Strong/Additive/SecondMoments/Trees/FillStatement.lean`). In the proof it
bounds the time in which an operator on one site spreads to the whole tree. -/
def treeTau (q n d H : ℕ) : ℝ :=
  100 * n * H * Real.log (100 * n) * treeV (treeD q d) (10 * d) (106 * (H + 2)) H

/-- **Random edges of a tree of large degree.** For `d ≥ 200 (q² + 1) H log d`,
`T ≥ 100 · treeTau q n d H · log (n/ε)` uniformly random edges of the complete `d`-ary tree of height `H ≥ 1` form a
strong `ε`-approximate 2-design. The condition needs a very large degree (for `q = 2` and `H = 1`, `d` above about
`9100`), and it bounds `H` in terms of `d`. -/
def StrongDesignTree : Prop :=
  ∀ (n q d H : ℕ) [NeZero q] (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ),
    IsDaryTree d H root par ht → 2 ≤ q → 1 ≤ H → 2 ≤ d →
    200 * ((q : ℝ) ^ 2 + 1) * H * Real.log d ≤ d →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ T : ℕ,
    100 * treeTau q n d H * Real.log (n / ε) ≤ T →
    IsStrongDesign (randomEdgeLaw q (treeW root par) T) 2 ε

/-- **Random edges of a tree of large degree, lower bound.** Let `d ≥ 8 q⁴`, `m ≥ 1` and `ℓ(ℓ+1)/2 + m ≤ H`. After any
number of gates up to `2^ℓ ⌊(n-1)/(2 p q²)⌋`, with `p = q²/(q² + 1)`, and for every choice of one forward and one
backward query in either order, some two-query experiment has advantage at least `1 - 2/q^(2m)`. So the circuit is not
a strong 2-design with a smaller error. With `ℓ` of order `√H` the number of gates is `n · exp(c √(log n))` for fixed
`d`. -/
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

/-- **Sweeps of the `b`-ary tree of qubits, `b ≥ 17`, are slow.** Let `B` be a list with every edge of the tree once,
in any order. For every error `ε < 1` and every tree of height at least `H₀(b, ε)`, no contiguous part of
`N ≤ exp(c √(log n))` repetitions of `B` is a strong `ε`-approximate `k`-design, for any `k ≥ 2`. The constant `c > 0`
depends only on `b`. -/
def TreeSlowDesign : Prop :=
  ∀ b : ℕ, 17 ≤ b → ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, ε < 1 → ∃ H₀ : ℕ,
    ∀ (n H : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ), IsDaryTree b H root par ht → H₀ ≤ H →
    ∀ B : List (Edge n), IsTreeSweep root par B →
    ∀ (N L : ℕ) (S : Fin L → Edge n), List.ofFn S <:+: (List.replicate N B).flatten →
      (N : ℝ) ≤ Real.exp (c * Real.sqrt (Real.log n)) →
    ∀ k : ℕ, 2 ≤ k → ¬ IsStrongDesign (circuitLaw 2 S) k ε

end StrongKDesign

end
