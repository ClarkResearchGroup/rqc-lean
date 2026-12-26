import Designs.Model.RandomScheduleStatement
import Designs.Model.RelativeErrorStatement
import Designs.Model.TwoQueries.LightConeStatement
import Results.Definitions.DesignVariants
import Results.Definitions.Designs
import Results.Definitions.Laws
import Results.Definitions.ScheduleLaw
import Results.Strong.Relative

/-!
# Strong designs on the open chain need linear depth: the constants

The circuits have `T` layers of disjoint gates, and every gate acts on two neighbouring sites of the open chain of `n`
sites. The schedule may be fixed or random, and bonds may be left out. Brickwork (`chainBrickwork`) is a special case.

* `ChainDepthLower`, `BrickworkDepthLower`: strong additive error `ε < 3/4` needs
  `T ≥ ((q² + 1)/(q² − 1)) n − O(√n)` layers, that is `1.67 n` for qubits.
* `ChainRelDepthLower`, `BrickworkRelDepthLower`: strong relative error `ε ≤ 1` needs
  `T ≥ (1 − o(1)) 2 n log q / log ((q² + 1)/(2q))` layers, that is `6.21 n` for qubits. At `k = 2` this is the main term
  of the upper bound `BrickworkRelDesign` (`Results/Strong/Relative.lean`). `ChainRelLower` is the bound for finite `n`.

The bounds do not grow with `k`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign IsStrongRelativeDesign scheduleLaw circuitLaw)

/-- Every gate of the list acts on two neighbouring sites of the open chain, in either order. -/
def OnChain {n : ℕ} (S : List (Edge n)) : Prop :=
  ∀ e ∈ S, e.1.1.val + 1 = e.1.2.val ∨ e.1.2.val + 1 = e.1.1.val

/-- **Depth of strong designs on the open chain, additive error.** If a circuit of `T` layers of disjoint
nearest-neighbour gates, with a fixed or random schedule, is a strong `k`-design with additive error `ε < 3/4`, `k ≥ 2`,
then `v T ≥ (n − 1) − √(2 (n − 1) log (1/(3/4 − ε)) / v)`, where `v = (q² − 1)/(q² + 1)`. -/
def ChainDepthLower : Prop :=
  ∀ (n q k T : ℕ) (X : RandomSchedule n) (ε : ℝ), 2 ≤ n → 2 ≤ q → 2 ≤ k → 0 ≤ ε → ε < 3 / 4 →
    (∀ ω, IsLayered (X.sched ω).get T ∧ OnChain (X.sched ω)) →
    IsStrongDesign (scheduleLaw q X) k ε →
      ((n : ℝ) - 1) - Real.sqrt (2 * ((n : ℝ) - 1) * Real.log (1 / (3 / 4 - ε)) *
          (((q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1))) ≤
        ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) * T

/-- **Depth of one-dimensional brickwork, strong additive error.** `ChainDepthLower` for `T` layers of brickwork, with
either type of first layer. -/
def BrickworkDepthLower : Prop :=
  ∀ (n q k s T : ℕ) (ε : ℝ), 2 ≤ n → 2 ≤ q → 2 ≤ k → 0 ≤ ε → ε < 3 / 4 →
    IsStrongDesign (circuitLaw q (chainBrickwork n s T).get) k ε →
      ((n : ℝ) - 1) - Real.sqrt (2 * ((n : ℝ) - 1) * Real.log (1 / (3 / 4 - ε)) *
          (((q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1))) ≤
        ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) * T

/-- **Relative error on the open chain, finite form** with a free parameter `N`. For a circuit of `T` layers of disjoint
nearest-neighbour gates, with a fixed or random schedule, let the channel of one copy of `U` and one of `Ū` be at most `C`
times that of Haar. Then `q^(2n) sin(π/N) (2q/(q² + 1) cos(π/N))^T ≤ C q^N`. A strong `k`-design with relative error `ε`,
`k ≥ 2`, satisfies the hypothesis with `C = 1 + ε`. -/
def ChainRelLower : Prop :=
  ∀ (n q T N : ℕ) (X : RandomSchedule n) (C : ℝ), 1 ≤ n → 2 ≤ q → 2 ≤ N → 0 ≤ C →
    (∀ ω, IsLayered (X.sched ω).get T ∧ OnChain (X.sched ω)) →
    SecRelUpper (randLaw q X) 1 1 C →
      (q : ℝ) ^ (2 * n) * Real.sin (Real.pi / N) *
          (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) * Real.cos (Real.pi / N)) ^ T ≤ C * (q : ℝ) ^ N

/-- **Depth of strong designs on the open chain, relative error.** For every `δ > 0` and all large `n`, a circuit of
`T` layers of disjoint nearest-neighbour gates, with a fixed or random schedule, that is a strong `k`-design with relative
error `ε ≤ 1`, `k ≥ 2`, has `T ≥ (1 − δ) 2 n log q / log ((q² + 1)/(2q))`. How large `n` must be depends on `q` and `δ`
only. -/
def ChainRelDepthLower : Prop :=
  ∀ (q : ℕ) (δ : ℝ), 2 ≤ q → 0 < δ → ∃ n₀ : ℕ, ∀ (n k T : ℕ) (X : RandomSchedule n) (ε : ℝ),
    n₀ ≤ n → 2 ≤ k → 0 ≤ ε → ε ≤ 1 →
    (∀ ω, IsLayered (X.sched ω).get T ∧ OnChain (X.sched ω)) →
    IsStrongRelativeDesign (scheduleLaw q X) k ε →
      (1 - δ) * (2 * (n : ℝ) * Real.log q / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))) ≤ T

/-- **Depth of one-dimensional brickwork, strong relative error.** `ChainRelDepthLower` for `T` layers of brickwork, with
either type of first layer. -/
def BrickworkRelDepthLower : Prop :=
  ∀ (q : ℕ) (δ : ℝ), 2 ≤ q → 0 < δ → ∃ n₀ : ℕ, ∀ (n k s T : ℕ) (ε : ℝ),
    n₀ ≤ n → 2 ≤ k → 0 ≤ ε → ε ≤ 1 →
    IsStrongRelativeDesign (circuitLaw q (chainBrickwork n s T).get) k ε →
      (1 - δ) * (2 * (n : ℝ) * Real.log q / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))) ≤ T

end StrongKDesign

end
