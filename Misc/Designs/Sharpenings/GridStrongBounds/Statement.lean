import Designs.Graphs.GridDStatement
import Results.Definitions.Designs
import Results.Definitions.DesignVariants
import Results.Definitions.Laws
import Results.LowerBounds.RelativeError

/-!
# Brickwork on a `D`-dimensional grid, strong error: bounds with explicit constants (statements)

This file imports only Mathlib (through Statement files of `Designs/` and the definitions in `Results/`). The grid has
side `L`, `n = L ^ D` sites and an open boundary. The `2 D` types of layers follow each other in any order that repeats
with period `2 D`.

* `GridStrongAddFrontLower`: strong additive error stays close to `1` up to the depth `c D L` for every `c` with
  `c log (2 q²/(q² + 1) cosh s) < s` for some `s > 0`. For qubits `c = 1.13` is allowed (`s = log 4` gives every
  `c < log 4 / log (17/5) = 1.1328…`). The light cone gives only `c < 1`.
* `GridStrongRelBounds`: strong relative error, for all sizes. Depth `(2 n log q + log (2/ε)) / log ((q² + 1)/(2 q)) + 3 D`
  is sufficient for `k = 2`, and depth `2 ((n − 1) log q² − log (1 + ε)) / log (q² + 1) − 2 D` is necessary for every
  `k ≥ 2`.
* `GridStrongRelQubits`: the same for qubits and large grids: `6.22 n` layers suffice, `1.72 n` layers do not.
* `GridStrongRelLargeQ`: for `q → ∞` the necessary and the sufficient depth both approach `2 n`.
-/

noncomputable section

namespace StrongKDesign

open Real
open StrongDesign (brickwork IsBrickOrder)
open ApproxDesign (IsStrongDesign IsStrongRelativeDesign circuitLaw)

/-- **Strong additive error, lower bound on the depth**, any dimension `D ≥ 1`. Let `s > 0` and
`c log (2 q²/(q² + 1) cosh s) < s`. On large grids brickwork of depth `T ≤ c D L` is not a strong `k`-design with error
`1 - δ`, for any `k ≥ 2`. For qubits this holds with `c = 1.13`. -/
def GridStrongAddFrontLower : Prop :=
  (∀ (q D : ℕ) (σ : ℕ → Fin D × Fin 2) (s c δ : ℝ), 2 ≤ q → 1 ≤ D → IsBrickOrder D σ → 0 < s → 0 ≤ c →
    c * log (2 * (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * cosh s) < s → 0 < δ →
      ∃ L₀ : ℕ, ∀ L T k : ℕ, L₀ ≤ L → 2 ≤ k → (T : ℝ) ≤ c * D * L →
        ¬ IsStrongDesign (circuitLaw q (brickwork L D T σ).get) k (1 - δ)) ∧
  ∀ (D : ℕ) (σ : ℕ → Fin D × Fin 2) (δ : ℝ), 1 ≤ D → IsBrickOrder D σ → 0 < δ →
    ∃ L₀ : ℕ, ∀ L T k : ℕ, L₀ ≤ L → 2 ≤ k → (T : ℝ) ≤ 1.13 * D * L →
      ¬ IsStrongDesign (circuitLaw 2 (brickwork L D T σ).get) k (1 - δ)

/-- **Strong relative error, both bounds on the depth**, any dimension `D ≥ 1`, all sizes. Lower bound: if brickwork of
depth `T` is a strong `k`-design with relative error `ε`, `k ≥ 2`, then
`T ≥ 2 ((n − 1) log q² − log (1 + ε)) / log (q² + 1) − 2 D` (a corner of the grid has a gate in only half of the
layers). Upper bound, for side `L ≥ 3 D − 1`: depth `T ≥ (2 n log q + log (2/ε)) / log ((q² + 1)/(2 q)) + 3 D` gives a
strong 2-design with relative error `ε`. -/
def GridStrongRelBounds : Prop :=
  ∀ (q D L : ℕ) (σ : ℕ → Fin D × Fin 2), 2 ≤ q → 1 ≤ D → 2 ≤ L → IsBrickOrder D σ →
    (∀ (T k : ℕ) (ε : ℝ), 2 ≤ k → 0 < ε →
      IsStrongRelativeDesign (circuitLaw q (brickwork L D T σ).get) k ε →
        2 * mixedGateBound (L ^ D) q (1 + ε) - 2 * D ≤ T) ∧
    (3 * D ≤ L + 1 → ∀ (T : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      (2 * (L : ℝ) ^ D * log q + log (2 / ε)) / log (((q : ℝ) ^ 2 + 1) / (2 * q)) + 3 * D ≤ T →
        IsStrongRelativeDesign (circuitLaw q (brickwork L D T σ).get) 2 ε)

/-- **Strong relative error, qubits.** On large grids `6.22 n` layers give a strong 2-design with relative error `ε`,
and `1.72 n` layers do not give a strong `k`-design with relative error `ε`, for any `k ≥ 2`. The numbers are
`2 log 2 / log (5/4) = 6.2126…` and `2 log 4 / log 5 = 1.7227…`. -/
def GridStrongRelQubits : Prop :=
  ∀ (D : ℕ) (σ : ℕ → Fin D × Fin 2) (ε : ℝ), 1 ≤ D → IsBrickOrder D σ → 0 < ε → ε ≤ 1 →
    ∃ L₀ : ℕ, ∀ L T : ℕ, L₀ ≤ L →
      (6.22 * (L : ℝ) ^ D ≤ T → IsStrongRelativeDesign (circuitLaw 2 (brickwork L D T σ).get) 2 ε) ∧
      ((T : ℝ) ≤ 1.72 * (L : ℝ) ^ D → ∀ k : ℕ, 2 ≤ k →
        ¬ IsStrongRelativeDesign (circuitLaw 2 (brickwork L D T σ).get) k ε)

/-- **Strong relative error, large local dimension**: the depth approaches `2 n`, for every dimension `D ≥ 1`. If
`q ≥ q₀(δ)`, then on large grids `(2 + δ) n` layers give a strong 2-design with relative error `ε`, and `(2 - δ) n`
layers do not give a strong `k`-design with relative error `ε`, for any `k ≥ 2`. The size of the grid does not depend
on `q`. -/
def GridStrongRelLargeQ : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ q₀ : ℕ, ∀ (D : ℕ) (σ : ℕ → Fin D × Fin 2) (ε : ℝ), 1 ≤ D → IsBrickOrder D σ → 0 < ε → ε ≤ 1 →
    ∃ L₀ : ℕ, ∀ q L T : ℕ, q₀ ≤ q → L₀ ≤ L →
      ((2 + δ) * (L : ℝ) ^ D ≤ T → IsStrongRelativeDesign (circuitLaw q (brickwork L D T σ).get) 2 ε) ∧
      ((T : ℝ) ≤ (2 - δ) * (L : ℝ) ^ D → ∀ k : ℕ, 2 ≤ k →
        ¬ IsStrongRelativeDesign (circuitLaw q (brickwork L D T σ).get) k ε)

end StrongKDesign

end
