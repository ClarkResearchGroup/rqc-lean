import Designs.Graphs.GridDStatement
import Results.Definitions.AdditiveError
import Results.Definitions.Laws

/-!
# Grid brickwork in `D ≥ 2` dimensions, weak error, three copies: statements

Brickwork on the `L × ⋯ × L` grid in `D ≥ 2` dimensions, `n = L ^ D` sites. The layer order `σ` has period `2 D`, and the
two layers of one direction follow each other. The statements are for `k` copies with `q ≥ 3`, or for `k ≤ 3` copies of
qubits. Up to terms of order `log (1/ε) + log log (n/ε)`, whose constant depends on `q`, `D` and `k`, the depth is

* `log n / log ((q² + 1)/(2q))` for relative error `ε`: `4.482 log n` for qubits;
* half of it for additive error `ε` with parallel queries: `2.241 log n` for qubits.

## Main statements

* `GridWeakRelK`, `GridWeakAddK`: these two bounds, for every grid whose side is at least a constant times
  `(1 + log (n/ε))²`.
* `GridWeakThird`: three copies of qubits, `D ≥ 2` and fixed `ε`. For all large `L`, `4.75 log n` layers give relative error
  `ε`, and `2.38 log n` layers give additive error `ε`.
-/

noncomputable section

namespace StrongKDesign

open Real
open StrongDesign (brickwork IsBrickOrder)
open ApproxDesign (IsRelativeDesign DiamondLe circuitLaw)

/-- **Grid brickwork, relative error, `k` copies** (`q ≥ 3`, or `q = 2` and `k ≤ 3`). There is a constant `C`, which
depends on `q`, `D` and `k`, such that `log n / log ((q² + 1)/(2q)) + C (1 + log (1/ε) + log (1 + log (n/ε)))` layers form a
`k`-design with relative error `ε`, if the side `L` is at least `C (1 + log (n/ε))²`, `n = L ^ D`. -/
def GridWeakRelK : Prop :=
  ∀ q D k : ℕ, 2 ≤ D → 1 ≤ k → (3 ≤ q ∨ q = 2 ∧ k ≤ 3) → ∃ C : ℝ, 0 < C ∧
    ∀ (L T : ℕ) (σ : ℕ → Fin D × Fin 2) (ε : ℝ), 0 < ε → ε ≤ 1 →
      IsBrickOrder D σ → (∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) →
      C * (1 + log ((L : ℝ) ^ D / ε)) ^ 2 ≤ L →
      log ((L : ℝ) ^ D) / log (((q : ℝ) ^ 2 + 1) / (2 * q)) +
          C * (1 + log (1 / ε) + log (1 + log ((L : ℝ) ^ D / ε))) ≤ T →
        IsRelativeDesign (circuitLaw q (brickwork L D T σ).get) k ε

/-- **Grid brickwork, additive error for parallel queries, `k` copies** (`q ≥ 3`, or `q = 2` and `k ≤ 3`): half the
coefficient of `log n` of `GridWeakRelK`. The error is the diamond norm of the difference of the `k`-copy channels. -/
def GridWeakAddK : Prop :=
  ∀ q D k : ℕ, 2 ≤ D → 1 ≤ k → (3 ≤ q ∨ q = 2 ∧ k ≤ 3) → ∃ C : ℝ, 0 < C ∧
    ∀ (L T : ℕ) (σ : ℕ → Fin D × Fin 2) (ε : ℝ), 0 < ε → ε ≤ 1 →
      IsBrickOrder D σ → (∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) →
      C * (1 + log ((L : ℝ) ^ D / ε)) ^ 2 ≤ L →
      log ((L : ℝ) ^ D) / (2 * log (((q : ℝ) ^ 2 + 1) / (2 * q))) +
          C * (1 + log (1 / ε) + log (1 + log ((L : ℝ) ^ D / ε))) ≤ T →
        DiamondLe (circuitLaw q (brickwork L D T σ).get) (fun _ : Fin k => .fwd) ε

/-- **Three copies of qubits on grids in `D ≥ 2` dimensions, leading order.** For fixed `D` and `ε` and all large `L`,
`4.75 log n` layers of brickwork form a 3-design with relative error `ε`, and `2.38 log n` layers one with additive error
`ε` for parallel queries, `n = L ^ D`. -/
def GridWeakThird : Prop :=
  ∀ (D : ℕ) (ε : ℝ), 2 ≤ D → 0 < ε → ε ≤ 1 → ∃ L₀ : ℕ, ∀ (L T : ℕ) (σ : ℕ → Fin D × Fin 2), L₀ ≤ L →
    IsBrickOrder D σ → (∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) →
      (4.75 * log ((L : ℝ) ^ D) ≤ T → IsRelativeDesign (circuitLaw 2 (brickwork L D T σ).get) 3 ε) ∧
      (2.38 * log ((L : ℝ) ^ D) ≤ T → DiamondLe (circuitLaw 2 (brickwork L D T σ).get) (fun _ : Fin 3 => .fwd) ε)

end StrongKDesign

end
