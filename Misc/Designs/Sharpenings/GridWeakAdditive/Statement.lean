import Designs.Graphs.GridDStatement
import Designs.Model.ErrorStatement
import Designs.Model.WeakStatement
import Misc.Designs.Sharpenings.TorusWeakRel.Statement
import Results.Definitions.DesignVariants
import Results.Definitions.Laws

/-!
# Brickwork on a `D`-dimensional grid, weak error of order two (statements)

This file imports only Mathlib (through the Statement files it imports).

The upper bounds for additive error are for `IsWeakDesign`: all experiments with two queries to `U`, adaptive or in
parallel. The lower bounds already hold for the error against parallel queries, `WeakErrLe`.

* `GridWeakAdditive`: the open grid of side `L` in `D ≥ 2` dimensions, `n = L ^ D` sites. Depth
  `log n / (4 log ((q² + 1)/(2 q)))`, up to terms of order `log (1/ε)` and `log log (n/ε)`, is enough. For qubits the
  leading term is `1.12 log n`. All constants are explicit. The leading coefficient is not claimed to be optimal.
* `TorusWeakAdditiveSharp`: the periodic grid, `D ≥ 2`. The sharp depth is `log n / (2 log (1/b))` for constant error,
  with the decay rate `b` of `TorusWeakRelSharp`: half the depth for relative error. This is an upper bound for `k = 2`
  and a lower bound for every `k ≥ 2`. The value of `b` is not computed; for qubits in two dimensions the numerical
  value `b ≈ 0.403` gives `0.55 log n`.
* `GridWeakAdditiveSharp`: the open grid, every `D ≥ 2`. The sharp depth is `log n / (2 log (1/b))` as on the periodic
  grid, for errors down to a small power of `1/n`. For smaller errors the corners of the grid decide, and the depth is
  not claimed to be optimal. Numerical values for qubits are `b ≈ 0.4032`, `0.4001`, `0.4000` in `D = 2, 3, 4`
  dimensions; they are not part of the theorems.
* `GridWeakRelativeSharp`: the open grid, weak relative error. The sharp depth is `log n / log (1/b)`.
-/

noncomputable section

namespace StrongKDesign

open Real
open StrongDesign (Edge brickwork IsBrickOrder)
open ApproxDesign (IsWeakDesign IsRelativeDesign circuitLaw)

/-- **Weak additive-error 2-designs from brickwork on the open `D`-dimensional grid.** `T` layers of brickwork on the
grid of side `L` in `D ≥ 2` dimensions with independent Haar gates on `U(q²)`, `q ≥ 2`, form a weak 2-design with
additive error `ε ≤ 1` if the two layers of each direction follow each other in the order `σ`,
`T ≥ log (L^D) / (4 log ((q² + 1)/(2 q))) + 10 D log (1/ε) + 500 D³ (1 + log (1 + log (L^D/ε)))`
and `L ≥ 2000 D (1 + log (L^D/ε))²`. The leading term is half the one of `GridWeakRel` for relative error. The last
term is of lower order, but larger than the first unless `n` is astronomically large. -/
def GridWeakAdditive : Prop :=
  ∀ (q D L T : ℕ) (σ : ℕ → Fin D × Fin 2) (ε : ℝ), 2 ≤ q → 2 ≤ D → 0 < ε → ε ≤ 1 →
    IsBrickOrder D σ → (∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) →
    2000 * D * (1 + log ((L : ℝ) ^ D / ε)) ^ 2 ≤ L →
    log ((L : ℝ) ^ D) / (4 * log (((q : ℝ) ^ 2 + 1) / (2 * q))) + 10 * D * log (1 / ε) +
        500 * D ^ 3 * (1 + log (1 + log ((L : ℝ) ^ D / ε))) ≤ T →
      IsWeakDesign (circuitLaw q (brickwork L D T σ).get) 2 ε

/-- **The sharp depth of weak additive-error 2-designs from brickwork on the periodic grid.** The side `L` is even, the
dimension is `D ≥ 2`, `n = L ^ D`, and `σ` is any periodic order of the `2 D` layers in which the two layers of each
direction follow each other. The number `b` is the decay rate per layer of the largest weight that a finite set can
keep.
* Depth `(1 + η) log (n/ε²) / (2 log (1/b))` gives a weak 2-design with additive error `ε`, for every `η > 0` once `L`
  is large, for all `ε ≤ 1` with `log (1/ε) ≤ L ^ (1/3)`.
* For no `k ≥ 2` and no constant `ε < 1` a depth below `(1 - η) log n / (2 log (1/b))` has error at most `ε` against `k`
  parallel queries, once `L` is large.

How large `L` must be is not explicit, and the value of `b` is not computed. -/
def TorusWeakAdditiveSharp : Prop :=
  ∀ (q D : ℕ) (σ : ℕ → Fin D × Fin 2), 2 ≤ q → 2 ≤ D → IsBrickOrder D σ →
    (∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) →
    ∃ b : ℝ, IsDecayRate q σ b ∧ 2 / ((q : ℝ) ^ 2 + 1) ≤ b ∧ b < 1 ∧
      (∀ η : ℝ, 0 < η → ∃ L₀ : ℕ, ∀ (L T : ℕ) (ε : ℝ), L₀ ≤ L → Even L → 0 < ε → ε ≤ 1 → log (1 / ε) ^ 3 ≤ L →
        (1 + η) * (log ((L : ℝ) ^ D / ε ^ 2) / (2 * log (1 / b))) ≤ T →
          IsWeakDesign (circuitLaw q (torusBrickwork L D T σ).get) 2 ε) ∧
      ∀ η ε : ℝ, 0 < η → ε < 1 → ∃ L₀ : ℕ, ∀ L T k : ℕ, L₀ ≤ L → Even L → 2 ≤ k →
        WeakErrLe (lawAvg (q := q) (torusBrickwork L D T σ).get) k ε →
          (1 - η) * (log ((L : ℝ) ^ D) / (2 * log (1 / b))) ≤ T

/-- **The sharp depth of weak additive-error 2-designs from brickwork on the open grid** in `D ≥ 2` dimensions,
`n = L ^ D`. The number `b` is the decay rate of the infinite grid.
* For every `η > 0` depth `(1 + η) log n / (2 log (1/b))` gives a weak 2-design with additive error `ε` once `L` is
  large, for all `ε ≤ 1` with `ε ≥ L ^ (-δ)`, where `δ > 0` depends on `q`, `σ` and `η`.
* For no `k ≥ 2` and no constant `ε < 1` a depth below `(1 - η) log n / (2 log (1/b))` has error at most `ε` against `k`
  parallel queries, once `L` is large. -/
def GridWeakAdditiveSharp : Prop :=
  ∀ (q D : ℕ) (σ : ℕ → Fin D × Fin 2), 2 ≤ q → 2 ≤ D → IsBrickOrder D σ →
    (∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) →
    ∃ b : ℝ, IsDecayRate q σ b ∧ 2 / ((q : ℝ) ^ 2 + 1) ≤ b ∧ b < 1 ∧
      (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ (L T : ℕ) (ε : ℝ), L₀ ≤ L → 0 < ε → ε ≤ 1 →
        log (1 / ε) ≤ δ * log L → (1 + η) * (log ((L : ℝ) ^ D) / (2 * log (1 / b))) ≤ T →
          IsWeakDesign (circuitLaw q (brickwork L D T σ).get) 2 ε) ∧
      ∀ η ε : ℝ, 0 < η → ε < 1 → ∃ L₀ : ℕ, ∀ L T k : ℕ, L₀ ≤ L → 2 ≤ k →
        WeakErrLe (lawAvg (q := q) (brickwork L D T σ).get) k ε →
          (1 - η) * (log ((L : ℝ) ^ D) / (2 * log (1 / b))) ≤ T

/-- **The sharp depth of weak relative-error 2-designs from brickwork on the open grid** in `D ≥ 2` dimensions,
`n = L ^ D`. The number `b` is the decay rate of the infinite grid.
* For every `η > 0` depth `(1 + η) log n / log (1/b)` gives a weak 2-design with relative error `ε` once `L` is large,
  for all `ε ≤ 1` with `ε ≥ L ^ (-δ)`, where `δ > 0` depends on `q`, `σ` and `η`.
* For no `k ≥ 2` a depth below `(1 - η) log (n/ε) / log (1/b)` gives a weak `k`-design with relative error `ε`, once `L`
  is large, for all `ε ≤ 1` with `log (1/ε) ≤ L ^ (1/3)`. -/
def GridWeakRelativeSharp : Prop :=
  ∀ (q D : ℕ) (σ : ℕ → Fin D × Fin 2), 2 ≤ q → 2 ≤ D → IsBrickOrder D σ →
    (∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) →
    ∃ b : ℝ, IsDecayRate q σ b ∧ 2 / ((q : ℝ) ^ 2 + 1) ≤ b ∧ b < 1 ∧
      (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ (L T : ℕ) (ε : ℝ), L₀ ≤ L → 0 < ε → ε ≤ 1 →
        log (1 / ε) ≤ δ * log L → (1 + η) * (log ((L : ℝ) ^ D) / log (1 / b)) ≤ T →
          IsRelativeDesign (circuitLaw q (brickwork L D T σ).get) 2 ε) ∧
      ∀ η : ℝ, 0 < η → ∃ L₀ : ℕ, ∀ (L T k : ℕ) (ε : ℝ), L₀ ≤ L → 2 ≤ k → 0 < ε → ε ≤ 1 →
        log (1 / ε) ^ 3 ≤ L → IsRelativeDesign (circuitLaw q (brickwork L D T σ).get) k ε →
          (1 - η) * (log ((L : ℝ) ^ D / ε) / log (1 / b)) ≤ T

end StrongKDesign

end
