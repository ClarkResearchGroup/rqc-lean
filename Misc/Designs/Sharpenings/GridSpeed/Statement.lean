import Misc.Designs.Sharpenings.BrickworkSpeedStatement
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# Brickwork on the `D`-dimensional grid at the speed of a single particle (statements)

This file imports only Mathlib (through Statement files of `Designs/` and the definitions in `Results/`). It sharpens
`TwoDesignBrickwork` (`Results/Strong/Additive/SecondMoments/Sweeps/Architectures.lean`): the leading term of the
depth is `D L / v` with `v = (q² − 1)/(q² + 1)` (`wallSpeed q`; `5 D L / 3` for qubits) in place of `134 D³ L`.

## Main statements

* `GridSpeedTwoDesign`: depth `D (L / v + 5 √(L Λ) + 3 (24 Λ)^(D+1))` with `Λ = log (2 L^D / ε)` gives a strong
  `ε`-approximate 2-design.
-/

open Real

noncomputable section

namespace StrongDesign

open ApproxDesign (IsStrongDesign circuitLaw)

/-- **Brickwork on the `D`-dimensional grid of side `L`, sharp in `L` up to the speed `v = (q² − 1)/(q² + 1)`.** The
`2 D` types of layers follow each other in any order that repeats with period `2 D`. With `n = L^D` sites and
`Λ = log (2n/ε)`, every depth `T ≥ D (L / v + 5 √(L Λ) + 3 (24 Λ)^(D+1))` gives a strong `ε`-approximate 2-design. -/
def GridSpeedTwoDesign : Prop :=
  ∀ (L D q T M : ℕ) [NeZero q] (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (ε : ℝ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 → IsBrickOrder D σ → List.ofFn S = brickwork L D T σ →
    D * (L / wallSpeed q + 5 * √(L * log (2 * (L : ℝ) ^ D / ε)) + 3 * (24 * log (2 * (L : ℝ) ^ D / ε)) ^ (D + 1)) ≤ T →
    IsStrongDesign (circuitLaw q S) 2 ε

end StrongDesign

end
