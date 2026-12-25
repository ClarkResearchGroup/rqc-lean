import Misc.Designs.Sharpenings.BrickworkSpeedStatement
import Results.Definitions.Designs
import Results.Definitions.Laws
import Results.LowerBounds.RelativeError

/-!
# Brickwork on the `D`-dimensional grid at the speed of a single particle (statements)

This file imports only Mathlib (through Statement files of `Designs/` and the definitions in `Results/`). It sharpens
`TwoDesignBrickwork` (`Results/Strong/Additive/SecondMoments/Sweeps/Architectures.lean`): the leading term of the
depth is `D L / v` with `v = (q² − 1)/(q² + 1)` (`wallSpeed q`; `5 D L / 3` for qubits) in place of `134 D³ L`.

## Main statements

* `GridSpeedTwoDesign`: depth `D (L / v + 5 √(L Λ) + 3 (24 Λ)^(D+1))` with `Λ = log (2 L^D / ε)` gives a strong
  `ε`-approximate 2-design.
* `GridSpeedKDesign`: for every `k`, depth `2 D L / v` plus lower-order terms in `L` gives a strong `ε`-approximate
  `k`-design.
* `RelativeGatesLower`, `RelativeDepthLower`: a lower bound for weak 2-designs with relative error, for every circuit.
  Depth `T` needs `T ≥ log (n / (2 (T + 1) ε)) / (2 log (q + 1/q))`. Brickwork on a grid is a special case.
-/

open Real

noncomputable section

namespace StrongDesign

open ApproxDesign (IsStrongDesign IsRelativeDesign circuitLaw)

/-- **Brickwork on the `D`-dimensional grid of side `L`, sharp in `L` up to the speed `v = (q² − 1)/(q² + 1)`.** The
`2 D` types of layers follow each other in any order that repeats with period `2 D`. With `n = L^D` sites and
`Λ = log (2n/ε)`, every depth `T ≥ D (L / v + 5 √(L Λ) + 3 (24 Λ)^(D+1))` gives a strong `ε`-approximate 2-design. -/
def GridSpeedTwoDesign : Prop :=
  ∀ (L D q T M : ℕ) [NeZero q] (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (ε : ℝ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 → IsBrickOrder D σ → List.ofFn S = brickwork L D T σ →
    D * (L / wallSpeed q + 5 * √(L * log (2 * (L : ℝ) ^ D / ε)) + 3 * (24 * log (2 * (L : ℝ) ^ D / ε)) ^ (D + 1)) ≤ T →
    IsStrongDesign (circuitLaw q S) 2 ε

/-- **Brickwork on the `D`-dimensional grid of side `L`, every `k ≥ 2`.** With `n = L^D` sites, `ℓ = log (2nk/ε)` and
`v = (q² − 1)/(q² + 1)`, every depth `T ≥ 2 D L / v + C (√(L ℓ) + ℓ^(D+1) + k log(2k) ℓ)` gives a strong
`ε`-approximate `k`-design. `C` depends only on `q` and `D`. -/
def GridSpeedKDesign : Prop :=
  ∀ (q D : ℕ), 2 ≤ q → 1 ≤ D → ∃ C : ℝ, 0 < C ∧
    ∀ (k L T M : ℕ) (ε : ℝ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)),
      2 ≤ k → 2 ≤ L → 0 < ε → ε ≤ 1 → IsBrickOrder D σ → List.ofFn S = brickwork L D T σ →
      2 * D * L / wallSpeed q + C * (√(L * log (2 * (L : ℝ) ^ D * k / ε)) + log (2 * (L : ℝ) ^ D * k / ε) ^ (D + 1) +
        k * log (2 * k) * log (2 * (L : ℝ) ^ D * k / ε)) ≤ T →
      IsStrongDesign (circuitLaw q S) k ε

/-- **Lower bound for weak relative error, every circuit.** If a circuit with at most `d ≤ n − 2` gates at each site is
a weak 2-design with relative error `ε`, then `n ≤ 2 (d + 1) ε (q + 1/q)^(2d)`. -/
def RelativeGatesLower : Prop :=
  ∀ (n q M d : ℕ) (S : Fin M → Edge n) (ε : ℝ), 2 ≤ q → d + 2 ≤ n →
    (∀ v, StrongKDesign.siteGates v (List.ofFn S) ≤ d) → IsRelativeDesign (circuitLaw q S) 2 ε →
    (n : ℝ) ≤ 2 * (d + 1) * ε * ((q : ℝ) + 1 / q) ^ (2 * d)

/-- **The same bound for the depth**: a circuit of `T ≤ n − 2` layers of disjoint gates that is a weak 2-design with
relative error `ε` has `T ≥ log (n / (2 (T + 1) ε)) / (2 log (q + 1/q))`. -/
def RelativeDepthLower : Prop :=
  ∀ (n q M T : ℕ) (S : Fin M → Edge n) (ε : ℝ), 2 ≤ q → T + 2 ≤ n → 0 < ε → IsLayered S T →
    IsRelativeDesign (circuitLaw q S) 2 ε → log (n / (2 * (T + 1) * ε)) / (2 * log ((q : ℝ) + 1 / q)) ≤ T

end StrongDesign

end
