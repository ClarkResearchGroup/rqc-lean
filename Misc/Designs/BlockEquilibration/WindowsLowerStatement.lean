import Designs.Weak.ConnectedBlocks.Statement

/-!
# The number of connected blocks that mirrored brickwork needs, with the error: statements

Audit surface for the lower bounds that belong to `StrongDesign.RelativeDesignSharpWindows`
(`Designs/Weak/Relative/SecondMoments/SharpWindows/Statement.lean`). They are about `mirroredBrickwork`
(`Designs/Weak/ConnectedBlocks/Statement.lean`): the brickwork layers `A` and `B` in the order `AB|BA|AB|⋯`, with one
connected block per pair of layers. The proofs are in `Misc/Designs/BlockEquilibration/Quantum/WindowsLower.lean`. This
file imports only Mathlib (through the Statement files and definitions it imports).

## Main statements

* `MirroredBrickworkRelativeLowerSharp`: for even `n ≥ 4` and `ε ≥ exp (-n)`, mirrored brickwork with `R` connected
  blocks is a weak 2-design with relative error `ε` only if `R ≥ log (n/ε) / log ((q² + 1)/(2q)) - 30`.
* `MirroredBrickworkRelativeLowerAll`: the same for every `ε > 0`, with the `n`-dependent rate
  `log ((q² + 1)/(2q cos(π/n)))` and the additive constant `2`.

`MirroredBrickworkRelativeLower` (`Designs/Weak/ConnectedBlocks/Statement.lean`) has no condition on the parity of `n`,
but its lower bound does not grow with `1/ε`.
-/

noncomputable section

namespace StrongDesign

open Real
open ApproxDesign (IsRelativeDesign circuitLaw)

/-- **Mirrored brickwork needs `log (n/ε) / log ((q² + 1)/(2q)) - 30` connected blocks** to be a weak 2-design with
relative error `ε`, for even `n ≥ 4`, every `q ≥ 2` and every `ε ≥ exp (-n)`. For qubits this is `4.48 log (n/ε) - 30`.
So the coefficient of `log (n/ε)` in `RelativeDesignSharpWindows` cannot be lowered.

`MirroredBrickworkRelativeLowerAll` covers every `ε > 0`. Its rate depends on `n`, and this cannot be avoided: for fixed
`n` and `ε → 0`, every circuit needs only `log (1/ε) / log ((q² + 1)/(2q cos(π/n)))` connected blocks, up to a constant
that depends on `n` and `q` (`TwoCopyWindowProductGap` in `Results/SpectralGap.lean`). -/
def MirroredBrickworkRelativeLowerSharp : Prop :=
  ∀ (n q s R : ℕ) (ε : ℝ), Even n → 4 ≤ n → 2 ≤ q → exp (-(n : ℝ)) ≤ ε →
    IsRelativeDesign (circuitLaw q (mirroredBrickwork n s R).get) 2 ε →
      log (n / ε) / log (((q : ℝ) ^ 2 + 1) / (2 * q)) - 30 ≤ R

/-- **The lower bound for every `ε > 0`.** Mirrored brickwork needs
`log (n/(10 ε)) / log ((q² + 1)/(2q cos(π/n))) - 2` connected blocks to be a weak 2-design with relative error `ε`, for
even `n ≥ 4` and every `q ≥ 2`. -/
def MirroredBrickworkRelativeLowerAll : Prop :=
  ∀ (n q s R : ℕ) (ε : ℝ), Even n → 4 ≤ n → 2 ≤ q → 0 < ε →
    IsRelativeDesign (circuitLaw q (mirroredBrickwork n s R).get) 2 ε →
      log (n / (10 * ε)) / log (((q : ℝ) ^ 2 + 1) / (2 * q * cos (π / n))) - 2 ≤ R

end StrongDesign
