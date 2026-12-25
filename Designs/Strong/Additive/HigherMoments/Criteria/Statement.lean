import Designs.Model.MiddleWinStatement
import Designs.Model.WindowsStatement
import Results.Constants
import Results.Definitions.Laws

/-!
# Strong `k`-designs for general fixed circuits: statements

This file imports only Mathlib (through the Statement files `Designs/Model/WindowsStatement.lean`,
`Designs/Model/MiddleWinStatement.lean` and those they import) and is part of the audit surface. The proofs are in
`Design.lean`.

The circuit has two halves, each a 2-design seed and a middle part, joined by the cascade lift (`cascadeLift`,
`Designs/KCopies/TwoHalves/Proof.lean`). The middle part has `NarbP n q k g Δ θ` windows, where
`Δ = (q − 1)² / (q² + 1)` is the value of the path gap, and needs a seed of accuracy `etaArbP n q k θ`
(`Designs/Model/MiddleWinStatement.lean`): a pair-removal level costs `⌈(1 + a) log (2 / tmin)⌉₊` windows
(no `log n`), and, when the cells fit, the level rate `a` is at most that of a pinching over `lvlS` disjoint cells of
`lvlM` sites each. The errors of the middle theorem are in the half norm; "strong `k`-design" is
`ApproxDesign.IsStrongDesign` (`Results/Definitions/Designs.lean`) for the law `circuitLaw q S` of the circuit.

The seed accuracy is `etaArbP = min etaArb etaLvl`, where `etaArb` decreases like `1/n` and `etaLvl` does not depend on
`n`. All statements assume `2 ≤ k`.

## Main statements

* `MiddleGSweepGapP`: the middle theorem `MiddleGSweep n q k g (NarbP n q k g ((q − 1)² / (q² + 1))) (etaArbP n q k)`
  for `q ≥ 2`, `k ≥ 2`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign circuitLaw)

/-- **Middle theorem for arbitrary `g`-sweeps with pinched levels.** For `q ≥ 2` and `k ≥ 2`, the
middle theorem (TEX Theorem 7) holds for `g`-sweeps with the count `NarbP n q k g ((q − 1)² / (q² + 1)) θ` and the
seed accuracy `etaArbP n q k θ`. -/
def MiddleGSweepGapP : Prop :=
  ∀ (n q k g : ℕ), 2 ≤ q → 2 ≤ k →
    MiddleGSweep n q k g (NarbP n q k g (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1))) (etaArbP n q k)

end StrongKDesign
