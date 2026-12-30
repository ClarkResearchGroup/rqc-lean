import Designs.Weak.Relative.SecondMoments.SharpWindows.Statement
import Results.Definitions.AdditiveError
import Results.Strong.Relative

/-!
# How many connected blocks make a weak 2-design: every circuit, and mirrored brickwork

A *connected block* is a run of consecutive gates whose graph connects all sites (`IsWindow`); `HasWindows S R IsWindow`
says that the circuit `S` contains `R` disjoint ones. Write `L = log ((q² + 1)/(2q))`; for qubits `1/L ≈ 4.48` and
`1/(2L) ≈ 2.24`. *Mirrored brickwork* fires the two layers `A`, `B` of brickwork in the order `AB|BA|AB|⋯`. It has one
connected block per pair of layers, but every second layer repeats the one before and changes nothing.

| error `ε` | enough for every circuit | needed by mirrored brickwork |
|---|---|---|
| relative | `(log (n/ε) + log (1 + log n))/L + 110` | `log n/L - 28`, for `ε ≤ 1` |
| additive | `(log (n/ε²) + log (1 + log n))/(2L) + 55` | `log n/(2L) - 14`, for `ε ≤ 1` |

So mirrored brickwork needs the most connected blocks of all circuits, to leading order in `n`.

* Relative error: `RelativeDesignSharpWindows` (`Designs/Weak/Relative/SecondMoments/SharpWindows/Statement.lean`) and
  `MirroredBrickworkRelativeLower`. The experiments may be adaptive, but for relative error this makes no difference
  (`RelativeIffMomentOrder` in `Results/Definitions/Equivalence.lean`). `MirroredBrickworkRelativeLowerSharp`
  (`Misc/Designs/BlockEquilibration/WindowsLowerStatement.lean`) has the lower bound `log (n/ε)/L - 30` for even
  `n ≥ 4` and `ε ≥ exp (-n)`.
* Additive error: `AdditiveDesignConnectedBlocks` and `MirroredBrickworkAdditiveLower`. The error is the diamond norm of
  the difference of the two-copy channels (`DiamondLe`), so the two queries to `U` are made in parallel. It is a full
  trace norm, between `0` and `2`, and not half of it.

This file imports only Mathlib, through Statement files and definitions. The proofs are in
`Designs/Weak/ConnectedBlocks/Additive.lean` and `Designs/LowerBounds/MirroredBrickwork/Proof.lean`.
-/

noncomputable section

namespace StrongDesign

open Real
open ApproxDesign (IsRelativeDesign DiamondLe circuitLaw)
open StrongKDesign (chainLayer)

/-- **Mirrored brickwork** on the open chain of `n` sites, in firing order: `R` pairs of brickwork layers `AB|BA|AB|⋯`.
Pair `j` consists of the layers with the parities `s + j` and `s + j + 1`, so `s` decides which layer comes first. -/
def mirroredBrickwork (n s R : ℕ) : List (Edge n) :=
  (List.range R).flatMap fun j => chainLayer n ((s + j) % 2) ++ chainLayer n ((s + j + 1) % 2)

/-- **Mirrored brickwork, relative error.** It has `R` connected blocks, and if it is a weak 2-design with relative
error `ε ≤ 1`, then `R ≥ log n / log ((q² + 1)/(2q)) - 28`. For qubits this is `4.48 log n - 28`. -/
def MirroredBrickworkRelativeLower : Prop :=
  ∀ (n q s R : ℕ) (ε : ℝ), 2 ≤ n → 2 ≤ q → 0 ≤ ε → ε ≤ 1 →
    HasWindows (mirroredBrickwork n s R).get R IsWindow ∧
      (IsRelativeDesign (circuitLaw q (mirroredBrickwork n s R).get) 2 ε →
        log n / log (((q : ℝ) ^ 2 + 1) / (2 * q)) - 28 ≤ R)

/-- **Every circuit, additive error.** A fixed circuit that contains
`R ≥ (log (n/ε²) + log (1 + log n)) / (2 log ((q² + 1)/(2q))) + 55` disjoint connected blocks has additive error at most
`ε` for two parallel queries to `U`. The gates between the blocks are arbitrary. For qubits the coefficient of `log n`
is `2.24`. -/
def AdditiveDesignConnectedBlocks : Prop :=
  ∀ (n q L R : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 → HasWindows S R IsWindow →
    (log (n / ε ^ 2) + log (1 + log n)) / (2 * log (((q : ℝ) ^ 2 + 1) / (2 * q))) + 55 ≤ R →
    DiamondLe (circuitLaw q S) (fun _ : Fin 2 => .fwd) ε

/-- **Mirrored brickwork, additive error.** It has `R` connected blocks, and if its additive error for two parallel
queries to `U` is at most `ε ≤ 1`, then `R ≥ log n / (2 log ((q² + 1)/(2q))) - 14`. For qubits this is
`2.24 log n - 14`. -/
def MirroredBrickworkAdditiveLower : Prop :=
  ∀ (n q s R : ℕ) (ε : ℝ), 2 ≤ n → 2 ≤ q → ε ≤ 1 →
    HasWindows (mirroredBrickwork n s R).get R IsWindow ∧
      (DiamondLe (circuitLaw q (mirroredBrickwork n s R).get) (fun _ : Fin 2 => .fwd) ε →
        log n / (2 * log (((q : ℝ) ^ 2 + 1) / (2 * q))) - 14 ≤ R)

end StrongDesign
