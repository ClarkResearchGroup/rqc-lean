import Designs.TwoCopies.ConnectedBlocks.CircuitDesignStatement
import Misc.Designs.BlockEquilibration.WallCostStatement

/-!
# 1D brickwork circuits form relative-error unitary 2-designs: statement

Audit surface for the circuit form of Corollary 5.4(a) (`BrickworkRatio`), with the explicit
`δ = ((1 + θ^K)^{n-2} - 1) θ^{2(P-K)-1}` for `P` periods (`2P` layers) on `n ≥ 4` sites with `K`
periods of burn-in. `MomentBetween` is the completely positive order of
`Designs/TwoCopies/ConnectedBlocks/CircuitDesignStatement.lean`.

## Main statements

* `BrickworkCircuit`: if `δ < 1`, the second moment of the brickwork circuit lies between
  `(1 - δ)` and `1/(1 - δ)` times the Haar second moment.
* `BrickworkDesign`: if `δ ≤ ε/(1+ε)`, the brickwork circuit is a relative-error `ε`
  approximate unitary 2-design.
-/

namespace BlockEquilibration

/-- The `δ` of `BrickworkRatio`. -/
noncomputable def brickDelta (n : ℕ) (q : ℝ) (P K : ℕ) : ℝ :=
  ((1 + theta q ^ K) ^ (n - 2) - 1) * theta q ^ (2 * (P - K) - 1)

/-- **Circuit form of Corollary 5.4(a)**. -/
def BrickworkCircuit : Prop :=
  ∀ n q P K : ℕ, 4 ≤ n → 2 ≤ q → 1 ≤ K → K < P → brickDelta n q P K < 1 →
    MomentBetween (q := q) (brickwork n (2 * P)) (1 - brickDelta n q P K)
      (1 / (1 - brickDelta n q P K))

/-- **Brickwork 2-designs**: `δ ≤ ε/(1+ε)` gives relative error `ε`. -/
def BrickworkDesign : Prop :=
  ∀ (n q P K : ℕ) (ε : ℝ), 4 ≤ n → 2 ≤ q → 1 ≤ K → K < P → 0 < ε →
    brickDelta n q P K ≤ ε / (1 + ε) →
    MomentBetween (q := q) (brickwork n (2 * P)) (1 - ε) (1 + ε)

end BlockEquilibration
