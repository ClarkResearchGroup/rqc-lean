import Designs.TwoCopies.ConnectedBlocks.CircuitDesignStatement
import Misc.Designs.BlockEquilibration.WallCostStatement

/-!
# Lower bound on the relative error of 1D brickwork: statements

Audit surface for the lower bound on the relative error of the open 1D brickwork circuit of Haar-random two-site
gates on an even number `n ≥ 4` of sites. Imports only Mathlib (through the other Statement files). The proofs are
in `Misc/Designs/BlockEquilibration/BrickworkLower/`.

The second moment of the circuit acts on labels `x ∈ {±1}^n` by the stochastic matrix `schedKernel`, whose
stationary law on a parity sector is `sectorWeight`. The circuit has exact eigenfunctions made of a single domain
wall: for odd `j < n/2` a sine wave in the wall position, with decay rate `μ_j = (2q/(q²+1)) cos(jπ/n)` per layer.
Their contributions to the return probability of the label `wallState = - + + ⋯ + + -` (antisymmetric at the two
end sites, symmetric elsewhere) are all nonnegative, and the other eigenfunctions contribute a nonnegative amount.

* `wallRate n j q = μ_j`; `wallAmp n j q = A_j`, the exact amplitude at finite `n`;
  `wallSum n q t = ∑_{j odd, j < n/2} A_j μ_j^t`.
* `BrickworkReturnLower`: the return probability of `wallState` after `2P+1` layers, relative to its stationary
  value, is at least `1 + ∑_j A_j μ_j^{2P}`.
* `BrickworkRelErrorLower`: `ε(T) ≥ ∑_j A_j μ_j^{2⌊T/2⌋}` for the relative error `relError` of the label chain.
* `BrickworkCircuitLower`: the same bound for the circuit: if its second moment is at most `c` times the Haar second
  moment in the completely positive order, then `c ≥ 1 + ∑_j A_j μ_j^{2⌊T/2⌋}`.
* `BrickworkDepthLower`: relative error `ε` needs depth
  `T ≥ log(4 (q²-1) cot²(π/n) / ((q²+1) n ε)) / log(1/μ_1)`, that is about
  `log(4 (q²-1) n / (π² (q²+1) ε)) / log((q²+1)/(2q))` for large `n`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

/-- The label `- + + ⋯ + + -`: antisymmetric (`false`) at the two end sites, symmetric (`true`) elsewhere. -/
def wallState (n : ℕ) : Config n := fun i => decide (i.val ≠ 0 ∧ i.val + 1 ≠ n)

/-- `μ_j = (2q/(q²+1)) cos(jπ/n)`, the decay rate per layer of the `j`-th single-wall mode. -/
def wallRate (n j : ℕ) (q : ℝ) : ℝ := 2 * beta q * Real.cos (j * Real.pi / n)

/-- `A_j`, the weight of the `j`-th single-wall mode in the return probability of `wallState`:
`(4/n) cot²(jπ/n) ((q²+1)² - 4q² cos(2jπ/n))² / ((q⁴-1)(q⁴ - 2q² cos(2jπ/n) + 1)) · (qⁿ+1)/(qⁿ-1)`. -/
def wallAmp (n j : ℕ) (q : ℝ) : ℝ :=
  4 / n * (Real.cos (j * Real.pi / n) / Real.sin (j * Real.pi / n)) ^ 2 *
    (((q ^ 2 + 1) ^ 2 - 4 * q ^ 2 * Real.cos (2 * (j * Real.pi / n))) ^ 2 /
      ((q ^ 4 - 1) * (q ^ 4 - 2 * q ^ 2 * Real.cos (2 * (j * Real.pi / n)) + 1))) *
    ((q ^ n + 1) / (q ^ n - 1))

/-- `∑_{j odd, j < n/2} A_j μ_j^t`. -/
def wallSum (n : ℕ) (q : ℝ) (t : ℕ) : ℝ :=
  ∑ j ∈ (range (n / 2)).filter Odd, wallAmp n j q * wallRate n j q ^ t

/-- Return probability of `wallState` after an odd number of brickwork layers. -/
def BrickworkReturnLower : Prop :=
  ∀ (n : ℕ) (q : ℝ) (P : ℕ), Even n → 4 ≤ n → 1 < q →
    1 + wallSum n q (2 * P) ≤
      schedKernel q (brickwork n (2 * P + 1)) (wallState n) (wallState n) / sectorWeight q (wallState n)

/-- Lower bound on the relative error of the label chain, at every depth. -/
def BrickworkRelErrorLower : Prop :=
  ∀ (n : ℕ) (q : ℝ) (T : ℕ), Even n → 4 ≤ n → 1 < q →
    wallSum n q (2 * (T / 2)) ≤ relError q (brickwork n T)

/-- Lower bound for the circuit in the completely positive order, at every depth `T ≥ 1`. -/
def BrickworkCircuitLower : Prop :=
  ∀ (n q T : ℕ) (a c : ℝ), Even n → 4 ≤ n → 2 ≤ q → 1 ≤ T →
    MomentBetween (q := q) (brickwork n T) a c → 1 + wallSum n q (2 * (T / 2)) ≤ c

/-- Depth needed for relative error `ε`. -/
def BrickworkDepthLower : Prop :=
  ∀ (n q T : ℕ) (ε : ℝ), Even n → 4 ≤ n → 2 ≤ q → 1 ≤ T → 0 < ε →
    MomentBetween (q := q) (brickwork n T) (1 - ε) (1 + ε) →
      Real.log (4 * ((q : ℝ) ^ 2 - 1) * (Real.cos (Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 /
        (((q : ℝ) ^ 2 + 1) * n * ε)) / Real.log (1 / wallRate n 1 q) ≤ T

end BlockEquilibration
