import ApproxDesign.LawStatement
import StrongKDesign.ArbStatement
import StrongKDesign.MiddleArbPinchStatement

/-!
# Strong `k`-designs for general fixed circuits: statements

This file imports only Mathlib (through the Statement files `StrongKDesign/ArbStatement.lean`,
`StrongKDesign/MiddleArbPinchStatement.lean` and those they import) and is part of the audit surface. The proofs are in
`StrongKDesign/ArbGapPinchFree.lean`.

The circuit has two halves, each a 2-design seed and a middle part, joined by the cascade lift (`cascadeLift`,
`StrongKDesign/Cascade/Proof.lean`). The middle part has `NarbP n q k g Δ θ` windows, where
`Δ = (q − 1)² / (q² + 1)` is the value of the path gap, and needs a seed of accuracy `etaArbP n q k θ`
(`StrongKDesign/MiddleArbPinchStatement.lean`): a pair-removal level costs `⌈(1 + a) log (2 / tmin)⌉₊` windows
(no `log n`), and, when the cells fit, the level rate `a` is at most that of a pinching over `lvlS` disjoint cells of
`lvlM` sites each. The errors of the middle theorem are in the half norm; "strong `k`-design" is
`ApproxDesign.IsStrongDesign` (`ApproxDesign/Statement.lean`) for the law `circuitLaw q S` of the circuit.

The seed accuracy is `etaArbP = min etaArb etaLvl`, where `etaArb` decreases like `1/n` and `etaLvl` does not depend on
`n`. All statements assume `2 ≤ k`.

## Main statements

* `MiddleGSweepGapP`: the middle theorem `MiddleGSweep n q k g (NarbP n q k g ((q − 1)² / (q² + 1))) (etaArbP n q k)`
  for `q ≥ 2`, `k ≥ 2`.
* **`WindowsKDesign`**: a fixed circuit with `2 ⌈R₂⌉ + 2 NarbP` disjoint connected windows, possibly on different
  graphs, is a strong `k`-design.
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

/-- **Strong `k`-designs for general fixed circuits.** Every window of type `P` is a `g`-sweep, and the `k = 2` input
`K2Windows n q P R₂` holds. Then a schedule with
`R ≥ 2 ⌈R₂ (etaArbP n q k θ)⌉ + 2 NarbP n q k g ((q − 1)² / (q² + 1)) θ` disjoint consecutive windows of type `P`
is a strong `ε`-approximate `k`-design, where `θ = ε² / (8 (2k+1)²)`. The windows may be sweeps of different graphs, and
any gates may fire before, between and after them. -/
def WindowsKDesign : Prop :=
  ∀ (n q k g : ℕ) (P : List (Edge n) → Prop) (R₂ : ℝ → ℝ) (ε : ℝ) (R M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 2 ≤ k → 0 < ε → ε ≤ 1 →
    K2Windows n q P R₂ → (∀ B, P B → IsGSweep g B) → HasWindows S R P →
    2 * ⌈R₂ (etaArbP n q k (ε ^ 2 / (8 * (2 * (k : ℝ) + 1) ^ 2)))⌉₊ +
        2 * NarbP n q k g (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1))
          (ε ^ 2 / (8 * (2 * (k : ℝ) + 1) ^ 2)) ≤ R →
    IsStrongDesign (circuitLaw q S) k ε

end StrongKDesign
