import StrongKDesign.ArbStatement
import StrongKDesign.Middle.PathGap
import StrongKDesign.MiddleArbPinchStatement

/-!
# Strong `k`-designs for general fixed circuits in terms of the path gap: statements

This file imports only Mathlib (through the Statement files `StrongKDesign/ArbStatement.lean`,
`StrongKDesign/Middle/PathGap.lean`, `StrongKDesign/MiddleArbPinchStatement.lean` and those they import) and is part of
the audit surface. The proofs are in `StrongKDesign/ArbGapPinchFree.lean`.

The circuit has two halves, each a 2-design seed and a middle part, joined by the cascade lift (`cascadeLift`,
`StrongKDesign/Cascade/Proof.lean`). The middle part has `NarbP n q k g (pathGap q k) θ` windows and needs a seed of
accuracy `etaArbP n q k θ` (`StrongKDesign/MiddleArbPinchStatement.lean`): a pair-removal level costs
`⌈(1 + a) log (2 / tmin)⌉₊` windows (no `log n`), and, when the cells fit, the level rate `a` is at most that of a
pinching over `lvlS` disjoint cells of `lvlM` sites each. All errors are in the half norm. No path-gap hypothesis is
needed (`pathGap_pos`).

The seed accuracy is `etaArbP = min etaArb etaLvl`, where `etaArb` decreases like `1/n` and `etaLvl` does not depend on
`n`. For `k ≤ 1` the denominator of `etaLvl` is `0`, so `etaArbP = 0` and `MiddleGSweepGapP` asks for exact seeds there;
`WindowsKDesign` assumes `2 ≤ k`.

## Main statements

* `MiddleGSweepGapP`: the middle theorem `MiddleGSweep n q k g (NarbP n q k g (pathGap q k)) (etaArbP n q k)`
  for `q ≥ 2`, `k ≥ 1`.
* **`WindowsKDesign`**: a fixed circuit with `2 ⌈R₂⌉ + 2 NarbP` disjoint connected windows, possibly on different
  graphs, is a strong `k`-design.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Middle theorem for arbitrary `g`-sweeps with pinched levels.** For `q ≥ 2` and `k ≥ 1`, the
middle theorem (TEX Theorem 7) holds for `g`-sweeps with the count `NarbP n q k g (pathGap q k) θ` and the seed
accuracy `etaArbP n q k θ`. -/
def MiddleGSweepGapP : Prop :=
  ∀ (n q k g : ℕ), 2 ≤ q → 1 ≤ k →
    MiddleGSweep n q k g (NarbP n q k g (pathGap q k)) (etaArbP n q k)

/-- **Strong `k`-designs for general fixed circuits.** Every window of type `P` is a `g`-sweep, and the `k = 2` input
`K2Windows n q P R₂` holds. Then a schedule with
`R ≥ 2 ⌈R₂ (etaArbP n q k θ)⌉ + 2 NarbP n q k g (pathGap q k) θ` disjoint consecutive windows of type `P` has strong
`k`-error at most `ε`, where `θ = ε² / (8 (2k+1)²)`. The windows may be sweeps of different graphs, and any gates may
fire before, between and after them. -/
def WindowsKDesign : Prop :=
  ∀ (n q k g : ℕ) (P : List (Edge n) → Prop) (R₂ : ℝ → ℝ) (ε : ℝ) (R M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 2 ≤ k → 0 < ε → ε ≤ 1 →
    K2Windows n q P R₂ → (∀ B, P B → IsGSweep g B) → HasWindows S R P →
    2 * ⌈R₂ (etaArbP n q k (ε ^ 2 / (8 * (2 * (k : ℝ) + 1) ^ 2)))⌉₊ +
        2 * NarbP n q k g (pathGap q k) (ε ^ 2 / (8 * (2 * (k : ℝ) + 1) ^ 2)) ≤ R →
    SErrLe (lawAvg (q := q) S) k ε

end StrongKDesign
