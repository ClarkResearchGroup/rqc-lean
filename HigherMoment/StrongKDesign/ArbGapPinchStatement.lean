import StrongKDesign.ArbStatement
import StrongKDesign.Middle.PathGap
import StrongKDesign.MiddleArbPinchStatement

/-!
# Strong `k`-designs on arbitrary architectures in terms of the path gap, pinched levels: statements

This file imports only Mathlib (through the Statement files `StrongKDesign/ArbStatement.lean`, `StrongKDesign/Middle/PathGap.lean`,
`StrongKDesign/MiddleArbPinchStatement.lean` and those they import) and is part of the audit surface. The proofs are
in `StrongKDesign/ArbGapPinchFree.lean`.

The statements are the path-gap versions of Theorem 9 (`ArbBlocksK`, `ArbWindowsK` of `StrongKDesign/ArbStatement.lean`)
with the middle count
`NarbP n q k g (pathGap q k) θ` (`StrongKDesign/MiddleArbPinchStatement.lean`) in place of the counts `Narb` and `NarbR`
(whose path-gap statements are in `Misc/`) and the seed
accuracy `etaArbP n q k θ` in place of `etaArb n q k θ`: each pair-removal level starts from `log 2 + t/4` instead of
`2 k n log q`, so a level costs `⌈(1 + a) log (2 / tmin)⌉₊` windows (no `log n`), and, when the
cells fit, the level rate `a` is at most that of a pinching over `lvlS` disjoint cells of `lvlM` sites each. All other conventions (`κ = 136`,
`θ = kTheta 136 ε k`, the half norm) are the same; the only assumption that is not arithmetic is `0 < pathGap q k`.

`NarbP ≤ NarbR` (`NarbP_le_NarbR`, `StrongKDesign/MiddleArbPinchConst.lean`), but the seed accuracy is
`etaArbP = min etaArb etaLvl ≤ etaArb`: when `etaLvl < etaArb`, a statement here asks for more accurate seeds than its `R` twin and therefore does not
imply it. `etaArb` decreases like `1/n` and `etaLvl` does not depend on `n`, so this happens for `n` below a
threshold that depends on `q`, `k`, `ε`: at `q = 2`, `ε = 0.01` for `n ≲ 100` when `k = 3` and for `n ≲ 3·10¹⁸`
when `k = 4`. For `k ≤ 1` the denominator of `etaLvl` is `0`, so `etaArbP = 0` and `MiddleGSweepGapP` asks for
exact seeds there; the headlines assume `3 ≤ k`.

## Main statements

* `MiddleGSweepGapP`: the middle theorem `MiddleGSweep n q k g (NarbP n q k g (pathGap q k)) (etaArbP n q k)`
  given `0 < pathGap q k`;
* `ArbBlocksKGapP`, `ArbWindowsKGapP`: Theorem 9 per block and counted in windows, given `0 < pathGap q k`, with
  `NarbP` as the middle count and `etaArbP` as the seed accuracy.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Middle theorem for arbitrary `g`-sweeps with pinched levels, given the path gap.** If `0 < pathGap q k`, the
middle theorem (TEX Theorem 7) holds for `g`-sweeps with the count `NarbP n q k g (pathGap q k) θ` and the seed
accuracy `etaArbP n q k θ`. -/
def MiddleGSweepGapP : Prop :=
  ∀ (n q k g : ℕ), 0 < pathGap q k →
    MiddleGSweep n q k g (NarbP n q k g (pathGap q k)) (etaArbP n q k)

/-- **TEX Theorem 9, per-block inputs, given the path gap, pinched levels.** If `0 < pathGap q k`, a circuit `X`,
`B 0`, …, `B (2k − 4)`, `Y` (in firing order) whose `L` blocks `B (2i)` (`i < k − 1`) have strong 2-error
`≤ kEpsTwo 136 ε k` and `m ≤ etaArbP n q k θ`, and whose `M` blocks `B (2i+1)` (`i < k − 2`) contain
`NarbP n q k g (pathGap q k) θ` disjoint consecutive `g`-sweeps, has strong `k`-error `≤ ε`; `θ = kTheta 136 ε k`. -/
def ArbBlocksKGapP : Prop :=
  ∀ (n q k g : ℕ) (ε : ℝ) (B : ℕ → List (Edge n)) (X Y : List (Edge n)) (M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 3 ≤ k → 0 < ε → ε ≤ 1 → 0 < pathGap q k →
    (∀ i, i < k - 1 → SErrLe (lawAvg (q := q) (B (2 * i)).get) 2 (kEpsTwo 136 ε k) ∧
      MErrLe (q := q) (B (2 * i)).get (etaArbP n q k (kTheta 136 ε k))) →
    (∀ i, i < k - 2 →
      HasWindows (B (2 * i + 1)).get (NarbP n q k g (pathGap q k) (kTheta 136 ε k)) (IsGSweep g)) →
    List.ofFn S = X ++ (List.ofFn fun i : Fin (2 * k - 3) => B i).flatten ++ Y →
    SErrLe (lawAvg (q := q) S) k ε

/-- **TEX Theorem 9, counted in windows, given the path gap, pinched levels.** If `0 < pathGap q k`, every window of
type `P` is a `g`-sweep and `K2Windows n q P R₂` holds, then a schedule with
`R ≥ (k − 1)(R₂(etaArbP n q k θ) + 1) + (k − 2) NarbP n q k g (pathGap q k) θ` disjoint consecutive windows of type
`P` has strong `k`-error `≤ ε`; `θ = kTheta 136 ε k`. -/
def ArbWindowsKGapP : Prop :=
  ∀ (n q k g : ℕ) (P : List (Edge n) → Prop) (R₂ : ℝ → ℝ) (ε : ℝ) (R M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 3 ≤ k → 0 < ε → ε ≤ 1 → 0 < pathGap q k →
    K2Windows n q P R₂ → (∀ B, P B → IsGSweep g B) →
    0 ≤ R₂ (etaArbP n q k (kTheta 136 ε k)) →
    HasWindows S R P →
    ((k : ℝ) - 1) * (R₂ (etaArbP n q k (kTheta 136 ε k)) + 1) +
        ((k : ℝ) - 2) * NarbP n q k g (pathGap q k) (kTheta 136 ε k) ≤ R →
    SErrLe (lawAvg (q := q) S) k ε

end StrongKDesign
