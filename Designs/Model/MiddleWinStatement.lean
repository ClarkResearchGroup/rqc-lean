import Designs.Constants.RoutedSweepStatement
import Designs.Model.MiddleStatement

/-!
# Explicit constants of the middle theorem for arbitrary `g`-sweeps, pinched levels: definitions

This file imports only Mathlib (through the Statement files `Designs/Constants/RoutedSweepStatement.lean` and
`MiddleStatement.lean`) and is part of the audit surface. It defines the count `NarbP` of the middle theorem for
arbitrary `g`-sweep schedules in which each pair-removal level starts from the value `log 2 + t/4` instead of
`2 k n log q`, so that a level costs `⌈(1 + a) log (2 / tmin)⌉₊` windows (no `log n`), and, when the cells
fit, the level rate `a = min lvlAc arbA0R` is at most the rate `lvlAc` of a pinching over `lvlS` disjoint cells of
`lvlM` sites each, which does not depend on `n` or `θ`.

## Definitions

* `lvlM q k`: sites per cell, the least `m ≥ 2` with `(32 P)^P ≤ q^(2m)`, `P = ⌊k²/4⌋` (the body of `witM1`);
* `lvlS k θ = ⌈log₁₆ (8 / tmin²)⌉₊`: cells per level;
* `lvlK q k Δ = (2 log 4 + 4 lvlM k log q)/Δ + 4/(lvlM − 1)`: block constant of one cell;
* `lvlAc = 66 · lvlK · arbPsweep`: level rate with cell pinching;
* `lvlA`: `min lvlAc arbA0R` if `lvlS · lvlM ≤ n`, else `arbA0R`;
* `lvlN a k θ = ⌈(1 + a) log (2 / tmin)⌉₊`, `arbNlvlP = lvlN lvlA`: windows per level;
* **`NarbP n q k g Δ θ = arbNordR + midJ k · arbNlvlP`**;
* `etaLvl k θ = tmin² / (8 (2P)^lvlS)`, `etaArbP = min etaArb etaLvl`: seed accuracy;
* `MiddleWinAt`: the middle conclusion for a window class at one `θ` (the inner body of `MiddleGSweep`).

The levels are covered in three regimes of `n`: if `n < 2 arbEll`, all sectors are within `tmin/2` after `arbNordR`
windows; if `2 arbEll ≤ n` and `lvlS · lvlM ≤ n`, the levels use the cell pinching (or the region twirl when its
rate is smaller); otherwise the levels use the region twirl over the first `2 arbEll` positions of a window.
`NarbP` is at most the count `NarbR` without pinching (`NarbP_le_NarbR`,
`Misc/Designs/StrongKDesign/MiddleArbPinchConst.lean`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- Sites per cell of a pair-removal level: the least `m ≥ 2` with `(32 P)^P ≤ q^(2m)`, `P = ⌊k²/4⌋`. -/
def lvlM (q k : ℕ) : ℕ := max 2 ((Nat.clog q ((32 * (k ^ 2 / 4)) ^ (k ^ 2 / 4)) + 1) / 2)

/-- Cells per level: `⌈log₁₆ (8 / tmin²)⌉₊`. -/
def lvlS (k : ℕ) (θ : ℝ) : ℕ := ⌈Real.logb 16 (8 / midTmin k θ ^ 2)⌉₊

/-- Block-lemma constant of one cell: `(2 log 4 + 4 m k log q)/Δ + 4/(m − 1)`, `m = lvlM q k`. -/
def lvlK (q k : ℕ) (Δ : ℝ) : ℝ :=
  (2 * Real.log 4 + 4 * ((lvlM q k * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((lvlM q k - 1 : ℕ) : ℝ)

/-- Level rate with cell pinching: `66 K P_g`; independent of `n` and `θ`. -/
def lvlAc (q k g : ℕ) (Δ : ℝ) : ℝ := 66 * lvlK q k Δ * arbPsweep q k g

/-- Level rate: the smaller of the cell rate and the region-twirl rate when the cells fit, else the latter. -/
def lvlA (n q k g : ℕ) (Δ θ : ℝ) : ℝ :=
  if lvlS k θ * lvlM q k ≤ n then min (lvlAc q k g Δ) (arbA0R n q k g Δ θ) else arbA0R n q k g Δ θ

/-- Windows of one level at rate `a`: `⌈(1 + a) log (2 / tmin)⌉₊`. -/
def lvlN (a : ℝ) (k : ℕ) (θ : ℝ) : ℕ := ⌈(1 + a) * Real.log (2 / midTmin k θ)⌉₊

/-- Windows per pair-removal level. -/
def arbNlvlP (n q k g : ℕ) (Δ θ : ℝ) : ℕ := lvlN (lvlA n q k g Δ θ) k θ

/-- The number of windows `N(θ)`: `arbNordR + ⌊k/2⌋ arbNlvlP`. -/
def NarbP (n q k g : ℕ) (Δ θ : ℝ) : ℕ := arbNordR n q k g Δ θ + midJ k * arbNlvlP n q k g Δ θ

/-- Seed accuracy of the cell pinching: `tmin² / (8 (2P)^lvlS)`, `P = ⌊k²/4⌋`. -/
def etaLvl (k : ℕ) (θ : ℝ) : ℝ := midTmin k θ ^ 2 / (8 * (2 * ((k ^ 2 / 4 : ℕ) : ℝ)) ^ lvlS k θ)

/-- Seed accuracy of the middle theorem with pinched levels. -/
def etaArbP (n q k : ℕ) (θ : ℝ) : ℝ := min (etaArb n q k θ) (etaLvl k θ)

/-- The middle conclusion for a window class `Pw` at one `θ` (the body of `MiddleGSweep` with `IsGSweep g`
replaced by `Pw` and `N θ`, `η θ` by numbers). -/
def MiddleWinAt (n q k : ℕ) (Pw : List (Edge n) → Prop) (θ : ℝ) (N : ℕ) (η : ℝ) : Prop :=
  ∀ (a b : ℕ) (W : Fin a → Edge n) (T : Fin b → Edge n), MErrLe (q := q) W η → HasWindows T N Pw →
    AFwdLe (lawAvg (q := q) (cat W T)) k θ ∧ AFwdLe (lawInvAvg (q := q) (cat T W)) k θ

end StrongKDesign

end
