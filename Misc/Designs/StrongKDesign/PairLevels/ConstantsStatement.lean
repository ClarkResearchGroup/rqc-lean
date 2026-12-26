import Results.ConstantsInternal

/-!
# Constants of the pair-removal levels: definitions

The counts of the middle theorem for `g`-sweeps in which the pairs of a copy of `U` and a copy of `Ū` are removed one
level at a time. The main line uses one contracting block for all levels (`NarbP`, `etaArbP`,
`Results/Constants.lean`). This file imports only `Results/ConstantsInternal.lean`.

## Definitions

* `lvlM`, `lvlS`: sites per cell and cells per level;
* `lvlK`, `lvlAc`, `lvlA`: the rate of a level;
* `lvlN`, `arbNlvlP`: windows of one level;
* `etaLvl`: the seed accuracy that the levels need;
* `NarbLvl`, `etaArbLvl`: the count and the seed accuracy of the whole middle part.
-/

noncomputable section

namespace StrongKDesign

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

/-- The second bound on the error of the seed, which does not depend on `n`: `tmin² / (8 (2P)^lvlS)`, `P = ⌊k²/4⌋`. -/
def etaLvl (k : ℕ) (θ : ℝ) : ℝ := midTmin k θ ^ 2 / (8 * (2 * ((k ^ 2 / 4 : ℕ) : ℝ)) ^ lvlS k θ)

/-- Windows of the middle part with pair-removal levels: `arbNordR` for the ordinary and `Q` sectors, then `arbNlvlP`
for each of the `⌊k/2⌋` levels. -/
def NarbLvl (n q k g : ℕ) (Δ θ : ℝ) : ℕ := arbNordR n q k g Δ θ + midJ k * arbNlvlP n q k g Δ θ

/-- Seed accuracy of the middle part with pair-removal levels: the smaller of `etaArb`, of order `θ⁴/n` for fixed `q`
and `k`, and `etaLvl`, which does not depend on `n`. -/
def etaArbLvl (n q k : ℕ) (θ : ℝ) : ℝ := min (etaArb n q k θ) (etaLvl k θ)

end StrongKDesign

end
