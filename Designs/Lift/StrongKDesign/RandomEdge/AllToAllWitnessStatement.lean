import StrongKDesign.RandomEdge.AllToAllAnnealedStatement

/-!
# All-to-all random circuits, single logarithm in `n`: constants

This file imports only Mathlib, through `StrongKDesign/AllToAllAnnealedStatement.lean` (`annT2`, `annNq`) and the
Statement files it imports (`StrongKDesign/AllToAllStatement.lean`: `iidLaw`;
`StrongKDesign/MiddleArbConstStatement.lean`: `arbEll`, `arbLam`, `etaArb`;
`StrongKDesign/MiddleConstStatement.lean`: `midJ`, `midTmin`; `StrongKDesign/LadderStatement.lean`: `kTheta`;
`StrongKDesign/Middle/PathGap.lean`: `pathGap`), and is part of the audit surface. It defines the constants, gate
counts and large-system hypothesis of the single-log all-to-all theorem. The headline itself (`witDepth`,
`AllToAllKDesignWitness`) is stated in `Architectures/AllToAll/AllToAllWitnessStatement.lean`; the general witness
machinery (`StrongKDesign/Witness/*`, `StrongKDesign/MiddleArbPinchConst.lean`) and the star statement use the
definitions below.

## Constants

With `θ = kTheta 136 ε k = 68 (ε/136)^(2^(k−3))`, `tmin = midTmin k θ = 2θ²/4^⌊k/2⌋`, `Λ = arbLam n q k θ =
log(4 k n log q / tmin)` and `P = ⌊k²/4⌋`:

* `w₀ = witW q k = max 5 ⌈log_q (896 k²)⌉` and `m₁ = witM1 q k`, the least `m ≥ 2` with `(32 P)^P ≤ q^(2m)`,
  depend on `q` and `k` only (`w₀ = 13`, `m₁ = 6` at `q = 2`, `k = 3`);
* `M = witM n q k θ = ⌈log₂ (256 k n log q / tmin)⌉₊`;
* `Kw = witKleaf q k Δ = (12 k (11 w₀ + m₁) log q + 3)/Δ + 4`, independent of `n` and `θ`;
* `witA = (9/4) Kw (2 e^(33/32) (m₁ + 1) n + M m₁)`;
* `η = etaWit n q k θ = min(etaArb n q k θ, tmin / (256 k n log q · k^(2M)))`.

The circuit is cut into `k − 1` blocks of `T₂ = annT2 n q η` gates (each a strong 2-design with error `η`) and
`k − 2` middle blocks of `N = Nwit n q k Δ θ = ⌈(1 + witA) Λ⌉₊ + ⌊k/2⌋ annNq n q k Δ θ` gates. Surplus gates go
into the last 2-design block. The first summand of `N` is `O(n log(n/θ)/Δ)` with a constant that depends on `q`
and `k` only; in `Nann` the corresponding summand `⌈(1 + annA) Λ⌉₊` is `O(k n log²(n/θ)/Δ)`. The second summand
is the one of `Nann` and has no factor `n`.

## Main definitions

* `witW`, `witM1`, `witM`: overlap, sites per witness block, witness blocks per family;
* `witKleaf`, `witGamma`, `witA`: the block-lemma constant, the bisection constant and the per-gate rate;
* `witNord`, `Nwit`: gate counts of the middle blocks;
* `etaWit`: accuracy of the 2-design blocks;
* `witLarge`: the large-system hypothesis.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- Overlap of the path factorization: `max 5 ⌈log_q (896 k²)⌉`. -/
def witW (q k : ℕ) : ℕ := max 5 (Nat.clog q (896 * k ^ 2))

/-- Sites per witness block: the least `m ≥ 2` with `(32 P)^P ≤ q^(2m)`, `P = ⌊k²/4⌋`. -/
def witM1 (q k : ℕ) : ℕ := max 2 ((Nat.clog q ((32 * (k ^ 2 / 4)) ^ (k ^ 2 / 4)) + 1) / 2)

/-- Witness blocks per family: `⌈log₂ (256 k n log q / tmin)⌉₊`, `tmin = midTmin k θ`. -/
def witM (n q k : ℕ) (θ : ℝ) : ℕ :=
  ⌈Real.logb 2 (256 * (k : ℝ) * (n : ℝ) * Real.log q / midTmin k θ)⌉₊

/-- Block-lemma constant for blocks of at most `32 witW + witM1` sites: `(12 k (11 w₀ + m₁) log q + 3)/Δ + 4`. -/
def witKleaf (q k : ℕ) (Δ : ℝ) : ℝ :=
  (12 * (k : ℝ) * ((11 * witW q k + witM1 q k : ℕ) : ℝ) * Real.log q + 3) / Δ + 4

/-- The bisection constant `e^(33/32)`. -/
def witGamma : ℝ := Real.exp (33 / 32)

/-- Per-gate rate of the `Q` and ordinary sectors: `(9/4) Kw (2 Γ (m₁ + 1) n + M m₁)`. -/
def witA (n q k : ℕ) (Δ θ : ℝ) : ℝ :=
  9 / 4 * witKleaf q k Δ *
    (2 * witGamma * ((witM1 q k : ℝ) + 1) * (n : ℝ) + (witM n q k θ : ℝ) * (witM1 q k : ℝ))

/-- Gates for the ordinary and `Q` sectors: `⌈(1 + witA) Λ⌉₊`. -/
def witNord (n q k : ℕ) (Δ θ : ℝ) : ℕ := ⌈(1 + witA n q k Δ θ) * arbLam n q k θ⌉₊

/-- The number of gates of a middle block: `witNord + ⌊k/2⌋ annNq`. -/
def Nwit (n q k : ℕ) (Δ θ : ℝ) : ℕ := witNord n q k Δ θ + midJ k * annNq n q k Δ θ

/-- Accuracy of the 2-design blocks: `min(etaArb, tmin / (256 k n log q · k^(2M)))`. -/
def etaWit (n q k : ℕ) (θ : ℝ) : ℝ :=
  min (etaArb n q k θ)
    (midTmin k θ / (256 * (k : ℝ) * (n : ℝ) * Real.log q * (k : ℝ) ^ (2 * witM n q k θ)))

/-- The large-system hypothesis: `2 ℓ ≤ n` (room for the region of a pair-removal level) and `2 M m₁ + w₀ ≤ n`
(room for two families of `M` witness blocks of `m₁` sites and `w₀` sites between them). -/
def witLarge (n q k : ℕ) (θ : ℝ) : Prop :=
  2 * arbEll n q k θ ≤ n ∧ 2 * witM n q k θ * witM1 q k + witW q k ≤ n

end StrongKDesign
