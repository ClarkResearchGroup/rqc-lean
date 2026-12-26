import Designs.Constants.PathFactor
import Designs.KCopies.Step2GatesToRegion.ConnectedRegion
import Designs.Strong.Additive.HigherMoments.Sweeps.Colouring
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.Constants
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.CountDefs

/-!
# The parameters of the recursion as functions of `q` and `k`

One record `llDC q k D₀` serves every sector `p + p' ≤ k`: the number of copies is replaced by `k` in all upper bounds.
`D₀` is the prefactor of the initial pair weights `D₀ α^|A|`, `α = colourAlpha q k`; it is the only parameter that
depends on the error. The block scale `llM` does not depend on it.

## Sizes, for all `q, k ≥ 2` with `ℓ = 1 + log q`, `L = log (2k)`

`1/llDelta ≤ 100 k/9`, `λ ≤ 9/10`, `llM ≤ 70 ℓ L`, `1/stepRate ≤ 4·10⁷ ℓ² k L` (`Parameters.lean`).

## Main definitions

* `llGap`: the value of the path gap. `llB0`, `llB1`, `llBeta`: the rates `b₀ < b₁ < β < q` of the pair weights.
* `llDelta`, `llR`, `llT`, `llN`, `llEnt`: parameters of the inequality for one gate.
* `llCS`, `llCH`, `llCD`, `llScaleArg`, `llM`, `llDC`: the record.
* `llK`, `llDecay`: size cut-off and number of gates of the entropy decay to relative entropy `v`.
* `llD0`, `llTail`: the prefactor for the target error `β`, and all gates after the seed.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open StrongDesign SweepColour

/-- The value `(q − 1)²/(q² + 1)` of the path gap (`pathGapGe_value`). -/
def llGap (q : ℕ) : ℝ := ((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)

/-- The rate `b₀ = q α` of the pair weights after the filter. -/
def llB0 (q k : ℕ) : ℝ := q * colourAlpha q k

/-- The largest rate `β`, halfway between `b₀` and `q`. -/
def llBeta (q k : ℕ) : ℝ := (llB0 q k + q) / 2

/-- The rate `b₁`, halfway between `b₀` and `β`. -/
def llB1 (q k : ℕ) : ℝ := (llB0 q k + llBeta q k) / 2

/-- `2q/(q² + 1) · (β + 1/β)`; it is less than `2`. -/
def llLs (q k : ℕ) : ℝ := 2 * q / ((q : ℝ) ^ 2 + 1) * (llBeta q k + 1 / llBeta q k)

/-- The loss `δ` allowed in one gate. -/
def llDelta (q k : ℕ) : ℝ := (2 - llLs q k) / (2 * llLs q k)

/-- The ratio parameter `R` of the pair defect. -/
def llR (q k : ℕ) : ℝ := 48 / llDelta q k - 1

/-- The parameter `t` of the inequality for one gate. -/
def llT (q k : ℕ) : ℝ := llDelta q k / 12

/-- The offset `N` in `β(a) = B0 (a + N)`. -/
def llN (q k : ℕ) : ℝ := 4 * (1 + llDelta q k) / llDelta q k

/-- The factor `B0` in `β(a) = B0 (a + N)`. -/
def llEnt (q k : ℕ) : ℝ := 16 * k * Real.log q / llDelta q k

/-- The coefficient of the entropy term in (E1). -/
def llCS (q k : ℕ) : ℝ :=
  (1 + llR q k) * (6 + 8 * k * Real.log q) + llEnt q k * llN q k * (1 + 1 / llT q k) * (2 + llT q k)

/-- The coefficient in (E7). -/
def llCH (q k : ℕ) : ℝ :=
  (2 * k + 2) * Real.log q + 2 + 2 * llR q k * k * Real.log q + 2 * (llEnt q k * llN q k)

/-- The coefficient of the local comparisons (E2) and (E5): the sum of the constants for both kinds of sectors. -/
def llCD (q k : ℕ) : ℝ := lcF q k (llGap q) + 3 * arbK4 q k (llGap q) * pfCpath q k (llGap q) + 1

/-- The threshold whose base-2 logarithm sets the block scale. The number `1038` bounds `M⁶/2^M`, and `49² · 10` comes
from `33 M² + 16 ≤ 49 M²` and `9 M + 1 ≤ 10 M`. -/
def llScaleArg (q k : ℕ) : ℝ :=
  4 * 1038 * 49 ^ 2 * 10 * (SetChain.countConst (stepLam q (llDelta q k)) * (llCS q k * llCD q k)) * rsC7k q k 1

/-- The block scale. -/
def llM (q k : ℕ) : ℕ := max (pfW q k) (max (Nat.clog 2 (2 * k)) ⌈Real.logb 2 (llScaleArg q k)⌉₊)

/-- **The constants of (E1) to (E8)** for all sectors `p + p' ≤ k`. -/
def llDC (q k : ℕ) (D₀ : ℝ) : DC where
  lam := stepLam q (llDelta q k)
  qi := 1 / q
  cS := llCS q k
  cD := llCD q k
  cI := 2 * k * Real.log q
  cH := llCH q k
  jmax := 4 * k * Real.log q
  a' := max 1 (locC q (llGap q) / 2 * k * ((9 * llM q k + 1 : ℕ) : ℝ))
  h := rsC7k q k (llM q k) / (q : ℝ) ^ (2 * llM q k)
  C₀ := D₀
  b₀ := llB0 q k
  a := 9 * llM q k + 1
  mult := 33 * llM q k ^ 2

/-- The size cut-off `K` for the target `v` of the relative entropy. -/
def llK (q k : ℕ) (D₀ v : ℝ) (n : ℕ) : ℕ :=
  ⌈cutC (llDC q k D₀) (llBeta q k) (llB1 q k) * (1 + Real.log n + Real.log (1 / v))⌉₊

/-- The number of gates that bring the relative entropy to `v`; `e = E/c`. -/
def llDecay (q k : ℕ) (D₀ v X e : ℝ) (n : ℕ) : ℕ :=
  ⌈engineCount (llDC q k D₀) (llBeta q k) (llB1 q k) (llK q k D₀ v n) n e X v⌉₊

/-- The prefactor of the pair weights after a seed of accuracy `β²/(64 k²)`. -/
def llD0 (k : ℕ) (β : ℝ) : ℝ := max 4 (β ^ 2 / (64 * (k : ℝ) ^ 2))⁻¹

/-- All gates after the seed, for parallel error `β` on a graph with `E` edges and minimum cut `c`. -/
def llTail (q k E c n : ℕ) (X β : ℝ) : ℕ :=
  llDecay q k (llD0 k β) (β ^ 2 / 16) X ((E : ℝ) / c) n + pkContr k E c (llGap q) β

theorem one_le_llD0 (k : ℕ) (β : ℝ) : 1 ≤ llD0 k β :=
  (by norm_num : (1 : ℝ) ≤ 4).trans (le_max_left _ _)

end StrongKDesign.ScaleChain

end
