import StrongKDesign.MiddleArbConstStatement
import StrongKDesign.Middle.PathFactorStatement

/-!
# Single-log `Q` sectors for random edges of any connected graph: constants

This file imports only Mathlib (through the Statement files `StrongKDesign/MiddleArbConstStatement.lean` and
`StrongKDesign/Middle/PathFactorStatement.lean`) and is part of the audit surface. It holds the constants of the
`Q`-sector bound `qsecLeW_single` (`Misc/Designs/Architectures/RandomEdges/RandomEdgeExp/SingleQSectorW.lean`) for gates on
uniformly random edges of a connected graph with `E` edges on `n` sites: no degree or expansion condition, and a
number of gates with one factor `log n`. The headline statements that use them are in
`Misc/Designs/Architectures/RandomEdges/RandomEdgeSingleStatement.lean`; their arithmetic properties are proved in
`StrongKDesign/Tools/BellDefect/SingleConst.lean`. Write-up: `Notes/13_12_single_log_middle_any_graph.tex`,
Section 9.

`q` is the local dimension, `k` the moment order, `θ` the half-norm target and `Δ > 0` a lower bound on the path
gap (`PathGapGe q k Δ`, `StrongKDesign/Middle/PathGap.lean`). All logarithms are natural unless a base is written.

## Constants

* Local comparison on a connected edge set (`StrongKDesign/Tools/BellDefect/LocalCompare.lean`):
  `lcC q k Δ M = (2 log 4 + 4 M k log q)/Δ + 4`, `lcE q k Δ b = 2 arbK4 · lcC q k Δ b` (shared twirl on `b` sites),
  `lcF q k Δ = 2 e^{33/32} · lcE q k Δ (32 pfW q k)` (independent twirl, any number of sites).
* One-gate inequality and boundary values: `rsR = 2^97 − 1`, `rsB0 = 128 k log q`, `rsCSk`, `rsBk`.
* Block scale: `rsM q k Δ = max (32 pfW q k) ⌈log₂ rsP1⌉`, of order `log k + log (1/Δ)`; blocks have between
  `2 rsM` and `9 rsM + 1` sites. `rsC7k q k M` bounds the coefficient of the static bound on such blocks.
* Rate: `rsAS = 6 lcE q k Δ (9 rsM + 1)`, `rsC0 = e^{33/32} · 3 rsM`, `rsMuInv = 4 rsAS rsC0 + 40`. The relative
  entropy to the global twirl decays by a factor `1 + 1/(E · rsMuInv)` per gate; `rsMuInv` is of order
  `k² rsM² / Δ²`.
* Cutoff and seed: `rsL n q k Δ θ = 2 max ⌈log_q rsY⌉ (5 rsM + 1)`, of order `log (n k/(θ Δ))`; the bound needs
  `rsL ≤ n` and a seed with `(1,1)` parallel error at most `rsEta = q^{−2 rsL}`.
* Count: `rsNQ n q k E Δ θ = ⌈2 E rsMuInv log (2 rsZ0 / midTmin k θ)⌉`, of order
  `E k² rsM² Δ⁻² log (n k/(θ Δ))`.

The constants are explicit but large: for `q = 2`, `k = 3`, `Δ = 1`, `rsM = 416` and `rsMuInv` is about `2 · 10¹¹`.
-/

noncomputable section

namespace StrongKDesign

/-! ## Local comparison -/

/-- The coefficient of Lemma 4.3 on at most `M` sites, `(2 log 4 + 4 M k log q)/Δ + 4`. -/
def lcC (q k : ℕ) (Δ : ℝ) (M : ℕ) : ℝ := (2 * Real.log 4 + 4 * (M : ℝ) * (k : ℝ) * Real.log q) / Δ + 4

/-- The constant of the local comparison for the shared twirl on `b` sites. -/
def lcE (q k : ℕ) (Δ : ℝ) (b : ℕ) : ℝ := 2 * arbK4 q k Δ * lcC q k Δ b

/-- The constant of the local comparison for the independent twirl; it does not depend on the size of the set. -/
def lcF (q k : ℕ) (Δ : ℝ) : ℝ := 2 * pfGamma * lcE q k Δ (32 * pfW q k)

/-! ## The single-log `Q`-sector constants -/

/-- The ratio parameter of the one-gate inequality, `2^97 − 1`. -/
def rsR : ℝ := 2 ^ 97 - 1

/-- The entropy scale of the one-gate inequality, `128 k log q`. -/
def rsB0 (q k : ℕ) : ℝ := 128 * k * Real.log q

/-- Upper bound on the constant of the one-gate inequality. -/
def rsCSk (q k : ℕ) : ℝ := 2 ^ 97 * (3 + 8 * k * Real.log q) + rsB0 q k * 36 * 66 * (131 / 65)

/-- Upper bound on the coefficient of the static bound on blocks of at most `9 M + 1` sites. -/
def rsC7k (q k M : ℕ) : ℝ := 6 * (k : ℝ) ^ 2 * (10 + 104 / 5 * k * ((9 * M + 1 : ℕ) : ℝ) * Real.log q)

/-- Upper bound on the boundary values after the seed. -/
def rsBk (q k : ℕ) : ℝ := (6 * k + 6 + 2 * rsR * k) * Real.log q + 2 + 296 * rsB0 q k

/-- The threshold whose base-2 logarithm sets the block scale. -/
def rsP1 (q k : ℕ) (Δ : ℝ) : ℝ := 13200 * (k : ℝ) ^ 3 * Real.log q * (rsCSk q k * lcF q k Δ * 2700000 * 600)

/-- The block scale `M = max (32 pfW q k) ⌈log₂ rsP1⌉`. -/
def rsM (q k : ℕ) (Δ : ℝ) : ℕ := max (32 * pfW q k) ⌈Real.logb 2 (rsP1 q k Δ)⌉₊

/-- The constant of the static bound, `6 lcE` on `9 M + 1` sites. -/
def rsAS (q k : ℕ) (Δ : ℝ) : ℝ := 6 * lcE q k Δ (9 * rsM q k Δ + 1)

/-- The constant of the gluing over blocks, `e^{33/32} · 3 M`. -/
def rsC0 (q k : ℕ) (Δ : ℝ) : ℝ := pfGamma * (3 * rsM q k Δ)

/-- The inverse rate per gate, in units of the number of edges: `4 rsAS rsC0 + 40`. -/
def rsMuInv (q k : ℕ) (Δ : ℝ) : ℝ := 4 * rsAS q k Δ * rsC0 q k Δ + 40

/-- Upper bound on the initial value of the decaying quantity. -/
def rsZ0 (n q k : ℕ) (Δ : ℝ) : ℝ :=
  2 * rsC0 q k Δ * (n : ℝ) ^ 4 * (2 * rsAS q k Δ * k * Real.log q + 14 * rsC7k q k (rsM q k Δ) * rsBk q k)

/-- The quantity whose base-`q` logarithm sets the cutoff `rsL`. -/
def rsY (n q k : ℕ) (Δ θ : ℝ) : ℝ :=
  80 * rsC0 q k Δ * rsC7k q k (rsM q k Δ) * (n : ℝ) ^ 4 * rsMuInv q k Δ * rsBk q k / midTmin k θ

/-- The cutoff `2 max ⌈log_q rsY⌉ (5 M + 1)`; the single-log bound needs `rsL ≤ n`. -/
def rsL (n q k : ℕ) (Δ θ : ℝ) : ℕ := 2 * max ⌈Real.logb q (rsY n q k Δ θ)⌉₊ (5 * rsM q k Δ + 1)

/-- The accuracy of the seed for the `Q` sectors, `q^{−2 rsL}`. -/
def rsEta (n q k : ℕ) (Δ θ : ℝ) : ℝ := 1 / (q : ℝ) ^ (2 * rsL n q k Δ θ)

/-- Gates for the `Q` sectors on a graph with `E` edges: `⌈2 E rsMuInv log (2 rsZ0 / midTmin k θ)⌉`. -/
def rsNQ (n q k E : ℕ) (Δ θ : ℝ) : ℕ :=
  ⌈2 * (E : ℝ) * rsMuInv q k Δ * Real.log (2 * rsZ0 n q k Δ / midTmin k θ)⌉₊

end StrongKDesign

end
