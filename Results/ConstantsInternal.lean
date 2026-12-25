import Mathlib

/-!
# The definitions behind the constants

`Results/Constants.lean` defines `middleC`, `mcS`, `NarbP` and `etaArbP` from the functions in this file. No theorem
in `Results/` mentions them directly. They are the constants of the single steps of the proofs, kept explicit so that
every bound can be evaluated. They are not optimized.

Symbols and words used below:

* `q` is the dimension of a site, `n` the number of sites, `k` the number of queries.
* `Δ` is a positive lower bound on the spectral gap of the path; the theorems use `(q − 1)²/(q² + 1)`. Only in
  `omegaDeg` it is the maximum degree.
* `θ` is the error allowed for experiments that apply `p` copies of `U` and `p'` copies of `Ū` in parallel,
  `p + p' ≤ k`, as a total variation distance. Such a pair `(p, p')` is called a sector. It is ordinary if `p = 0` or
  `p' = 0`.
* The seed is the part of the circuit that is used as a 2-design; its accuracy is its error.
* A level is the step from the sector `(p, p')` to `(p − 1, p' − 1)`. A label is a pair of one copy of `U` and one of
  `Ū`.
* The shared twirl on a set of sites averages over one Haar unitary for all copies, the independent twirl over one for
  the copies of `U` and another for the copies of `Ū`.
* A window is a list of consecutive gates that connects all sites. `g` bounds the number of later, and of earlier,
  gates of the window that share a site with a given gate.
* A cell is a set of `lvlM` sites; the proofs use `lvlS` disjoint cells for each level.

To find the proofs that use a constant, search for its name in `Designs/`.

The sections: behind `mcS`, shared by `middleC` and `NarbP`, behind `middleC`, behind `NarbP` and `etaArbP`.
-/

noncomputable section

/-! ## Behind `mcS` -/

namespace StrongDesign

/-- `γ = (q² − λ)/(q² + 1)`. -/
def gamU (q : ℕ) (lam : ℝ) : ℝ := ((q : ℝ) ^ 2 - lam) / ((q : ℝ) ^ 2 + 1)

/-- `m₀ = 2/γ`. -/
def m0U (q : ℕ) (lam : ℝ) : ℝ := 2 / gamU q lam

/-- `κ = (w_min/Ω) min(1, λ/(m₀ + 1))`: the lower bound on the isoperimetric ratio in `LemmaBb`
(`Designs/Model/TwoQueries/RandomEdgeStatement.lean`). -/
def kappaB (q : ℕ) (lam wmin Ω : ℝ) : ℝ := wmin / Ω * min 1 (lam / (m0U q lam + 1))

/-- `c = γ/(2 + γ)`. -/
def cU (q : ℕ) (lam : ℝ) : ℝ := gamU q lam / (2 + gamU q lam)

/-- The volume bound for maximum degree `Δ`: `Ω = 1 + Δ/(λ − Δ + 1)`. -/
def omegaDeg (lam : ℝ) (Δ : ℕ) : ℝ := 1 + Δ / (lam - Δ + 1)

end StrongDesign

namespace StrongKDesign

/-- The value `λ = q² − 1/2` used for maximum degree `q²`; a site at distance `r` has the weight `λ^(−r)`. -/
def mcLm (q : ℕ) : ℝ := (q : ℝ) ^ 2 - 1 / 2

end StrongKDesign

/-! ## Shared by `middleC` and `NarbP` -/

namespace StrongKDesign

/-- The bound `2θ²` on a relative entropy that gives total variation distance at most `θ` (Pinsker's inequality). -/
def midT (θ : ℝ) : ℝ := 2 * θ ^ 2

/-- The largest number of levels, `⌊k/2⌋`. -/
def midJ (k : ℕ) : ℕ := k / 2

/-- `tmin = 2θ² / 4^⌊k/2⌋`: the bound on the relative entropy at the last level; it shrinks by a factor `4` per level.
-/
def midTmin (k : ℕ) (θ : ℝ) : ℝ := midT θ / 4 ^ midJ k

/-- `Λ = log(4 k n log q / tmin)`. -/
def arbLam (n q k : ℕ) (θ : ℝ) : ℝ := Real.log (4 * (k : ℝ) * (n : ℝ) * Real.log q / midTmin k θ)

end StrongKDesign

/-! ## Behind `middleC` -/

namespace StrongKDesign

/-- `lcC` for `M = 4` sites. -/
def arbK4 (q k : ℕ) (Δ : ℝ) : ℝ := (2 * Real.log 4 + 16 * (k : ℝ) * Real.log q) / Δ + 4

/-- `(2 log 4 + 4 M k log q)/Δ + 4`: the factor in the bound of the relative entropy to the shared twirl on at most
`M` consecutive sites by the sum over the neighbouring pairs of these sites. -/
def lcC (q k : ℕ) (Δ : ℝ) (M : ℕ) : ℝ := (2 * Real.log 4 + 4 * (M : ℝ) * (k : ℝ) * Real.log q) / Δ + 4

/-- The constant of the local comparison for the shared twirl on `b` sites. -/
def lcE (q k : ℕ) (Δ : ℝ) (b : ℕ) : ℝ := 2 * arbK4 q k Δ * lcC q k Δ b

/-- The bisection constant `Γ = e^{33/32} ≤ 2.81`. -/
def pfGamma : ℝ := Real.exp (33 / 32)

/-- The base overlap `w₀ = max 5 ⌈log_q (896 k²)⌉`. -/
def pfW (q k : ℕ) : ℕ := max 5 (Nat.clog q (896 * k ^ 2))

/-- The constant of the local comparison for the independent twirl; it does not depend on the size of the set. -/
def lcF (q k : ℕ) (Δ : ℝ) : ℝ := 2 * pfGamma * lcE q k Δ (32 * pfW q k)

/-- The ratio parameter `2^97 − 1` of the inequality for one gate (`Designs/Constants/GateStep.lean`). -/
def rsR : ℝ := 2 ^ 97 - 1

/-- The entropy scale `128 k log q` of the inequality for one gate. -/
def rsB0 (q k : ℕ) : ℝ := 128 * k * Real.log q

/-- Upper bound on the constant of the inequality for one gate. -/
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

/-- The quantity whose base-`q` logarithm sets the cutoff `rsL` (`Designs/Constants/PairDefectStatement.lean`). -/
def rsY (n q k : ℕ) (Δ θ : ℝ) : ℝ :=
  80 * rsC0 q k Δ * rsC7k q k (rsM q k Δ) * (n : ℝ) ^ 4 * rsMuInv q k Δ * rsBk q k / midTmin k θ

/-- The path-factorization constant `C_path = K_leaf · e^{33/32}`, with `w₀ = max 5 ⌈log_q (896 k²)⌉` and
`K_leaf = (32 k (8 w₀) log q + 8) / Δ + 4`. -/
def randEdgeCpath (q k : ℕ) (Δ : ℝ) : ℝ :=
  ((32 * (k : ℝ) * ((8 * max 5 (Nat.clog q (896 * k ^ 2)) : ℕ) : ℝ) * Real.log q + 8) / Δ + 4) *
    Real.exp (33 / 32)

/-- The constant of the static inequality for a spanning tree: `3 arbK4 q k Δ · C_path`. -/
def randTreeC (q k : ℕ) (Δ : ℝ) : ℝ := 3 * arbK4 q k Δ * randEdgeCpath q k Δ

/-- Coefficient of `log n + log (1/θ)` in the bound of the logarithm in `rcNQ` (`Designs/Model/MinCutStatement.lean`).
-/
def maCQ (q k : ℕ) (Δ : ℝ) : ℝ := |Real.log (2 * rsZ0 1 q k Δ / midTmin k 1)| + 4

/-- Coefficient of `log n + log (1/θ)` in the bound of `arbLam`. -/
def maCL (q k : ℕ) : ℝ := |arbLam 1 q k 1| + 2

/-- Coefficient of `log n + log (1/θ)` in the bound of the cutoff `rsL`
(`Designs/Constants/PairDefectStatement.lean`). -/
def maCY (q k : ℕ) (Δ : ℝ) : ℝ := 2 * |Real.logb q (rsY 1 q k Δ 1)| + 10 * rsM q k Δ + 20

/-- The constant of the count on small systems. -/
def mlSmallC (q k : ℕ) (Δ : ℝ) : ℝ := 4 * (4 * k * Real.log q + 2) / Δ ^ 2

/-- The rate of one smoothed filter with smoothing parameter `s`, `√((1 + u p)(1 + u (1 − s'))/(1 + u))` with
`u = s (1/p − 1)/2` and `s' = s + (1 − s) p`. It equals `Rqc.bitKap p s` by `rfl`. -/
def filBit (p s : ℝ) : ℝ :=
  √((1 + s * (1 / p - 1) / 2 * p) * (1 + s * (1 / p - 1) / 2 * (1 - (s + (1 - s) * p))) / (1 + s * (1 / p - 1) / 2))

/-- The rate after the filters of `l` labels: the next smoothing parameter is `(1 − filRate p l) / 2`. -/
def filRate (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | l + 1 => max ((1 + filRate p l) / 2) √(filBit p ((1 - filRate p l) / 2))

/-- `κ = (filRate (1/q²) ⌊k²/4⌋)²`: the rate at which the weight of maximally entangled pairs of copies decays with
the number of sites, after the filters of all labels. -/
def mlKap (q k : ℕ) : ℝ := filRate ((q : ℝ) ^ 2)⁻¹ (k * k / 4) ^ 2

/-- The accuracy exponent: the seed needs accuracy `(δ/64) ^ mlExp k`. -/
def mlExp (k : ℕ) : ℕ := 2 ^ (k * k / 4 + 1)

/-- Coefficient of `log n + log (1/θ)` in the bound of `mlK`
(`Designs/Strong/Additive/HigherMoments/RandomEdges/Arith.lean`), the number `K` of sites from which on
`C₀ κ^K ≤ q^(−2 rsL)`. -/
def mlAK (q k : ℕ) (Δ κ C₀ : ℝ) : ℝ := (Real.log C₀ + 2 * maCY q k Δ * Real.log q) / Real.log (1 / κ) + 1

/-- The constant of the cutoffs and of the gates after the seed. -/
def mlA (q k : ℕ) (Δ κ C₀ : ℝ) : ℝ :=
  maCY q k Δ + mlAK q k Δ κ C₀ +
    (2 * (mlAK q k Δ κ C₀ + 2 * maCY q k Δ) * Real.log q / (1 - 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) + 1) +
    (4 * rsMuInv q k Δ * maCQ q k Δ + (1 + 2 * randTreeC q k Δ) * maCL q k + 2)

/-- The accuracy exponent of a block: `log (1/δ) ≤ mlMK k K · log (1/θ)` for the block accuracy `δ` of a target
`τ` with `log (1/τ) ≤ K log (1/θ)`. -/
def mlMK (k : ℕ) (K : ℝ) : ℝ := 1 + 2 ^ midJ k * (4 + K)

/-- The constant of the cutoffs and of the gates after the seed (`mlA`), times the block exponent `mlMK k K`. -/
def mlAMK (q k : ℕ) (Δ K : ℝ) : ℝ := mlA q k Δ (mlKap q k) 9 * mlMK k K

/-- **The constant of the middle blocks at accuracy exponent `K`.** The four terms count the seed, the growth step with
the entropy decay, the spectral gap, and small systems. -/
def mlMidCK (q k : ℕ) (Δ K : ℝ) : ℝ :=
  (2 * (mlExp k * (Real.log 64 + mlMK k K)) + 1) + mlAMK q k Δ K + midJ k * (4 / Δ ^ 2 * mlMK k K + 1) +
    mlSmallC q k Δ * (2 * mlAMK q k Δ K * (2 + Real.log (2 * mlAMK q k Δ K)) + 1) * K

/-- The accuracy exponent of the cascade: `log (2 (4k + 2)² / θ²) ≤ maKCasc k · log (1/θ)` for `θ ≤ 1/4`. -/
def maKCasc (k : ℕ) : ℝ := 2 + Real.log (2 * (4 * (k : ℝ) + 2) ^ 2) / Real.log 4

end StrongKDesign

/-! ## Behind `NarbP` and `etaArbP` -/

namespace StrongKDesign

/-- Tile length `ℓ = ⌈log_q (64 k² n / tmin)⌉₊`. -/
def arbEll (n q k : ℕ) (θ : ℝ) : ℕ := ⌈Real.logb q (64 * (k : ℝ) ^ 2 * (n : ℝ) / midTmin k θ)⌉₊

/-- The factor `lcC` for at most `3ℓ` consecutive sites, `ℓ = arbEll`, with `2 log 4` rounded up to `3`. -/
def arbKblk (n q k : ℕ) (Δ θ : ℝ) : ℝ := (12 * (k : ℝ) * (arbEll n q k θ : ℝ) * Real.log q + 3) / Δ + 4

/-- `P = 4 (5 + (104/5) k log q) g²`. In one window the sum of the relative entropies to the twirls on the
neighbouring pairs of a path is at most `66 P` times the entropy gained in the window. -/
def arbPsweep (q k g : ℕ) : ℝ := 4 * (5 + 104 / 5 * (k : ℝ) * Real.log q) * (g : ℝ) ^ 2

/-- `θ⁴ / (64 · 4^k k³ n log q)`: a bound on the error of the seed, for one copy of `U` and one of `Ū` in parallel. -/
def etaArb (n q k : ℕ) (θ : ℝ) : ℝ := θ ^ 4 / (64 * 4 ^ k * (k : ℝ) ^ 3 * (n : ℝ) * Real.log q)

/-- Rate without gluing, routed comparison: `2 Kblk · 33 · Psweep` (congestion 2). -/
def arbA0R (n q k g : ℕ) (Δ θ : ℝ) : ℝ := 2 * arbKblk n q k Δ θ * 33 * arbPsweep q k g

/-- Rate of the ordinary and `Q` sectors on a large system: `2 a0`. -/
def arbAR (n q k g : ℕ) (Δ θ : ℝ) : ℝ := 2 * arbA0R n q k g Δ θ

/-- Sweeps for the ordinary sector: `⌈(1 + a) Λ⌉₊`. -/
def arbNordR (n q k g : ℕ) (Δ θ : ℝ) : ℕ := ⌈(1 + arbAR n q k g Δ θ) * arbLam n q k θ⌉₊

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

end StrongKDesign

end
