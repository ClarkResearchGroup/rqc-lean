import Designs.KCopies.Step2GatesToRegion.ConnectedRegion
import Designs.Strong.Additive.HigherMoments.RandomEdges.Arith
import Results.ConstantsInternal

/-!
# Gate counts of the middle theorem polynomial in `k`

Numbers of gates used in this folder, for a graph with `E` edges and edge connectivity `c`; `σ = rcSigma c = max 1 (c/2)`,
`Es = E/σ`, `M = rsM q k Δ`, blocks have at most `b = 9 M + 1` sites. `t` is the relative entropy to reach in each
sector of traceless states, `D₀` the factor in the bounds on the Bell weights after the seed, `β` the parallel error
to reach.

## Main definitions

* `pkA`: `a = 3 locC q Δ · k · b`, the coefficient of the static bound; its rate is `1/(a Es)` per gate.
* `pkY`, `pkL`: the largest size `L` of a set of sites whose Bell weights are used.
* `pkZ`: the start value of the decaying quantity.
* `pkGrowth`, `pkDecay`, `pkContr`: gates until the Bell weights on at most `L` sites are below their cap, gates of the
  entropy decay, gates of the Hilbert–Schmidt contraction.
* `pkCount`: their sum if `L ≤ n`, and the count of `aFwdLe_smallN` if `n < L`.

## Main results

* `ten_mul_rsM_le_pkL`: `10 M + 2 ≤ L`.
* `one_sub_mlGap_pow_mul_le`: `pkContr` gates contract by a factor `c` with `c k ≤ β²`.
-/

noncomputable section

namespace StrongKDesign

/-- The coefficient `a = 3 locC q Δ · k · (9 M + 1)` of the static bound. -/
def pkA (q k : ℕ) (Δ : ℝ) : ℝ := 3 * locC q Δ * k * ((9 * rsM q k Δ + 1 : ℕ) : ℝ)

/-- `Y = 1280 a C₇ B n⁴ / t`; the second remainder term, bounded in `rs_second_le` with the factor `320 = 20 · 2 · 8`, is
at most `t/2` once `q^(L/2) ≥ Y`. -/
def pkY (n q k : ℕ) (Δ t : ℝ) : ℝ :=
  1280 * pkA q k Δ * rsC7k q k (rsM q k Δ) * rsBk q k * (n : ℝ) ^ 4 / t

/-- The largest size of a set of sites whose Bell weights are used, `L = 2 max ⌈log_q Y⌉ (1000 (5 M + 1))`. The proof
needs `L ≥ 10 M + 2` only. The factor `1000` makes `log n ≥ 14` whenever `L ≤ n`, so that the additive constant in the
logarithm of `pkDecay` is a small multiple of `log n`. -/
def pkL (n q k : ℕ) (Δ t : ℝ) : ℕ := 2 * max ⌈Real.logb q (pkY n q k Δ t)⌉₊ (1000 * (5 * rsM q k Δ + 1))

/-- The start value `12 n⁴ a k log q` of the decaying quantity. It bounds `4 n⁴ (2 a k log q + 14 C₇ B / q^(2M))`: the
blocks have at least `2 M` sites, and `q^(2M)` is much larger than `C₇ B`. -/
def pkZ (n q k : ℕ) (Δ : ℝ) : ℝ := 12 * (n : ℝ) ^ 4 * (pkA q k Δ * k * Real.log q)

/-- Gates of the entropy decay, `⌈(41/5) a Es log (2 Z / t)⌉`. One gate divides the decaying quantity by
`1 + 1/(8 a Es)`, and `log (1 + u) ≥ (40/41) u` for `u ≤ 1/40`. -/
def pkDecay (n q k E c : ℕ) (Δ t : ℝ) : ℕ :=
  ⌈41 / 5 * pkA q k Δ * ((E : ℝ) / rcSigma c) * Real.log (2 * pkZ n q k Δ / t)⌉₊

/-- Gates until the Bell weights on at most `L` sites are below their cap, `⌈(25 k/9) Es (log D₀ + 2 L log q)⌉`. -/
def pkGrowth (n q k E c : ℕ) (Δ t D₀ : ℝ) : ℕ :=
  ⌈25 * (k : ℝ) / 9 * ((E : ℝ) / rcSigma c) * (Real.log D₀ + 2 * (pkL n q k Δ t : ℝ) * Real.log q)⌉₊

/-- Gates that contract the squared Hilbert–Schmidt norm off Haar by `β²/k`. -/
def pkContr (k E c : ℕ) (Δ β : ℝ) : ℕ := mlS Δ E c (β ^ 2 / k)

/-- Gates after the seed that bring every sector `p + p' ≤ k` within parallel error `β`. -/
def pkCount (n q k E c : ℕ) (Δ β : ℝ) : ℕ :=
  if pkL n q k Δ (β ^ 2 / 16) ≤ n then
    pkGrowth n q k E c Δ (β ^ 2 / 16) (max 4 (β ^ 2 / (64 * (k : ℝ) ^ 2))⁻¹) + pkDecay n q k E c Δ (β ^ 2 / 16) +
      pkContr k E c Δ β
  else ⌈mlSmallC q k Δ * ((E : ℝ) / c * (n + Real.log (1 / β)))⌉₊

theorem ten_mul_rsM_le_pkL (n q k : ℕ) (Δ t : ℝ) : 10 * rsM q k Δ + 2 ≤ pkL n q k Δ t := by
  have h := le_max_right ⌈Real.logb q (pkY n q k Δ t)⌉₊ (1000 * (5 * rsM q k Δ + 1))
  unfold pkL
  omega

/-- `s ≥ pkContr` gates contract by a factor `c = (1 − mlGap)^s` with `c k ≤ β²`. -/
theorem one_sub_mlGap_pow_mul_le {k E c s : ℕ} {Δ β : ℝ} (hk : 1 ≤ k) (hβ : 0 < β) (hg0 : 0 < mlGap Δ E c)
    (hg1 : mlGap Δ E c ≤ 1) (hs : pkContr k E c Δ β ≤ s) : (1 - mlGap Δ E c) ^ s * k ≤ β ^ 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := ml_gap_steps hg0 hg1 (δ := β ^ 2 / k) (by positivity)
  have h2 : (1 - mlGap Δ E c) ^ s ≤ (1 - mlGap Δ E c) ^ pkContr k E c Δ β :=
    pow_le_pow_of_le_one (sub_nonneg.2 hg1) (by linarith) hs
  calc (1 - mlGap Δ E c) ^ s * k ≤ β ^ 2 / k * k := mul_le_mul_of_nonneg_right (h2.trans h1) hk0.le
    _ = β ^ 2 := div_mul_cancel₀ _ hk0.ne'

end StrongKDesign

end
