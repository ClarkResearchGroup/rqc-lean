import Designs.Constants.BasicStatement
import Mathlib.Analysis.Complex.ExponentialBounds
import Results.ConstantsInternal

/-!
# Constants of the middle theorem: tile length, block coefficient, targets

The definitions are in the Mathlib-only audit-surface file `BasicStatement.lean`; this file explains
them and proves their arithmetic properties. They are written for the box `{0, …, L − 1}^D` with `n = L^D` sites. The
constants of the middle theorem for arbitrary `g`-sweeps are the case `L = n`, `D = 1`
(`AnyGraph.lean`). `q` is the local dimension, `k` the moment order, `θ` the half-norm target of
`AFwdLe`, and `Δ > 0` a lower bound on the path gap `PathGapGe q k Δ` (for paths of ALL lengths `b ≥ 2`, short paths
included). All logarithms are natural.

## Definitions (in `Results/ConstantsInternal.lean` and `BasicStatement.lean`)

* `midJ k = k / 2` (pair-removal levels);
* `midT θ = 2θ²` (entropy target, Pinsker), `midTmin k θ = midT θ / 4^{midJ k}`;
* `midEll L D q k θ = ⌈log_q (64 k² n / tmin)⌉₊` (tile length ℓ);
* `midKblk = (12 k ℓ log q + 3)/Δ + 4` (block coefficient for blocks of at most `3ℓ` sites);
* `midLam = log(4 k n log q / tmin)`;
* **`etaMid L D q k θ = θ⁴ / (64 · 4^k k³ n log q)`**, the seed accuracy.

The sweep count `Nmid` of brickwork and its rates are in `Misc/Designs/StrongKDesign/MiddleConstStatement.lean`.

## Main results

For `2 ≤ q`, `1 ≤ k`, `2 ≤ L`, `1 ≤ D`, `0 < θ ≤ 1/2`, `0 < Δ`:
* `midTmin_pos`, `midTmin_le_half`, `etaMid_pos`, `midLam_pos`, `midKblk_ge_four`;
* `le_pow_midEll`: `64 k² n / tmin ≤ q^ℓ`; hence `one_le_midEll`, `two_mul_sq_le_pow_midEll` (`2k² ≤ q^ℓ`, SHH's
  condition) and `mul_le_midTmin_mul_pow_midEll` (`64 k² n ≤ tmin q^ℓ`, the size condition for the gluing error).
-/

noncomputable section

namespace StrongKDesign

section Arith

variable {L D q k : ℕ} {Δ θ : ℝ}

theorem midT_pos (hθ : 0 < θ) : 0 < midT θ := by unfold midT; positivity

theorem midT_le_half (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) : midT θ ≤ 1 / 2 := by
  unfold midT; nlinarith

theorem midTmin_pos (hθ : 0 < θ) : 0 < midTmin k θ := by
  unfold midTmin; exact div_pos (midT_pos hθ) (by positivity)

theorem midTmin_le_midT (hθ : 0 < θ) : midTmin k θ ≤ midT θ :=
  div_le_self (midT_pos hθ).le (one_le_pow₀ (by norm_num))

theorem midTmin_le_half (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) : midTmin k θ ≤ 1 / 2 :=
  (midTmin_le_midT hθ).trans (midT_le_half hθ hθ2)

/-- `n = L^D ≥ 2`. -/
theorem two_le_pow_sites (hL : 2 ≤ L) (hD : 1 ≤ D) : (2 : ℝ) ≤ (L : ℝ) ^ D := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  calc (2 : ℝ) ≤ L := hL'
    _ ≤ (L : ℝ) ^ D := le_self_pow₀ (by linarith) (by omega)

theorem log_q_pos (hq : 2 ≤ q) : 0 < Real.log q :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < q))

/-- `log q ≥ 1/2` for `q ≥ 2`. -/
theorem half_le_log_q (hq : 2 ≤ q) : 1 / 2 ≤ Real.log q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < q by linarith)
  have hinv : (q : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

theorem etaMid_pos (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hθ : 0 < θ) : 0 < etaMid L D q k θ := by
  unfold etaMid
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have := log_q_pos hq
  apply div_pos (pow_pos hθ 4)
  exact mul_pos (mul_pos (mul_pos (by positivity) (pow_pos hk0 3)) (pow_pos hL0 D)) this

/-- `64 k² n / tmin ≤ q^ℓ`: the defining property of the tile length `ℓ = midEll`. -/
theorem le_pow_midEll (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hθ : 0 < θ) :
    64 * (k : ℝ) ^ 2 * (L : ℝ) ^ D / midTmin k θ ≤ (q : ℝ) ^ midEll L D q k θ := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hX : 0 < 64 * (k : ℝ) ^ 2 * (L : ℝ) ^ D / midTmin k θ :=
    div_pos (mul_pos (mul_pos (by norm_num) (pow_pos hk0 2)) (pow_pos hL0 D)) (midTmin_pos hθ)
  calc 64 * (k : ℝ) ^ 2 * (L : ℝ) ^ D / midTmin k θ
      = (q : ℝ) ^ Real.logb q (64 * (k : ℝ) ^ 2 * (L : ℝ) ^ D / midTmin k θ) :=
        (Real.rpow_logb (by linarith) hq1.ne' hX).symm
    _ ≤ (q : ℝ) ^ ((midEll L D q k θ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hq1.le (Nat.le_ceil _)
    _ = (q : ℝ) ^ midEll L D q k θ := Real.rpow_natCast _ _

/-- `64 k² n ≤ tmin · q^ℓ` (multiplied-out form of `le_pow_midEll`): the size condition that makes the additive
gluing error, of order `k² n / q^ℓ`, at most `tmin / 64`. -/
theorem mul_le_midTmin_mul_pow_midEll (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hθ : 0 < θ) :
    64 * (k : ℝ) ^ 2 * (L : ℝ) ^ D ≤ midTmin k θ * (q : ℝ) ^ midEll L D q k θ := by
  have h := le_pow_midEll (D := D) hq hk hL hθ
  rw [div_le_iff₀ (midTmin_pos hθ)] at h
  linarith

/-- `2 k² ≤ q^ℓ` (SHH's condition on the overlap dimension). -/
theorem two_mul_sq_le_pow_midEll (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) : 2 * (k : ℝ) ^ 2 ≤ (q : ℝ) ^ midEll L D q k θ := by
  have h := mul_le_midTmin_mul_pow_midEll (D := D) hq hk hL hθ
  have ht := midTmin_le_half (k := k) hθ hθ2
  have ht0 := midTmin_pos (k := k) hθ
  have hn := two_le_pow_sites hL hD
  have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
  have hp : (0 : ℝ) ≤ (q : ℝ) ^ midEll L D q k θ := by positivity
  have h1 : 2 * (k : ℝ) ^ 2 ≤ 64 * (k : ℝ) ^ 2 * (L : ℝ) ^ D := by nlinarith
  have h2 : midTmin k θ * (q : ℝ) ^ midEll L D q k θ ≤ (q : ℝ) ^ midEll L D q k θ := by nlinarith
  linarith

theorem one_le_midEll (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) : 1 ≤ midEll L D q k θ := by
  have h := two_mul_sq_le_pow_midEll hq hk hL hD hθ hθ2
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hk)
  by_contra hc
  have h0 : midEll L D q k θ = 0 := by omega
  rw [h0, pow_zero] at h
  linarith

theorem midLam_pos (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    0 < midLam L D q k θ := by
  unfold midLam
  apply Real.log_pos
  rw [lt_div_iff₀ (midTmin_pos hθ)]
  have ht := midTmin_le_half (k := k) hθ hθ2
  have hlq := half_le_log_q hq
  have hn := two_le_pow_sites hL hD
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn : (2 : ℝ) ≤ (k : ℝ) * (L : ℝ) ^ D := by nlinarith
  have h3 : 2 * Real.log q ≤ (k : ℝ) * (L : ℝ) ^ D * Real.log q :=
    mul_le_mul_of_nonneg_right hkn (by linarith)
  nlinarith

theorem midKblk_ge_four (hq : 2 ≤ q) (hΔ : 0 < Δ) : 4 ≤ midKblk L D q k Δ θ := by
  unfold midKblk
  have hlq := (log_q_pos hq).le
  have h1 : 0 ≤ 12 * (k : ℝ) * (midEll L D q k θ : ℝ) := by positivity
  have h2 : 0 ≤ 12 * (k : ℝ) * (midEll L D q k θ : ℝ) * Real.log q := mul_nonneg h1 hlq
  have : 0 ≤ (12 * (k : ℝ) * (midEll L D q k θ : ℝ) * Real.log q + 3) / Δ :=
    div_nonneg (by linarith) hΔ.le
  linarith

end Arith

end StrongKDesign
