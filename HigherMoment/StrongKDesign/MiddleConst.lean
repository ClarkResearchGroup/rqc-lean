import Mathlib.Analysis.Complex.ExponentialBounds
import StrongKDesign.MiddleConstStatement

/-!
# Explicit constants of the middle theorem on `D`-dimensional brickwork

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md` §2 (milestone P12, arithmetic part). The definitions are in the
Mathlib-only audit-surface file `StrongKDesign/MiddleConstStatement.lean`; this file explains them and proves their
arithmetic properties.
The box `{0, …, L − 1}^D` has `n = L^D` sites; `q` is the local dimension, `k` the moment order, `θ` the half-norm
target of `AFwdLe`, and `Δ > 0` a lower bound on the path gap `PathGapGe q k Δ` (for paths of ALL lengths `b ≥ 2`,
short paths included). All logarithms are natural.

## Definitions (in `MiddleConstStatement.lean`)

* `midG D = 4D − 2` (gate overlap of a brickwork sweep), `midJ k = k / 2` (pair-removal levels);
* `midT θ = 2θ²` (entropy target, Pinsker), `midTmin k θ = midT θ / 4^{midJ k}`;
* `midEll L D q k θ = ⌈log_q (64 k² n / tmin)⌉₊` (tile length ℓ);
* `midKblk = (12 k ℓ log q + 3)/Δ + 4` (block coefficient for blocks of at most `3ℓ` sites);
* `midPsweep D q k = 4 (5 + (104/5) k log q) g²` (entropy produced per sweep, Eisert Lemma 4.2);
* `midA0 = midKblk · midPsweep`, `midA = 2 midA0` (sweep rates);
* `midLam = log(4 k n log q / tmin)`;
* `midNord = ⌈(1 + midA) midLam⌉₊`, `midNq = ⌈(1 + midA0) midLam⌉₊`;
* **`Nmid L D q k Δ θ = midNord + midJ k · midNq`** and **`etaMid L D q k θ = θ⁴ / (64 · 4^k k³ n log q)`**, the
  `N` and `η` of `MiddleBrickwork`.

The rate `midA = 2 midA0` is what the additive gluing route of the roadmap (§1(b)) needs in the ordinary and in the
`Q` sector (each path edge lies in at most two blocks, gluing factor 1).

## Main results

For `2 ≤ q`, `1 ≤ k`, `2 ≤ L`, `1 ≤ D`, `0 < θ ≤ 1/2`, `0 < Δ`:
* `midTmin_pos`, `midTmin_le_half`, `etaMid_pos`, `midLam_pos`, `midA0_nonneg`, `midA0_le_midA`,
  `two_mul_midA0_le_midA`;
* `le_pow_midEll`: `64 k² n / tmin ≤ q^ℓ`; hence `one_le_midEll`, `two_mul_sq_le_pow_midEll` (`2k² ≤ q^ℓ`, SHH's
  condition) and `mul_le_midTmin_mul_pow_midEll` (`64 k² n ≤ tmin q^ℓ`, the size condition for the gluing error);
* `blockCoeff_le_midKblk`: the coefficient `(4/M) max(1, ⌈log(4C)/(2 log(1/λ))⌉)` of the block factorisation
  (`Rqc.Drel_groupTwirl_le_avg_blockK`, `M = b − 1` path edges) is at most `midKblk` whenever `2 ≤ b ≤ 3ℓ`,
  `r ≤ k`, `0 ≤ λ ≤ 1 − Δ/M` and `1 ≤ C ≤ q^{2rb}`;
* `sweepConstJSLog_le_midPsweep`: `4 (5 + (26/5) log c) g² ≤ midPsweep` for `1 ≤ c ≤ q^{4k}` (`g = midG D`);
* `le_midNord`, `le_midNq`, `midNord_le_Nmid`, `midNq_le_Nmid`.

The sweep constant `midPsweep` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum
Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for
`ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`).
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

theorem midPsweep_nonneg : 0 ≤ midPsweep D q k := by
  unfold midPsweep
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hkl : 0 ≤ 104 / 5 * (k : ℝ) * Real.log q := mul_nonneg (by positivity) hlq
  have h2 : (0 : ℝ) ≤ (midG D : ℝ) ^ 2 := by positivity
  exact mul_nonneg (by linarith) h2

theorem midA0_nonneg (hq : 2 ≤ q) (hΔ : 0 < Δ) : 0 ≤ midA0 L D q k Δ θ :=
  mul_nonneg (by linarith [midKblk_ge_four (L := L) (D := D) (k := k) (θ := θ) hq hΔ]) midPsweep_nonneg

theorem midA0_le_midA (hq : 2 ≤ q) (hΔ : 0 < Δ) : midA0 L D q k Δ θ ≤ midA L D q k Δ θ := by
  unfold midA; linarith [midA0_nonneg (L := L) (D := D) (k := k) (θ := θ) hq hΔ]

/-- `midA = 2 midA0` (an equality by definition, stated as the inequality the recursions use). -/
theorem two_mul_midA0_le_midA : 2 * midA0 L D q k Δ θ ≤ midA L D q k Δ θ := by
  unfold midA; exact le_rfl

/-- The sweep constant `4 (5 + (26/5) log c) g²` (`sweepConstJSLog`) with `g = 4D − 2` and an index constant
`1 ≤ c ≤ q^{4k}` is at most `midPsweep = 4 (5 + (104/5) k log q) g²` (it is increasing in `c`, and
`log q^{4k} = 4 k log q`). The constant comes from Eisert Lemma 4.2 via the quantum Jensen–Shannon divergence,
Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ`
(`Rqc.Drel_le_log_mul_qjs`). -/
theorem sweepConstJSLog_le_midPsweep {c : ℝ} (hc1 : 1 ≤ c) (hc : c ≤ (q : ℝ) ^ (4 * k)) :
    4 * (5 + 26 / 5 * Real.log c) * (midG D : ℝ) ^ 2 ≤ midPsweep D q k := by
  unfold midPsweep
  have h2 : (0 : ℝ) ≤ (midG D : ℝ) ^ 2 := by positivity
  have hlog : Real.log c ≤ 4 * (k : ℝ) * Real.log q := by
    have h := Real.log_le_log (by linarith) hc
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  exact mul_le_mul_of_nonneg_right (by linarith) h2

/-- The coefficient `(4/M) · max(1, ⌈log(4C) / (2 log(1/λ))⌉₊)` of the block factorisation
(`Rqc.blockK`, `Rqc.Drel_groupTwirl_le_avg_blockK`) on a path block of `b` sites (`M = b − 1` edges) is at most
`midKblk`, when `2 ≤ b ≤ 3ℓ`, `r ≤ k`, the averaged edge channel contracts by `0 ≤ λ ≤ 1 − Δ/M` (path gap `Δ`), and
`1 ≤ C ≤ q^{2rb}` (index of the block twirl). -/
theorem blockCoeff_le_midKblk (hq : 2 ≤ q) (hΔ : 0 < Δ) {b r : ℕ} (hb2 : 2 ≤ b)
    (hb : b ≤ 3 * midEll L D q k θ) (hr : r ≤ k) {lam C : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ 1 - Δ / ((b - 1 : ℕ) : ℝ)) (hC1 : 1 ≤ C) (hC : C ≤ (q : ℝ) ^ (2 * r * b)) :
    4 * ((max 1 ⌈Real.log (4 * C) / (2 * Real.log (1 / lam))⌉₊ : ℕ) : ℝ) / ((b - 1 : ℕ) : ℝ)
      ≤ midKblk L D q k Δ θ := by
  show _ ≤ (12 * (k : ℝ) * (midEll L D q k θ : ℝ) * Real.log q + 3) / Δ + 4
  have hM : (1 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ b - 1)
  have hrb : 2 * r * b ≤ 6 * k * midEll L D q k θ := by
    calc 2 * r * b ≤ 2 * k * (3 * midEll L D q k θ) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hr) hb
      _ = 6 * k * midEll L D q k θ := by ring
  generalize ((b - 1 : ℕ) : ℝ) = M at hlam hM ⊢
  generalize midEll L D q k θ = ℓ at hrb ⊢
  have hM0 : 0 < M := by linarith
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h4C : 0 < 4 * C := by linarith
  have hlog4C0 : 0 ≤ Real.log (4 * C) := Real.log_nonneg (by linarith)
  have hlog4C : Real.log (4 * C) ≤ 3 / 2 + 6 * (k : ℝ) * (ℓ : ℝ) * Real.log q := by
    have h1 : Real.log (4 * C) ≤ Real.log (4 * (q : ℝ) ^ (2 * r * b)) := Real.log_le_log h4C (by linarith)
    rw [Real.log_mul (by norm_num) (pow_pos hq0 _).ne', Real.log_pow] at h1
    have h2 : Real.log 4 ≤ 3 / 2 := by
      have h2 := Real.log_two_lt_d9
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      linarith
    have h3 : ((2 * r * b : ℕ) : ℝ) ≤ 6 * (k : ℝ) * (ℓ : ℝ) := by exact_mod_cast hrb
    have h4 : ((2 * r * b : ℕ) : ℝ) * Real.log q ≤ 6 * (k : ℝ) * (ℓ : ℝ) * Real.log q :=
      mul_le_mul_of_nonneg_right h3 hlogq
    linarith
  have hΔM0 : 0 < Δ / M := div_pos hΔ hM0
  have hlam1 : lam ≤ 1 := by linarith
  have hY : 0 ≤ Real.log (4 * C) * M / (2 * Δ) := div_nonneg (mul_nonneg hlog4C0 hM0.le) (by linarith)
  have hden : 0 ≤ 2 * Real.log (1 / lam) := by
    rw [one_div, Real.log_inv]
    have := Real.log_nonpos hlam0 hlam1
    linarith
  have hy0 : 0 ≤ Real.log (4 * C) / (2 * Real.log (1 / lam)) := div_nonneg hlog4C0 hden
  have hyY : Real.log (4 * C) / (2 * Real.log (1 / lam)) ≤ Real.log (4 * C) * M / (2 * Δ) := by
    rcases hlam0.eq_or_lt with h | h
    · have h0 : Real.log (1 / lam) = 0 := by rw [← h]; simp
      rw [h0, mul_zero, div_zero]
      exact hY
    · have hl1 : 1 - lam ≤ Real.log (1 / lam) := by
        have := Real.one_sub_inv_le_log_of_pos (one_div_pos.mpr h)
        rwa [inv_div, div_one] at this
      have hΔM : Δ / M ≤ Real.log (1 / lam) := by linarith
      have hΔne : Δ ≠ 0 := hΔ.ne'
      have hMne : M ≠ 0 := hM0.ne'
      calc Real.log (4 * C) / (2 * Real.log (1 / lam)) ≤ Real.log (4 * C) / (2 * (Δ / M)) :=
            div_le_div_of_nonneg_left hlog4C0 (by linarith) (by linarith)
        _ = Real.log (4 * C) * M / (2 * Δ) := by field_simp
  have hceil : ((⌈Real.log (4 * C) / (2 * Real.log (1 / lam))⌉₊ : ℕ) : ℝ)
      ≤ 1 + Real.log (4 * C) * M / (2 * Δ) := by
    have := Nat.ceil_lt_add_one hy0
    linarith
  have hK : ((max 1 ⌈Real.log (4 * C) / (2 * Real.log (1 / lam))⌉₊ : ℕ) : ℝ)
      ≤ 1 + Real.log (4 * C) * M / (2 * Δ) := by
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) hceil
  have hΔne : Δ ≠ 0 := hΔ.ne'
  have hMne : M ≠ 0 := hM0.ne'
  have hkl : 0 ≤ (k : ℝ) * (ℓ : ℝ) * Real.log q := mul_nonneg (by positivity) hlogq
  calc 4 * ((max 1 ⌈Real.log (4 * C) / (2 * Real.log (1 / lam))⌉₊ : ℕ) : ℝ) / M
      ≤ 4 * (1 + Real.log (4 * C) * M / (2 * Δ)) / M :=
        div_le_div_of_nonneg_right (by linarith) hM0.le
    _ = 4 / M + 2 * Real.log (4 * C) / Δ := by field_simp; ring
    _ ≤ (12 * (k : ℝ) * (ℓ : ℝ) * Real.log q + 3) / Δ + 4 := by
        have h1 : 4 / M ≤ 4 := div_le_self (by norm_num) hM
        have h2 : 2 * Real.log (4 * C) / Δ ≤ (12 * (k : ℝ) * (ℓ : ℝ) * Real.log q + 3) / Δ :=
          div_le_div_of_nonneg_right (by linarith) hΔ.le
        linarith

theorem le_midNord : (1 + midA L D q k Δ θ) * midLam L D q k θ ≤ midNord L D q k Δ θ := Nat.le_ceil _

theorem le_midNq : (1 + midA0 L D q k Δ θ) * midLam L D q k θ ≤ midNq L D q k Δ θ := Nat.le_ceil _

theorem midNord_le_Nmid : midNord L D q k Δ θ ≤ Nmid L D q k Δ θ := Nat.le_add_right _ _

theorem midNq_le_Nmid (hk : 2 ≤ k) : midNq L D q k Δ θ ≤ Nmid L D q k Δ θ := by
  unfold Nmid
  have hJ : 1 ≤ midJ k := by unfold midJ; omega
  have : midNq L D q k Δ θ ≤ midJ k * midNq L D q k Δ θ := Nat.le_mul_of_pos_left _ hJ
  omega

end Arith

end StrongKDesign
