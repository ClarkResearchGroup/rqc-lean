import StrongKDesign.MiddleConst
import Mathlib.Analysis.Complex.ExponentialBounds
import StrongKDesign.MiddleConstStatement
import Misc.Designs.StrongKDesign.MiddleConstStatement

/-!
# Explicit constants of the middle theorem on `D`-dimensional brickwork: rates and sweep counts

The part of `Designs/Lift/StrongKDesign/MiddleConst.lean` that the main line does not use. The definitions are in
`Misc/Designs/StrongKDesign/MiddleConstStatement.lean`.

The rate `midA = 2 midA0` is what the additive gluing route of `Notes/plans/ROADMAP_no_hypotheses.md` (§1(b)) needs in
the ordinary and in the `Q` sector (each path edge lies in at most two blocks, gluing factor 1).

## Main results

* `midA0_nonneg`, `midA0_le_midA`, `two_mul_midA0_le_midA`;
* `sweepConstJSLog_le_midPsweep`: `4 (5 + (26/5) log c) g² ≤ midPsweep` for `1 ≤ c ≤ q^{4k}` (`g = midG D`);
* `le_midNord`, `le_midNq`, `midNord_le_Nmid`, `midNq_le_Nmid`;
* `blockCoeff_le_midKblk`: the coefficient `(4/M) max(1, ⌈log(4C)/(2 log(1/λ))⌉)` of the block factorisation is at
  most `midKblk` on path blocks of `b ≤ 3ℓ` sites.
-/

noncomputable section

namespace StrongKDesign

section Arith

variable {L D q k : ℕ} {Δ θ : ℝ}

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

theorem le_midNord : (1 + midA L D q k Δ θ) * midLam L D q k θ ≤ midNord L D q k Δ θ := Nat.le_ceil _

theorem le_midNq : (1 + midA0 L D q k Δ θ) * midLam L D q k θ ≤ midNq L D q k Δ θ := Nat.le_ceil _

theorem midNord_le_Nmid : midNord L D q k Δ θ ≤ Nmid L D q k Δ θ := Nat.le_add_right _ _

theorem midNq_le_Nmid (hk : 2 ≤ k) : midNq L D q k Δ θ ≤ Nmid L D q k Δ θ := by
  unfold Nmid
  have hJ : 1 ≤ midJ k := by unfold midJ; omega
  have : midNq L D q k Δ θ ≤ midJ k * midNq L D q k Δ θ := Nat.le_mul_of_pos_left _ hJ
  omega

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

end Arith

end StrongKDesign
