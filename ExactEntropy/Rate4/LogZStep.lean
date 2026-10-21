import ExactEntropy.Rate4.XiBound
import RqcLean.Matrix.SpecSum
import RqcLean.Probability.Integrable
import RqcLean.Spectral.PowerSums

/-!
# Rate note 4, Lemma 3.2 (l. 197–227): one step of `log Z`

`ℓ(u, M) = log(1 + ξ(u, M))` (`ell`), `a(M) = E_u ℓ(u, M)` (`aell`), `Δ = ℓ − a`. With `M = X_t(V)` frozen
(`1 + ξ(u, X_t V) = Z_{t+1}(cons u V)/Z_t(V) > 0` by `Rate.Z_cons`), `|ξ| ≤ ε` (`xi_abs_le_X`), `E_u ξ = 0`,
`E_u ξ² ≤ κ/d` (`xi_sq_int_le`):
* `ell_abs_le`: `|ℓ| ≤ ε/(1 − ε)` (`|log(1+u)| ≤ |u|/(1−|u|)`), hence `|a| ≤ ε/(1−ε)` (`abs_aell_le`);
* `aell_nonpos`, `aell_ge` (drift, l. 209–210): `−(κ/d)/(2(1−ε)²) ≤ a ≤ 0`
  (`u − u²/(2(1−ε)²) ≤ log(1+u) ≤ u` for `|u| ≤ ε`);
* `integral_Delta_sq_le` (l. 213–214): `E_u Δ² ≤ E_u ℓ² ≤ E_u ξ²/(1−ε)² ≤ (κ/d)/(1−ε)²`;
* continuity/integrability in `u` and in the path (for `Rate.integral_cons`).
-/

open MeasureTheory Matrix Rqc

noncomputable section

namespace Rate4

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- `ℓ(u, M) = log(1 + ξ(u, M))` -/
def ell (u : UG d) (M : Matrix (Fin d) (Fin d) ℂ) : ℝ := Real.log (1 + Rate.xi B u M)

/-- `a(M) = E_u log(1 + ξ(u, M))` -/
def aell (M : Matrix (Fin d) (Fin d) ℂ) : ℝ := ∫ u, ell B u M ∂haarU

/-- `tr X_t > 0` -/
theorem lzs_trace_pos (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (V : Fin t → UG d) :
    0 < (Walk.X B t V).trace.re := by
  have hPD := Walk.X_posDef B hB t V
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [hPD.1.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact Finset.sum_pos (fun i _ => by simpa using hPD.eigenvalues_pos i) Finset.univ_nonempty

/-- `Z_t > 0` -/
theorem lzs_Z_pos (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (V : Fin t → UG d) :
    0 < Walk.Z B t V := by
  have hPD := Walk.X_posDef B hB t V
  unfold Walk.Z
  rw [Rqc.specSum_id hPD.1]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  exact div_pos (lzs_trace_pos B hd hB t V) hd'

/-- joint continuity of `(u, V) ↦ ξ(u, X_t V)` -/
theorem lzs_continuous_xi_X (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) :
    Continuous fun p : UG d × (Fin t → UG d) => Rate.xi B p.1 (Walk.X B t p.2) := by
  have hcoe1 : Continuous (fun p : UG d × (Fin t → UG d) =>
      (p.1 : Matrix (Fin d) (Fin d) ℂ)) := Rqc.continuous_coe.comp continuous_fst
  have hX2 : Continuous (fun p : UG d × (Fin t → UG d) => Walk.X B t p.2) :=
    (Walk.continuous_X B t).comp continuous_snd
  have hnum : Continuous (fun p : UG d × (Fin t → UG d) =>
      ((B * Bᴴ - 1) * (star (p.1 : Matrix (Fin d) (Fin d) ℂ) * Walk.X B t p.2 *
        (p.1 : Matrix (Fin d) (Fin d) ℂ))).trace.re) :=
    Complex.continuous_re.comp
      ((continuous_const.matrix_mul ((hcoe1.matrix_conjTranspose.matrix_mul hX2).matrix_mul
        hcoe1)).matrix_trace)
  have hden : Continuous (fun p : UG d × (Fin t → UG d) =>
      (Walk.X B t p.2).trace.re) := Complex.continuous_re.comp hX2.matrix_trace
  exact hnum.div hden (fun p => (lzs_trace_pos B hd hB t p.2).ne')

/-- `|log(1 + x)| ≤ |x|/(1 − e)` for `|x| ≤ e < 1` -/
theorem lzs_abs_log_le {x e : ℝ} (hx : |x| ≤ e) (he : e < 1) :
    |Real.log (1 + x)| ≤ |x| / (1 - e) := by
  have hx1 : |-x| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx1 0
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, sub_neg_eq_add, abs_neg, pow_one] at h
  refine h.trans (div_le_div_of_nonneg_left (abs_nonneg x) (by linarith : (0:ℝ) < 1 - e)
    (by linarith : 1 - e ≤ 1 - |x|))

/-- `log(1 + x) ≥ x − x²/(2(1 − e)²)` for `|x| ≤ e < 1` -/
theorem lzs_log_ge {x e : ℝ} (hx : |x| ≤ e) (he : e < 1) :
    x - x ^ 2 / (2 * (1 - e) ^ 2) ≤ Real.log (1 + x) := by
  have hx1 : |-x| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx1 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    sub_neg_eq_add, abs_neg] at h
  norm_num at h
  -- `h : |-x + x²/2 + log(1+x)| ≤ |x|³/(1 − |x|)`
  have ha0 : 0 ≤ |x| := abs_nonneg x
  have hc : 0 < 1 - e := by linarith
  have hca : 0 < 1 - |x| := by linarith
  have hlow := (abs_le.1 h).1
  have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  -- `x²/2 + |x|³/(1−|x|) ≤ x²/(2(1−e)²)`
  have key : |x| ^ 3 / (1 - |x|) ≤ x ^ 2 / (2 * (1 - e) ^ 2) - x ^ 2 / 2 := by
    rw [hx2, div_le_iff₀ hca]
    have : |x| ^ 2 / (2 * (1 - e) ^ 2) - |x| ^ 2 / 2
        = |x| ^ 2 * (1 - (1 - e) ^ 2) / (2 * (1 - e) ^ 2) := by field_simp
    rw [this, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    -- `2|x|(1−e)² ≤ (1 − (1−e)²)(1 − |x|)` after dividing by `|x|²`
    have hpoly : 2 * |x| * (1 - e) ^ 2 ≤ (1 - (1 - e) ^ 2) * (1 - |x|) := by
      nlinarith [mul_nonneg ha0 (sq_nonneg e), mul_nonneg (sub_nonneg.2 hx) hc.le,
        mul_nonneg (sub_nonneg.2 hx) (mul_nonneg hc.le hc.le), mul_nonneg ha0 hc.le]
    nlinarith [mul_le_mul_of_nonneg_left hpoly (sq_nonneg |x|)]
  linarith

/-- `1 + ξ(u, X_t V) > 0` -/
theorem one_add_xi_pos (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (V : Fin t → UG d) (u : UG d) :
    0 < 1 + Rate.xi B u (Walk.X B t V) := by
  have h := Rate.Z_cons B hd hB t u V
  have h1 := lzs_Z_pos B hd hB (t + 1) (Fin.cons u V)
  have h0 := lzs_Z_pos B hd hB t V
  rw [h] at h1
  exact pos_of_mul_pos_right h1 h0.le

theorem continuous_ell_X (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) :
    Continuous fun p : UG d × (Fin t → UG d) => ell B p.1 (Walk.X B t p.2) := by
  unfold ell
  exact (continuous_const.add (lzs_continuous_xi_X B hd hB t)).log
    (fun p => (one_add_xi_pos B hd hB t p.2 p.1).ne')

theorem continuous_aell_X (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) :
    Continuous fun V : Fin t → UG d => aell B (Walk.X B t V) := by
  have h0 := (continuous_ell_X B hd hB t).comp (continuous_swap (X := Fin t → UG d) (Y := UG d))
  have hf : Continuous (fun q : (Fin t → UG d) × UG d => ell B q.2 (Walk.X B t q.1)) := h0
  have h := continuous_parametric_integral_of_continuous (μ := (haarU : Measure (UG d)))
    (f := fun (V : Fin t → UG d) (u : UG d) => ell B u (Walk.X B t V)) hf
    (isCompact_univ (X := UG d))
  simp only [Measure.restrict_univ] at h
  exact h

/-- `u ↦ ℓ(u, X_t V)` is continuous -/
theorem lzs_continuous_ell_u (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (V : Fin t → UG d) :
    Continuous (fun u : UG d => ell B u (Walk.X B t V)) := by
  have h0 := (continuous_ell_X B hd hB t).comp (Continuous.prodMk_left (X := UG d) V)
  exact h0

/-- `u ↦ ξ(u, X_t V)` is continuous -/
theorem lzs_continuous_xi_u (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (V : Fin t → UG d) :
    Continuous (fun u : UG d => Rate.xi B u (Walk.X B t V)) := by
  have h0 := (lzs_continuous_xi_X B hd hB t).comp (Continuous.prodMk_left (X := UG d) V)
  exact h0

theorem ell_abs_le (hd : 0 < d) (hB : IsUnit B.det) (hε : Rqc.PowerSums.ε (Setting.stepC B) < 1)
    (t : ℕ) (V : Fin t → UG d) (u : UG d) :
    |ell B u (Walk.X B t V)|
      ≤ Rqc.PowerSums.ε (Setting.stepC B) / (1 - Rqc.PowerSums.ε (Setting.stepC B)) := by
  have hx := xi_abs_le_X B hd hB t V u
  unfold ell
  exact (lzs_abs_log_le hx hε).trans (div_le_div_of_nonneg_right hx (by linarith))

theorem abs_aell_le (hd : 0 < d) (hB : IsUnit B.det) (hε : Rqc.PowerSums.ε (Setting.stepC B) < 1)
    (t : ℕ) (V : Fin t → UG d) :
    |aell B (Walk.X B t V)|
      ≤ Rqc.PowerSums.ε (Setting.stepC B) / (1 - Rqc.PowerSums.ε (Setting.stepC B)) := by
  unfold aell
  refine (abs_integral_le_integral_abs).trans ?_
  have h := integral_mono (Rqc.integrable_of_continuous haarU (lzs_continuous_ell_u B hd hB t V).abs)
    (integrable_const (Rqc.PowerSums.ε (Setting.stepC B) / (1 - Rqc.PowerSums.ε (Setting.stepC B))))
    (fun u => ell_abs_le B hd hB hε t V u)
  simpa using h

/-- drift, upper side: `a ≤ E_u ξ = 0` -/
theorem aell_nonpos (hd : 0 < d) (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) < 1) (t : ℕ) (V : Fin t → UG d) :
    aell B (Walk.X B t V) ≤ 0 := by
  unfold aell
  rw [← Rate.xi_mean B hd htr (Walk.X B t V)]
  refine integral_mono (Rqc.integrable_of_continuous haarU (lzs_continuous_ell_u B hd hB t V))
    (Rqc.integrable_of_continuous haarU (lzs_continuous_xi_u B hd hB t V)) (fun u => ?_)
  have hpos := one_add_xi_pos B hd hB t V u
  have := Real.log_le_sub_one_of_pos hpos
  simp only [ell]
  linarith

/-- drift, lower side: `a ≥ −E_u ξ²/(2(1−ε)²) ≥ −(κ/d)/(2(1−ε)²)` -/
theorem aell_ge (hd : 4 ≤ d) (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) < 1) (t : ℕ) (V : Fin t → UG d) :
    -(Rqc.PowerSums.κ d (Setting.stepC B) / d / (2 * (1 - Rqc.PowerSums.ε (Setting.stepC B)) ^ 2))
      ≤ aell B (Walk.X B t V) := by
  have hd0 : 0 < d := by omega
  set e := Rqc.PowerSums.ε (Setting.stepC B) with he
  set c : ℝ := 2 * (1 - e) ^ 2 with hc
  have he1 : 0 < 1 - e := by linarith
  have hc0 : 0 < c := by rw [hc]; positivity
  have hI1 : Integrable (fun u => Rate.xi B u (Walk.X B t V)) haarU :=
    Rqc.integrable_of_continuous haarU (lzs_continuous_xi_u B hd0 hB t V)
  have hI2 : Integrable (fun u => Rate.xi B u (Walk.X B t V) ^ 2) haarU :=
    Rqc.integrable_of_continuous haarU ((lzs_continuous_xi_u B hd0 hB t V).pow 2)
  have hlow : ∫ u, (Rate.xi B u (Walk.X B t V) - Rate.xi B u (Walk.X B t V) ^ 2 / c) ∂haarU
      ≤ aell B (Walk.X B t V) := by
    unfold aell
    have hL : Integrable (fun u => ell B u (Walk.X B t V)) haarU :=
      Rqc.integrable_of_continuous haarU (lzs_continuous_ell_u B hd0 hB t V)
    refine integral_mono (hI1.sub (hI2.div_const c)) hL (fun u => ?_)
    simp only [ell]
    exact lzs_log_ge (xi_abs_le_X B hd0 hB t V u) hε
  rw [integral_sub hI1 (hI2.div_const c), integral_div, Rate.xi_mean B hd0 htr] at hlow
  have hsq := xi_sq_int_le B hd hB htr t V
  have : (∫ u, Rate.xi B u (Walk.X B t V) ^ 2 ∂haarU) / c
      ≤ Rqc.PowerSums.κ d (Setting.stepC B) / d / c := div_le_div_of_nonneg_right hsq hc0.le
  linarith

/-- conditional variance of the martingale increment: `E_u Δ² ≤ (κ/d)/(1−ε)²` -/
theorem integral_Delta_sq_le (hd : 4 ≤ d) (hB : IsUnit B.det)
    (htr : (Setting.stepMat B).trace.re = d) (hε : Rqc.PowerSums.ε (Setting.stepC B) < 1)
    (t : ℕ) (V : Fin t → UG d) :
    ∫ u, (ell B u (Walk.X B t V) - aell B (Walk.X B t V)) ^ 2 ∂haarU
      ≤ Rqc.PowerSums.κ d (Setting.stepC B) / d / (1 - Rqc.PowerSums.ε (Setting.stepC B)) ^ 2 := by
  have hd0 : 0 < d := by omega
  set e := Rqc.PowerSums.ε (Setting.stepC B) with he
  have he1 : 0 < 1 - e := by linarith
  have hc0 : 0 < (1 - e) ^ 2 := by positivity
  set a := aell B (Walk.X B t V) with ha
  have hL1 : Integrable (fun u => ell B u (Walk.X B t V)) haarU :=
    Rqc.integrable_of_continuous haarU (lzs_continuous_ell_u B hd0 hB t V)
  have hL2 : Integrable (fun u => ell B u (Walk.X B t V) ^ 2) haarU :=
    Rqc.integrable_of_continuous haarU ((lzs_continuous_ell_u B hd0 hB t V).pow 2)
  have hX2 : Integrable (fun u => Rate.xi B u (Walk.X B t V) ^ 2) haarU :=
    Rqc.integrable_of_continuous haarU ((lzs_continuous_xi_u B hd0 hB t V).pow 2)
  have hA : Integrable (fun u => ell B u (Walk.X B t V) ^ 2 - 2 * a * ell B u (Walk.X B t V))
      haarU := hL2.sub (hL1.const_mul (2 * a))
  -- `∫(ℓ − a)² = ∫ℓ² − a²`
  have hexp : ∀ u, (ell B u (Walk.X B t V) - a) ^ 2
      = ell B u (Walk.X B t V) ^ 2 - 2 * a * ell B u (Walk.X B t V) + a ^ 2 := fun u => by ring
  have hvar : ∫ u, (ell B u (Walk.X B t V) - a) ^ 2 ∂haarU
      = ∫ u, ell B u (Walk.X B t V) ^ 2 ∂haarU - a ^ 2 := by
    simp_rw [hexp]
    rw [integral_add hA (integrable_const _),
      integral_sub hL2 (hL1.const_mul (2 * a)), integral_const_mul, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    have : ∫ u, ell B u (Walk.X B t V) ∂haarU = a := rfl
    rw [this]; ring
  -- `ℓ² ≤ ξ²/(1−ε)²`
  have hpt : ∀ u, ell B u (Walk.X B t V) ^ 2 ≤ Rate.xi B u (Walk.X B t V) ^ 2 / (1 - e) ^ 2 := by
    intro u
    have h := lzs_abs_log_le (xi_abs_le_X B hd0 hB t V u) hε
    have h0 : 0 ≤ |ell B u (Walk.X B t V)| := abs_nonneg _
    have h2 := pow_le_pow_left₀ h0 h 2
    rw [sq_abs, div_pow, sq_abs] at h2
    exact h2
  have hmono := integral_mono hL2 (hX2.div_const _) hpt
  rw [integral_div] at hmono
  have hsq := xi_sq_int_le B hd hB htr t V
  have : (∫ u, Rate.xi B u (Walk.X B t V) ^ 2 ∂haarU) / (1 - e) ^ 2
      ≤ Rqc.PowerSums.κ d (Setting.stepC B) / d / (1 - e) ^ 2 := div_le_div_of_nonneg_right hsq hc0.le
  rw [hvar]
  nlinarith [sq_nonneg a]

end Rate4
