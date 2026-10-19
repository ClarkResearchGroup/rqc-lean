import ExactEntropy.Variance.Tier2

/-!
# Route 2: scalar (pure real arithmetic) parts of the final assembly

* `split_real`, `split_real_23`: threshold split at a general `z ∈ (0,1)` (and `z = 2/3`) as a
  real inequality; `dGm_split_z23`: the matrix-level pointwise split at `z = 2/3`
  (`m̃ₙ ≤ z⁻ⁿ m̂ₙ` on `{Z ≥ z}`, bad-event weight `(1-z)⁻²`).
* `Gcal`, `M2cal`, `Lam`: the functions of `route2_alt.tex` (`𝒢`, `M₂`, `Λ*`).
* `route2_scalar`: intermediate bound ⟹ `τ(1+τ)/d² e^{3τ/d}[14.34 + 4.5 log²(1+τ) + 4.5 Ḡ τ/d](1+3ε)²`.
-/

open Real
open scoped ComplexOrder

noncomputable section

namespace Route2

/-! ## Threshold split, real form -/

/-- pointwise threshold split at `z`: good event `Z ≥ z` (bound from `dG_pointwise` with
`m̃ₙ = m̂ₙ/Zⁿ`), bad event `Z < z` (`dG ≤ dḠ`, `(Z-1)² ≥ (1-z)²`). -/
theorem split_real (z d Z m2 m3 a g Gb : ℝ) (hz : 0 < z) (hz1 : z < 1) (hZ : 0 < Z)
    (hm2 : 0 ≤ m2) (hm3 : 0 ≤ m3) (ha : 0 < a) (hGb : 0 ≤ Gb) (hd : 0 ≤ d)
    (hgood : z ≤ Z → g ≤ (1065 / 1000 : ℝ) * a + (2148 / 1000 : ℝ) * (m3 / Z ^ 3) / a
        + 2 * (m2 / Z ^ 2) * Real.log a ^ 2)
    (hbad : g ≤ d * Gb) :
    g ≤ (1065 / 1000 : ℝ) * a + (2148 / 1000 : ℝ) * (m3 / z ^ 3) / a
        + 2 * (m2 / z ^ 2) * Real.log a ^ 2 + d * Gb / (1 - z) ^ 2 * (Z - 1) ^ 2 := by
  have h1z : 0 < 1 - z := by linarith
  have hlog : 0 ≤ Real.log a ^ 2 := sq_nonneg _
  have t4 : 0 ≤ d * Gb / (1 - z) ^ 2 * (Z - 1) ^ 2 := by positivity
  by_cases hzZ : z ≤ Z
  · have h := hgood hzZ
    have e3 : m3 / Z ^ 3 ≤ m3 / z ^ 3 :=
      div_le_div_of_nonneg_left hm3 (by positivity) (pow_le_pow_left₀ hz.le hzZ 3)
    have e2 : m2 / Z ^ 2 ≤ m2 / z ^ 2 :=
      div_le_div_of_nonneg_left hm2 (by positivity) (pow_le_pow_left₀ hz.le hzZ 2)
    have f3 : (2148 / 1000 : ℝ) * (m3 / Z ^ 3) / a ≤ (2148 / 1000 : ℝ) * (m3 / z ^ 3) / a :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e3 (by norm_num)) ha.le
    have f2 : 2 * (m2 / Z ^ 2) * Real.log a ^ 2 ≤ 2 * (m2 / z ^ 2) * Real.log a ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 (by norm_num)) hlog
    linarith
  · push Not at hzZ
    have hsq : (1 - z) ^ 2 ≤ (Z - 1) ^ 2 := by nlinarith
    have hb : d * Gb ≤ d * Gb / (1 - z) ^ 2 * (Z - 1) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have t1 : 0 ≤ (1065 / 1000 : ℝ) * a := by positivity
    have t3 : 0 ≤ (2148 / 1000 : ℝ) * (m3 / z ^ 3) / a := by positivity
    have t2 : 0 ≤ 2 * (m2 / z ^ 2) * Real.log a ^ 2 := by positivity
    linarith

/-- `z = 2/3`: constants `7.25 ≥ 2.148·27/8`, `4.5 = 2·(3/2)²`, `9 = (1-z)⁻²`. -/
theorem split_real_23 (d Z m2 m3 a g Gb : ℝ) (hZ : 0 < Z)
    (hm2 : 0 ≤ m2) (hm3 : 0 ≤ m3) (ha : 0 < a) (hGb : 0 ≤ Gb) (hd : 0 ≤ d)
    (hgood : 2 / 3 ≤ Z → g ≤ (1065 / 1000 : ℝ) * a + (2148 / 1000 : ℝ) * (m3 / Z ^ 3) / a
        + 2 * (m2 / Z ^ 2) * Real.log a ^ 2)
    (hbad : g ≤ d * Gb) :
    g ≤ (1065 / 1000 : ℝ) * a + (29 / 4 : ℝ) * m3 / a + (9 / 2 : ℝ) * m2 * Real.log a ^ 2
        + 9 * d * Gb * (Z - 1) ^ 2 := by
  have h := split_real (2 / 3) d Z m2 m3 a g Gb (by norm_num) (by norm_num) hZ hm2 hm3 ha hGb hd
    hgood hbad
  have hlog : 0 ≤ Real.log a ^ 2 := sq_nonneg _
  have e1 : (2148 / 1000 : ℝ) * (m3 / (2 / 3) ^ 3) / a ≤ (29 / 4 : ℝ) * m3 / a := by
    rw [show (29 / 4 : ℝ) * m3 / a = (29 / 4 : ℝ) * m3 * a⁻¹ from rfl,
      show (2148 / 1000 : ℝ) * (m3 / (2 / 3) ^ 3) / a
        = (2148 / 1000 : ℝ) * (27 / 8) * m3 * a⁻¹ by field_simp; norm_num; ring]
    have : 0 ≤ m3 * a⁻¹ := by positivity
    nlinarith
  have e2 : 2 * (m2 / (2 / 3) ^ 2) * Real.log a ^ 2 = (9 / 2 : ℝ) * m2 * Real.log a ^ 2 := by
    field_simp; ring
  have e3 : d * Gb / (1 - 2 / 3) ^ 2 * (Z - 1) ^ 2 = 9 * d * Gb * (Z - 1) ^ 2 := by
    rw [show (1 - 2 / 3 : ℝ) ^ 2 = 1 / 9 by norm_num]; ring
  linarith

/-! ## Matrix-level pointwise split at `z = 2/3` -/

open Matrix in
/-- `dGm_split` with `z = 2/3`:
`d·Gm X ≤ 1.065 a + 7.25 m̂₃/a + 4.5 m̂₂ log² a + 9 d Ḡ_d (Z−1)²`. -/
theorem dGm_split_z23 {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) (hd : 2 ≤ d)
    (a : ℝ) (ha : 0 < a) :
    (d : ℝ) * Variance.Gm X ≤ (1065 / 1000 : ℝ) * a
        + (29 / 4 : ℝ) * (Spectral.specSum (fun x => x ^ 3) X / d) / a
        + (9 / 2 : ℝ) * (Spectral.specSum (fun x => x ^ 2) X / d) * Real.log a ^ 2
        + 9 * d * Variance.Pointwise.Gbar d * (Spectral.specSum id X / d - 1) ^ 2 := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  set l := Variance.normEig hX.1
  have hpos : ∀ i, 0 < l i := Variance.normEig_pos hX
  have hsum : ∑ i, l i = 1 := Variance.normEig_sum hX hd0
  have hp := hX.eigenvalues_pos
  set Z := Spectral.specSum id X / d with hZ
  set m2 := Spectral.specSum (fun x => x ^ 2) X / d with hm2
  set m3 := Spectral.specSum (fun x => x ^ 3) X / d with hm3
  have hZ0 : 0 < Z := by
    rw [hZ, Spectral.specSum_of_isHermitian hX.1]
    exact div_pos (Finset.sum_pos (fun j _ => hp j) ⟨⟨0, hd0⟩, Finset.mem_univ _⟩) hdR
  have hm20 : 0 ≤ m2 := by
    rw [hm2, Spectral.specSum_of_isHermitian hX.1]
    exact div_nonneg (Finset.sum_nonneg fun j _ => by have := hp j; positivity) hdR.le
  have hm30 : 0 ≤ m3 := by
    rw [hm3, Spectral.specSum_of_isHermitian hX.1]
    exact div_nonneg (Finset.sum_nonneg fun j _ => by have := hp j; positivity) hdR.le
  have hGb := Variance.Gbar_nonneg hd
  rw [Variance.Gm_of_isHermitian hX.1]
  refine split_real_23 d Z m2 m3 a _ _ hZ0 hm20 hm30 ha hGb hdR.le ?_ ?_
  · intro _
    have hpw := Variance.Pointwise.dG_pointwise hpos hsum a ha
    rw [Variance.mt_normEig hX hd0, Variance.mt_normEig hX hd0] at hpw
    rw [← hZ, ← hm2, ← hm3] at hpw
    exact hpw
  · exact mul_le_mul_of_nonneg_left (Variance.Pointwise.G_le_Gbar hpos hsum hd) hdR.le

/-! ## The functions of `route2_alt.tex` -/

/-- `𝒢(τ)` at `z = 2/3`, with `Gb = Ḡ_d`. -/
def Gcal (d Gb τ : ℝ) : ℝ :=
  (1 + τ) * (1.065 + 13.267125 * exp (3 * τ / d) + 4.5 * exp (τ / d) * Real.log (1 + τ) ^ 2)
    + 4.5 * Gb * τ ^ 2 * exp (τ / d) / d

/-- `M₂(τ)` at `z = 2/3`. -/
def M2cal (d τ : ℝ) : ℝ := exp (τ / d) * (2.25 * (1 + τ) + 4.5 * τ ^ 2 / d)

/-- `c_ε = -log(1-ε)/ε` (`c₀ = 1`). -/
def cEps (ε : ℝ) : ℝ := if ε = 0 then 1 else -Real.log (1 - ε) / ε

def aEps (ε : ℝ) : ℝ := 1 / (1 - ε) ^ 2 + 1 / (1 - ε)
def bEps (ε : ℝ) : ℝ := 1 / (1 - ε) ^ 2
/-- `δ = log((1+ε)/(1-ε))` -/
def deltaEps (ε : ℝ) : ℝ := Real.log ((1 + ε) / (1 - ε))

/-- `Λ*(g, m)` of Theorem `inter`. -/
def Lam (d ε g m : ℝ) : ℝ :=
  cEps ε / (1 - ε) + aEps ε * Real.sqrt (g / d)
    + bEps ε * (deltaEps ε + 1 / Real.sqrt d) * Real.sqrt m

/-- the intermediate bound of Theorem `inter`:
`τ'/d² (√𝒢₁ + √8 ε Λ*(𝒢₁, M₂'))²`. -/
def interBound (d τ' ε g m : ℝ) : ℝ :=
  τ' / d ^ 2 * (Real.sqrt g + Real.sqrt 8 * ε * Lam d ε g m) ^ 2

/-- the final bound (constant 3). -/
def finalBound (d Gb τ ε : ℝ) : ℝ :=
  τ * (1 + τ) / d ^ 2 * exp (3 * τ / d) *
    (14.34 + 4.5 * Real.log (1 + τ) ^ 2 + 4.5 * Gb * τ / d) * (1 + 3 * ε) ^ 2

/-! ## Numerical lemmas -/

theorem inv_one_sub_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) : 1 / (1 - ε) ≤ 33 / 32 := by
  rw [div_le_iff₀ (by linarith)]; linarith

theorem cEps_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) : cEps ε ≤ 33 / 32 := by
  unfold cEps
  split_ifs with h
  · norm_num
  · have hpos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm h)
    have h1 : 0 < 1 - ε := by linarith
    have hl : Real.log (1 - ε) ≥ 1 - 1 / (1 - ε) := by
      have := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
      rw [Real.log_inv] at this
      rw [one_div]; linarith
    have hb : 1 / (1 - ε) - 1 ≤ 1 / 32 * 33 * ε := by
      have : 1 / (1 - ε) - 1 = ε / (1 - ε) := by field_simp; ring
      rw [this, div_le_iff₀ h1]; nlinarith
    rw [div_le_iff₀ hpos]
    nlinarith

theorem cEps_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) : 0 ≤ cEps ε := by
  unfold cEps
  split_ifs with h
  · norm_num
  · have hpos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm h)
    have h1 : 0 < 1 - ε := by linarith
    have : Real.log (1 - ε) ≤ 0 := Real.log_nonpos h1.le (by linarith)
    exact div_nonneg (by linarith) hpos.le

theorem deltaEps_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) : deltaEps ε ≤ 1 / 16 := by
  unfold deltaEps
  have h1 : 0 < 1 - ε := by linarith
  have hr : 0 < (1 + ε) / (1 - ε) := by positivity
  have := Real.log_le_sub_one_of_pos hr
  have hb : (1 + ε) / (1 - ε) - 1 ≤ 1 / 16 := by
    have : (1 + ε) / (1 - ε) - 1 = 2 * ε / (1 - ε) := by field_simp; ring
    rw [this, div_le_iff₀ h1]; nlinarith
  linarith

theorem deltaEps_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) : 0 ≤ deltaEps ε := by
  unfold deltaEps
  have h1 : 0 < 1 - ε := by linarith
  exact Real.log_nonneg (by rw [le_div_iff₀ h1]; linarith)

/-- `Ḡ_d ≥ 2` for `d ≥ 16` -/
theorem Gbar_ge_two {d : ℕ} (hd : 16 ≤ d) : 2 ≤ Variance.Pointwise.Gbar d := by
  unfold Variance.Pointwise.Gbar
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 := Real.log_two_gt_d9
  have hl16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hl15 : Real.log 15 ≥ Real.log 16 - 1 / 15 := by
    have : Real.log 15 - Real.log 16 = Real.log (15 / 16) := (Real.log_div (by norm_num) (by norm_num)).symm
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 / 15 by norm_num)
    have h' : Real.log (16 / 15) = - Real.log (15 / 16) := by
      rw [← Real.log_inv]; norm_num
    linarith
  have hl : Real.log 15 ≤ Real.log ((d : ℝ) - 1) := Real.log_le_log (by norm_num) (by linarith)
  have hl2 : 2.7 ≤ Real.log ((d : ℝ) - 1) := by norm_num at h2 ⊢; linarith
  have he : 0 ≤ exp (-2 : ℝ) := (exp_pos _).le
  nlinarith [sq_nonneg (Real.log ((d : ℝ) - 1)), Real.log_two_gt_d9]

/-- `4.5 Ḡ_d ≤ 0.667 log² d + 1.56 log d + 4.6` -/
theorem Gbar_explicit {d : ℕ} (hd : 2 ≤ d) :
    4.5 * Variance.Pointwise.Gbar d ≤ 0.667 * Real.log d ^ 2 + 1.56 * Real.log d + 4.6 := by
  unfold Variance.Pointwise.Gbar
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hl0 : 0 ≤ Real.log ((d : ℝ) - 1) := Real.log_nonneg (by linarith)
  have hl1 : Real.log ((d : ℝ) - 1) ≤ Real.log d := Real.log_le_log (by linarith) (by linarith)
  have h2 := Real.log_two_lt_d9
  have h2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he := Variance.Pointwise.exp_neg_two_le
  have hsq : Real.log ((d : ℝ) - 1) ^ 2 ≤ Real.log d ^ 2 := pow_le_pow_left₀ hl0 hl1 2
  have hl2 : Real.log 2 ^ 2 ≤ 0.6931471808 ^ 2 := pow_le_pow_left₀ h2'.le h2.le 2
  have hm : Real.log 2 * Real.log ((d : ℝ) - 1) ≤ 0.6931471808 * Real.log d :=
    mul_le_mul h2.le hl1 hl0 (by norm_num)
  nlinarith

/-! ## `route2_scalar` -/

theorem Gcal_ge (d Gb τ : ℝ) (hd : 0 < d) (hτ : 0 ≤ τ) (hGb : 0 ≤ Gb) : 14.33 ≤ Gcal d Gb τ := by
  unfold Gcal
  have he3 : 1 ≤ exp (3 * τ / d) := one_le_exp (by positivity)
  have h1 : 0 ≤ exp (τ / d) * Real.log (1 + τ) ^ 2 := by positivity
  have h2 : 0 ≤ 4.5 * Gb * τ ^ 2 * exp (τ / d) / d := by positivity
  nlinarith

theorem M2cal_le (d Gb τ : ℝ) (hd : 0 < d) (hτ : 0 ≤ τ) (hGb : 2 ≤ Gb) :
    M2cal d τ ≤ Gcal d Gb τ / 2 := by
  unfold M2cal Gcal
  have he13 : exp (τ / d) ≤ exp (3 * τ / d) :=
    exp_le_exp.mpr (by rw [div_le_div_iff_of_pos_right hd]; linarith)
  have he1 : 0 < exp (τ / d) := exp_pos _
  have hL : 0 ≤ Real.log (1 + τ) ^ 2 := sq_nonneg _
  have hA : 2.25 * (1 + τ) * exp (τ / d) ≤ (1 + τ) * (1.065 + 13.267125 * exp (3 * τ / d)) / 2 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + τ) (sub_nonneg.mpr he13),
      mul_nonneg (by linarith : (0:ℝ) ≤ 1 + τ) he1.le]
  have hB : 4.5 * τ ^ 2 / d * exp (τ / d) ≤ 4.5 * Gb * τ ^ 2 * exp (τ / d) / d / 2 := by
    have : 0 ≤ τ ^ 2 * exp (τ / d) / d := by positivity
    have e1 : 4.5 * τ ^ 2 / d * exp (τ / d) = 4.5 * (τ ^ 2 * exp (τ / d) / d) := by ring
    have e2 : 4.5 * Gb * τ ^ 2 * exp (τ / d) / d / 2 = 2.25 * Gb * (τ ^ 2 * exp (τ / d) / d) := by
      ring
    rw [e1, e2]; nlinarith
  have hC : 0 ≤ (1 + τ) * (4.5 * exp (τ / d) * Real.log (1 + τ) ^ 2) := by positivity
  nlinarith

theorem kappa_le (d Gb τ ε : ℝ) (hd : 16 ≤ d) (hτ : 0 ≤ τ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33)
    (hGb : 2 ≤ Gb) :
    Real.sqrt 8 * Lam d ε (Gcal d Gb τ) (M2cal d τ) ≤ 3 * Real.sqrt (Gcal d Gb τ) := by
  set G := Gcal d Gb τ with hGdef
  set M := M2cal d τ
  have hd0 : 0 < d := by linarith
  have hG14 : 14.33 ≤ G := Gcal_ge d Gb τ hd0 hτ (by linarith)
  have hMG : M ≤ G / 2 := M2cal_le d Gb τ hd0 hτ hGb
  set s := Real.sqrt G with hs
  have hs0 : 3.78 ≤ s := by
    rw [hs]; apply Real.le_sqrt_of_sq_le; norm_num; linarith
  have hss : s ^ 2 = G := Real.sq_sqrt (by linarith)
  have hsd : Real.sqrt (G / d) ≤ s / 4 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    rw [div_pow, hss, div_le_div_iff₀ hd0 (by norm_num)]
    nlinarith
  have hsM : Real.sqrt M ≤ 0.7072 * s := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, hss]; nlinarith
  have hd4 : 4 ≤ Real.sqrt d := by
    apply Real.le_sqrt_of_sq_le; nlinarith
  have hinv : 1 / Real.sqrt d ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hd4
  have h1 := inv_one_sub_le hε0 hε
  have h1' : 0 < 1 / (1 - ε) := by
    have : 0 < 1 - ε := by linarith
    positivity
  have hc := cEps_le hε0 hε
  have hc0 := cEps_nonneg hε0 hε
  have hδ := deltaEps_le hε0 hε
  have hδ0 := deltaEps_nonneg hε0 hε
  have hsq : 1 / (1 - ε) ^ 2 ≤ (33 / 32) ^ 2 := by
    rw [← one_div_pow]; exact pow_le_pow_left₀ h1'.le h1 2
  have hb : bEps ε ≤ (33 / 32) ^ 2 := hsq
  have hb0 : 0 ≤ bEps ε := by unfold bEps; positivity
  have ha : aEps ε ≤ (33 / 32) ^ 2 + 33 / 32 := by unfold aEps; linarith
  have ha0 : 0 ≤ aEps ε := by unfold aEps; positivity
  have hcd : cEps ε / (1 - ε) ≤ 33 / 32 * (33 / 32) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul hc h1 h1'.le (by norm_num)
  have hcd0 : 0 ≤ cEps ε / (1 - ε) := by
    have : 0 < 1 - ε := by linarith
    positivity
  -- pieces of Lam
  have T1 : cEps ε / (1 - ε) ≤ 0.2814 * s := by
    nlinarith
  have T2 : aEps ε * Real.sqrt (G / d) ≤ ((33 / 32) ^ 2 + 33 / 32) * (s / 4) :=
    mul_le_mul ha hsd (Real.sqrt_nonneg _) (by positivity)
  have T3 : bEps ε * (deltaEps ε + 1 / Real.sqrt d) * Real.sqrt M
      ≤ (33 / 32) ^ 2 * (1 / 16 + 1 / 4) * (0.7072 * s) := by
    have : deltaEps ε + 1 / Real.sqrt d ≤ 1 / 16 + 1 / 4 := by linarith
    have hpos : 0 ≤ deltaEps ε + 1 / Real.sqrt d := by positivity
    exact mul_le_mul (mul_le_mul hb this hpos (by positivity)) hsM (Real.sqrt_nonneg _)
      (by positivity)
  have hLam : Lam d ε G M ≤ 1.0401 * s := by
    unfold Lam; nlinarith
  have h8 : Real.sqrt 8 ≤ 2.8285 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLam0 : 0 ≤ Lam d ε G M := by
    unfold Lam
    have : 0 ≤ deltaEps ε + 1 / Real.sqrt d := by positivity
    positivity
  calc Real.sqrt 8 * Lam d ε G M ≤ 2.8285 * (1.0401 * s) :=
        mul_le_mul h8 hLam hLam0 (by norm_num)
    _ ≤ 3 * s := by nlinarith

theorem Lam_mono (d ε g m G M : ℝ) (hd : 0 < d) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33)
    (hg : g ≤ G) (hm : m ≤ M) : Lam d ε g m ≤ Lam d ε G M := by
  unfold Lam
  have h1 : 0 < 1 - ε := by linarith
  have ha : 0 ≤ aEps ε := by unfold aEps; positivity
  have hb : 0 ≤ bEps ε := by unfold bEps; positivity
  have hδ := deltaEps_nonneg hε0 hε
  have hc : 0 ≤ deltaEps ε + 1 / Real.sqrt d := by positivity
  have s1 : Real.sqrt (g / d) ≤ Real.sqrt (G / d) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hg hd.le)
  have s2 : Real.sqrt m ≤ Real.sqrt M := Real.sqrt_le_sqrt hm
  have := mul_le_mul_of_nonneg_left s1 ha
  have := mul_le_mul_of_nonneg_left s2 (mul_nonneg hb hc)
  linarith

/-- **`route2_scalar`**: if `𝒢₁ ≤ 𝒢(τ)` and `M₂' ≤ M₂(τ)` (with `τ' ≤ τ`), then the
intermediate bound is at most the final bound with constant `3`. -/
theorem route2_scalar (d Gb τ τ' ε g m : ℝ) (hd : 16 ≤ d) (hτ' : 0 ≤ τ') (hττ : τ' ≤ τ)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) (hGb : 2 ≤ Gb)
    (hg : g ≤ Gcal d Gb τ) (hm : m ≤ M2cal d τ) :
    interBound d τ' ε g m ≤ finalBound d Gb τ ε := by
  have hd0 : 0 < d := by linarith
  have hτ : 0 ≤ τ := hτ'.trans hττ
  set G := Gcal d Gb τ with hGdef
  have hG14 : 14.33 ≤ G := Gcal_ge d Gb τ hd0 hτ (by linarith)
  have hs2 : Real.sqrt G ^ 2 = G := Real.sq_sqrt (by linarith)
  have hk := kappa_le d Gb τ ε hd hτ hε0 hε hGb
  have hLm := Lam_mono d ε g m G (M2cal d τ) hd0 hε0 hε hg hm
  have hsg : Real.sqrt g ≤ Real.sqrt G := Real.sqrt_le_sqrt hg
  have hX : Real.sqrt g + Real.sqrt 8 * ε * Lam d ε g m ≤ Real.sqrt G * (1 + 3 * ε) := by
    have : Real.sqrt 8 * ε * Lam d ε g m ≤ ε * (3 * Real.sqrt G) := by
      have h8 : 0 ≤ Real.sqrt 8 := Real.sqrt_nonneg _
      calc Real.sqrt 8 * ε * Lam d ε g m = ε * (Real.sqrt 8 * Lam d ε g m) := by ring
        _ ≤ ε * (Real.sqrt 8 * Lam d ε G (M2cal d τ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLm h8) hε0
        _ ≤ ε * (3 * Real.sqrt G) := mul_le_mul_of_nonneg_left hk hε0
    nlinarith
  have hX0 : 0 ≤ Real.sqrt g + Real.sqrt 8 * ε * Lam d ε g m := by
    have : 0 ≤ Lam d ε g m := by
      unfold Lam
      have h1 : 0 < 1 - ε := by linarith
      have : 0 ≤ deltaEps ε + 1 / Real.sqrt d := by
        have := deltaEps_nonneg hε0 hε; positivity
      have := cEps_nonneg hε0 hε
      have : 0 ≤ aEps ε := by unfold aEps; positivity
      have : 0 ≤ bEps ε := by unfold bEps; positivity
      positivity
    positivity
  have hX2 : (Real.sqrt g + Real.sqrt 8 * ε * Lam d ε g m) ^ 2 ≤ G * (1 + 3 * ε) ^ 2 := by
    calc _ ≤ (Real.sqrt G * (1 + 3 * ε)) ^ 2 := pow_le_pow_left₀ hX0 hX 2
      _ = G * (1 + 3 * ε) ^ 2 := by rw [mul_pow, hs2]
  -- tau * G bound
  have he13 : exp (τ / d) ≤ exp (3 * τ / d) :=
    exp_le_exp.mpr (by rw [div_le_div_iff_of_pos_right hd0]; linarith)
  have he3 : 1 ≤ exp (3 * τ / d) := one_le_exp (by positivity)
  have he1 : 0 < exp (τ / d) := exp_pos _
  have hL : 0 ≤ Real.log (1 + τ) ^ 2 := sq_nonneg _
  have hτG : τ * G ≤ τ * (1 + τ) * exp (3 * τ / d) *
      (14.34 + 4.5 * Real.log (1 + τ) ^ 2 + 4.5 * Gb * τ / d) := by
    have hGb0 : 0 ≤ Gb := by linarith
    have k1 : (1 + τ) * (1.065 + 13.267125 * exp (3 * τ / d))
        ≤ 14.34 * ((1 + τ) * exp (3 * τ / d)) := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + τ) (sub_nonneg.mpr he3),
        mul_nonneg (by linarith : (0:ℝ) ≤ 1 + τ) (by linarith : (0:ℝ) ≤ exp (3 * τ / d))]
    have k2 : (1 + τ) * (4.5 * exp (τ / d) * Real.log (1 + τ) ^ 2)
        ≤ 4.5 * Real.log (1 + τ) ^ 2 * ((1 + τ) * exp (3 * τ / d)) := by
      have := mul_le_mul_of_nonneg_right he13
        (by positivity : 0 ≤ 4.5 * Real.log (1 + τ) ^ 2 * (1 + τ))
      nlinarith
    have k3 : τ * (4.5 * Gb * τ ^ 2 * exp (τ / d) / d)
        ≤ τ * (1 + τ) * exp (3 * τ / d) * (4.5 * Gb * τ / d) := by
      have e : τ * (4.5 * Gb * τ ^ 2 * exp (τ / d) / d)
          = (4.5 * Gb / d) * τ ^ 2 * (τ * exp (τ / d)) := by ring
      have e' : τ * (1 + τ) * exp (3 * τ / d) * (4.5 * Gb * τ / d)
          = (4.5 * Gb / d) * τ ^ 2 * (( 1 + τ) * exp (3 * τ / d)) := by ring
      rw [e, e']
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have := mul_le_mul (show τ ≤ 1 + τ by linarith) he13 he1.le (by linarith)
      exact this
    have eG : τ * G = τ * ((1 + τ) * (1.065 + 13.267125 * exp (3 * τ / d))
        + (1 + τ) * (4.5 * exp (τ / d) * Real.log (1 + τ) ^ 2))
        + τ * (4.5 * Gb * τ ^ 2 * exp (τ / d) / d) := by
      rw [hGdef]; unfold Gcal; ring
    rw [eG]
    have := mul_le_mul_of_nonneg_left (add_le_add k1 k2) hτ
    nlinarith
  unfold interBound finalBound
  have hd2 : 0 < d ^ 2 := by positivity
  calc τ' / d ^ 2 * (Real.sqrt g + Real.sqrt 8 * ε * Lam d ε g m) ^ 2
      ≤ τ / d ^ 2 * (G * (1 + 3 * ε) ^ 2) := by
        apply mul_le_mul (div_le_div_of_nonneg_right hττ hd2.le) hX2 (by positivity)
        positivity
    _ = (τ * G) / d ^ 2 * (1 + 3 * ε) ^ 2 := by ring
    _ ≤ _ := by
        rw [show τ * (1 + τ) / d ^ 2 * exp (3 * τ / d) *
            (14.34 + 4.5 * Real.log (1 + τ) ^ 2 + 4.5 * Gb * τ / d) * (1 + 3 * ε) ^ 2
          = (τ * (1 + τ) * exp (3 * τ / d) *
            (14.34 + 4.5 * Real.log (1 + τ) ^ 2 + 4.5 * Gb * τ / d)) / d ^ 2 * (1 + 3 * ε) ^ 2
          by ring]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hτG hd2.le) (by positivity)

end Route2

#print axioms Route2.route2_scalar
#print axioms Route2.dGm_split_z23
#print axioms Route2.Gbar_ge_two
#print axioms Route2.Gbar_explicit
#print axioms Route2.split_real_23
