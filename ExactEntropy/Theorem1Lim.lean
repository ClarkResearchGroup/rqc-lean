import ExactEntropy.Theorem1LimStatement
import ExactEntropy.ConcProof3

/-!
# Proof of `Theorem1Lim` (qualitative Theorem 1)

From `theoremConc3` with `x = δ`.  Writing `τ = x d` (`x = τ/d`, `y = 1/d`), for `16 ≤ d`,
`0 ≤ x ≤ 1`, `0 ≤ ε ≤ 1/33`:
* `Vb_le_lim`: `Vb ≤ (e/2) x²`;
* `VS3_le_lim`: `V_S ≤ gLim x y = 2·56.44·e⁷ (x y + x²)`;
* `betaOd_le_lim`: `β ≤ fLim x y ε` (an explicit continuous function with `fLim 0 0 0 = 0`).
Then `x_n, y_n, ε_n → 0` gives `fLim → 0`, `gLim → 0`; eventually `β_n < δ/2` and
`P_n ≤ V_S/(δ − β_n)² ≤ 4 gLim/δ²`.
-/

open Matrix MeasureTheory Real Filter Topology

noncomputable section

namespace ExactEntropyStatement

theorem Vb_le_lim (d x : ℝ) (hd : 16 ≤ d) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Vb d (x * d) ≤ Real.exp 1 / 2 * x ^ 2 := by
  have hd0 : 0 < d := by linarith
  unfold Vb
  have e1 : (x * d) ^ 2 / (2 * d ^ 2) = x ^ 2 / 2 := by field_simp
  have h2 : x * d * (d - 1) / d ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hE : Real.exp (x * d * (d - 1) / d ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr h2
  have h3 : 1 - 1 / d ^ 2 ≤ 1 := by
    have : 0 ≤ 1 / d ^ 2 := by positivity
    linarith
  have h30 : 0 ≤ 1 - 1 / d ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
  rw [e1]
  have := mul_le_mul h3 hE (Real.exp_pos _).le (by norm_num)
  have hx2 : 0 ≤ x ^ 2 / 2 := by positivity
  calc x ^ 2 / 2 * (1 - 1 / d ^ 2) * Real.exp (x * d * (d - 1) / d ^ 2)
      = x ^ 2 / 2 * ((1 - 1 / d ^ 2) * Real.exp (x * d * (d - 1) / d ^ 2)) := by ring
    _ ≤ x ^ 2 / 2 * (1 * Real.exp 1) := mul_le_mul_of_nonneg_left this hx2
    _ = Real.exp 1 / 2 * x ^ 2 := by ring

/-- `gLim x y = 2·56.44·e⁷ (x y + x²)` -/
def gLim (x y : ℝ) : ℝ := 2 * 56.44 * Real.exp 7 * (x * y + x ^ 2)

theorem VS3_le_lim (d x ε : ℝ) (hd : 16 ≤ d) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 33) : VS3 d ε (x * d) ≤ gLim x d⁻¹ := by
  have hd0 : 0 < d := by linarith
  unfold VS3 Gam3 gLim
  set E := Real.exp (6.65 * (x * d) / d) with hEdef
  have hE : E ≤ Real.exp 7 := by
    rw [hEdef]; apply Real.exp_le_exp.mpr
    rw [show 6.65 * (x * d) / d = 6.65 * x by field_simp]; linarith
  have hq : (1 + 2.04 * ε) ^ 2 ≤ 2 := by nlinarith
  have hq0 : 0 ≤ (1 + 2.04 * ε) ^ 2 := sq_nonneg _
  have e : x * d * (56.44 * (1 + x * d) * E) * (1 + 2.04 * ε) ^ 2 / d ^ 2
      = 56.44 * (x * d⁻¹ + x ^ 2) * (E * (1 + 2.04 * ε) ^ 2) := by
    field_simp
  rw [e]
  have h1 : E * (1 + 2.04 * ε) ^ 2 ≤ Real.exp 7 * 2 :=
    mul_le_mul hE hq hq0 (Real.exp_pos _).le
  have h0 : 0 ≤ 56.44 * (x * d⁻¹ + x ^ 2) := by positivity
  have := mul_le_mul_of_nonneg_left h1 h0
  linarith

/-- the explicit majorant of `betaOd` -/
def fLim (x y ε : ℝ) : ℝ :=
  Real.exp 1 / 2 * x ^ 2 + √(Real.exp 1 / 2 * x ^ 2 * gLim x y)
    + (x ^ 2 + 10 * x * y + 2 * y ^ 2) / 24 + (x ^ 4 / 1440 + x ^ 3 * y / 540)
    + 1.11 * ε + x * ε * y + x * ε ^ 2 / 10

theorem betaOd_le_lim (d x ε : ℝ) (hd : 16 ≤ d) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 33) : betaOd d ε (x * d) ≤ fLim x d⁻¹ ε := by
  have hd0 : 0 < d := by linarith
  have hVb := Vb_le_lim d x hd hx0 hx1
  have hVS := VS3_le_lim d x ε hd hx0 hx1 hε0 hε
  have hVb0 : 0 ≤ Vb d (x * d) := by
    unfold Vb
    have : 0 ≤ 1 - 1 / d ^ 2 := by
      rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
    positivity
  have hVS0 : 0 ≤ VS3 d ε (x * d) := by unfold VS3 Gam3; positivity
  have hs : √(Vb d (x * d) * VS3 d ε (x * d)) ≤ √(Real.exp 1 / 2 * x ^ 2 * gLim x d⁻¹) :=
    Real.sqrt_le_sqrt (mul_le_mul hVb hVS hVS0 (by positivity))
  have e1 : ((x * d) ^ 2 + 10 * (x * d) + 2) / (24 * d ^ 2)
      = (x ^ 2 + 10 * x * d⁻¹ + 2 * d⁻¹ ^ 2) / 24 := by field_simp
  have e2 : ((x * d) ^ 4 / 1440 + (x * d) ^ 3 / 540) / d ^ 4
      = x ^ 4 / 1440 + x ^ 3 * d⁻¹ / 540 := by field_simp
  have e3 : x * d * ε / d ^ 2 = x * ε * d⁻¹ := by field_simp
  have e4 : x * d * ε ^ 2 / (10 * d) = x * ε ^ 2 / 10 := by field_simp
  unfold betaOd fLim
  rw [e1, e2, e3, e4]
  linarith

theorem fLim_tendsto {ι : Type*} {l : Filter ι} {x y e : ι → ℝ} (hx : Tendsto x l (𝓝 0))
    (hy : Tendsto y l (𝓝 0)) (he : Tendsto e l (𝓝 0)) :
    Tendsto (fun n => fLim (x n) (y n) (e n)) l (𝓝 0) := by
  have hc : Continuous fun p : ℝ × ℝ × ℝ => fLim p.1 p.2.1 p.2.2 := by
    unfold fLim gLim; fun_prop
  have h := (hc.tendsto ((0 : ℝ), (0 : ℝ), (0 : ℝ))).comp (hx.prodMk_nhds (hy.prodMk_nhds he))
  have h0 : fLim 0 0 0 = 0 := by unfold fLim gLim; simp
  rw [h0] at h
  exact h

theorem gLim_tendsto {ι : Type*} {l : Filter ι} {x y : ι → ℝ} (hx : Tendsto x l (𝓝 0))
    (hy : Tendsto y l (𝓝 0)) : Tendsto (fun n => gLim (x n) (y n)) l (𝓝 0) := by
  have h := ((hx.mul hy).add (hx.pow 2)).const_mul (2 * 56.44 * Real.exp 7)
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  exact h

theorem theorem1Lim : Theorem1Lim := by
  intro d B t htr hp2 ht hd hε hx δ hδ
  set x : ℕ → ℝ := fun n => κ (B n) * t n / d n with hxdef
  set y : ℕ → ℝ := fun n => ((d n : ℝ))⁻¹ with hydef
  have hy : Tendsto y atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hd
  have hf := fLim_tendsto hx hy hε
  have hg := gLim_tendsto hx hy
  have hg' : Tendsto (fun n => gLim (x n) (y n) / (δ / 2) ^ 2) atTop (𝓝 0) := by
    simpa using hg.div_const ((δ / 2) ^ 2)
  have ev1 : ∀ᶠ n in atTop, (16 : ℝ) ≤ d n := hd.eventually_ge_atTop 16
  have ev2 : ∀ᶠ n in atTop, ε (B n) ≤ 1 / 33 :=
    hε.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 33))
  have ev3 : ∀ᶠ n in atTop, x n ≤ 1 := hx.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have ev4 : ∀ᶠ n in atTop, fLim (x n) (y n) (ε (B n)) < δ / 2 :=
    hf.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < δ / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg'
    (Eventually.of_forall fun n => ENNReal.toReal_nonneg) ?_
  filter_upwards [ev1, ev2, ev3, ev4] with n h1 h2 h3 h4
  have hdn : (16 : ℕ) ≤ d n := by exact_mod_cast h1
  have hd0 : (0 : ℝ) < d n := by linarith
  have hε0 : 0 ≤ ε (B n) := norm_nonneg _
  have hκ : 0 ≤ κ (B n) := by
    unfold κ
    have : 0 ≤ (d n : ℝ) ^ 2 - 1 := by nlinarith
    exact div_nonneg (mul_nonneg (by positivity) (hp2 n).le) this
  have hx0 : 0 ≤ x n := by
    simp only [hxdef]; exact div_nonneg (mul_nonneg hκ (Nat.cast_nonneg _)) hd0.le
  have hτ : κ (B n) * t n = x n * d n := by simp only [hxdef]; field_simp
  have hβ : betaOd (d n) (ε (B n)) (κ (B n) * t n) < δ / 2 := by
    rw [hτ]; exact (betaOd_le_lim _ _ _ h1 hx0 h3 hε0 h2).trans_lt h4
  have hc := theoremConc3 (d n) (B n) (htr n) hdn h2 (hp2 n) (t n) (ht n) δ (by linarith)
  refine hc.trans ?_
  have hVS := VS3_le_lim _ _ _ h1 hx0 h3 hε0 h2
  rw [← hτ] at hVS
  have hVS0 : 0 ≤ VS3 (d n) (ε (B n)) (κ (B n) * t n) := by
    rw [hτ]; unfold VS3 Gam3; positivity
  have hδ2 : 0 < (δ / 2) ^ 2 := by positivity
  have hle : (δ / 2) ^ 2 ≤ (δ - betaOd (d n) (ε (B n)) (κ (B n) * t n)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  calc VS3 (d n) (ε (B n)) (κ (B n) * t n) / (δ - betaOd (d n) (ε (B n)) (κ (B n) * t n)) ^ 2
      ≤ VS3 (d n) (ε (B n)) (κ (B n) * t n) / (δ / 2) ^ 2 :=
        div_le_div_of_nonneg_left hVS0 hδ2 hle
    _ ≤ gLim (x n) (y n) / (δ / 2) ^ 2 := div_le_div_of_nonneg_right hVS hδ2.le

end ExactEntropyStatement

#print axioms ExactEntropyStatement.theorem1Lim
