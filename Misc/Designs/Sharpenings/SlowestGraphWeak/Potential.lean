import Misc.Designs.Sharpenings.SlowestGraphWeak.Influence

/-!
# The mean of an exponential of the number of blocks

The number of blocks minus one, plus a correction from the predictions of `siteSum`, is lowered by every random gate by
the factor `1 / (1 + θ/E)` in the mean, `θ = (1 - d) (1 - eta q)`, for any `0 < d < 1`. The correction is bounded by a
constant per site, and one gate changes it by at most a constant. So the same holds for the exponential of a small
multiple of this quantity.

The constants depend on `q` and `d` only: `rateC`, `jump` (the largest change by one gate), `expC` (the coefficient in
the exponential) and `sizeC` (the size of the corrected number of blocks per site).

## Main result

* `edgeMean_iterate_exp_le`: the mean of `exp (expC (N - 1))` after `T` gates is at most
  `exp (sizeC expC n (1 + θ/E)^(-T))`, for every number of sites and every `T`.
-/

open Finset

noncomputable section

namespace StrongDesign.SlowestGraphWeak

open BlockEquilibration StrongKDesign

variable {n : ℕ} {q d : ℝ} {w : Edge n → ℝ} {E : ℝ}

/-! ## The constants -/

/-- The rate of decay, a little below `1 - eta q`. -/
def rateC (q d : ℝ) : ℝ := (1 - d) * (1 - eta q)

/-- A bound for the change of the corrected number of blocks by one gate. -/
def jump (q d : ℝ) : ℝ := 1 + 16 * lossConst q / d

/-- The coefficient in the exponential. -/
def expC (q d : ℝ) : ℝ := d * (1 - eta q) / jump q d ^ 2

/-- The corrected number of blocks is at most `sizeC q d * n`. -/
def sizeC (q d : ℝ) : ℝ := 1 + 4 * lossConst q / d

theorem rateC_pos (hq : 2 ≤ q) (hd1 : d < 1) : 0 < rateC q d := by
  have h1 := (eta_bounds hq).2
  unfold rateC
  exact mul_pos (sub_pos.2 hd1) (sub_pos.2 h1)

theorem rateC_le_one (hq : 2 ≤ q) (hd0 : 0 < d) (hd1 : d < 1) : rateC q d ≤ 1 := by
  obtain ⟨h0, h1⟩ := eta_bounds hq
  have h2 : (1 - d) * (1 - eta q) ≤ 1 * 1 :=
    mul_le_mul (by linarith only [hd0]) (by linarith only [h0]) (by linarith only [h1]) zero_le_one
  unfold rateC
  linarith only [h2, hd1]

private theorem lossConst_nonneg' (hq : 2 ≤ q) : 0 ≤ lossConst q :=
  lossConst_nonneg (by linarith only [hq])

private theorem one_le_jump (hq : 2 ≤ q) (hd0 : 0 < d) : 1 ≤ jump q d := by
  have h : 0 ≤ 16 * lossConst q / d := div_nonneg (mul_nonneg (by norm_num) (lossConst_nonneg' hq)) hd0.le
  unfold jump
  linarith only [h]

private theorem jump_pos (hq : 2 ≤ q) (hd0 : 0 < d) : 0 < jump q d := zero_lt_one.trans_le (one_le_jump hq hd0)

theorem expC_pos (hq : 2 ≤ q) (hd0 : 0 < d) : 0 < expC q d := by
  have h1 := (eta_bounds hq).2
  unfold expC
  exact div_pos (mul_pos hd0 (sub_pos.2 h1)) (pow_pos (jump_pos hq hd0) 2)

private theorem expC_mul_jump_sq (hq : 2 ≤ q) (hd0 : 0 < d) : expC q d * jump q d ^ 2 = d * (1 - eta q) := by
  unfold expC
  exact div_mul_cancel₀ _ (pow_ne_zero 2 (jump_pos hq hd0).ne')

/-- `1 ≤ jump`, so `expC * jump ≤ d * (1 - eta q) ≤ 1`. -/
theorem expC_mul_jump_le_one (hq : 2 ≤ q) (hd0 : 0 < d) (hd1 : d < 1) : expC q d * jump q d ≤ 1 := by
  obtain ⟨h0, h1⟩ := eta_bounds hq
  have hJ := one_le_jump hq hd0
  have h2 : jump q d ≤ jump q d ^ 2 := by nlinarith only [hJ]
  have h3 := mul_le_mul_of_nonneg_left h2 (expC_pos hq hd0).le
  rw [expC_mul_jump_sq hq hd0] at h3
  have h4 : d * (1 - eta q) ≤ 1 * 1 :=
    mul_le_mul hd1.le (by linarith only [h0]) (by linarith only [h1]) zero_le_one
  linarith only [h3, h4]

theorem expC_le_one (hq : 2 ≤ q) (hd0 : 0 < d) (hd1 : d < 1) : expC q d ≤ 1 := by
  have h1 := mul_le_mul_of_nonneg_left (one_le_jump hq hd0) (expC_pos hq hd0).le
  have h2 := expC_mul_jump_le_one hq hd0 hd1
  linarith only [h1, h2]

theorem one_le_sizeC (hq : 2 ≤ q) (hd0 : 0 < d) : 1 ≤ sizeC q d := by
  have h : 0 ≤ 4 * lossConst q / d := div_nonneg (mul_nonneg (by norm_num) (lossConst_nonneg' hq)) hd0.le
  unfold sizeC
  linarith only [h]

/-! ## Linear combinations of the predictions -/

/-- The combination `P 0 + t ∑ (1 + t)^j P j - (1 + t)^m P m`, `j < m`. Its coefficients have the sum `0`. -/
private def combo (t : ℝ) (m : ℕ) (P : ℕ → ℝ) : ℝ :=
  P 0 + t * ∑ j ∈ range m, (1 + t) ^ j * P j - (1 + t) ^ m * P m

private theorem combo_const (t : ℝ) (m : ℕ) (u : ℝ) : combo t m (fun _ => u) = 0 := by
  change u + t * ∑ j ∈ range m, (1 + t) ^ j * u - (1 + t) ^ m * u = 0
  have hS : (∑ j ∈ range m, (1 + t) ^ j) * (1 + t - 1) = (1 + t) ^ m - 1 := geom_sum_mul (1 + t) m
  rw [← sum_mul]
  linear_combination u * hS

private theorem combo_sub (t : ℝ) (m : ℕ) (P P' : ℕ → ℝ) : combo t m P' - combo t m P =
    (P' 0 - P 0) + t * ∑ j ∈ range m, (1 + t) ^ j * (P' j - P j) - (1 + t) ^ m * (P' m - P m) := by
  have s : ∑ j ∈ range m, (1 + t) ^ j * (P' j - P j) =
      ∑ j ∈ range m, (1 + t) ^ j * P' j - ∑ j ∈ range m, (1 + t) ^ j * P j := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => mul_sub _ _ _
  rw [s]
  unfold combo
  ring

/-- The geometric sum with `y` for `(1 - eta q) / E`. -/
private theorem geom_aux {d y : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hy0 : 0 < y) (hy1 : y ≤ 1) (m : ℕ) :
    (1 - d) * y * ∑ j ∈ range m, (1 + (1 - d) * y) ^ j * (1 - y) ^ j ≤ (1 - d) / d ∧
      (1 + (1 - d) * y) ^ m * (1 - y) ^ m ≤ 1 := by
  have hd : 0 ≤ 1 - d := (sub_pos.2 hd1).le
  obtain ⟨x, hx⟩ : ∃ x, x = (1 + (1 - d) * y) * (1 - y) := ⟨_, rfl⟩
  have hpow : ∀ j : ℕ, (1 + (1 - d) * y) ^ j * (1 - y) ^ j = x ^ j := fun j => by rw [hx, mul_pow]
  have h0 : 0 ≤ (1 - d) * y := mul_nonneg hd hy0.le
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact mul_nonneg (by linarith only [h0]) (sub_nonneg.2 hy1)
  have h1 : 0 ≤ (1 - d) * y ^ 2 := mul_nonneg hd (sq_nonneg y)
  have hx' : x = 1 - d * y - (1 - d) * y ^ 2 := by rw [hx]; ring
  have hx1 : d * y ≤ 1 - x := by linarith only [hx', h1]
  have hdy : 0 < d * y := mul_pos hd0 hy0
  simp only [hpow]
  refine ⟨?_, pow_le_one₀ hx0 (by linarith only [hx1, hdy])⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j ∈ range m, x ^ j := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact sum_nonneg fun j _ => pow_nonneg hx0 j
  have hS1 : S * (x - 1) = x ^ m - 1 := by
    rw [hS]
    exact geom_sum_mul x m
  have hxm : 0 ≤ (1 - d) * x ^ m := mul_nonneg hd (pow_nonneg hx0 m)
  have h2 : (1 - d) * (d * y * S) ≤ (1 - d) * ((1 - x) * S) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx1 hS0) hd
  have h3 : (1 - x) * S = 1 - x ^ m := by linear_combination -hS1
  rw [h3] at h2
  rw [← hS, le_div_iff₀ hd0]
  linarith only [h2, hxm]

/-! ## The correction -/

/-- The correction with `m` gates still to come, multiplied by the weight `h`. -/
def corr (q d : ℝ) (w : Edge n → ℝ) (E : ℝ) (m : ℕ) (X : SLab n) : ℝ :=
  lossConst q * (siteSum q X + rateC q d / E * ∑ j ∈ range m, (1 + rateC q d / E) ^ j * predict q w j X -
    (1 + rateC q d / E) ^ m * predict q w m X)

/-- The number of blocks minus one, with the correction for `m` gates still to come. -/
def partsPot (q d : ℝ) (w : Edge n → ℝ) (E : ℝ) (m : ℕ) (X : SLab n) : ℝ :=
  (X.parts : ℝ) - 1 + corr q d w E m X / X.h q

/-- Without gates to come there is no correction, since `predict q w 0 = siteSum q` by definition. -/
theorem corr_zero (q d : ℝ) (w : Edge n → ℝ) (E : ℝ) (X : SLab n) : corr q d w E 0 X = 0 := by
  have h : predict q w 0 X = siteSum q X := rfl
  unfold corr
  rw [sum_range_zero, pow_zero, h]
  ring

/-- `edgeMean` of the linear combination in `corr`. -/
private theorem edgeMean_comb (q : ℝ) (w : Edge n → ℝ) (c t u : ℝ) (m : ℕ) (v : ℕ → ℝ) (G P : SLab n → ℝ)
    (F : ℕ → SLab n → ℝ) (X : SLab n) :
    edgeMean q w (fun Y => c * (G Y + t * ∑ j ∈ range m, v j * F j Y - u * P Y)) X =
      c * (edgeMean q w G X + t * ∑ j ∈ range m, v j * edgeMean q w (F j) X - u * edgeMean q w P X) := by
  have e1 : edgeMean q w (fun Y => ∑ j ∈ range m, v j * F j Y) X = ∑ j ∈ range m, v j * edgeMean q w (F j) X :=
    edgeMean_sum q w (range m) v F X
  have e2 : edgeMean q w (fun Y => t * ∑ j ∈ range m, v j * F j Y + -u * P Y) X =
      t * edgeMean q w (fun Y => ∑ j ∈ range m, v j * F j Y) X + -u * edgeMean q w P X :=
    congrFun (edgeMean_add_mul q t (-u) w (fun Y => ∑ j ∈ range m, v j * F j Y) P) X
  have e3 : edgeMean q w (fun Y => c * G Y + c * (t * ∑ j ∈ range m, v j * F j Y + -u * P Y)) X =
      c * edgeMean q w G X + c * edgeMean q w (fun Y => t * ∑ j ∈ range m, v j * F j Y + -u * P Y) X :=
    congrFun (edgeMean_add_mul q c c w G (fun Y => t * ∑ j ∈ range m, v j * F j Y + -u * P Y)) X
  have e0 : (fun Y : SLab n => c * (G Y + t * ∑ j ∈ range m, v j * F j Y - u * P Y)) =
      fun Y => c * G Y + c * (t * ∑ j ∈ range m, v j * F j Y + -u * P Y) := by
    funext Y
    ring
  rw [e0, e3, e2, e1]
  ring

private theorem edgeMean_predict (q : ℝ) (w : Edge n → ℝ) (j : ℕ) (X : SLab n) :
    edgeMean q w (predict q w j) X = predict q w (j + 1) X :=
  (congrFun (Function.iterate_succ_apply' (edgeMean q w) j (siteSum q)) X).symm

/-- The correction for one more gate to come. By linearity, and because one gate turns the prediction for `j` gates into
the prediction for `j + 1` gates. -/
theorem corr_succ (q d : ℝ) (w : Edge n → ℝ) (E : ℝ) (m : ℕ) (X : SLab n) :
    corr q d w E (m + 1) X = (1 + rateC q d / E) *
      (lossConst q * (siteSum q X - edgeMean q w (siteSum q) X) + edgeMean q w (corr q d w E m) X) := by
  have h0 : edgeMean q w (siteSum q) X = predict q w 1 X := edgeMean_predict q w 0 X
  have h1 : edgeMean q w (corr q d w E m) X = lossConst q * (edgeMean q w (siteSum q) X +
      rateC q d / E * ∑ j ∈ range m, (1 + rateC q d / E) ^ j * edgeMean q w (predict q w j) X -
        (1 + rateC q d / E) ^ m * edgeMean q w (predict q w m) X) :=
    edgeMean_comb q w (lossConst q) (rateC q d / E) ((1 + rateC q d / E) ^ m) m
      (fun j => (1 + rateC q d / E) ^ j) (siteSum q) (predict q w m) (fun j => predict q w j) X
  have h2 : ∑ j ∈ range m, (1 + rateC q d / E) ^ j * edgeMean q w (predict q w j) X =
      ∑ j ∈ range m, (1 + rateC q d / E) ^ j * predict q w (j + 1) X :=
    sum_congr rfl fun j _ => by rw [edgeMean_predict q w j X]
  have h3 : ∑ j ∈ range (m + 1), (1 + rateC q d / E) ^ j * predict q w j X =
      (1 + rateC q d / E) * ∑ j ∈ range m, (1 + rateC q d / E) ^ j * predict q w (j + 1) X + siteSum q X := by
    have h4 : predict q w 0 X = siteSum q X := rfl
    have h5 : ∑ j ∈ range m, (1 + rateC q d / E) ^ (j + 1) * predict q w (j + 1) X =
        (1 + rateC q d / E) * ∑ j ∈ range m, (1 + rateC q d / E) ^ j * predict q w (j + 1) X := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [pow_succ']; exact mul_assoc _ _ _
    rw [sum_range_succ', h5, h4, pow_zero, one_mul]
  rw [h1, h2, h0, edgeMean_predict q w m X]
  unfold corr
  rw [h3, pow_succ']
  generalize ∑ j ∈ range m, (1 + rateC q d / E) ^ j * predict q w (j + 1) X = S
  generalize (1 + rateC q d / E) ^ m = A
  ring

/-- The geometric sum in the bounds for the correction: `(1 + θ/E) (1 - g/E) ≤ 1 - d g/E`, `g = 1 - eta q`. -/
theorem geom_corr_le (hn : 2 ≤ n) (hq : 2 ≤ q) (hd0 : 0 < d) (hd1 : d < 1) (h : IsEdgeLaw w E) (m : ℕ) :
    rateC q d / E * ∑ j ∈ range m, (1 + rateC q d / E) ^ j * (1 - (1 - eta q) / E) ^ j ≤ (1 - d) / d ∧
      (1 + rateC q d / E) ^ m * (1 - (1 - eta q) / E) ^ m ≤ 1 := by
  obtain ⟨hη0, hη1⟩ := eta_bounds hq
  have hE1 : 1 ≤ E := h.one_le hn
  have hE0 : 0 < E := zero_lt_one.trans_le hE1
  have ht : rateC q d / E = (1 - d) * ((1 - eta q) / E) := by
    unfold rateC
    exact mul_div_assoc _ _ _
  have hy0 : 0 < (1 - eta q) / E := div_pos (sub_pos.2 hη1) hE0
  have hy1 : (1 - eta q) / E ≤ 1 := by
    rw [div_le_one hE0]
    linarith only [hη0, hE1]
  rw [ht]
  exact geom_aux hd0 hd1 hy0 hy1 m

private theorem rate_div_nonneg (hn : 2 ≤ n) (hq : 2 ≤ q) (hd1 : d < 1) (h : IsEdgeLaw w E) : 0 ≤ rateC q d / E :=
  div_nonneg (rateC_pos hq hd1).le (zero_le_one.trans (h.one_le hn))

/-- If two sequences differ by at most `B (1 - g/E)^j`, their combinations differ by at most `2 B / d`. -/
private theorem abs_combo_sub_le (hn : 2 ≤ n) (hq : 2 ≤ q) (hd0 : 0 < d) (hd1 : d < 1) (h : IsEdgeLaw w E) (m : ℕ)
    {P P' : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hD : ∀ j, |P' j - P j| ≤ B * (1 - (1 - eta q) / E) ^ j) :
    |combo (rateC q d / E) m P' - combo (rateC q d / E) m P| ≤ 2 * B / d := by
  obtain ⟨g1, g2⟩ := geom_corr_le hn hq hd0 hd1 h m
  have ht := rate_div_nonneg hn hq hd1 h
  have ha : 0 ≤ 1 + rateC q d / E := by linarith only [ht]
  rw [combo_sub]
  have h0 : |P' 0 - P 0| ≤ B := by
    have h := hD 0
    rwa [pow_zero, mul_one] at h
  have h1 : |∑ j ∈ range m, (1 + rateC q d / E) ^ j * (P' j - P j)| ≤
      B * ∑ j ∈ range m, (1 + rateC q d / E) ^ j * (1 - (1 - eta q) / E) ^ j := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (pow_nonneg ha j)]
    exact (mul_le_mul_of_nonneg_left (hD j) (pow_nonneg ha j)).trans (mul_left_comm _ _ _).le
  have h2 : |rateC q d / E * ∑ j ∈ range m, (1 + rateC q d / E) ^ j * (P' j - P j)| ≤ B * ((1 - d) / d) := by
    rw [abs_mul, abs_of_nonneg ht]
    exact ((mul_le_mul_of_nonneg_left h1 ht).trans (mul_left_comm _ _ _).le).trans (mul_le_mul_of_nonneg_left g1 hB)
  have h3 : |(1 + rateC q d / E) ^ m * (P' m - P m)| ≤ B * 1 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg ha m)]
    exact ((mul_le_mul_of_nonneg_left (hD m) (pow_nonneg ha m)).trans (mul_left_comm _ _ _).le).trans
      (mul_le_mul_of_nonneg_left g2 hB)
  have h4 : B + B * ((1 - d) / d) + B * 1 ≤ 2 * B / d := by
    have e1 : (1 - d) / d = 1 / d - 1 := by rw [sub_div, div_self hd0.ne']
    have e2 : 2 * B / d = 2 * (B * (1 / d)) := by ring
    have hi : 1 ≤ 1 / d := (one_le_div hd0).2 hd1.le
    have h5 := mul_le_mul_of_nonneg_left hi hB
    rw [e1, e2]
    linarith only [h5]
  obtain ⟨a1, a2⟩ := abs_le.1 h0
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  obtain ⟨c1, c2⟩ := abs_le.1 h3
  exact abs_le.2 ⟨by linarith only [a1, b1, c2, h4], by linarith only [a2, b2, c1, h4]⟩

private theorem corr_div (q d : ℝ) (w : Edge n → ℝ) (E : ℝ) (m : ℕ) (X : SLab n) :
    corr q d w E m X / X.h q = lossConst q * combo (rateC q d / E) m (fun j => predict q w j X / X.h q) := by
  have h0 : predict q w 0 X = siteSum q X := rfl
  have s : ∑ j ∈ range m, (1 + rateC q d / E) ^ j * (predict q w j X / X.h q) =
      (∑ j ∈ range m, (1 + rateC q d / E) ^ j * predict q w j X) / X.h q := by
    rw [sum_div]
    exact sum_congr rfl fun j _ => (mul_div_assoc _ _ _).symm
  change corr q d w E m X / X.h q = lossConst q * (predict q w 0 X / X.h q +
    rateC q d / E * ∑ j ∈ range m, (1 + rateC q d / E) ^ j * (predict q w j X / X.h q) -
      (1 + rateC q d / E) ^ m * (predict q w m X / X.h q))
  rw [s, h0]
  unfold corr
  ring

/-- **One gate changes the correction by at most a constant.** `predict_step` for `j = 0, …, m`, and the geometric sum
`geom_corr_le`. -/
theorem corr_step (hn : 2 ≤ n) (hq : 2 ≤ q) (hd0 : 0 < d) (hd1 : d < 1) (h : IsEdgeLaw w E) (m : ℕ) {X Y : SLab n}
    (hXY : IsStep X Y) (hX : X.h q ≠ 0) (hY : Y.h q ≠ 0) :
    |corr q d w E m Y / Y.h q - corr q d w E m X / X.h q| ≤ 16 * lossConst q / d := by
  have hc := lossConst_nonneg' hq
  have key : |combo (rateC q d / E) m (fun j => predict q w j Y / Y.h q) -
      combo (rateC q d / E) m (fun j => predict q w j X / X.h q)| ≤ 2 * 8 / d :=
    abs_combo_sub_le hn hq hd0 hd1 h m (by norm_num : (0 : ℝ) ≤ 8)
      (fun j => predict_step hn hq h hXY hX hY j)
  rw [corr_div, corr_div, ← mul_sub, abs_mul, abs_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left key hc).trans (le_of_eq (by ring))

/-- **The correction is at most a constant per site.** The coefficients of the predictions in `corr` have the sum `0`,
so the number `u` of `exists_predict_bound` can be subtracted from all of them. -/
theorem abs_corr_le (hn : 2 ≤ n) (hq : 2 ≤ q) (hd0 : 0 < d) (hd1 : d < 1) (h : IsEdgeLaw w E) (m : ℕ) {X : SLab n}
    (hX : X.h q ≠ 0) : |corr q d w E m X / X.h q| ≤ 4 * lossConst q / d * n := by
  have hc := lossConst_nonneg' hq
  obtain ⟨u, hu⟩ := exists_predict_bound hn hq h hX
  have hB : (0 : ℝ) ≤ 2 * n := mul_nonneg zero_le_two (Nat.cast_nonneg n)
  have key : |combo (rateC q d / E) m (fun j => predict q w j X / X.h q) -
      combo (rateC q d / E) m (fun _ => u)| ≤ 2 * (2 * n) / d :=
    abs_combo_sub_le hn hq hd0 hd1 h m hB hu
  rw [combo_const, sub_zero] at key
  rw [corr_div, abs_mul, abs_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left key hc).trans (le_of_eq (by ring))

/-! ## The size of the corrected number of blocks -/

private theorem parts_le (X : SLab n) : X.parts ≤ n := by
  simpa [SLab.parts] using card_image_le (s := (univ : Finset (Fin n))) (f := X.l)

private theorem partsPot_le (hn : 2 ≤ n) (hq : 2 ≤ q) (hd0 : 0 < d) (hd1 : d < 1) (h : IsEdgeLaw w E) (m : ℕ)
    {X : SLab n} (hX : X.h q ≠ 0) : partsPot q d w E m X ≤ sizeC q d * n := by
  have h1 := (abs_le.1 (abs_corr_le hn hq hd0 hd1 h m hX)).2
  have h2 : (X.parts : ℝ) ≤ n := Nat.cast_le.2 (parts_le X)
  unfold partsPot sizeC
  rw [add_mul, one_mul]
  linarith only [h1, h2]

private theorem parts_move_le' (X : SLab n) (i j : Fin n) : (X.move i (X.l j)).parts ≤ X.parts := by
  refine card_le_card fun k hk => ?_
  obtain ⟨s, -, rfl⟩ := mem_image.1 hk
  by_cases h : s = i
  · simp [SLab.move, h]
  · simp [SLab.move, h]

private theorem parts_le_move (X : SLab n) (i b : Fin n) : X.parts ≤ (X.move i b).parts + 1 := by
  have hs : univ.image X.l ⊆ insert (X.l i) (univ.image (X.move i b).l) := by
    intro k hk
    obtain ⟨s, -, rfl⟩ := mem_image.1 hk
    by_cases h : s = i
    · rw [h]
      exact mem_insert_self _ _
    · refine mem_insert_of_mem (mem_image.2 ⟨s, mem_univ s, ?_⟩)
      exact Function.update_of_ne h b X.l
  exact (card_le_card hs).trans (card_insert_le _ _)

private theorem abs_parts_move (X : SLab n) (i j : Fin n) :
    |((X.move i (X.l j)).parts : ℝ) - X.parts| ≤ 1 := by
  have h1 : ((X.move i (X.l j)).parts : ℝ) ≤ X.parts := Nat.cast_le.2 (parts_move_le' X i j)
  have h2 : (X.parts : ℝ) ≤ (X.move i (X.l j)).parts + 1 := by exact_mod_cast parts_le_move X i (X.l j)
  exact abs_le.2 ⟨by linarith only [h2], by linarith only [h1]⟩

private theorem abs_parts_merge (X : SLab n) (e : Edge n) (hab : X.l e.1.1 ≠ X.l e.1.2) :
    |((X.merge (X.l e.1.1) (X.l e.1.2)).parts : ℝ) - X.parts| ≤ 1 := by
  have p : (X.merge (X.l e.1.1) (X.l e.1.2)).parts + 1 = X.parts := SLab.parts_merge X (toGate e) hab
  have h : ((X.merge (X.l e.1.1) (X.l e.1.2)).parts : ℝ) + 1 = X.parts := by exact_mod_cast p
  exact abs_le.2 ⟨by linarith only [h], by linarith only [h]⟩

private theorem abs_parts_sub_le {X Y : SLab n} (hXY : IsStep X Y) : |(Y.parts : ℝ) - X.parts| ≤ 1 := by
  obtain ⟨e, hab, hY⟩ := hXY
  rcases hY with hY | hY | hY
  · rw [hY]
    exact abs_parts_merge X e hab
  · rw [hY]
    exact abs_parts_move X e.1.1 e.1.2
  · rw [hY]
    exact abs_parts_move X e.1.2 e.1.1

private theorem abs_partsPot_sub_le (hn : 2 ≤ n) (hq : 2 ≤ q) (hd0 : 0 < d) (hd1 : d < 1) (h : IsEdgeLaw w E) (m : ℕ)
    {X Y : SLab n} (hXY : IsStep X Y) (hX : X.h q ≠ 0) (hY : Y.h q ≠ 0) :
    |partsPot q d w E m Y - partsPot q d w E m X| ≤ jump q d := by
  obtain ⟨a1, a2⟩ := abs_le.1 (corr_step hn hq hd0 hd1 h m hXY hX hY)
  obtain ⟨b1, b2⟩ := abs_le.1 (abs_parts_sub_le hXY)
  unfold partsPot jump
  exact abs_le.2 ⟨by linarith only [a1, b1], by linarith only [a2, b2]⟩

/-! ## One gate on the exponential -/

private theorem gate_inside {e : Edge n} {X : SLab n} (hab : X.l e.1.1 = X.l e.1.2) (G : SLab n → ℝ) :
    gateMean q G e X = G X := by
  unfold gateMean
  rw [ite_eq_left hab]

private theorem gate_cross {e : Edge n} {X : SLab n} (hab : ¬ X.l e.1.1 = X.l e.1.2) (G : SLab n → ℝ) :
    gateMean q G e X = (1 - eta q) / 2 * G (X.merge (X.l e.1.1) (X.l e.1.2)) +
      eta q / 2 * G (X.move e.1.1 (X.l e.1.2)) + eta q / 2 * G (X.move e.1.2 (X.l e.1.1)) := by
  unfold gateMean
  rw [ite_eq_right hab]

/-- `exp s ≤ 1 + s + s²` for `s = z (a - y)`, `|s| ≤ z J ≤ 1`, multiplied by `exp (z y)` and a weight `v`. -/
private theorem exp_mul_le {z J a y v : ℝ} (hz0 : 0 ≤ z) (hzJ : z * J ≤ 1) (hJ : |a - y| ≤ J) (hv : 0 ≤ v) :
    Real.exp (z * a) * v ≤ Real.exp (z * y) * (v + z * (a * v - y * v) + (z * J) ^ 2 * v) := by
  have hs : |z * (a - y)| ≤ z * J := by
    rw [abs_mul, abs_of_nonneg hz0]
    exact mul_le_mul_of_nonneg_left hJ hz0
  have h1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (hs.trans hzJ))).2
  have h2 : (z * (a - y)) ^ 2 ≤ (z * J) ^ 2 := by
    have h3 := pow_le_pow_left₀ (abs_nonneg (z * (a - y))) hs 2
    rwa [sq_abs] at h3
  have e : Real.exp (z * a) = Real.exp (z * y) * Real.exp (z * (a - y)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp (z * (a - y)) * v ≤ (1 + z * (a - y) + (z * J) ^ 2) * v :=
    mul_le_mul_of_nonneg_right (by linarith only [h1, h2]) hv
  have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (z * y)).le
  rw [e, mul_assoc]
  exact h4.trans (le_of_eq (by ring))

/-- The exponential at one state after a gate between two blocks. -/
private theorem step_exp_le (hn : 2 ≤ n) (hq : 2 ≤ q) (hd0 : 0 < d) (hd1 : d < 1) (h : IsEdgeLaw w E) {z : ℝ}
    (hz0 : 0 ≤ z) (hz : z ≤ expC q d) (m : ℕ) {X Y : SLab n} (hXY : IsStep X Y) (hX : X.h q ≠ 0) :
    Real.exp (z * partsPot q d w E m Y) * Y.h q ≤ Real.exp (z * partsPot q d w E m X) *
      (Y.h q + z * (partsPot q d w E m Y * Y.h q - partsPot q d w E m X * Y.h q) +
        (z * jump q d) ^ 2 * Y.h q) := by
  rcases eq_or_ne (Y.h q) 0 with hY | hY
  · rw [hY]
    exact le_of_eq (by ring)
  · have hzJ : z * jump q d ≤ 1 :=
      (mul_le_mul_of_nonneg_right hz (jump_pos hq hd0).le).trans (expC_mul_jump_le_one hq hd0 hd1)
    exact exp_mul_le hz0 hzJ (abs_partsPot_sub_le hn hq hd0 hd1 h m hXY hX hY) (Y.h_nonneg (by linarith only [hq]))

/-- The weighted sum of three inequalities of the form in `step_exp_le`. -/
private theorem split_combine {A₁ A₂ A₃ f₁ f₂ f₃ p₁ p₂ p₃ h₁ h₂ h₃ H y z K R : ℝ} (a₁ : 0 ≤ A₁) (a₂ : 0 ≤ A₂)
    (a₃ : 0 ≤ A₃) (s : A₁ * h₁ + A₂ * h₂ + A₃ * h₃ = H) (c₁ : f₁ ≤ R * (h₁ + z * (p₁ * h₁ - y * h₁) + K * h₁))
    (c₂ : f₂ ≤ R * (h₂ + z * (p₂ * h₂ - y * h₂) + K * h₂)) (c₃ : f₃ ≤ R * (h₃ + z * (p₃ * h₃ - y * h₃) + K * h₃)) :
    A₁ * f₁ + A₂ * f₂ + A₃ * f₃ ≤
      R * (H + z * (A₁ * (p₁ * h₁) + A₂ * (p₂ * h₂) + A₃ * (p₃ * h₃) - y * H) + K * 1 * H) := by
  have w := add_le_add (add_le_add (mul_le_mul_of_nonneg_left c₁ a₁) (mul_le_mul_of_nonneg_left c₂ a₂))
    (mul_le_mul_of_nonneg_left c₃ a₃)
  refine w.trans (le_of_eq ?_)
  rw [← s]
  ring

/-- **One gate.** The states with `h = 0` contribute `0` on both sides. For the others the corrected number of blocks
changes by at most `jump q d`, and `exp s ≤ 1 + s + s²` for `|s| ≤ 1`. For a gate inside a block there is equality
without the last term. -/
theorem gateMean_exp_le (hn : 2 ≤ n) (hq : 2 ≤ q) (hd0 : 0 < d) (hd1 : d < 1) (h : IsEdgeLaw w E) {z : ℝ}
    (hz0 : 0 ≤ z) (hz : z ≤ expC q d) (m : ℕ) (e : Edge n) {X : SLab n} (hX : X.h q ≠ 0) :
    gateMean q (fun Y => Real.exp (z * partsPot q d w E m Y) * Y.h q) e X ≤
      Real.exp (z * partsPot q d w E m X) * (X.h q +
        z * (gateMean q (fun Y => partsPot q d w E m Y * Y.h q) e X - partsPot q d w E m X * X.h q) +
        (z * jump q d) ^ 2 * (if X.l e.1.1 = X.l e.1.2 then 0 else 1) * X.h q) := by
  by_cases hab : X.l e.1.1 = X.l e.1.2
  · have g1 : gateMean q (fun Y => Real.exp (z * partsPot q d w E m Y) * Y.h q) e X =
        Real.exp (z * partsPot q d w E m X) * X.h q := gate_inside hab _
    have g2 : gateMean q (fun Y => partsPot q d w E m Y * Y.h q) e X = partsPot q d w E m X * X.h q :=
      gate_inside hab _
    rw [g1, g2, ite_eq_left hab]
    exact le_of_eq (by ring)
  · obtain ⟨hη0, hη1⟩ := eta_bounds hq
    have a1 : 0 ≤ (1 - eta q) / 2 := by linarith only [hη1]
    have a2 : 0 ≤ eta q / 2 := by linarith only [hη0]
    have s : (1 - eta q) / 2 * (X.merge (X.l e.1.1) (X.l e.1.2)).h q +
        eta q / 2 * (X.move e.1.1 (X.l e.1.2)).h q + eta q / 2 * (X.move e.1.2 (X.l e.1.1)).h q = X.h q :=
      SLab.h_split (by linarith only [hq]) X (toGate e) hab
    have c1 := step_exp_le hn hq hd0 hd1 h hz0 hz m
      (show IsStep X (X.merge (X.l e.1.1) (X.l e.1.2)) from ⟨e, hab, Or.inl rfl⟩) hX
    have c2 := step_exp_le hn hq hd0 hd1 h hz0 hz m
      (show IsStep X (X.move e.1.1 (X.l e.1.2)) from ⟨e, hab, Or.inr (Or.inl rfl)⟩) hX
    have c3 := step_exp_le hn hq hd0 hd1 h hz0 hz m
      (show IsStep X (X.move e.1.2 (X.l e.1.1)) from ⟨e, hab, Or.inr (Or.inr rfl)⟩) hX
    rw [gate_cross hab (fun Y => Real.exp (z * partsPot q d w E m Y) * Y.h q),
      gate_cross hab (fun Y => partsPot q d w E m Y * Y.h q), ite_eq_right hab]
    exact split_combine a1 a2 a2 s c1 c2 c3

/-! ## States with weight zero -/

/-- The weight `h` bounds every mean of a character, because the density `X.g` is nonnegative. -/
private theorem abs_charMean_le_h (hq : 1 < q) (S : Finset (Fin n)) (X : SLab n) : |charMean q S X| ≤ X.h q := by
  have h0 : ∑ x : Config n, piWeight q x * X.g x = X.h q := by
    rw [← charMean_empty q X, ← sum_piWeight_charF_mul_g hq ∅ X]
    refine sum_congr rfl fun x _ => ?_
    have h1 : charF (∅ : Finset (Fin n)) x = 1 := by simp [charF]
    rw [h1, one_mul]
  have h2 : ∀ x : Config n, |charF S x| = 1 := fun x => by
    rcases charF_cases S x with h | h <;> rw [h] <;> simp
  rw [← sum_piWeight_charF_mul_g hq S X, ← h0]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => le_of_eq ?_)
  rw [abs_mul, abs_mul, abs_of_pos (piWeight_pos hq x), abs_of_nonneg (X.g_nonneg x), h2 x, one_mul]

private theorem abs_siteSum_le (hq : 1 < q) (X : SLab n) : |siteSum q X| ≤ n * X.h q := by
  calc |∑ x : Fin n, charMean q {x} X| ≤ ∑ x : Fin n, |charMean q {x} X| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : Fin n, X.h q := sum_le_sum fun x _ => abs_charMean_le_h hq {x} X
    _ = n * X.h q := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem iterate_const_h (hq : 2 ≤ q) (h : IsEdgeLaw w E) (c : ℝ) (j : ℕ) (X : SLab n) :
    (edgeMean q w)^[j] (fun Y => c * Y.h q + 0 * Y.h q) X = c * X.h q := by
  have e : (edgeMean q w)^[j] (fun Y => c * Y.h q + 0 * Y.h q) X =
      c * (edgeMean q w)^[j] (SLab.h q) X + 0 * (edgeMean q w)^[j] (SLab.h q) X :=
    congrFun (edgeMean_iterate_add_mul q c 0 w (SLab.h q) (SLab.h q) j) X
  rw [e, edgeMean_iterate_h hq h.sum_eq_one j]
  ring

private theorem iterate_le_const_h (hq : 2 ≤ q) (h : IsEdgeLaw w E) {G : SLab n → ℝ} {c : ℝ}
    (hG : ∀ Y, G Y ≤ c * Y.h q) (j : ℕ) (X : SLab n) : (edgeMean q w)^[j] G X ≤ c * X.h q := by
  have h0 : ∀ Y : SLab n, G Y ≤ c * Y.h q + 0 * Y.h q := fun Y => by linarith only [hG Y]
  have h1 : (edgeMean q w)^[j] G X ≤ (edgeMean q w)^[j] (fun Y => c * Y.h q + 0 * Y.h q) X :=
    (edgeMean_monotone hq h.nonneg).iterate j h0 X
  rwa [iterate_const_h hq h c j X] at h1

private theorem const_h_le_iterate (hq : 2 ≤ q) (h : IsEdgeLaw w E) {G : SLab n → ℝ} {c : ℝ}
    (hG : ∀ Y, c * Y.h q ≤ G Y) (j : ℕ) (X : SLab n) : c * X.h q ≤ (edgeMean q w)^[j] G X := by
  have h0 : ∀ Y : SLab n, c * Y.h q + 0 * Y.h q ≤ G Y := fun Y => by linarith only [hG Y]
  have h1 : (edgeMean q w)^[j] (fun Y => c * Y.h q + 0 * Y.h q) X ≤ (edgeMean q w)^[j] G X :=
    (edgeMean_monotone hq h.nonneg).iterate j h0 X
  rwa [iterate_const_h hq h c j X] at h1

private theorem predict_eq_zero (hq : 2 ≤ q) (h : IsEdgeLaw w E) (j : ℕ) {X : SLab n} (hX : X.h q = 0) :
    predict q w j X = 0 := by
  have hq1 : 1 < q := by linarith only [hq]
  have h1 : (edgeMean q w)^[j] (siteSum q) X ≤ (n : ℝ) * X.h q :=
    iterate_le_const_h hq h (fun Y => (abs_le.1 (abs_siteSum_le hq1 Y)).2) j X
  have h2 : (-(n : ℝ)) * X.h q ≤ (edgeMean q w)^[j] (siteSum q) X :=
    const_h_le_iterate hq h (fun Y => by linarith only [(abs_le.1 (abs_siteSum_le hq1 Y)).1]) j X
  rw [hX, mul_zero] at h1 h2
  exact le_antisymm h1 h2

private theorem corr_eq_zero (hq : 2 ≤ q) (h : IsEdgeLaw w E) (m : ℕ) {X : SLab n} (hX : X.h q = 0) :
    corr q d w E m X = 0 := by
  have h0 : siteSum q X = 0 := predict_eq_zero hq h 0 hX
  have h1 : ∑ j ∈ range m, (1 + rateC q d / E) ^ j * predict q w j X = 0 :=
    sum_eq_zero fun j _ => by rw [predict_eq_zero hq h j hX, mul_zero]
  unfold corr
  rw [h0, h1, predict_eq_zero hq h m hX]
  ring

/-! ## One random gate -/

private theorem edgeMean_sub_add (q : ℝ) (w : Edge n → ℝ) (A B C : SLab n → ℝ) (X : SLab n) :
    edgeMean q w (fun Y => A Y - B Y + C Y) X = edgeMean q w A X - edgeMean q w B X + edgeMean q w C X := by
  have e1 : edgeMean q w (fun Y => 1 * A Y + -1 * B Y) X = 1 * edgeMean q w A X + -1 * edgeMean q w B X :=
    congrFun (edgeMean_add_mul q 1 (-1) w A B) X
  have e2 : edgeMean q w (fun Y => 1 * (1 * A Y + -1 * B Y) + 1 * C Y) X =
      1 * edgeMean q w (fun Y => 1 * A Y + -1 * B Y) X + 1 * edgeMean q w C X :=
    congrFun (edgeMean_add_mul q 1 1 w (fun Y => 1 * A Y + -1 * B Y) C) X
  have e0 : (fun Y : SLab n => A Y - B Y + C Y) = fun Y => 1 * (1 * A Y + -1 * B Y) + 1 * C Y := by
    funext Y
    ring
  rw [e0, e2, e1]
  ring

/-- **The mean of the corrected number of blocks.** `edgeMean_parts_le` and `corr_succ`; the function `h * corr / h` is
`corr` also at the states with `h = 0`, because `corr` vanishes there. -/
theorem edgeMean_partsPot_le (hn : 2 ≤ n) (hq : 2 ≤ q) (hd1 : d < 1) (h : IsEdgeLaw w E) (m : ℕ) (X : SLab n) :
    edgeMean q w (fun Y => partsPot q d w E m Y * Y.h q) X ≤
      ((X.parts : ℝ) - 1 - (1 - eta q) * crossWeight w X.l) * X.h q +
        corr q d w E (m + 1) X / (1 + rateC q d / E) := by
  have ha : 0 < 1 + rateC q d / E := by linarith only [rate_div_nonneg hn hq hd1 h]
  have e : (fun Y : SLab n => partsPot q d w E m Y * Y.h q) =
      fun Y => (Y.parts : ℝ) * Y.h q - Y.h q + corr q d w E m Y := by
    funext Y
    have hc : corr q d w E m Y / Y.h q * Y.h q = corr q d w E m Y := by
      rcases eq_or_ne (Y.h q) 0 with hY | hY
      · rw [corr_eq_zero hq h m hY, zero_div, zero_mul]
      · exact div_mul_cancel₀ _ hY
    unfold partsPot
    rw [add_mul, hc]
    ring
  have h1 : edgeMean q w (fun Y => (Y.parts : ℝ) * Y.h q - Y.h q + corr q d w E m Y) X =
      edgeMean q w (fun Y => (Y.parts : ℝ) * Y.h q) X - edgeMean q w (SLab.h q) X +
        edgeMean q w (corr q d w E m) X :=
    edgeMean_sub_add q w (fun Y => (Y.parts : ℝ) * Y.h q) (SLab.h q) (corr q d w E m) X
  have h2 := edgeMean_parts_le hq h.nonneg h.sum_eq_one X
  have h3 : corr q d w E (m + 1) X / (1 + rateC q d / E) =
      lossConst q * (siteSum q X - edgeMean q w (siteSum q) X) + edgeMean q w (corr q d w E m) X := by
    rw [corr_succ q d w E m X]
    exact mul_div_cancel_left₀ _ ha.ne'
  rw [edgeMean_h hq h.sum_eq_one] at h1
  rw [e, h1, h3]
  linarith only [h2]

/-- The average of the right side of `gateMean_exp_le` over the gates. -/
private theorem sum_combine {ι : Type*} (s : Finset ι) (v A B : ι → ℝ) (h1 : ∑ i ∈ s, v i = 1) (R H z y K : ℝ) :
    ∑ i ∈ s, v i * (R * (H + z * (A i - y * H) + K * B i * H)) =
      R * (H + z * (∑ i ∈ s, v i * A i - y * H) + K * (∑ i ∈ s, v i * B i) * H) := by
  have e : ∀ i ∈ s, v i * (R * (H + z * (A i - y * H) + K * B i * H)) =
      R * (H - z * (y * H)) * v i + R * z * (v i * A i) + R * K * H * (v i * B i) := fun i _ => by ring
  rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, h1]
  ring

/-- `1 + s ≤ exp s` for the averaged bound. -/
private theorem exp_combine {N κ a U H Q z y J g : ℝ} (hz0 : 0 ≤ z) (hH : 0 ≤ H)
    (hQ : Q ≤ (N - 1 - g * κ) * H + U * H / a) :
    Real.exp (z * y) * (H + z * (Q - y * H) + (z * J) ^ 2 * κ * H) ≤
      Real.exp (z * (N - 1 - g * κ + U / a + z * J ^ 2 * κ)) * H := by
  have k := mul_le_mul_of_nonneg_left hQ hz0
  have k1 : H + z * (Q - y * H) + (z * J) ^ 2 * κ * H ≤
      H + z * ((N - 1 - g * κ) * H + U * H / a) - z * (y * H) + (z * J) ^ 2 * κ * H := by
    linarith only [k]
  have k2 : H + z * ((N - 1 - g * κ) * H + U * H / a) - z * (y * H) + (z * J) ^ 2 * κ * H =
      (z * (N - 1 - g * κ + U / a + z * J ^ 2 * κ) - z * y + 1) * H := by ring
  have k3 := mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (z * (N - 1 - g * κ + U / a + z * J ^ 2 * κ) - z * y)) hH
  have k4 := mul_le_mul_of_nonneg_left (k1.trans (k2.le.trans k3)) (Real.exp_pos (z * y)).le
  refine k4.trans (le_of_eq ?_)
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The exponent after one gate, with `t` for `rateC q d / E`. -/
private theorem exponent_le {N κ t g d E z J U : ℝ} (hz0 : 0 ≤ z) (hκ0 : 0 ≤ κ) (hE : 0 ≤ E) (ht : 0 ≤ t)
    (hθ : t * E = (1 - d) * g) (hzJ : z * J ^ 2 ≤ d * g) (hcr : N - 1 ≤ E * κ) :
    z * (N - 1 - g * κ + U / (1 + t) + z * J ^ 2 * κ) ≤ z / (1 + t) * (N - 1 + U) := by
  have ha : 0 < 1 + t := by linarith only [ht]
  have h1 : z * J ^ 2 * κ ≤ d * g * κ := mul_le_mul_of_nonneg_right hzJ hκ0
  have h2 : t * (N - 1) ≤ t * (E * κ) := mul_le_mul_of_nonneg_left hcr ht
  have h3 : 0 ≤ t * (t * (E * κ)) := mul_nonneg ht (mul_nonneg ht (mul_nonneg hE hκ0))
  have h4 : N - 1 - t * (E * κ) ≤ (N - 1) / (1 + t) := by
    rw [le_div_iff₀ ha]
    linarith only [h2, h3]
  have h5 : t * (E * κ) = (1 - d) * g * κ := by rw [← mul_assoc, hθ]
  have h6 : z / (1 + t) * (N - 1 + U) = z * ((N - 1) / (1 + t) + U / (1 + t)) := by ring
  rw [h6]
  refine mul_le_mul_of_nonneg_left ?_ hz0
  linarith only [h1, h4, h5]

/-- A bound with a constant that is not good. It gives `0` at the states with `h = 0`. -/
private theorem edgeMean_exp_le_mul (hn : 2 ≤ n) (hq : 2 ≤ q) (hd0 : 0 < d) (hd1 : d < 1) (h : IsEdgeLaw w E) {z : ℝ}
    (hz0 : 0 ≤ z) (m : ℕ) (X : SLab n) :
    edgeMean q w (fun Y => Real.exp (z * partsPot q d w E m Y) * Y.h q) X ≤
      Real.exp (z * (sizeC q d * n)) * X.h q := by
  have hF : ∀ Y : SLab n, Real.exp (z * partsPot q d w E m Y) * Y.h q ≤ Real.exp (z * (sizeC q d * n)) * Y.h q := by
    intro Y
    rcases eq_or_ne (Y.h q) 0 with hY | hY
    · exact le_of_eq (by simp only [hY, mul_zero])
    · exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (partsPot_le hn hq hd0 hd1 h m hY) hz0))
        (Y.h_nonneg (by linarith only [hq]))
  exact iterate_le_const_h hq h hF 1 X

/-- **One random gate.** If `X.h q = 0`, both sides are `0`. Otherwise average `gateMean_exp_le`, and use
`1 + s ≤ exp s`, `edgeMean_partsPot_le`, `z * jump² ≤ d (1 - eta q)` and `IsEdgeLaw.crossing`. -/
theorem edgeMean_exp_le (hn : 2 ≤ n) (hq : 2 ≤ q) (hd0 : 0 < d) (hd1 : d < 1) (h : IsEdgeLaw w E) {z : ℝ}
    (hz0 : 0 ≤ z) (hz : z ≤ expC q d) (m : ℕ) (X : SLab n) :
    edgeMean q w (fun Y => Real.exp (z * partsPot q d w E m Y) * Y.h q) X ≤
      Real.exp (z / (1 + rateC q d / E) * partsPot q d w E (m + 1) X) * X.h q := by
  have hhX : 0 ≤ X.h q := X.h_nonneg (by linarith only [hq])
  rcases eq_or_ne (X.h q) 0 with hX | hX
  · have k := edgeMean_exp_le_mul hn hq hd0 hd1 h hz0 m X
    rw [hX, mul_zero] at k ⊢
    exact k
  have hE0 : 0 < E := zero_lt_one.trans_le (h.one_le hn)
  -- the average over the gates
  have h1 : edgeMean q w (fun Y => Real.exp (z * partsPot q d w E m Y) * Y.h q) X ≤
      ∑ e : Edge n, w e * (Real.exp (z * partsPot q d w E m X) * (X.h q +
        z * (gateMean q (fun Y => partsPot q d w E m Y * Y.h q) e X - partsPot q d w E m X * X.h q) +
        (z * jump q d) ^ 2 * (if X.l e.1.1 = X.l e.1.2 then 0 else 1) * X.h q)) :=
    sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (gateMean_exp_le hn hq hd0 hd1 h hz0 hz m e hX) (h.nonneg e)
  have h2 : ∑ e : Edge n, w e * (Real.exp (z * partsPot q d w E m X) * (X.h q +
        z * (gateMean q (fun Y => partsPot q d w E m Y * Y.h q) e X - partsPot q d w E m X * X.h q) +
        (z * jump q d) ^ 2 * (if X.l e.1.1 = X.l e.1.2 then 0 else 1) * X.h q)) =
      Real.exp (z * partsPot q d w E m X) * (X.h q +
        z * (edgeMean q w (fun Y => partsPot q d w E m Y * Y.h q) X - partsPot q d w E m X * X.h q) +
        (z * jump q d) ^ 2 * crossWeight w X.l * X.h q) :=
    sum_combine univ w (fun e => gateMean q (fun Y => partsPot q d w E m Y * Y.h q) e X)
      (fun e => if X.l e.1.1 = X.l e.1.2 then (0 : ℝ) else 1) h.sum_eq_one
      (Real.exp (z * partsPot q d w E m X)) (X.h q) z (partsPot q d w E m X) ((z * jump q d) ^ 2)
  -- the mean of the corrected number of blocks
  have hQ := edgeMean_partsPot_le hn hq hd1 h m X
  obtain ⟨U, hU⟩ : ∃ U, corr q d w E (m + 1) X = U * X.h q :=
    ⟨corr q d w E (m + 1) X / X.h q, (div_mul_cancel₀ _ hX).symm⟩
  have hP : partsPot q d w E (m + 1) X = (X.parts : ℝ) - 1 + U := by
    unfold partsPot
    rw [hU, mul_div_cancel_right₀ _ hX]
  rw [hU] at hQ
  have h3 := exp_combine (y := partsPot q d w E m X) (J := jump q d) hz0 hhX hQ
  -- the exponent
  have hzJ : z * jump q d ^ 2 ≤ d * (1 - eta q) := by
    have k := mul_le_mul_of_nonneg_right hz (sq_nonneg (jump q d))
    rwa [expC_mul_jump_sq hq hd0] at k
  have hθ : rateC q d / E * E = (1 - d) * (1 - eta q) := div_mul_cancel₀ (rateC q d) hE0.ne'
  have hcr : (X.parts : ℝ) - 1 ≤ E * crossWeight w X.l := h.crossing X.l
  have h4 := exponent_le (U := U) hz0 (h.crossWeight_nonneg X.l) hE0.le (rate_div_nonneg hn hq hd1 h) hθ hzJ hcr
  rw [hP]
  exact ((h1.trans h2.le).trans h3).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h4) hhX)

/-! ## Many random gates -/

private theorem div_step (z a : ℝ) (T : ℕ) : z * (a ^ T)⁻¹ / a = z * (a ^ (T + 1))⁻¹ := by
  rw [pow_succ, mul_inv, div_eq_mul_inv, mul_assoc]

/-- The mean of the exponential in terms of the corrected number of blocks at the start. -/
private theorem iterate_exp_le_partsPot (hn : 2 ≤ n) (hq : 2 ≤ q) (hd0 : 0 < d) (hd1 : d < 1) (h : IsEdgeLaw w E)
    (T : ℕ) : ∀ X : SLab n,
      (edgeMean q w)^[T] (fun Y => Real.exp (expC q d * ((Y.parts : ℝ) - 1)) * Y.h q) X ≤
        Real.exp (expC q d * ((1 + rateC q d / E) ^ T)⁻¹ * partsPot q d w E T X) * X.h q := by
  have hz := expC_pos hq hd0
  have ht := rate_div_nonneg hn hq hd1 h
  have ha1 : 1 ≤ 1 + rateC q d / E := by linarith only [ht]
  induction T with
  | zero =>
    intro X
    have e : expC q d * ((1 + rateC q d / E) ^ 0)⁻¹ * partsPot q d w E 0 X = expC q d * ((X.parts : ℝ) - 1) := by
      unfold partsPot
      rw [pow_zero, inv_one, mul_one, corr_zero, zero_div, add_zero]
    refine le_of_eq ?_
    change Real.exp (expC q d * ((X.parts : ℝ) - 1)) * X.h q = _
    rw [e]
  | succ T ih =>
    intro X
    have hp1 : 1 ≤ (1 + rateC q d / E) ^ T := one_le_pow₀ ha1
    have hi0 : 0 ≤ ((1 + rateC q d / E) ^ T)⁻¹ := inv_nonneg.2 (zero_le_one.trans hp1)
    have hi1 : ((1 + rateC q d / E) ^ T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
    have k1 : edgeMean q w
        ((edgeMean q w)^[T] (fun Y => Real.exp (expC q d * ((Y.parts : ℝ) - 1)) * Y.h q)) X ≤
        edgeMean q w (fun Y =>
          Real.exp (expC q d * ((1 + rateC q d / E) ^ T)⁻¹ * partsPot q d w E T Y) * Y.h q) X :=
      edgeMean_monotone hq h.nonneg ih X
    have k2 := edgeMean_exp_le hn hq hd0 hd1 h (mul_nonneg hz.le hi0) (mul_le_of_le_one_right hz.le hi1) T X
    rw [div_step] at k2
    rw [Function.iterate_succ_apply']
    exact k1.trans k2

/-- **The mean of the exponential after `T` gates.** Induction on `T` with `edgeMean_exp_le` gives the bound
`exp (expC (1 + θ/E)^(-T) partsPot T X) h`, since `partsPot 0 = parts - 1`; and `partsPot T X ≤ sizeC n` if
`X.h q ≠ 0`. -/
theorem edgeMean_iterate_exp_le (hn : 2 ≤ n) (hq : 2 ≤ q) (hd0 : 0 < d) (hd1 : d < 1) (h : IsEdgeLaw w E) (T : ℕ)
    (X : SLab n) :
    (edgeMean q w)^[T] (fun Y => Real.exp (expC q d * ((Y.parts : ℝ) - 1)) * Y.h q) X ≤
      Real.exp (sizeC q d * expC q d * n * ((1 + rateC q d / E) ^ T)⁻¹) * X.h q := by
  have k := iterate_exp_le_partsPot hn hq hd0 hd1 h T X
  rcases eq_or_ne (X.h q) 0 with hX | hX
  · rw [hX, mul_zero] at k ⊢
    exact k
  have ha : 0 ≤ 1 + rateC q d / E := by linarith only [rate_div_nonneg hn hq hd1 h]
  have hi0 : 0 ≤ expC q d * ((1 + rateC q d / E) ^ T)⁻¹ :=
    mul_nonneg (expC_pos hq hd0).le (inv_nonneg.2 (pow_nonneg ha T))
  have h1 := mul_le_mul_of_nonneg_left (partsPot_le hn hq hd0 hd1 h T hX) hi0
  have e : expC q d * ((1 + rateC q d / E) ^ T)⁻¹ * (sizeC q d * n) =
      sizeC q d * expC q d * n * ((1 + rateC q d / E) ^ T)⁻¹ := by ring
  rw [e] at h1
  exact k.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h1) (X.h_nonneg (by linarith only [hq])))

end StrongDesign.SlowestGraphWeak

end
