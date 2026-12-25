import Designs.Strong.Additive.SecondMoments.Matchings.Sharp.OppositeGates

/-!
# The number of occupied sites after one layer of disjoint gates

`sizeEx u o h` is the mean of `h (o + Bin(o, 1 - u))`: `o` gates meet the support, and each of them leaves one occupied
site with probability `u` and two with probability `1 - u`.

## Main results

* `sizeEx_psi_sub_le`: with `ψ(w) = 1/(w - 2/3)` the mean of `ψ` contracts at the rate `1/(2 - u)`, the inverse of the
  mean growth factor, already for small `o`.
* `abs_sizeEx_sub_le`: for a function with values in `[-1, 1]`, the means for `o` and `o'` gates differ by at most
  `2 (o' - o) / √((o + 1) u (1 - u))`.

Proof of the first. `ψ(w + 1) = ∫₀¹ 3 z^(3w) dz`, so the difference for `k + 1` and `k + 2` gates is the integral of
`3 r^(3k) (1 - r³) t`, `t = u + (1 - u) z³`, `r = z t^(1/3)`, while `ψ(k + 1) - ψ(k + 2)` is the integral of
`3 r^(3k) (1 - r³) r'`. The claim is the pointwise inequality `(2 - u) t ≤ r' = (2t - u) t^(-2/3)`.
-/

open Finset intervalIntegral

noncomputable section

namespace StrongDesign.LayerGates

/-! ## Elementary properties -/

theorem sizeEx_mono {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : ∀ (o : ℕ) {f g : ℕ → ℝ}, (∀ w, o ≤ w → f w ≤ g w) →
    sizeEx u o f ≤ sizeEx u o g
  | 0, _, _, h => h 0 le_rfl
  | o + 1, _, _, h => add_le_add
      (mul_le_mul_of_nonneg_left (sizeEx_mono hu0 hu1 o fun w hw => h (w + 1) (by omega)) hu0)
      (mul_le_mul_of_nonneg_left (sizeEx_mono hu0 hu1 o fun w hw => h (w + 2) (by omega)) (sub_nonneg.2 hu1))

theorem sizeEx_const (u c : ℝ) (o : ℕ) : sizeEx u o (fun _ => c) = c := by
  induction o with
  | zero => rfl
  | succ o ih =>
    simp only [sizeEx, ih]
    ring

theorem sizeEx_sub (u : ℝ) (o : ℕ) (f g : ℕ → ℝ) :
    sizeEx u o (fun w => f w - g w) = sizeEx u o f - sizeEx u o g := by
  have h := sizeEx_linear u 1 (-1) o f g
  have e : (fun w => 1 * f w + -1 * g w) = fun w => f w - g w := by
    funext w
    ring
  rw [e] at h
  rw [h]
  ring

/-! ## The potential -/

/-- The potential `1/(w - 2/3)` of a support of size `w`. -/
def psi (w : ℕ) : ℝ := 1 / ((w : ℝ) - 2 / 3)

theorem psi_succ (w : ℕ) : psi (w + 1) = ∫ z in (0 : ℝ)..1, (z ^ 3) ^ w * 3 := by
  have e : ∀ z : ℝ, (z ^ 3) ^ w * 3 = 3 * z ^ (3 * w) := fun z => by rw [← pow_mul]; ring
  simp only [e, integral_const_mul, integral_pow, one_pow]
  rw [zero_pow (by omega), psi]
  have h2 : (w : ℝ) + 1 - 2 / 3 = (3 * w + 1) / 3 := by ring
  push_cast
  rw [h2, one_div_div]
  ring

/-- `(2 - u) c⁵ ≤ 2 c³ - u` for `u ≤ c³ ≤ 1`. -/
theorem pow_five_le {u c : ℝ} (hu1 : u ≤ 2 / 5) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hc : u ≤ c ^ 3) :
    (2 - u) * c ^ 5 ≤ 2 * c ^ 3 - u := by
  have key : 0 ≤ 2 * c ^ 3 * (1 + c) - u * (1 + c + c ^ 2 + c ^ 3 + c ^ 4) := by
    have hS : 0 ≤ 1 + c + c ^ 2 + c ^ 3 + c ^ 4 := by positivity
    rcases le_total c (4 / 5) with h | h
    · have h1 : c ^ 2 + c ^ 3 + c ^ 4 ≤ 1 + c := by
        have h2 : c ^ 2 ≤ 4 / 5 * c := by nlinarith only [h, hc0]
        have h3 : c ^ 3 ≤ 4 / 5 * c ^ 2 := by nlinarith only [h, sq_nonneg c]
        have h4 : c ^ 4 ≤ 4 / 5 * c ^ 3 := by nlinarith only [h, pow_nonneg hc0 3]
        linarith only [h, h2, h3, h4]
      have h2 := mul_le_mul_of_nonneg_right hc hS
      have h3 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hc0 3)
      nlinarith only [h2, h3]
    · have h2 := mul_le_mul_of_nonneg_right hu1 hS
      obtain ⟨d, hd, rfl⟩ : ∃ d, 0 ≤ d ∧ c = 4 / 5 + d := ⟨c - 4 / 5, by linarith only [h], by ring⟩
      have h3 : 0 ≤ 2 * (4 / 5 + d) ^ 3 * (1 + (4 / 5 + d)) -
          2 / 5 * (1 + (4 / 5 + d) + (4 / 5 + d) ^ 2 + (4 / 5 + d) ^ 3 + (4 / 5 + d) ^ 4) := by
        ring_nf
        positivity
      linarith only [h2, h3]
  have e : 2 * c ^ 3 - u - (2 - u) * c ^ 5 =
      (1 - c) * (2 * c ^ 3 * (1 + c) - u * (1 + c + c ^ 2 + c ^ 3 + c ^ 4)) := by ring
  have := mul_nonneg (sub_nonneg.2 hc1) key
  linarith only [this, e]

section Contraction

variable {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 2 / 5)
include hu0 hu1

omit hu0 hu1 in
theorem sizeEx_psi_succ (k : ℕ) :
    sizeEx u (k + 1) psi = ∫ z in (0 : ℝ)..1, yy u (z ^ 3) ^ k * (3 * (u + (1 - u) * z ^ 3)) := by
  have h1 : sizeEx u (k + 1) psi =
      sizeEx u k fun w => ∫ z in (0 : ℝ)..1, (z ^ 3) ^ w * (3 * (u + (1 - u) * z ^ 3)) := by
    rw [sizeEx, ← sizeEx_linear]
    congr 1
    funext w
    have e : ∀ z : ℝ, (z ^ 3) ^ w * (3 * (u + (1 - u) * z ^ 3)) =
        u * ((z ^ 3) ^ w * 3) + (1 - u) * ((z ^ 3) ^ (w + 1) * 3) := fun z => by ring
    simp only [e]
    rw [integral_linear _ _ (by fun_prop) (by fun_prop), ← psi_succ, ← psi_succ]
  rw [h1, sizeEx_integral u k (G := fun w z => (z ^ 3) ^ w * (3 * (u + (1 - u) * z ^ 3))) fun w => by fun_prop]
  simp only [sizeEx_pow, yy]

/-- One more gate. -/
theorem sizeEx_psi_step (k : ℕ) :
    sizeEx u (k + 1) psi - sizeEx u (k + 2) psi ≤ 1 / (2 - u) * (psi (k + 1) - psi (k + 2)) := by
  have hm : 0 < 2 - u := by linarith only [hu1]
  set t : ℝ → ℝ := fun z => u + (1 - u) * z ^ 3 with ht
  set c : ℝ → ℝ := fun z => t z ^ (1 / 3 : ℝ) with hc
  set r : ℝ → ℝ := fun z => z * c z with hr
  set H : ℝ → ℝ := fun z => 1 / (2 - u) * (3 / (3 * (k : ℝ) + 1) * r z ^ (3 * k + 1) -
    3 / (3 * (k : ℝ) + 4) * r z ^ (3 * k + 4)) with hH
  have htpos : ∀ z, 0 ≤ z → 0 < t z := fun z hz => by
    have : 0 ≤ (1 - u) * z ^ 3 := mul_nonneg (by linarith only [hu1]) (pow_nonneg hz 3)
    simp only [ht]
    linarith only [this, hu0]
  have hc3 : ∀ z, 0 ≤ z → c z ^ 3 = t z := fun z hz => by
    rw [hc]
    beta_reduce
    rw [← Real.rpow_natCast, ← Real.rpow_mul (htpos z hz).le]
    norm_num
  have hcpos : ∀ z, 0 ≤ z → 0 < c z := fun z hz => Real.rpow_pos_of_pos (htpos z hz) _
  have hderiv : ∀ z, 0 ≤ z → HasDerivAt H (1 / (2 - u) *
      (3 * r z ^ (3 * k) * (1 - r z ^ 3) * ((2 * t z - u) / c z ^ 2))) z := by
    intro z hz
    have h1 : HasDerivAt t ((1 - u) * (3 * z ^ 2)) z := by
      exact (((hasDerivAt_pow 3 z).const_mul (1 - u)).const_add u).congr_deriv (by norm_num)
    have h2 := h1.rpow_const (p := 1 / 3) (Or.inl (htpos z hz).ne')
    have h3 : HasDerivAt r ((2 * t z - u) / c z ^ 2) z := by
      have h4 := (hasDerivAt_id z).mul h2
      refine h4.congr_deriv ?_
      have hcz := (hcpos z hz).ne'
      have e1 : t z ^ (1 / 3 - 1 : ℝ) = c z / c z ^ 3 := by
        rw [Real.rpow_sub_one (htpos z hz).ne', hc3 z hz]
      have e2 : (1 - u) * z ^ 3 = c z ^ 3 - u := by
        rw [hc3 z hz]
        simp only [ht]
        ring
      rw [e1]
      change 1 * c z + z * ((1 - u) * (3 * z ^ 2) * (1 / 3) * (c z / c z ^ 3)) = _
      rw [← hc3 z hz]
      field_simp
      linear_combination e2
    have h5 := (((h3.pow (3 * k + 1)).const_mul (3 / (3 * (k : ℝ) + 1))).sub
      ((h3.pow (3 * k + 4)).const_mul (3 / (3 * (k : ℝ) + 4)))).const_mul (1 / (2 - u))
    refine h5.congr_deriv ?_
    have n1 : (3 * (k : ℝ) + 1) ≠ 0 := by positivity
    have n4 : (3 * (k : ℝ) + 4) ≠ 0 := by positivity
    have e1 : 3 * k + 1 - 1 = 3 * k := by omega
    have e4 : 3 * k + 4 - 1 = 3 * k + 3 := by omega
    rw [e1, e4]
    push_cast
    field_simp
    ring
  have hint : ∀ j : ℕ, Continuous fun z : ℝ => yy u (z ^ 3) ^ j * (3 * (u + (1 - u) * z ^ 3)) := fun j =>
    (((continuous_yy u).comp (continuous_pow 3)).pow j).mul (by fun_prop)
  have hmain : ∫ z in (0 : ℝ)..1, (yy u (z ^ 3) ^ k * (3 * (u + (1 - u) * z ^ 3)) -
      yy u (z ^ 3) ^ (k + 1) * (3 * (u + (1 - u) * z ^ 3))) ≤ H 1 - H 0 := by
    refine integral_le_sub_of_hasDeriv_right_of_le zero_le_one
      (fun z hz => (hderiv z hz.1).continuousAt.continuousWithinAt)
      (fun z hz => (hderiv z hz.1.le).hasDerivWithinAt)
      ((hint k).sub (hint (k + 1))).continuousOn.integrableOn_Icc fun z hz => ?_
    have hz0 := hz.1.le
    have hr3 : r z ^ 3 = yy u (z ^ 3) := by
      rw [hr]
      beta_reduce
      rw [mul_pow, hc3 z hz0]
      simp only [ht, yy]
      ring
    have hz3 : z ^ 3 ≤ 1 := pow_le_one₀ hz0 hz.2.le
    have hz3' : 0 ≤ z ^ 3 := pow_nonneg hz0 3
    have ht1 : t z ≤ 1 := by
      simp only [ht]
      nlinarith only [hz3, hu1]
    have hc1 : c z ≤ 1 := Real.rpow_le_one (htpos z hz0).le ht1 (by norm_num)
    have hcz := hcpos z hz0
    have h5 := pow_five_le (c := c z) hu1 hcz.le hc1 (by
      rw [hc3 z hz0]
      simp only [ht]
      nlinarith only [hz3', hu1])
    have hy0 : 0 ≤ yy u (z ^ 3) := by
      rw [← hr3]
      exact pow_nonneg (mul_nonneg hz0 hcz.le) 3
    have hy1 : yy u (z ^ 3) ≤ 1 := by
      rw [← hr3]
      exact pow_le_one₀ (mul_nonneg hz0 hcz.le) (by nlinarith only [hz0, hz.2, hcz, hc1])
    have h6 : t z ≤ 1 / (2 - u) * ((2 * t z - u) / c z ^ 2) := by
      rw [← hc3 z hz0, one_div, ← div_eq_inv_mul, div_div, le_div_iff₀ (by positivity)]
      linarith only [h5, show c z ^ 3 * (c z ^ 2 * (2 - u)) = (2 - u) * c z ^ 5 by ring]
    have h7 : 0 ≤ 3 * yy u (z ^ 3) ^ k * (1 - yy u (z ^ 3)) :=
      mul_nonneg (by positivity) (sub_nonneg.2 hy1)
    have h8 := mul_le_mul_of_nonneg_left h6 h7
    rw [pow_mul, hr3]
    refine le_trans (le_of_eq ?_) (h8.trans (le_of_eq ?_))
    · simp only [ht]
      ring
    · ring
  rw [sizeEx_psi_succ, sizeEx_psi_succ, ← integral_sub (intervalIntegrable_of_continuous (hint k))
    (intervalIntegrable_of_continuous (hint (k + 1)))]
  refine hmain.trans (le_of_eq ?_)
  have e1 : r 1 = 1 := by simp [hr, hc, ht]
  have e0 : r 0 = 0 := by simp [hr]
  simp only [hH, e1, e0, one_pow, psi]
  rw [zero_pow (by omega), zero_pow (by omega)]
  have n1 : (3 * (k : ℝ) + 1) ≠ 0 := by positivity
  have n4 : (3 * (k : ℝ) + 4) ≠ 0 := by positivity
  have p1 : ((k + 1 : ℕ) : ℝ) - 2 / 3 = (3 * k + 1) / 3 := by push_cast; ring
  have p4 : ((k + 2 : ℕ) : ℝ) - 2 / 3 = (3 * k + 4) / 3 := by push_cast; ring
  rw [p1, p4, one_div_div, one_div_div]
  ring

/-- **The mean of the potential contracts at the inverse growth rate.** -/
theorem sizeEx_psi_sub_le {o o' : ℕ} (h1 : 1 ≤ o) (h : o ≤ o') :
    sizeEx u o psi - sizeEx u o' psi ≤ 1 / (2 - u) * (psi o - psi o') := by
  induction o', h using Nat.le_induction with
  | base => simp
  | succ o' ho ih =>
    obtain ⟨k, rfl⟩ : ∃ k, o' = k + 1 := ⟨o' - 1, by omega⟩
    have := sizeEx_psi_step hu0 hu1 k
    linarith only [ih, this]

end Contraction

/-! ## Smoothing -/

/-- Summation by parts for the binomial law. -/
theorem sizeEx_stein (u : ℝ) (o : ℕ) (f : ℕ → ℝ) :
    sizeEx u (o + 1) (fun w => ((w : ℝ) - (o + 1) * (2 - u)) * f w) =
      (o + 1) * (u * (1 - u)) * sizeEx u o fun w => f (w + 2) - f (w + 1) := by
  induction o generalizing f with
  | zero =>
    simp only [sizeEx]
    push_cast
    ring
  | succ o ih =>
    have h1 := ih fun w => f (w + 1)
    have h2 := ih fun w => f (w + 2)
    have e1 : (fun w : ℕ => (((w + 1 : ℕ) : ℝ) - ((o + 1 : ℕ) + 1) * (2 - u)) * f (w + 1)) =
        fun w : ℕ => 1 * (((w : ℝ) - (o + 1) * (2 - u)) * f (w + 1)) + (u - 1) * f (w + 1) := by
      funext w
      push_cast
      ring
    have e2 : (fun w : ℕ => (((w + 2 : ℕ) : ℝ) - ((o + 1 : ℕ) + 1) * (2 - u)) * f (w + 2)) =
        fun w : ℕ => 1 * (((w : ℝ) - (o + 1) * (2 - u)) * f (w + 2)) + u * f (w + 2) := by
      funext w
      push_cast
      ring
    rw [sizeEx, e1, e2, sizeEx_linear, sizeEx_linear, h1, h2]
    rw [show sizeEx u (o + 1) (fun w => f (w + 2) - f (w + 1)) =
      sizeEx u (o + 1) (fun w => f (w + 2)) - sizeEx u (o + 1) (fun w => f (w + 1)) from sizeEx_sub _ _ _ _]
    have e3 : sizeEx u (o + 1) (fun w => f (w + 2)) - sizeEx u (o + 1) (fun w => f (w + 1)) =
        u * sizeEx u o (fun w => f (w + 1 + 2) - f (w + 1 + 1)) +
          (1 - u) * sizeEx u o fun w => f (w + 2 + 2) - f (w + 2 + 1) := by
      rw [← sizeEx_sub]
      rfl
    have e4 : (fun w => f (w + 2 + 1) - f (w + 1 + 1)) = fun w => f (w + 1 + 2) - f (w + 1 + 1) := rfl
    have e5 : (fun w => f (w + 2 + 2) - f (w + 1 + 2)) = fun w => f (w + 2 + 2) - f (w + 2 + 1) := rfl
    rw [e4, e5]
    push_cast
    linear_combination (-((o : ℝ) + 1) * (u * (1 - u))) * e3

variable {u : ℝ}

/-- A function with values in `[-1, 1]` and its shift. -/
theorem sizeEx_shift_le (hu0 : 0 < u) (hu1 : u < 1) (o : ℕ) {f : ℕ → ℝ} (hf : ∀ w, |f w| ≤ 1) :
    sizeEx u o (fun w => f (w + 2) - f (w + 1)) ≤ 1 / √((o + 1) * (u * (1 - u))) := by
  set V : ℝ := (o + 1) * (u * (1 - u)) with hV
  have hVpos : 0 < V := mul_pos (by positivity) (mul_pos hu0 (sub_pos.2 hu1))
  have hs := Real.sqrt_pos.2 hVpos
  have hss := Real.mul_self_sqrt hVpos.le
  have h1 := sizeEx_stein u o f
  have h2 : sizeEx u (o + 1) (fun w => ((w : ℝ) - (o + 1) * (2 - u)) * ((w : ℝ) - (o + 1) * (2 - u))) = V := by
    rw [sizeEx_stein u o fun w => (w : ℝ) - (o + 1) * (2 - u)]
    have : (fun w : ℕ => ((w + 2 : ℕ) : ℝ) - (o + 1) * (2 - u) - (((w + 1 : ℕ) : ℝ) - (o + 1) * (2 - u))) =
        fun _ => 1 := by
      funext w
      push_cast
      ring
    rw [this, sizeEx_const, mul_one]
  have h3 : sizeEx u (o + 1) (fun w => ((w : ℝ) - (o + 1) * (2 - u)) * f w) ≤
      sizeEx u (o + 1) fun w => 1 / (2 * √V) * (((w : ℝ) - (o + 1) * (2 - u)) * ((w : ℝ) - (o + 1) * (2 - u))) +
        √V / 2 * 1 := by
    refine sizeEx_mono hu0.le hu1.le _ fun w _ => ?_
    set y : ℝ := (w : ℝ) - (o + 1) * (2 - u)
    have h4 : y * f w ≤ |y| := (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hf w))
    refine h4.trans ?_
    have h5 : 1 / (2 * √V) * (y * y) + √V / 2 * 1 - |y| = (|y| - √V) ^ 2 / (2 * √V) := by
      rw [← abs_mul_abs_self y]
      field_simp
      ring
    have h6 : 0 ≤ (|y| - √V) ^ 2 / (2 * √V) := by positivity
    linarith only [h5, h6]
  rw [sizeEx_linear, h2, sizeEx_const, h1] at h3
  have h4 : 1 / (2 * √V) * V + √V / 2 * 1 = √V := by
    rw [← hss]
    rw [Real.sqrt_mul_self hs.le]
    field_simp
    ring
  rw [h4] at h3
  rw [le_div_iff₀ hs]
  have h5 : √V * (sizeEx u o (fun w => f (w + 2) - f (w + 1)) * √V) ≤ √V * 1 := by
    calc _ = V * sizeEx u o (fun w => f (w + 2) - f (w + 1)) := by
          nth_rewrite 3 [← hss]
          ring
      _ ≤ _ := by rw [mul_one]; exact h3
  exact le_of_mul_le_mul_left h5 hs

theorem sizeEx_sub_succ_le (hu0 : 0 < u) (hu1 : u < 1) (o : ℕ) {h : ℕ → ℝ} (hh : ∀ w, |h w| ≤ 1) :
    |sizeEx u o h - sizeEx u (o + 1) h| ≤ 2 / √((o + 1) * (u * (1 - u))) := by
  have key : ∀ h : ℕ → ℝ, (∀ w, |h w| ≤ 1) →
      sizeEx u o h - sizeEx u (o + 1) h ≤ 2 / √((o + 1) * (u * (1 - u))) := by
    intro h hh
    have h1 := sizeEx_shift_le hu0 hu1 o (f := fun w => -h (w - 1)) fun w => by rw [abs_neg]; exact hh _
    have h2 := sizeEx_shift_le hu0 hu1 o (f := fun w => -h w) fun w => by rw [abs_neg]; exact hh _
    have e1 : (fun w => -h (w + 2 - 1) - -h (w + 1 - 1)) = fun w => h w - h (w + 1) := by
      funext w
      rw [show w + 2 - 1 = w + 1 by omega, show w + 1 - 1 = w by omega]
      ring
    have e2 : (fun w => -h (w + 2) - -h (w + 1)) = fun w => h (w + 1) - h (w + 2) := by
      funext w
      ring
    beta_reduce at h1 h2
    rw [e1, sizeEx_sub] at h1
    rw [e2, sizeEx_sub] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hu1.le)
    have h4 : (1 - u) * (1 / √((o + 1) * (u * (1 - u)))) ≤ 1 / √((o + 1) * (u * (1 - u))) :=
      mul_le_of_le_one_left (by positivity) (by linarith only [hu0])
    have e3 : 2 / √((o + 1) * (u * (1 - u))) = 1 / √((o + 1) * (u * (1 - u))) + 1 / √((o + 1) * (u * (1 - u))) := by
      ring
    rw [e3, sizeEx]
    linarith only [h1, h3, h4]
  refine abs_le.2 ⟨?_, key h hh⟩
  have h1 := key (fun w => -h w) fun w => by rw [abs_neg]; exact hh w
  have e : ∀ o, sizeEx u o (fun w => -h w) = -sizeEx u o h := fun o => by
    have := sizeEx_sub u o (fun _ => 0) h
    simpa [sizeEx_const] using this
  rw [e, e] at h1
  linarith only [h1]

/-- **Smoothing.** The means of a bounded function for `o ≤ o'` gates. -/
theorem abs_sizeEx_sub_le (hu0 : 0 < u) (hu1 : u < 1) {o o' : ℕ} (hoo : o ≤ o') {h : ℕ → ℝ} (hh : ∀ w, |h w| ≤ 1) :
    |sizeEx u o h - sizeEx u o' h| ≤ ((o' : ℝ) - o) * (2 / √((o + 1) * (u * (1 - u)))) := by
  induction o', hoo using Nat.le_induction with
  | base => simp
  | succ o' ho ih =>
    have h1 := sizeEx_sub_succ_le hu0 hu1 o' hh
    have hv : 0 < u * (1 - u) := mul_pos hu0 (sub_pos.2 hu1)
    have h2 : 2 / √(((o' : ℝ) + 1) * (u * (1 - u))) ≤ 2 / √((o + 1) * (u * (1 - u))) := by
      have ho' : (o : ℝ) ≤ o' := by exact_mod_cast ho
      refine div_le_div_of_nonneg_left zero_le_two (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt ?_)
      exact mul_le_mul_of_nonneg_right (by linarith only [ho']) hv.le
    have h3 := abs_sub_le (sizeEx u o h) (sizeEx u o' h) (sizeEx u (o' + 1) h)
    push_cast
    linarith only [ih, h1, h2, h3]

end StrongDesign.LayerGates

end
