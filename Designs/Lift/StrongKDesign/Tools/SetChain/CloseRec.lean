import Mathlib

/-!
# Closing recursion with geometric time weights

Abstract real-sequence form of the closing argument (Section 6 of
`Notes/13_12_single_log_middle_any_graph.tex`). A nonnegative quantity `x t` with production `P t = x t - x (t+1)`
satisfies a static bound `y t ≤ a E P t + β Z t`, a count bound for the weighted sums of `Z`, and `x t ≤ C0 y t`.
Then `x T` decays like `(1 + mu/E)^(-T)` down to a floor `2 C0 β F1 (1 + mu/E) E / mu`.

## Main results

* `StrongKDesign.close_rec`: `x T ≤ 2 C0 (a E x 0 + β F0) / (1 + mu/E)^T + 2 C0 β F1 (1 + mu/E) E / mu`.
* `StrongKDesign.inv_one_add_pow_le_exp`: for `0 < mu ≤ E`, `1 / (1 + mu/E)^T ≤ exp (-(mu T) / (2 E))`.
-/

noncomputable section

namespace StrongKDesign

/-- Summation by parts with geometric weights. -/
theorem sum_by_parts (x : ℕ → ℝ) (om : ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), om ^ t * (x t - x (t + 1)) + om ^ T * x (T + 1)
      = x 0 + ∑ t ∈ Finset.range T, (om ^ (t + 1) - om ^ t) * x (t + 1) := by
  induction T with
  | zero => simp
  | succ n ih =>
    have : ∑ t ∈ Finset.range (n + 1), om ^ t * (x t - x (t + 1)) =
        x 0 + ∑ t ∈ Finset.range n, (om ^ (t + 1) - om ^ t) * x (t + 1) - om ^ n * x (n + 1) := by
      linarith
    rw [Finset.sum_range_succ _ (n + 1), this, Finset.sum_range_succ _ n]
    ring

theorem close_rec {x y P Z : ℕ → ℝ} {E a β C0 K F0 F1 mu : ℝ}
    (hE : 0 < E) (ha : 0 ≤ a) (hβ : 0 ≤ β) (hC0 : 0 ≤ C0) (hK : 0 ≤ K) (hF1 : 0 ≤ F1)
    (hmu : 0 < mu)
    (hx : ∀ t, 0 ≤ x t) (hy : ∀ t, 0 ≤ y t)
    (hP : ∀ t, P t = x t - x (t + 1))
    (hxy : ∀ t, x t ≤ C0 * y t)
    (hstatic : ∀ t, y t ≤ a * E * P t + β * Z t)
    (hcount : ∀ T, ∑ t ∈ Finset.range (T + 1), (1 + mu / E) ^ t * Z t
      ≤ F0 + F1 * ∑ t ∈ Finset.range (T + 1), (1 + mu / E) ^ t
        + K * ∑ t ∈ Finset.range T, (1 + mu / E) ^ t * y t)
    (hsmall1 : β * K ≤ 1 / 4) (hsmall2 : a * C0 * mu ≤ 1 / 4) (T : ℕ) :
    x T ≤ 2 * C0 * (a * E * x 0 + β * F0) / (1 + mu / E) ^ T
      + 2 * C0 * β * F1 * (1 + mu / E) * E / mu := by
  set om : ℝ := 1 + mu / E with hom
  have hq : 0 < mu / E := div_pos hmu hE
  have hom1 : 1 < om := by rw [hom]; linarith
  have hom0 : 0 < om := by linarith
  have homT : 0 < om ^ T := pow_pos hom0 T
  set Y : ℝ := ∑ t ∈ Finset.range (T + 1), om ^ t * y t with hY
  set S : ℝ := ∑ t ∈ Finset.range (T + 1), om ^ t with hS
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun t _ => mul_nonneg (pow_pos hom0 t).le (hy t)
  -- step 1
  have h1 : Y ≤ a * E * ∑ t ∈ Finset.range (T + 1), om ^ t * P t
      + β * ∑ t ∈ Finset.range (T + 1), om ^ t * Z t := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    have := mul_le_mul_of_nonneg_left (hstatic t) (pow_pos hom0 t).le
    linarith
  -- step 2
  have hY' : ∑ t ∈ Finset.range T, om ^ t * y t ≤ Y := by
    rw [hY, Finset.sum_range_succ]
    have := mul_nonneg (pow_pos hom0 T).le (hy T)
    linarith
  have h2 : β * ∑ t ∈ Finset.range (T + 1), om ^ t * Z t ≤ β * F0 + β * F1 * S + Y / 4 := by
    have hc := hcount T
    have hKY : K * ∑ t ∈ Finset.range T, om ^ t * y t ≤ K * Y := mul_le_mul_of_nonneg_left hY' hK
    have hbK : β * (K * Y) ≤ Y / 4 := by
      have := mul_le_mul_of_nonneg_right hsmall1 hY0
      linarith
    have : β * ∑ t ∈ Finset.range (T + 1), om ^ t * Z t ≤ β * (F0 + F1 * S + K * Y) :=
      mul_le_mul_of_nonneg_left (by linarith) hβ
    nlinarith only [this, hbK]
  -- step 3
  have h3 : ∑ t ∈ Finset.range (T + 1), om ^ t * P t ≤ x 0 + (mu / E) * C0 * Y := by
    have hsp := sum_by_parts x om T
    have hxT : 0 ≤ om ^ T * x (T + 1) := mul_nonneg homT.le (hx _)
    have hPs : ∑ t ∈ Finset.range (T + 1), om ^ t * P t
        = ∑ t ∈ Finset.range (T + 1), om ^ t * (x t - x (t + 1)) :=
      Finset.sum_congr rfl fun t _ => by rw [hP]
    have hsh : ∑ t ∈ Finset.range T, om ^ (t + 1) * y (t + 1) ≤ Y := by
      rw [hY, Finset.sum_range_succ' _ T]
      have := mul_nonneg (pow_pos hom0 0).le (hy 0)
      linarith
    have hterm : ∑ t ∈ Finset.range T, (om ^ (t + 1) - om ^ t) * x (t + 1)
        ≤ (mu / E) * C0 * ∑ t ∈ Finset.range T, om ^ (t + 1) * y (t + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ => ?_
      have e : om ^ (t + 1) - om ^ t = (mu / E) * om ^ t := by rw [pow_succ, hom]; ring
      have hp : om ^ t ≤ om ^ (t + 1) := pow_le_pow_right₀ hom1.le (Nat.le_succ t)
      have hxt := hxy (t + 1)
      have hpt : 0 < om ^ t := pow_pos hom0 t
      rw [e]
      have h5 : om ^ t * x (t + 1) ≤ C0 * (om ^ (t + 1) * y (t + 1)) := by
        calc om ^ t * x (t + 1) ≤ om ^ (t + 1) * x (t + 1) :=
              mul_le_mul_of_nonneg_right hp (hx _)
          _ ≤ om ^ (t + 1) * (C0 * y (t + 1)) :=
              mul_le_mul_of_nonneg_left hxt (pow_pos hom0 _).le
          _ = _ := by ring
      calc mu / E * om ^ t * x (t + 1) = mu / E * (om ^ t * x (t + 1)) := by ring
        _ ≤ mu / E * (C0 * (om ^ (t + 1) * y (t + 1))) :=
            mul_le_mul_of_nonneg_left h5 hq.le
        _ = _ := by ring
    have : (mu / E) * C0 * ∑ t ∈ Finset.range T, om ^ (t + 1) * y (t + 1) ≤ (mu / E) * C0 * Y :=
      mul_le_mul_of_nonneg_left hsh (mul_nonneg hq.le hC0)
    linarith
  -- step 4
  have hEq : a * E * ((mu / E) * C0) = a * C0 * mu := by field_simp
  have h4 : Y ≤ 2 * (a * E * x 0 + β * F0 + β * F1 * S) := by
    have hh := mul_le_mul_of_nonneg_left h3 (mul_nonneg ha hE.le)
    have hh2 : a * E * ((mu / E) * C0 * Y) = a * C0 * mu * Y := by rw [← mul_assoc, ← mul_assoc]; rw [hEq] at *; field_simp
    have hh3 : a * C0 * mu * Y ≤ Y / 4 := by
      have := mul_le_mul_of_nonneg_right hsmall2 hY0
      linarith
    have : a * E * (x 0 + (mu / E) * C0 * Y) = a * E * x 0 + a * C0 * mu * Y := by
      rw [mul_add, hh2]
    nlinarith only [h1, h2, hh, hh3, this]
  -- step 5
  have hS' : S * (mu / E) = om ^ (T + 1) - 1 := by
    have := geom_sum_mul om (T + 1)
    rw [hom] at this ⊢
    linarith
  have hSle : S ≤ om ^ (T + 1) * E / mu := by
    rw [le_div_iff₀ hmu]
    have : S * mu = S * (mu / E) * E := by field_simp
    rw [this, hS']
    have : 0 < E := hE
    nlinarith only [this, pow_pos hom0 (T + 1)]
  have hyT : om ^ T * y T ≤ Y := by
    rw [hY, Finset.sum_range_succ]
    have : 0 ≤ ∑ t ∈ Finset.range T, om ^ t * y t :=
      Finset.sum_nonneg fun t _ => mul_nonneg (pow_pos hom0 t).le (hy t)
    linarith
  have hxT : x T * om ^ T ≤ C0 * Y := by
    calc x T * om ^ T ≤ (C0 * y T) * om ^ T := mul_le_mul_of_nonneg_right (hxy T) homT.le
      _ = C0 * (om ^ T * y T) := by ring
      _ ≤ C0 * Y := mul_le_mul_of_nonneg_left hyT hC0
  have hfin : x T * om ^ T ≤ 2 * C0 * (a * E * x 0 + β * F0)
      + 2 * C0 * β * F1 * (om ^ (T + 1) * E / mu) := by
    have h6 : β * F1 * S ≤ β * F1 * (om ^ (T + 1) * E / mu) :=
      mul_le_mul_of_nonneg_left hSle (mul_nonneg hβ hF1)
    have := mul_le_mul_of_nonneg_left h4 hC0
    nlinarith only [this, h6, hxT, hC0]
  have e2 : 2 * C0 * β * F1 * (om ^ (T + 1) * E / mu)
      = (2 * C0 * β * F1 * om * E / mu) * om ^ T := by rw [pow_succ]; ring
  have hfin2 : x T ≤ (2 * C0 * (a * E * x 0 + β * F0)
      + (2 * C0 * β * F1 * om * E / mu) * om ^ T) / om ^ T := by
    rw [le_div_iff₀ homT]; linarith
  calc x T ≤ _ := hfin2
    _ = _ := by rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ homT.ne']

/-- `1 / (1 + mu/E)^T ≤ exp (-(mu T)/(2E))` for `0 < mu ≤ E`. -/
theorem inv_one_add_pow_le_exp {E mu : ℝ} (hmu : 0 < mu) (hmuE : mu ≤ E) (T : ℕ) :
    1 / (1 + mu / E) ^ T ≤ Real.exp (-(mu * T) / (2 * E)) := by
  have hE : 0 < E := lt_of_lt_of_le hmu hmuE
  set z : ℝ := mu / E with hz
  have hz0 : 0 < z := div_pos hmu hE
  have hz1 : z ≤ 1 := (div_le_one hE).2 hmuE
  have hlog : z / 2 ≤ Real.log (1 + z) := by
    have h := Real.one_sub_inv_le_log_of_pos (x := 1 + z) (by linarith)
    have : z / 2 ≤ 1 - (1 + z)⁻¹ := by
      have : 1 - (1 + z)⁻¹ = z / (1 + z) := by field_simp; ring
      rw [this, div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith only [hz0, hz1]
    linarith
  have hpow : (1 + z) ^ T = Real.exp (T * Real.log (1 + z)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
  rw [hpow, one_div, ← Real.exp_neg]
  apply Real.exp_le_exp.2
  have : -(mu * T) / (2 * E) = -(T * (z / 2)) := by rw [hz]; field_simp
  rw [this]
  have := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg T : (0:ℝ) ≤ T)
  linarith

end StrongKDesign
