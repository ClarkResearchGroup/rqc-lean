import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.Close

/-!
# Closing recursion for windows of gates

The closing argument of Section 2.10 of `Notes/strong_designs_unified.pdf`. The quantity `x t` after `t` windows has
the production `P t = x t − x (t + 1)` in window `t`. The static bound is known at the end of a window, in terms of the
production of that window: `y (t + 1) ≤ a P t + β Z (t + 1)`. The term `Z s` is bounded by a memory sum over the
earlier windows with the kernel `(t + 1) λ^t`.

## Main results

* `sum_conv_le`: a truncated convolution is at most the product of the sums;
* `sum_succ_mul_pow_le`: `∑_{t < T} (t + 1) r^t ≤ 1 / (1 − r)²`;
* `sweep_close`: decay of `x` at the rate `ω = 1 + μ` per window, down to a floor.
-/

noncomputable section

namespace StrongKDesign

open Finset

theorem sum_conv_le {g h : ℕ → ℝ} (hg : ∀ t, 0 ≤ g t) (hh : ∀ t, 0 ≤ h t) (T : ℕ) :
    ∑ s ∈ range T, ∑ t ∈ range (s + 1), g t * h (s - t) ≤ (∑ t ∈ range T, g t) * ∑ u ∈ range T, h u := by
  have e : ∑ s ∈ range T, ∑ t ∈ range (s + 1), g t * h (s - t) =
      ∑ t ∈ range T, ∑ s ∈ Ico t T, g t * h (s - t) := by
    refine sum_comm' fun s t => ?_
    simp only [mem_range, mem_Ico]
    omega
  rw [e, sum_mul]
  refine sum_le_sum fun t _ => ?_
  rw [← mul_sum, sum_Ico_eq_sum_range]
  refine mul_le_mul_of_nonneg_left ?_ (hg t)
  simp only [Nat.add_sub_cancel_left]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) fun u _ _ => hh u

theorem sum_succ_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (T : ℕ) :
    ∑ t ∈ range T, ((t : ℝ) + 1) * r ^ t ≤ 1 / (1 - r) ^ 2 := by
  have h1 : 0 < 1 - r := by linarith
  have e : ∀ T : ℕ, (∑ t ∈ range T, ((t : ℝ) + 1) * r ^ t) * (1 - r) ^ 2 =
      1 - ((T : ℝ) + 1) * r ^ T + T * r ^ (T + 1) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [sum_range_succ, add_mul, ih]
      push_cast
      ring
  rw [le_div_iff₀ (by positivity), e]
  have h2 : (T : ℝ) * r ^ (T + 1) ≤ T * r ^ T :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1.le (Nat.le_succ T)) (Nat.cast_nonneg T)
  have h3 : 0 ≤ r ^ T := pow_nonneg hr0 T
  linarith

/-- The memory sum with geometric time weights. -/
theorem sum_memory_le {v : ℕ → ℝ} (hv : ∀ t, 0 ≤ v t) {lam om : ℝ} (hlam : 0 ≤ lam) (hom : 0 < om)
    (hlo : om * lam < 1) (T : ℕ) :
    ∑ s ∈ range T, om ^ (s + 1) * ∑ t ∈ range (s + 1), ((t : ℝ) + 1) * lam ^ t * v (s - t) ≤
      om / (1 - om * lam) ^ 2 * ∑ u ∈ range T, om ^ u * v u := by
  have h1 : ∀ s, om ^ (s + 1) * ∑ t ∈ range (s + 1), ((t : ℝ) + 1) * lam ^ t * v (s - t) =
      om * ∑ t ∈ range (s + 1), (((t : ℝ) + 1) * (om * lam) ^ t) * (om ^ (s - t) * v (s - t)) := by
    intro s
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun t ht => ?_
    have ht' : t ≤ s := by have := mem_range.1 ht; omega
    have e : om ^ (s + 1) = om * (om ^ t * om ^ (s - t)) := by
      rw [← pow_add, Nat.add_sub_cancel' ht', pow_succ, mul_comm]
    rw [e, mul_pow]
    ring
  rw [sum_congr rfl fun s _ => h1 s, ← mul_sum, div_eq_mul_one_div, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hom.le
  have hol : 0 ≤ om * lam := mul_nonneg hom.le hlam
  refine (sum_conv_le (g := fun t => ((t : ℝ) + 1) * (om * lam) ^ t) (h := fun u => om ^ u * v u)
    (fun t => by positivity) (fun u => mul_nonneg (pow_nonneg hom.le _) (hv u)) T).trans ?_
  exact mul_le_mul_of_nonneg_right (sum_succ_mul_pow_le hol hlo T)
    (sum_nonneg fun u _ => mul_nonneg (pow_nonneg hom.le _) (hv u))

/-- **Closing recursion for windows.** -/
theorem sweep_close {x y Z : ℕ → ℝ} {a β C0 A1 A2 F0 F1 lam mu : ℝ}
    (ha : 0 ≤ a) (hβ : 0 ≤ β) (hC0 : 0 ≤ C0) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hF0 : 0 ≤ F0) (hF1 : 0 ≤ F1)
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hlo : (1 + mu) * lam < 1)
    (hx : ∀ t, 0 ≤ x t) (hy : ∀ t, 0 ≤ y t) (hanti : ∀ t, x (t + 1) ≤ x t)
    (hxy : ∀ t, x t ≤ C0 * y t)
    (hstatic : ∀ t, y (t + 1) ≤ a * (x t - x (t + 1)) + β * Z (t + 1))
    (hZ : ∀ s, Z (s + 1) ≤ F0 * lam ^ (s + 1) + F1 +
      ∑ t ∈ range (s + 1), ((t : ℝ) + 1) * lam ^ t * (A1 * y (s - t) + A2 * (x (s - t) - x (s - t + 1))))
    (hsmall1 : β * ((1 + mu) / (1 - (1 + mu) * lam) ^ 2) * A1 ≤ 1 / 4)
    (hsmall2 : (a * (1 + mu) + β * ((1 + mu) / (1 - (1 + mu) * lam) ^ 2) * A2) * C0 * mu ≤ 1 / 4)
    {T : ℕ} (hT : 1 ≤ T) :
    x T ≤ 2 * C0 * ((a * (1 + mu) + β * ((1 + mu) / (1 - (1 + mu) * lam) ^ 2) * A2) * x 0 +
        β * (F0 / (1 - (1 + mu) * lam)) + y 0 / 4) / (1 + mu) ^ T
      + 2 * C0 * β * F1 * (1 + mu) / mu := by
  obtain ⟨N, rfl⟩ : ∃ N, T = N + 1 := ⟨T - 1, by omega⟩
  set om : ℝ := 1 + mu with hom
  have hom1 : 1 < om := by rw [hom]; linarith
  have hom0 : 0 < om := by linarith
  set R : ℝ := om / (1 - om * lam) ^ 2 with hR
  have h1l : 0 < 1 - om * lam := by linarith
  have hR0 : 0 ≤ R := by positivity
  set b : ℝ := a * om + β * R * A2 with hb
  have hb0 : 0 ≤ b := by positivity
  set Y : ℝ := ∑ s ∈ range (N + 1), om ^ (s + 1) * y (s + 1) with hY
  set PP : ℝ := ∑ s ∈ range (N + 1), om ^ s * (x s - x (s + 1)) with hPP
  set S : ℝ := ∑ s ∈ range (N + 1), om ^ (s + 1) with hS
  have hY0 : 0 ≤ Y := sum_nonneg fun s _ => mul_nonneg (pow_nonneg hom0.le _) (hy _)
  -- the weights `y s`, `s ≤ N`
  have hYs : ∑ s ∈ range (N + 1), om ^ s * y s ≤ y 0 + Y := by
    rw [sum_range_succ' _ N, hY, sum_range_succ _ N]
    have := mul_nonneg (pow_nonneg hom0.le (N + 1)) (hy (N + 1))
    simp only [pow_zero, one_mul]
    linarith
  -- the memory sum
  have hv : ∀ t, 0 ≤ A1 * y t + A2 * (x t - x (t + 1)) := fun t =>
    add_nonneg (mul_nonneg hA1 (hy t)) (mul_nonneg hA2 (by linarith [hanti t]))
  have hmem := sum_memory_le hv hlam hom0 hlo (N + 1)
  have e1 : ∑ u ∈ range (N + 1), om ^ u * (A1 * y u + A2 * (x u - x (u + 1))) =
      A1 * ∑ s ∈ range (N + 1), om ^ s * y s + A2 * PP := by
    rw [hPP, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => by ring
  rw [e1] at hmem
  -- the geometric part
  have hgeo : ∑ s ∈ range (N + 1), om ^ (s + 1) * (F0 * lam ^ (s + 1)) ≤ F0 / (1 - om * lam) := by
    have hol : 0 ≤ om * lam := mul_nonneg hom0.le hlam
    have e2 : ∀ s, om ^ (s + 1) * (F0 * lam ^ (s + 1)) = F0 * (om * lam) ^ (s + 1) := fun s => by
      rw [mul_pow]; ring
    rw [sum_congr rfl fun s _ => e2 s, ← mul_sum, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ hF0
    have h1 := geom_sum_mul (om * lam) (N + 1 + 1)
    have h2 := sum_range_succ' (fun s => (om * lam) ^ s) (N + 1)
    rw [le_div_iff₀ h1l]
    have h3 : 0 ≤ (om * lam) ^ (N + 1 + 1) := pow_nonneg hol _
    have h4 : 0 ≤ ∑ s ∈ range (N + 1), (om * lam) ^ (s + 1) := sum_nonneg fun s _ => pow_nonneg hol _
    simp only [pow_zero] at h2
    nlinarith only [h1, h2, h3, h4, h1l]
  -- the weighted sum of `Z`
  have hZs : ∑ s ∈ range (N + 1), om ^ (s + 1) * Z (s + 1) ≤
      F0 / (1 - om * lam) + F1 * S + R * (A1 * (y 0 + Y) + A2 * PP) := by
    have h1 : ∀ s ∈ range (N + 1), om ^ (s + 1) * Z (s + 1) ≤ om ^ (s + 1) * (F0 * lam ^ (s + 1)) +
        F1 * om ^ (s + 1) + om ^ (s + 1) * ∑ t ∈ range (s + 1), ((t : ℝ) + 1) * lam ^ t *
          (A1 * y (s - t) + A2 * (x (s - t) - x (s - t + 1))) := by
      intro s _
      have h := mul_le_mul_of_nonneg_left (hZ s) (pow_nonneg hom0.le (s + 1))
      rw [mul_add, mul_add] at h
      linarith
    have h2 := sum_le_sum h1
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at h2
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYs hA1) hR0
    have h4 : R * (A1 * ∑ s ∈ range (N + 1), om ^ s * y s + A2 * PP) ≤ R * (A1 * (y 0 + Y) + A2 * PP) := by
      rw [mul_add, mul_add]
      linarith
    linarith
  -- the static bound
  have h1 : Y ≤ a * om * PP + β * ∑ s ∈ range (N + 1), om ^ (s + 1) * Z (s + 1) := by
    rw [hY, hPP, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    have := mul_le_mul_of_nonneg_left (hstatic s) (pow_nonneg hom0.le (s + 1))
    refine this.trans (le_of_eq ?_)
    rw [pow_succ]
    ring
  -- the production
  have h2 : PP ≤ x 0 + mu * C0 * Y := by
    have hsp := sum_by_parts x om N
    have hxN : 0 ≤ om ^ N * x (N + 1) := mul_nonneg (pow_nonneg hom0.le _) (hx _)
    have hterm : ∑ t ∈ range N, (om ^ (t + 1) - om ^ t) * x (t + 1) ≤ mu * C0 * Y := by
      have h3 : ∀ t, (om ^ (t + 1) - om ^ t) * x (t + 1) ≤ mu * C0 * (om ^ (t + 1) * y (t + 1)) := by
        intro t
        have e3 : om ^ (t + 1) - om ^ t = mu * om ^ t := by rw [pow_succ, hom]; ring
        have h4 : om ^ t ≤ om ^ (t + 1) := pow_le_pow_right₀ hom1.le (Nat.le_succ t)
        have h5 := mul_le_mul h4 (hxy (t + 1)) (hx _) (pow_nonneg hom0.le _)
        have h6 := mul_le_mul_of_nonneg_left h5 hmu.le
        rw [e3]
        linarith
      refine (sum_le_sum fun t _ => h3 t).trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hmu.le hC0)
      rw [hY, sum_range_succ _ N]
      linarith [mul_nonneg (pow_nonneg hom0.le (N + 1)) (hy (N + 1))]
    linarith
  -- absorption
  have h3 : Y ≤ 2 * (b * x 0 + β * (F0 / (1 - om * lam)) + β * F1 * S + y 0 / 4) := by
    have h4 := mul_le_mul_of_nonneg_left hZs hβ
    have h5 := mul_le_mul_of_nonneg_left h2 hb0
    have h6 := mul_le_mul_of_nonneg_right hsmall2 hY0
    have h7 := mul_le_mul_of_nonneg_right hsmall1 (add_nonneg (hy 0) hY0)
    have h8 : Y ≤ b * PP + β * (F0 / (1 - om * lam)) + β * F1 * S + β * R * A1 * (y 0 + Y) := by
      rw [hb]; nlinarith only [h1, h4]
    nlinarith only [h8, h5, h6, h7]
  have hSle : S ≤ om ^ (N + 1) * om / mu := by
    have h4 := geom_sum_mul om (N + 1)
    have h5 : S = om * ∑ s ∈ range (N + 1), om ^ s := by
      rw [hS, mul_sum]; exact sum_congr rfl fun s _ => by rw [pow_succ, mul_comm]
    have h6 : om - 1 = mu := by rw [hom]; ring
    rw [h6] at h4
    rw [le_div_iff₀ hmu, h5, mul_assoc, h4]
    nlinarith only [hom0]
  have hyT : om ^ (N + 1) * y (N + 1) ≤ Y := by
    rw [hY, sum_range_succ]
    linarith [sum_nonneg fun s (_ : s ∈ range N) => mul_nonneg (pow_nonneg hom0.le (s + 1)) (hy (s + 1))]
  have homT : 0 < om ^ (N + 1) := pow_pos hom0 _
  have h9 : x (N + 1) * om ^ (N + 1) ≤ 2 * C0 * (b * x 0 + β * (F0 / (1 - om * lam)) + y 0 / 4) +
      2 * C0 * β * F1 * om / mu * om ^ (N + 1) := by
    have h4 : x (N + 1) * om ^ (N + 1) ≤ C0 * Y := by
      have := mul_le_mul_of_nonneg_right (hxy (N + 1)) homT.le
      have := mul_le_mul_of_nonneg_left hyT hC0
      linarith
    have h5 := mul_le_mul_of_nonneg_left h3 hC0
    have h6 := mul_le_mul_of_nonneg_left hSle (mul_nonneg (mul_nonneg hC0 hβ) hF1)
    have e4 : 2 * C0 * β * F1 * om / mu * om ^ (N + 1) = 2 * (C0 * β * F1 * (om ^ (N + 1) * om / mu)) := by ring
    rw [e4]
    linarith
  calc x (N + 1) ≤ (2 * C0 * (b * x 0 + β * (F0 / (1 - om * lam)) + y 0 / 4) +
      2 * C0 * β * F1 * om / mu * om ^ (N + 1)) / om ^ (N + 1) := (le_div_iff₀ homT).2 h9
    _ = _ := by rw [add_div, mul_div_cancel_right₀ _ homT.ne']

end StrongKDesign
