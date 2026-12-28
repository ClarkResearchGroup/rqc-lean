import Mathlib

/-!
# Random perfect matchings, weak additive error: the number of layers

The depth of `RelativeDesignMatchingsSharp` for a fixed relative error `ε` is `log n / L` plus terms of lower order,
`L = log ((q² + 1)/2)`. Here the lower-order terms are bounded by `η log n / L` for large `n`.

## Main results

* `relativeDepth_le`: the bound, for `log N` larger than three explicit numbers.
* `exists_relativeDepth_le`: the bound for all large `n`.
-/

noncomputable section

namespace StrongDesign

open Real

/-- **The lower-order terms** of the depth, for `N` sites with `log N` large. -/
theorem relativeDepth_le {Q L η ε N : ℝ} (hQ : 4 ≤ Q) (hL : 0 < L) (hη : 0 < η) (hε : 0 < ε) (hN : 0 < N)
    (ha : 0 ≤ -log ε) (h1 : 20 ≤ log N) (h2 : 54000 * Q / ε ≤ log N)
    (h3 : (1 + η / 2) * -log ε + L * (1 + 36 * log (8000 * Q / (η / (72 * L)))) ≤ η / 2 * log N) :
    40000 * Q * log (N / ε) ≤ N ∧
      log (N / ε) / L + 36 * log (8000 * Q * log (N / ε)) + 2000 * Q * log (N / ε) ^ 2 / N ≤
        (1 + η) * (log N / L) := by
  have hQ0 : 0 < Q := by linarith only [hQ]
  have hE : log (N / ε) = log N + -log ε := by
    rw [Real.log_div hN.ne' hε.ne']
    ring
  have hexp : exp (log (N / ε)) * ε = N := by
    rw [Real.exp_log (div_pos hN hε), div_mul_cancel₀ _ hε.ne']
  generalize log (N / ε) = E at hE hexp ⊢
  have hE20 : 20 ≤ E := by linarith only [hE, h1, ha]
  have hE0 : 0 < E := by linarith only [hE20]
  have hE1 : 54000 * Q ≤ E * ε := by
    have h : 54000 * Q / ε ≤ E := by linarith only [hE, h2, ha]
    exact (div_le_iff₀ hε).1 h
  -- the number of sites is much larger than `E²`
  have h4 : E ^ 3 ≤ 27 * exp E := by
    have h : E ≤ 3 * exp (E / 3) := by linarith only [Real.add_one_le_exp (E / 3)]
    have h' : exp (E / 3) ^ 3 = exp E := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    calc E ^ 3 ≤ (3 * exp (E / 3)) ^ 3 := pow_le_pow_left₀ hE0.le h 3
      _ = 27 * exp (E / 3) ^ 3 := by ring
      _ = 27 * exp E := by rw [h']
  have h5 : 2000 * Q * E ^ 2 ≤ N := by
    have h6 : E ^ 3 * ε ≤ 27 * N :=
      calc E ^ 3 * ε ≤ 27 * exp E * ε := mul_le_mul_of_nonneg_right h4 hε.le
        _ = 27 * N := by rw [mul_assoc, hexp]
    have h7 := mul_le_mul_of_nonneg_right hE1 (sq_nonneg E)
    linarith only [h6, h7]
  have h8 : 40000 * Q * E ≤ N := by
    have h6 := mul_le_mul_of_nonneg_left hE20 (show 0 ≤ 2000 * Q * E by positivity)
    linarith only [h5, h6]
  refine ⟨h8, ?_⟩
  have h9 : 2000 * Q * E ^ 2 / N ≤ 1 := (div_le_one hN).2 h5
  -- the logarithm of `E` is much smaller than `E`
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = η / (72 * L) := ⟨_, rfl⟩
  have hL72 : 0 < 72 * L := by linarith only [hL]
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact div_pos hη hL72
  have hκL : κ * (72 * L) = η := by rw [hκ, div_mul_cancel₀ _ hL72.ne']
  rw [← hκ] at h3
  have h10 : log (8000 * Q * E) ≤ κ * E + log (8000 * Q / κ) := by
    have e : 8000 * Q * E = κ * E * (8000 * Q / κ) := by
      rw [mul_div_assoc', eq_div_iff hκ0.ne']
      ring
    have hC : 0 < 8000 * Q / κ := by positivity
    rw [e, Real.log_mul (mul_pos hκ0 hE0).ne' hC.ne']
    linarith only [Real.log_le_sub_one_of_pos (mul_pos hκ0 hE0)]
  -- multiply by `L`
  have hy : E / L * L = E := div_mul_cancel₀ _ hL.ne'
  have hz : (1 + η) * (log N / L) * L = (1 + η) * log N := by rw [mul_assoc, div_mul_cancel₀ _ hL.ne']
  have h11 : 36 * log (8000 * Q * E) + 2000 * Q * E ^ 2 / N ≤ 36 * (κ * E + log (8000 * Q / κ)) + 1 := by
    linarith only [h9, h10]
  have h12 := mul_le_mul_of_nonneg_right h11 hL.le
  have h13 : 36 * (κ * E) * L = η / 2 * E := by linear_combination E / 2 * hκL
  have h14 : (1 + η / 2) * E = (1 + η / 2) * log N + (1 + η / 2) * -log ε := by
    rw [hE]
    ring
  have h15 : (E / L + 36 * log (8000 * Q * E) + 2000 * Q * E ^ 2 / N) * L =
      E + (36 * log (8000 * Q * E) + 2000 * Q * E ^ 2 / N) * L := by rw [add_assoc, add_mul, hy]
  refine le_of_mul_le_mul_right ?_ hL
  rw [h15, hz]
  linarith only [h3, h12, h13, h14]

/-- **The lower-order terms** of the depth, for all large `n`. -/
theorem exists_relativeDepth_le {q : ℕ} (hq : 2 ≤ q) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 2 ≤ n ∧ 40000 * (q : ℝ) ^ 2 * log (n / ε) ≤ n ∧
      log (n / ε) / log (((q : ℝ) ^ 2 + 1) / 2) + 36 * log (8000 * (q : ℝ) ^ 2 * log (n / ε)) +
          2000 * (q : ℝ) ^ 2 * log (n / ε) ^ 2 / n ≤
        (1 + η) * (log n / log (((q : ℝ) ^ 2 + 1) / 2)) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ : 4 ≤ (q : ℝ) ^ 2 := by nlinarith only [hq']
  have hL : 0 < log (((q : ℝ) ^ 2 + 1) / 2) := Real.log_pos (by linarith only [hQ])
  have ha : 0 ≤ -log ε := neg_nonneg.2 (Real.log_nonpos hε.le hε1)
  generalize log (((q : ℝ) ^ 2 + 1) / 2) = L at hL ⊢
  generalize (q : ℝ) ^ 2 = Q at hQ ⊢
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (1 + η / 2) * -log ε + L * (1 + 36 * log (8000 * Q / (η / (72 * L)))) := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (exp (max 20 (max (54000 * Q / ε) (B / (η / 2)))))
  refine ⟨max n₁ 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : exp (max 20 (max (54000 * Q / ε) (B / (η / 2)))) ≤ n :=
    hn₁.trans (Nat.cast_le.2 ((le_max_left _ _).trans hn))
  have h2 : max 20 (max (54000 * Q / ε) (B / (η / 2))) ≤ log n := (Real.le_log_iff_exp_le hn0).2 h1
  have h3 : 20 ≤ log (n : ℝ) := (le_max_left _ _).trans h2
  have h4 : max (54000 * Q / ε) (B / (η / 2)) ≤ log n := (le_max_right _ _).trans h2
  have h5 : 54000 * Q / ε ≤ log n := (le_max_left _ _).trans h4
  have h6 : B / (η / 2) ≤ log n := (le_max_right _ _).trans h4
  rw [div_le_iff₀ (half_pos hη), hB, mul_comm (log (n : ℝ)) (η / 2)] at h6
  exact ⟨hn2, relativeDepth_le hQ hL hη hε hn0 ha h3 h5 h6⟩

end StrongDesign

end
