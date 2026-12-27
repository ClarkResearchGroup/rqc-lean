import Mathlib

/-!
# Three inequalities that hold for large arguments

* `poly_le_exp`: a power is below an exponential.
* `log_le_mul`: a logarithm is below a linear function.
* `exists_side`: for a large side `L` the number `log (L ^ D / ε)` is large and its square is small compared with `L`,
  if `log (1/ε) ^ 3 ≤ L`.
-/

noncomputable section

namespace StrongDesign.TorusWeak

theorem poly_le_exp {η : ℝ} (hη : 0 < η) (K : ℝ) (k : ℕ) : ∃ x₀ : ℝ, ∀ x ≥ x₀, K * x ^ k ≤ Real.exp (η * x) := by
  -- `(η x) ^ (k + 1) / (k + 1)! ≤ exp (η x)`
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |K| * (k + 1).factorial / η ^ (k + 1) := ⟨_, rfl⟩
  have hf : (0 : ℝ) < (k + 1).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hη' : 0 < η ^ (k + 1) := pow_pos hη _
  refine ⟨max M 0, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := (le_max_right _ _).trans hx
  have hxM : M ≤ x := (le_max_left _ _).trans hx
  have h1 : (η * x) ^ (k + 1) / (k + 1).factorial ≤ Real.exp (η * x) :=
    Real.pow_div_factorial_le_exp (η * x) (mul_nonneg hη.le hx0) (k + 1)
  refine le_trans ?_ h1
  rw [le_div_iff₀ hf]
  rw [hM, div_le_iff₀ hη'] at hxM
  have h2 := mul_le_mul_of_nonneg_right hxM (pow_nonneg hx0 k)
  have h3 : K * x ^ k * (k + 1).factorial ≤ |K| * (k + 1).factorial * x ^ k := by
    have h4 := mul_le_mul_of_nonneg_right (le_abs_self K) (mul_nonneg hf.le (pow_nonneg hx0 k))
    linarith only [h4]
  refine (h3.trans h2).trans (le_of_eq ?_)
  ring

theorem log_le_mul {η : ℝ} (hη : 0 < η) (K : ℝ) : ∃ x₀ : ℝ, ∀ x ≥ x₀, K * (1 + Real.log x) ≤ η * x := by
  -- `(3 x) ^ |K| ≤ exp (η x)` would need real powers; use `log x ≤ x / A + log A` with `A = 2 |K| / η + 1`
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = |K| := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := hκ ▸ abs_nonneg K
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * κ / η + 1 := ⟨_, rfl⟩
  have hA1 : 0 < A := by
    rw [hA]
    positivity
  have hκA : 2 * κ ≤ η * A := by
    rw [hA, mul_add, mul_div_cancel₀ _ hη.ne']
    linarith only [hη]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * (κ * (1 + |Real.log A|)) / η := ⟨_, rfl⟩
  refine ⟨max c 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith only [hx1]
  have hcx : c ≤ x := (le_max_left _ _).trans hx
  rw [hc, div_le_iff₀ hη] at hcx
  have h1 : Real.log x ≤ x / A + |Real.log A| := by
    have h2 := Real.log_le_sub_one_of_pos (div_pos hx0 hA1)
    rw [Real.log_div hx0.ne' hA1.ne'] at h2
    linarith only [h2, le_abs_self (Real.log A)]
  have h3 : κ * (x / A) ≤ η * x / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hA1]
    have h4 := mul_le_mul_of_nonneg_right hκA hx0.le
    linarith only [h4]
  have h5 := mul_le_mul_of_nonneg_left h1 hκ0
  have h6 : 0 ≤ 1 + Real.log x := by linarith only [Real.log_nonneg hx1]
  have h7 := mul_le_mul_of_nonneg_right (hκ ▸ le_abs_self K : K ≤ κ) h6
  linarith only [hcx, h3, h5, h7]

/-- For a large side, `Λ = log (L ^ D / ε)` is large, and `Λ²` is small compared with `L`. -/
theorem exists_side {D : ℕ} (hD : 1 ≤ D) (K x₀ : ℝ) : ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    Real.log (1 / ε) ^ 3 ≤ L → x₀ ≤ Real.log ((L : ℝ) ^ D / ε) ∧ K * Real.log ((L : ℝ) ^ D / ε) ^ 2 ≤ L := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 + |K| := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := by
    rw [hκ]
    linarith only [abs_nonneg K]
  have hκK : K ≤ κ := by
    rw [hκ]
    linarith only [le_abs_self K]
  -- `4 κ D² ℓ² ≤ exp ℓ = L` and `4 κ e² ≤ L`, with `ℓ = log L` and `e = log (1/ε)`
  obtain ⟨y₀, hy₀⟩ := poly_le_exp one_pos (4 * κ * D ^ 2) 2
  obtain ⟨L₀, hL₀⟩ := exists_nat_ge (max (max (Real.exp y₀) (Real.exp x₀)) (max 1 ((4 * κ) ^ 3)))
  refine ⟨L₀, fun L hL ε hε hε1 hlog => ?_⟩
  have hLL : max (max (Real.exp y₀) (Real.exp x₀)) (max 1 ((4 * κ) ^ 3)) ≤ (L : ℝ) := hL₀.trans (Nat.cast_le.2 hL)
  have hL1 : Real.exp y₀ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hLL)
  have hL2 : Real.exp x₀ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hLL)
  have hL3 : (1 : ℝ) ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hLL)
  have hL4 : (4 * κ) ^ 3 ≤ (L : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hLL)
  have hL0 : (0 : ℝ) < L := by linarith only [hL3]
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log L := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = Real.log (1 / ε) := ⟨_, rfl⟩
  have hℓ0 : 0 ≤ ℓ := hℓ ▸ Real.log_nonneg hL3
  have he0 : 0 ≤ e := he ▸ Real.log_nonneg ((one_le_div hε).2 hε1)
  have hΛ : Real.log ((L : ℝ) ^ D / ε) = D * ℓ + e := by
    rw [Real.log_div (pow_pos hL0 D).ne' hε.ne', Real.log_pow, he, hℓ, one_div, Real.log_inv, sub_eq_add_neg]
  have hy : y₀ ≤ ℓ := by
    rw [hℓ]
    exact (Real.le_log_iff_exp_le hL0).2 hL1
  have hx : x₀ ≤ ℓ := by
    rw [hℓ]
    exact (Real.le_log_iff_exp_le hL0).2 hL2
  rw [hΛ]
  rw [← he] at hlog
  constructor
  · have h1 := mul_le_mul_of_nonneg_right hD1 hℓ0
    linarith only [h1, hx, he0]
  · have h1 : 4 * κ * D ^ 2 * ℓ ^ 2 ≤ L := by
      have h2 := hy₀ ℓ hy
      rwa [one_mul, hℓ, Real.exp_log hL0, ← hℓ] at h2
    have h3 : 4 * κ * e ^ 2 ≤ L := by
      rcases le_total e (4 * κ) with h | h
      · have h4 : e ^ 2 ≤ (4 * κ) ^ 2 := pow_le_pow_left₀ he0 h 2
        have h5 := mul_le_mul_of_nonneg_left h4 (by linarith only [hκ1] : 0 ≤ 4 * κ)
        linarith only [h5, hL4]
      · have h4 := mul_le_mul_of_nonneg_right h (sq_nonneg e)
        linarith only [h4, hlog]
    have h6 : (D * ℓ + e) ^ 2 ≤ 2 * (D ^ 2 * ℓ ^ 2 + e ^ 2) := by nlinarith only [sq_nonneg (D * ℓ - e)]
    have h7 := mul_le_mul_of_nonneg_right hκK (sq_nonneg (D * ℓ + e))
    have h8 := mul_le_mul_of_nonneg_left h6 (by linarith only [hκ1] : 0 ≤ κ)
    linarith only [h1, h3, h7, h8]

end StrongDesign.TorusWeak

end
