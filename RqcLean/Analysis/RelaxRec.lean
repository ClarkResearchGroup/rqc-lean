import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The relaxation recursion `x_{s+1} ≤ c (x_s − x_{s+1}) + β`

A quantity `x_s ≥ 0` (for instance a relative entropy `D(ρ_s‖E ρ_s)` after `s` sweeps) that obeys
`x_{s+1} ≤ c (x_s − x_{s+1}) + β` with a rate `c ≥ 0` and an additive error `β` decays geometrically with ratio
`c / (1 + c)` down to the floor `β` (Eisert notes (4.27), "relaxation time `1 + c`").

## Main results

* `relax_step`: one step, `x_{s+1} ≤ (c/(1+c)) x_s + (1 − c/(1+c)) β`;
* `relax_rec_le`: `x_N ≤ (c/(1+c))^N x_0 + (1 − (c/(1+c))^N) β`;
* `relax_rec_le_add`: for `β ≥ 0`, `x_N ≤ (c/(1+c))^N x_0 + β`;
* `relax_pow_le_exp`: `(c/(1+c))^N ≤ exp(−N/(1+c))`;
* `relax_rec_le_of_log`: for `X, τ > 0`, `x_0 ≥ 0` and `N ≥ (1 + c) log(X/τ)`, `x_N ≤ (τ/X) x_0 + β`;
* `relax_rec_le_target`: in addition `x_0 ≤ X` gives `x_N ≤ τ + β`.

The recursion hypothesis is only used for `s < N`.
-/

noncomputable section

namespace Rqc

/-- One step of the relaxation recursion: `b ≤ c (a − b) + β` with `c ≥ 0` gives
`b ≤ (c/(1+c)) a + (1 − c/(1+c)) β`. -/
theorem relax_step {a b c β : ℝ} (hc : 0 ≤ c) (h : b ≤ c * (a - b) + β) :
    b ≤ c / (1 + c) * a + (1 - c / (1 + c)) * β := by
  have h1 : 0 < 1 + c := by linarith
  have hρ : c / (1 + c) * (1 + c) = c := div_mul_cancel₀ c h1.ne'
  have key : (1 + c) * (c / (1 + c) * a + (1 - c / (1 + c)) * β) = c * a + β := by
    linear_combination (a - β) * hρ
  refine le_of_mul_le_mul_left ?_ h1
  rw [key]
  linarith

/-- The relaxation recursion for `s < N` gives `x_N ≤ ρ^N x_0 + (1 − ρ^N) β` with `ρ = c/(1+c)`. -/
theorem relax_rec_le {x : ℕ → ℝ} {c β : ℝ} (hc : 0 ≤ c) :
    ∀ N : ℕ, (∀ s < N, x (s + 1) ≤ c * (x s - x (s + 1)) + β) →
      x N ≤ (c / (1 + c)) ^ N * x 0 + (1 - (c / (1 + c)) ^ N) * β := by
  have hρ0 : 0 ≤ c / (1 + c) := div_nonneg hc (by linarith)
  intro N
  induction N with
  | zero => intro _; simp
  | succ N ih =>
    intro h
    have hN := ih fun s hs => h s (by omega)
    have hs := relax_step hc (h N (by omega))
    have hm := mul_le_mul_of_nonneg_left hN hρ0
    calc x (N + 1) ≤ c / (1 + c) * x N + (1 - c / (1 + c)) * β := hs
      _ ≤ c / (1 + c) * ((c / (1 + c)) ^ N * x 0 + (1 - (c / (1 + c)) ^ N) * β)
            + (1 - c / (1 + c)) * β := by linarith
      _ = (c / (1 + c)) ^ (N + 1) * x 0 + (1 - (c / (1 + c)) ^ (N + 1)) * β := by ring

/-- For `β ≥ 0`: `x_N ≤ (c/(1+c))^N x_0 + β`. -/
theorem relax_rec_le_add {x : ℕ → ℝ} {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) (N : ℕ)
    (h : ∀ s < N, x (s + 1) ≤ c * (x s - x (s + 1)) + β) :
    x N ≤ (c / (1 + c)) ^ N * x 0 + β := by
  have hρ0 : 0 ≤ c / (1 + c) := div_nonneg hc (by linarith)
  have hp := pow_nonneg hρ0 N
  have := relax_rec_le hc N h
  nlinarith

/-- `(c/(1+c))^N ≤ exp(−N/(1+c))` for `c ≥ 0`. -/
theorem relax_pow_le_exp {c : ℝ} (hc : 0 ≤ c) (N : ℕ) :
    (c / (1 + c)) ^ N ≤ Real.exp (-(N / (1 + c))) := by
  have h1 : 0 < 1 + c := by linarith
  have hρ0 : 0 ≤ c / (1 + c) := div_nonneg hc h1.le
  have hρ : c / (1 + c) = 1 - 1 / (1 + c) := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq h1.ne']
    ring
  have hle : c / (1 + c) ≤ Real.exp (-(1 / (1 + c))) := by
    rw [hρ]
    linarith [Real.add_one_le_exp (-(1 / (1 + c)))]
  calc (c / (1 + c)) ^ N ≤ (Real.exp (-(1 / (1 + c)))) ^ N := pow_le_pow_left₀ hρ0 hle N
    _ = Real.exp (-(N / (1 + c))) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

/-- With `N ≥ (1 + c) log(X/τ)` sweeps (`X, τ > 0`, `x_0 ≥ 0`): `x_N ≤ (τ/X) x_0 + β`. -/
theorem relax_rec_le_of_log {x : ℕ → ℝ} {c β X τ : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) (hX : 0 < X)
    (hτ : 0 < τ) (hx0 : 0 ≤ x 0) {N : ℕ} (hN : (1 + c) * Real.log (X / τ) ≤ N)
    (h : ∀ s < N, x (s + 1) ≤ c * (x s - x (s + 1)) + β) : x N ≤ τ / X * x 0 + β := by
  have h1 : 0 < 1 + c := by linarith
  have hpow : (c / (1 + c)) ^ N ≤ τ / X := by
    calc (c / (1 + c)) ^ N ≤ Real.exp (-(N / (1 + c))) := relax_pow_le_exp hc N
      _ ≤ Real.exp (-Real.log (X / τ)) := by
          apply Real.exp_le_exp.mpr
          have : Real.log (X / τ) ≤ N / (1 + c) := by
            rw [le_div_iff₀ h1]
            linarith
          linarith
      _ = τ / X := by rw [Real.exp_neg, Real.exp_log (div_pos hX hτ), inv_div]
  have h2 := relax_rec_le_add hc hβ N h
  have h3 := mul_le_mul_of_nonneg_right hpow hx0
  linarith

/-- With `0 ≤ x_0 ≤ X` and `N ≥ (1 + c) log(X/τ)`: `x_N ≤ τ + β`. -/
theorem relax_rec_le_target {x : ℕ → ℝ} {c β X τ : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) (hX : 0 < X)
    (hτ : 0 < τ) (hx0 : 0 ≤ x 0) (hxX : x 0 ≤ X) {N : ℕ} (hN : (1 + c) * Real.log (X / τ) ≤ N)
    (h : ∀ s < N, x (s + 1) ≤ c * (x s - x (s + 1)) + β) : x N ≤ τ + β := by
  have h1 := relax_rec_le_of_log hc hβ hX hτ hx0 hN h
  have h2 : τ / X * x 0 ≤ τ / X * X := mul_le_mul_of_nonneg_left hxX (div_nonneg hτ.le hX.le)
  rw [div_mul_cancel₀ τ hX.ne'] at h2
  linarith

end Rqc
