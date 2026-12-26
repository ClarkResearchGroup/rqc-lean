import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Discrete Gronwall lemmas for scalar recursions

* `rec_growth`: `x_{s+1} ≤ A x_s + b` for `s < t`, `A ≥ 1`, `b ≥ 0` ⇒ `x_t ≤ A^t (x_0 + t b)`;
* `geoSum g t = ∑_{s<t} (1 − g)^s`, with `S_t ≤ t` (`geoSum_le`), `g S_t ≤ 1` (`mul_geoSum_le`) and monotonicity in `t`
  (`geoSum_mono`), for `0 ≤ g ≤ 1`;
* **`rec_budget`**: `u_{s+1} ≤ (1 − c + α) u_s + b` for `s < t`, with `0 ≤ g ≤ c ≤ 1`, `r S_t ≤ H` and `α H ≤ r/2`, gives
  `u_s ≤ 2 u_0 + 2 b H/r` for all `s ≤ t`. The hypothesis `r S_t ≤ H` covers both a bounded window (`r t ≤ H`) and all
  times when `g` is at least a constant times `r` (`r/g ≤ H`).
-/

noncomputable section

namespace Rqc

/-- `x_{s+1} ≤ A x_s + b` (`A ≥ 1`, `b ≥ 0`) for `s < t` gives `x_t ≤ A^t (x_0 + t b)`. -/
theorem rec_growth {x : ℕ → ℝ} {A b : ℝ} (hA : 1 ≤ A) (hb : 0 ≤ b) :
    ∀ t : ℕ, (∀ s < t, x (s + 1) ≤ A * x s + b) → x t ≤ A ^ t * (x 0 + t * b) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro h
    have ht := ih fun s hs => h s (by omega)
    have hst := h t (by omega)
    have hp : 1 ≤ A ^ (t + 1) := one_le_pow₀ hA
    have hA0 : 0 ≤ A := by linarith
    calc x (t + 1) ≤ A * x t + b := hst
      _ ≤ A * (A ^ t * (x 0 + t * b)) + A ^ (t + 1) * b := by
          gcongr
          nlinarith
      _ = A ^ (t + 1) * (x 0 + ((t + 1 : ℕ) : ℝ) * b) := by push_cast; ring

/-- the truncated geometric sum `S_t = ∑_{s<t} (1 − g)^s`, by recursion on `t` -/
def geoSum (g : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (1 - g) * geoSum g t + 1

theorem geoSum_zero (g : ℝ) : geoSum g 0 = 0 := rfl

theorem geoSum_succ (g : ℝ) (t : ℕ) : geoSum g (t + 1) = (1 - g) * geoSum g t + 1 := rfl

theorem geoSum_nonneg {g : ℝ} (hg1 : g ≤ 1) (t : ℕ) : 0 ≤ geoSum g t := by
  induction t with
  | zero => exact (geoSum_zero g).ge
  | succ t ih =>
    rw [geoSum_succ]
    have := mul_nonneg (sub_nonneg.2 hg1) ih
    linarith

/-- `S_t ≤ t` -/
theorem geoSum_le {g : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1) (t : ℕ) : geoSum g t ≤ t := by
  induction t with
  | zero => simp [geoSum_zero]
  | succ t ih =>
    rw [geoSum_succ]
    push_cast
    nlinarith [mul_nonneg hg (geoSum_nonneg hg1 t)]

/-- `g S_t ≤ 1` -/
theorem mul_geoSum_le {g : ℝ} (hg1 : g ≤ 1) (t : ℕ) : g * geoSum g t ≤ 1 := by
  induction t with
  | zero => rw [geoSum_zero, mul_zero]; exact zero_le_one
  | succ t ih =>
    rw [geoSum_succ]
    nlinarith [mul_nonneg (sub_nonneg.2 hg1) (sub_nonneg.2 ih)]

theorem geoSum_mono {g : ℝ} (hg1 : g ≤ 1) : Monotone (geoSum g) :=
  monotone_nat_of_le_succ fun t => by
    rw [geoSum_succ]
    nlinarith [mul_geoSum_le hg1 t]

/-- **Budget lemma.** If `u_{s+1} ≤ (1 − c + α) u_s + b` for `s < t`, where `0 ≤ g ≤ c ≤ 1`, `r S_t ≤ H` and `α H ≤ r/2`
(`S_t = geoSum g t`), then `u_s ≤ 2 u_0 + 2 b H/r` for all `s ≤ t`. -/
theorem rec_budget {u : ℕ → ℝ} {g c α b r H : ℝ} (hg : 0 ≤ g) (hgc : g ≤ c) (hc : c ≤ 1) (hα : 0 ≤ α)
    (hb : 0 ≤ b) (hr : 0 < r) (hu : ∀ s, 0 ≤ u s) {t : ℕ} (hH : r * geoSum g t ≤ H) (hαH : α * H ≤ r / 2)
    (h : ∀ s < t, u (s + 1) ≤ (1 - c + α) * u s + b) : ∀ s ≤ t, u s ≤ 2 * u 0 + 2 * b * H / r := by
  have hg1 : g ≤ 1 := hgc.trans hc
  have hu0 := hu 0
  have hH0 : 0 ≤ H := (mul_nonneg hr.le (geoSum_nonneg hg1 t)).trans hH
  have hbH : 0 ≤ b * H / r := div_nonneg (mul_nonneg hb hH0) hr.le
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * u 0 + 2 * (b * H / r) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = α * M + b := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; exact add_nonneg (mul_nonneg hα hM0) hb
  -- `E S_t ≤ M/2 + bH/r`
  have hES : E * geoSum g t ≤ M / 2 + b * H / r := by
    have h1 : geoSum g t ≤ H / r := by rw [le_div_iff₀ hr]; linarith
    have h2 : α * H / r ≤ 1 / 2 := by rw [div_le_iff₀ hr]; linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hM0
    calc E * geoSum g t ≤ E * (H / r) := mul_le_mul_of_nonneg_left h1 hE0
      _ = α * H / r * M + b * H / r := by rw [hE]; ring
      _ ≤ M / 2 + b * H / r := by linarith
  have hle : ∀ s ≤ t, u 0 + E * geoSum g s ≤ M := fun s hs => by
    have h1 := mul_le_mul_of_nonneg_left (geoSum_mono hg1 hs) hE0
    linarith
  have main : ∀ s ≤ t, u s ≤ u 0 + E * geoSum g s := by
    intro s
    induction s with
    | zero => intro _; exact le_of_eq (by rw [geoSum_zero, mul_zero, add_zero])
    | succ s ih =>
      intro hs
      have h1 := ih (by omega)
      have h2 : α * u s ≤ α * M := mul_le_mul_of_nonneg_left (h1.trans (hle s (by omega))) hα
      have h3 : (1 - c) * u s ≤ (1 - g) * u s := mul_le_mul_of_nonneg_right (by linarith) (hu s)
      have h4 : (1 - g) * u s ≤ (1 - g) * (u 0 + E * geoSum g s) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have h5 : 0 ≤ g * u 0 := mul_nonneg hg hu0
      calc u (s + 1) ≤ (1 - c + α) * u s + b := h s (by omega)
        _ = (1 - c) * u s + α * u s + b := by ring
        _ ≤ (1 - g) * (u 0 + E * geoSum g s) + α * M + b := by linarith
        _ = u 0 + E * ((1 - g) * geoSum g s + 1) - g * u 0 := by rw [hE]; ring
        _ ≤ u 0 + E * geoSum g (s + 1) := by rw [geoSum_succ]; linarith
  intro s hs
  calc u s ≤ M := (main s hs).trans (hle s hs)
    _ = 2 * u 0 + 2 * b * H / r := by rw [hM]; ring

end Rqc
