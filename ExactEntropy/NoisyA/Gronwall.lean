import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# NoisyA/Gronwall: the triangular discrete Gronwall lemma (`moment_theorem.tex`, Lemma 10)

Abstract forms over a finite index type `ι` with an `ℕ`-valued rank (a linear extension of the order `≺`
of the tex is encoded by `rk`; for the product hierarchy one may take `rk κ = (W+1)|κ| − ℓ(κ)`).

* `contr_le`: `x_{t+1} ≤ (1−a) x_t + c`, `x_0 ≤ c/a` ⇒ `x_t ≤ c/a`;
* **`tri_gronwall_unif`** (Lemma 10(b), abstract): componentwise
  `|x_{t+1}(κ)| ≤ (1−a)|x_t(κ)| + b ∑_{rk λ < rk κ} |x_t(λ)| + r`, `x_0 = 0` ⇒
  `|x_t(κ)| ≤ (r/a)(1 + bN/a)^{rk κ}` for all `t` (`N = card ι`);
* **`tri_gronwall_fin`** (Lemma 10(a), abstract): `|x_{t+1}(κ)| ≤ |x_t(κ)| + c ∑_λ |x_t(λ)| + r` ⇒
  `|x_t(κ)| ≤ t r (1 + cN)^t ≤ t r e^{cNt}`;
* **`lemma10b`**, **`lemma10a`**: the same for the linear recursion `X(t+1) = (I + L) X(t) + r(t)` of the tex, with
  `L` lower triangular for `rk`, diagonal `−dg κ ∈ [−1, −a]` and off-diagonal entries `≤ b` (resp. all entries `≤ c`).

In the application `a = 2γ` (`|κ| ≥ 2`, `γW ≤ 1`), `b = C_W(v+γ)`, so `b/a ≤ C_W(1 + 2/θ₀)/2` under `θ ≥ θ₀`, and
the bound is `C(W, θ₀) r̄/γ`, as in the tex.
-/

open Finset

noncomputable section

namespace NoisyA

/-- scalar contraction with constant forcing -/
theorem contr_le {x : ℕ → ℝ} {a c : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (h0 : x 0 ≤ c / a)
    (h : ∀ t, x (t + 1) ≤ (1 - a) * x t + c) : ∀ t, x t ≤ c / a := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    have h1 : (1 - a) * x t ≤ (1 - a) * (c / a) := mul_le_mul_of_nonneg_left ih (by linarith)
    have e : (1 - a) * (c / a) + c = c / a := by field_simp; ring
    linarith [h t]

/-- **Lemma 10(b), abstract form.** Uniform-in-time bound for a triangular system with contraction `a` on the
diagonal. -/
theorem tri_gronwall_unif {ι : Type*} [Fintype ι] (rk : ι → ℕ) (x : ℕ → ι → ℝ) {a b r : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hr : 0 ≤ r) (h0 : ∀ κ, x 0 κ = 0)
    (h : ∀ t κ, |x (t + 1) κ| ≤ (1 - a) * |x t κ| + b * ∑ l ∈ univ.filter (fun l => rk l < rk κ), |x t l| + r) :
    ∀ t κ, |x t κ| ≤ r / a * (1 + b * Fintype.card ι / a) ^ rk κ := by
  set N : ℝ := (Fintype.card ι : ℝ)
  set q : ℝ := b * N / a with hq
  have hq0 : 0 ≤ q := by positivity
  have hra : 0 ≤ r / a := by positivity
  -- `B k = (r/a)(1+q)^k` is monotone
  have hBmono : ∀ i j : ℕ, i ≤ j → r / a * (1 + q) ^ i ≤ r / a * (1 + q) ^ j := fun i j hij =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hij) hra
  suffices H : ∀ k, ∀ κ, rk κ = k → ∀ t, |x t κ| ≤ r / a * (1 + q) ^ k by
    intro t κ; exact H _ κ rfl t
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro κ hκ t
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · -- rank zero: no lower indices
      have hempty : univ.filter (fun l => rk l < rk κ) = ∅ := by
        ext l; simp [hκ]
      have hstep : ∀ t, |x (t + 1) κ| ≤ (1 - a) * |x t κ| + r := fun t => by
        have := h t κ; rw [hempty, sum_empty, mul_zero, add_zero] at this; exact this
      have := contr_le (x := fun t => |x t κ|) ha ha1 (by simp [h0 κ, hra]) hstep t
      simpa using this
    · -- lower indices are bounded by `B (k-1)`
      have hlow : ∀ t, ∀ l ∈ univ.filter (fun l => rk l < rk κ), |x t l| ≤ r / a * (1 + q) ^ (k - 1) := by
        intro t l hl
        rw [mem_filter] at hl
        exact (ih (rk l) (by omega) l rfl t).trans (hBmono _ _ (by omega))
      have hsum : ∀ t, ∑ l ∈ univ.filter (fun l => rk l < rk κ), |x t l| ≤ N * (r / a * (1 + q) ^ (k - 1)) := by
        intro t
        calc ∑ l ∈ univ.filter (fun l => rk l < rk κ), |x t l|
            ≤ ∑ l ∈ univ.filter (fun l => rk l < rk κ), r / a * (1 + q) ^ (k - 1) := sum_le_sum (hlow t)
          _ = (univ.filter (fun l => rk l < rk κ)).card * (r / a * (1 + q) ^ (k - 1)) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ N * (r / a * (1 + q) ^ (k - 1)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              simp only [N]; exact_mod_cast card_le_univ _
      set c := b * (N * (r / a * (1 + q) ^ (k - 1))) + r
      have hstep : ∀ t, |x (t + 1) κ| ≤ (1 - a) * |x t κ| + c := fun t => by
        have := h t κ
        have := mul_le_mul_of_nonneg_left (hsum t) hb
        linarith
      have hca : c / a ≤ r / a * (1 + q) ^ k := by
        have hk' : k = (k - 1) + 1 := by omega
        rw [hk', pow_succ]
        have hB1 : r / a ≤ r / a * (1 + q) ^ (k - 1) := by
          simpa using hBmono 0 (k - 1) (Nat.zero_le _)
        have e : c / a = q * (r / a * (1 + q) ^ (k - 1)) + r / a := by
          simp only [c, hq]; field_simp
        rw [e]
        nlinarith
      have hc0 : 0 ≤ c / a := by positivity
      have := contr_le (x := fun t => |x t κ|) ha ha1 (by simpa [h0 κ] using hc0) hstep t
      exact this.trans hca

/-- **Lemma 10(a), abstract form.** -/
theorem tri_gronwall_fin {ι : Type*} [Fintype ι] (x : ℕ → ι → ℝ) {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (h0 : ∀ κ, x 0 κ = 0) (h : ∀ t κ, |x (t + 1) κ| ≤ |x t κ| + c * ∑ l, |x t l| + r) :
    ∀ t κ, |x t κ| ≤ t * r * (1 + c * Fintype.card ι) ^ t := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  intro t
  induction t with
  | zero => intro κ; simp [h0 κ]
  | succ t ih =>
    intro κ
    have hs : ∑ l, |x t l| ≤ N * (t * r * (1 + c * N) ^ t) := by
      calc ∑ l, |x t l| ≤ ∑ _l : ι, t * r * (1 + c * N) ^ t := sum_le_sum fun l _ => ih l
        _ = N * (t * r * (1 + c * N) ^ t) := by rw [sum_const, card_univ, nsmul_eq_mul]
    have h1 : (1 : ℝ) ≤ (1 + c * N) ^ (t + 1) := one_le_pow₀ (by nlinarith)
    have hy : 0 ≤ (t : ℝ) * r * (1 + c * N) ^ t := by positivity
    calc |x (t + 1) κ| ≤ |x t κ| + c * ∑ l, |x t l| + r := h t κ
      _ ≤ t * r * (1 + c * N) ^ t + c * (N * (t * r * (1 + c * N) ^ t)) + r := by
          have := mul_le_mul_of_nonneg_left hs hc
          linarith [ih κ]
      _ = (1 + c * N) * (t * r * (1 + c * N) ^ t) + r := by ring
      _ ≤ ((t + 1 : ℕ) : ℝ) * r * (1 + c * N) ^ (t + 1) := by
          push_cast
          rw [pow_succ]
          have h1' : 1 ≤ (1 + c * N) ^ t * (1 + c * N) := by rw [← pow_succ]; exact h1
          nlinarith [mul_le_mul_of_nonneg_left h1' hr]

/-- `t r (1 + cN)^t ≤ t r e^{cNt}` -/
theorem fin_bound_le_exp {t : ℕ} {c r N : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (hN : 0 ≤ N) :
    t * r * (1 + c * N) ^ t ≤ t * r * Real.exp (c * N * t) := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc (1 + c * N) ^ t ≤ Real.exp (c * N) ^ t :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (c * N)]) t
    _ = Real.exp (c * N * t) := by rw [← Real.exp_nat_mul]; ring_nf

/-! ## The linear recursion `X(t+1) = (I + L) X(t) + r(t)` -/

/-- **Lemma 10(b)** for a lower-triangular `L` (w.r.t. `rk`) with diagonal `−dg κ`, `a ≤ dg κ ≤ 1`, and
off-diagonal entries bounded by `b`. -/
theorem lemma10b {ι : Type*} [Fintype ι] [DecidableEq ι] (rk : ι → ℕ) (L : ι → ι → ℝ) (dg : ι → ℝ)
    (X r : ℕ → ι → ℝ) {a b rbar : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hr0 : 0 ≤ rbar)
    (hX : ∀ t κ, X (t + 1) κ = X t κ + ∑ l, L κ l * X t l + r t κ)
    (hdiag : ∀ κ, L κ κ = -dg κ) (hdg : ∀ κ, a ≤ dg κ ∧ dg κ ≤ 1)
    (htri : ∀ κ l, l ≠ κ → L κ l ≠ 0 → rk l < rk κ) (hoff : ∀ κ l, l ≠ κ → |L κ l| ≤ b)
    (hr : ∀ t κ, |r t κ| ≤ rbar) (h0 : ∀ κ, X 0 κ = 0) :
    ∀ t κ, |X t κ| ≤ rbar / a * (1 + b * Fintype.card ι / a) ^ rk κ := by
  refine tri_gronwall_unif rk X ha ha1 hb hr0 h0 fun t κ => ?_
  have hsplit : ∑ l, L κ l * X t l = L κ κ * X t κ + ∑ l ∈ univ.erase κ, L κ l * X t l :=
    (add_sum_erase _ _ (mem_univ κ)).symm
  have hoffsum : |∑ l ∈ univ.erase κ, L κ l * X t l|
      ≤ b * ∑ l ∈ univ.filter (fun l => rk l < rk κ), |X t l| := by
    calc |∑ l ∈ univ.erase κ, L κ l * X t l| ≤ ∑ l ∈ univ.erase κ, |L κ l * X t l| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ univ.erase κ, (if rk l < rk κ then b * |X t l| else 0) := by
          refine sum_le_sum fun l hl => ?_
          have hlk : l ≠ κ := ne_of_mem_erase hl
          rw [abs_mul]
          by_cases hL : L κ l = 0
          · rw [hL, abs_zero, zero_mul]; split_ifs <;> positivity
          · simp only [htri κ l hlk hL, ↓reduceIte]
            exact mul_le_mul_of_nonneg_right (hoff κ l hlk) (abs_nonneg _)
      _ = ∑ l ∈ (univ.erase κ).filter (fun l => rk l < rk κ), b * |X t l| := (sum_filter _ _).symm
      _ ≤ ∑ l ∈ univ.filter (fun l => rk l < rk κ), b * |X t l| := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro l hl; simp only [mem_filter, mem_erase, mem_univ, true_and] at hl ⊢; exact hl.2
      _ = b * ∑ l ∈ univ.filter (fun l => rk l < rk κ), |X t l| := (mul_sum _ _ _).symm
  have hd := hdg κ
  have e : X (t + 1) κ = (1 - dg κ) * X t κ + ∑ l ∈ univ.erase κ, L κ l * X t l + r t κ := by
    rw [hX, hsplit, hdiag]; ring
  rw [e]
  calc |(1 - dg κ) * X t κ + ∑ l ∈ univ.erase κ, L κ l * X t l + r t κ|
      ≤ |(1 - dg κ) * X t κ| + |∑ l ∈ univ.erase κ, L κ l * X t l| + |r t κ| := abs_add_three _ _ _
    _ ≤ (1 - a) * |X t κ| + b * ∑ l ∈ univ.filter (fun l => rk l < rk κ), |X t l| + rbar := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - dg κ)]
        have := mul_le_mul_of_nonneg_right (by linarith : 1 - dg κ ≤ 1 - a) (abs_nonneg (X t κ))
        linarith [hr t κ]

/-- **Lemma 10(a)** for the linear recursion with all entries of `L` bounded by `c`. -/
theorem lemma10a {ι : Type*} [Fintype ι] (L : ι → ι → ℝ) (X r : ℕ → ι → ℝ) {c rbar : ℝ} (hc : 0 ≤ c)
    (hr0 : 0 ≤ rbar) (hX : ∀ t κ, X (t + 1) κ = X t κ + ∑ l, L κ l * X t l + r t κ)
    (hL : ∀ κ l, |L κ l| ≤ c) (hr : ∀ t κ, |r t κ| ≤ rbar) (h0 : ∀ κ, X 0 κ = 0) :
    ∀ t κ, |X t κ| ≤ t * rbar * Real.exp (c * Fintype.card ι * t) := by
  intro t κ
  refine (tri_gronwall_fin X hc hr0 h0 (fun t κ => ?_) t κ).trans
    (fin_bound_le_exp hc hr0 (Nat.cast_nonneg _))
  rw [hX]
  have hs : |∑ l, L κ l * X t l| ≤ c * ∑ l, |X t l| := by
    calc |∑ l, L κ l * X t l| ≤ ∑ l, |L κ l * X t l| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ l, c * |X t l| := sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hL κ l) (abs_nonneg _)
      _ = c * ∑ l, |X t l| := (mul_sum _ _ _).symm
  calc |X t κ + ∑ l, L κ l * X t l + r t κ| ≤ |X t κ| + |∑ l, L κ l * X t l| + |r t κ| := abs_add_three _ _ _
    _ ≤ |X t κ| + c * ∑ l, |X t l| + rbar := by linarith [hr t κ]

end NoisyA

#print axioms NoisyA.lemma10a
#print axioms NoisyA.lemma10b
