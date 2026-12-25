import Designs.Strong.Additive.SecondMoments.Trees.Local.Poisson

/-!
# From a Poisson number of gates to a fixed number

`semi q w univ Λ` averages the annealed voter chain over a Poisson number of gates with mean `Λ`. The number of gates
is within `s = √(2Λ/c)` of `Λ` up to probability `c/2`, and an active site `x` survives one gate with probability at
least `1 - (1 - p) W ≥ exp(-W)`, where `W ≤ 1` bounds the total weight of the edges at `x`.

## Main results (namespace `StrongDesign.Local`)

* `hasSum_pois_sq`: the variance of a Poisson variable is its mean.
* **`hit_fixed_of_poisson`**: if `x` is active from `y` at mean `Λ` with probability at least `c`, it is active after
  exactly `N` gates, `Λ + s ≤ N ≤ Λ + s + 1`, with probability at least `(c/2) exp(-(2s + 1) W)`.
-/

open Finset

noncomputable section

namespace StrongDesign.Local

variable {n q : ℕ} {w : Edge n → ℝ}

/-- The second factorial moment of a Poisson variable. -/
theorem hasSum_pois_mul_pred (Λ : ℝ) : HasSum (fun k : ℕ => pois Λ k * (k * (k - 1))) (Λ ^ 2) := by
  have h := (hasSum_pois_mul Λ).mul_left Λ
  have e : (fun k : ℕ => pois Λ (k + 1) * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1))) =
      fun k => Λ * (pois Λ k * k) := by
    funext k
    have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have h2 : (k : ℝ) + 1 ≠ 0 := by positivity
    unfold pois
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
    ring
  rw [← e] at h
  have h3 := (hasSum_nat_add_iff (f := fun k : ℕ => pois Λ k * (k * (k - 1))) 1).1 h
  rw [pow_two]
  simpa using h3

/-- The variance of a Poisson variable. -/
theorem hasSum_pois_sq (Λ : ℝ) : HasSum (fun k : ℕ => pois Λ k * ((k : ℝ) - Λ) ^ 2) Λ := by
  have h := ((hasSum_pois_mul_pred Λ).add ((hasSum_pois_mul Λ).mul_left (1 - 2 * Λ))).add
    ((hasSum_pois Λ).mul_left (Λ ^ 2))
  have e1 : Λ ^ 2 + (1 - 2 * Λ) * Λ + Λ ^ 2 * 1 = Λ := by ring
  rw [e1] at h
  refine h.congr_fun fun k => ?_
  ring

/-- Probability that `x` is active after `k` gates, from `V`. -/
def hitP (q : ℕ) (w : Edge n → ℝ) (k : ℕ) (V : Finset (Fin n)) (x : Fin n) : ℝ :=
  ∑ D, (annVoter q w ^ k) V D * ind x D

theorem hitP_nonneg (hw : ∀ e, 0 ≤ w e) (k : ℕ) (V : Finset (Fin n)) (x : Fin n) : 0 ≤ hitP q w k V x :=
  sum_nonneg fun D _ => mul_nonneg (annVoter_pow_nonneg hw k V D) (by unfold ind; split_ifs <;> norm_num)

theorem hitP_le_one (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (k : ℕ) (V : Finset (Fin n)) (x : Fin n) :
    hitP q w k V x ≤ 1 := by
  rw [← annVoter_pow_row_sum (q := q) hw1 k V]
  refine sum_le_sum fun D _ => mul_le_of_le_one_right (annVoter_pow_nonneg hw k V D) ?_
  unfold ind
  split_ifs <;> norm_num

/-- An active site survives one gate with probability at least `1 - (1 - p) W`. -/
theorem le_hitP_one (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (V : Finset (Fin n)) (x : Fin n) :
    (1 - (1 - coefP q) * siteRate w x) * ind x V ≤ hitP q w 1 V x := by
  have hp0 := Coins.coefP_nonneg q
  have hp1 := Coins.one_sub_coefP_nonneg q
  have hi : ∀ (D : Finset (Fin n)), 0 ≤ ind x D := fun D => by unfold ind; split_ifs <;> norm_num
  by_cases hx : x ∈ V
  swap
  · have h : ind x V = 0 := by simp [ind, hx]
    rw [h, mul_zero]
    exact hitP_nonneg hw 1 V x
  have h1 : ind x V = 1 := by simp [ind, hx]
  unfold hitP
  rw [pow_one, annVoter_apply_sum_step, h1, mul_one]
  have hsplit : 1 - (1 - coefP q) * siteRate w x =
      ∑ e, w e * (1 - (1 - coefP q) * if e.1.1 = x ∨ e.1.2 = x then 1 else 0) := by
    have h2 : siteRate w x = ∑ e, w e * if e.1.1 = x ∨ e.1.2 = x then 1 else 0 := by
      unfold siteRate
      exact sum_congr rfl fun e _ => by split_ifs <;> simp
    rw [h2, mul_sum]
    nth_rewrite 1 [← hw1]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by ring
  rw [hsplit]
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hw e)
  have hup : ind x (Coins.step V e true) = 1 := by
    have hsub : V ⊆ Coins.step V e true := by
      unfold Coins.step
      simp only [↓reduceIte]
      split_ifs
      · exact (subset_insert _ _).trans (subset_insert _ _)
      · exact subset_rfl
    simp [ind, hsub hx]
  rw [hup]
  by_cases he : e.1.1 = x ∨ e.1.2 = x
  · rw [ite_eq_left he]
    have := mul_nonneg hp1 (hi (Coins.step V e false))
    linarith only [this]
  · rw [ite_eq_right he]
    have hdn : ind x (Coins.step V e false) = 1 := by
      push Not at he
      have h2 : x ∈ Coins.step V e false := by
        unfold Coins.step
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · simp [hx, he.1.symm, he.2.symm]
        · exact hx
      simp [ind, h2]
    rw [hdn]
    linarith only

theorem hitP_add_ge (hq : 2 ≤ q) (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {W : ℝ} {x : Fin n}
    (hW : siteRate w x ≤ W) (hW1 : W ≤ 1) (k m : ℕ) (V : Finset (Fin n)) :
    Real.exp (-(m * W)) * hitP q w k V x ≤ hitP q w (k + m) V x := by
  have hp := coefP_ge q hq
  have hp1 := Coins.one_sub_coefP_nonneg q
  have hsr : 0 ≤ siteRate w x := by
    unfold siteRate
    exact sum_nonneg fun e _ => by split_ifs <;> [exact hw e; exact le_rfl]
  have hW0 : 0 ≤ W := hsr.trans hW
  have hone : Real.exp (-W) ≤ 1 - (1 - coefP q) * siteRate w x := by
    have h1 : (1 - coefP q) * siteRate w x ≤ 1 / 5 * W :=
      mul_le_mul (by linarith only [hp]) hW hsr (by norm_num)
    have h2 : Real.exp (-W) ≤ 1 / (1 + W) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith only [hW0]) (by linarith only [Real.add_one_le_exp W])
    have h3 : 1 / (1 + W) ≤ 1 - 1 / 5 * W := by
      rw [div_le_iff₀ (by linarith only [hW0])]
      nlinarith only [hW0, hW1]
    linarith only [h1, h2, h3]
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : Real.exp (-W) * hitP q w (k + m) V x ≤ hitP q w (k + m + 1) V x := by
      unfold hitP
      rw [annVoter_pow_add_apply_sum q w (k + m) 1 V, mul_sum]
      refine sum_le_sum fun D _ => ?_
      have h1 := le_hitP_one (q := q) hw hw1 D x
      have h2 : 0 ≤ ind x D := by unfold ind; split_ifs <;> norm_num
      have h3 := (mul_le_mul_of_nonneg_right hone h2).trans h1
      have h4 := mul_le_mul_of_nonneg_left h3 (annVoter_pow_nonneg (q := q) hw (k + m) V D)
      unfold hitP at h4
      linarith only [h4]
    have e : Real.exp (-(((m + 1 : ℕ) : ℝ) * W)) = Real.exp (-W) * Real.exp (-(m * W)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [e, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans hstep

/-- **A hitting bound at a Poisson number of gates gives one at a fixed number.** -/
theorem hit_fixed_of_poisson (hq : 2 ≤ q) (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {c Λ s W : ℝ}
    (hs : 0 < s) (hsΛ : 2 * Λ ≤ c * s ^ 2) {x : Fin n} (hW : siteRate w x ≤ W) (hW1 : W ≤ 1) (hΛ : 0 ≤ Λ)
    {V : Finset (Fin n)} (hhit : c ≤ semi q w univ Λ (ind x) V) {N : ℕ} (hN : Λ + s ≤ N) (hN1 : N ≤ Λ + s + 1) :
    c / 2 * Real.exp (-((2 * s + 1) * W)) ≤ ∑ D, (annVoter q w ^ N) V D * if x ∈ D then 1 else 0 := by
  change _ ≤ hitP q w N V x
  have hW0 : 0 ≤ W := by
    refine le_trans ?_ hW
    unfold siteRate
    exact sum_nonneg fun e _ => by split_ifs <;> [exact hw e; exact le_rfl]
  set K := (2 * s + 1) * W with hK
  have hP := hitP_nonneg (q := q) hw N V x
  have hterm : ∀ k : ℕ, pois Λ k * hitP q w k V x ≤
      pois Λ k * (Real.exp K * hitP q w N V x) + pois Λ k * ((k : ℝ) - Λ) ^ 2 * (1 / s ^ 2) := by
    intro k
    have hpk := pois_nonneg hΛ k
    have hle : hitP q w k V x ≤ Real.exp K * hitP q w N V x + ((k : ℝ) - Λ) ^ 2 * (1 / s ^ 2) := by
      by_cases hk : s ^ 2 ≤ ((k : ℝ) - Λ) ^ 2
      · have h1 : 1 ≤ ((k : ℝ) - Λ) ^ 2 * (1 / s ^ 2) := by
          rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
          exact hk
        have h2 := hitP_le_one (q := q) hw hw1 k V x
        have h3 : 0 ≤ Real.exp K * hitP q w N V x := mul_nonneg (Real.exp_pos _).le hP
        linarith only [h1, h2, h3]
      · have habs := abs_lt_of_sq_lt_sq (lt_of_not_ge hk) hs.le
        obtain ⟨h1, h2⟩ := abs_lt.1 habs
        have hkN : k ≤ N := by
          have : (k : ℝ) ≤ N := by linarith only [h2, hN]
          exact_mod_cast this
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkN
        have hm : (m : ℝ) ≤ 2 * s + 1 := by
          push_cast at hN1
          linarith only [hN1, h1]
        have h3 := hitP_add_ge hq hw hw1 hW hW1 k m V
        have h4 : Real.exp (-K) ≤ Real.exp (-(m * W)) :=
          Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hm hW0))
        have h5 := (mul_le_mul_of_nonneg_right h4 (hitP_nonneg (q := q) hw k V x)).trans h3
        have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos K).le
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h6
        have h7 : 0 ≤ ((k : ℝ) - Λ) ^ 2 * (1 / s ^ 2) := by positivity
        linarith only [h6, h7]
    have := mul_le_mul_of_nonneg_left hle hpk
    linarith only [this]
  have hsum := hasSum_le hterm (hasSum_semi_pois (q := q) hw1 Λ (ind x) V)
    (((hasSum_pois Λ).mul_right (Real.exp K * hitP q w N V x)).add ((hasSum_pois_sq Λ).mul_right (1 / s ^ 2)))
  have htail : Λ * (1 / s ^ 2) ≤ c / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith only [hsΛ]
  have hmain : c / 2 ≤ Real.exp K * hitP q w N V x := by linarith only [hhit, hsum, htail]
  have h8 := mul_le_mul_of_nonneg_left hmain (Real.exp_pos (-K)).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h8
  linarith only [h8]

end StrongDesign.Local

end
