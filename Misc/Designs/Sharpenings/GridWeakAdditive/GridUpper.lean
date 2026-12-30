import Misc.Designs.Sharpenings.GridWeakAdditive.Fold
import Misc.Designs.Sharpenings.GridWeakAdditive.Reverse
import Misc.Designs.Sharpenings.GridWeakAdditive.Statement

/-!
# Brickwork on the open grid, weak additive error: the upper bound

`gridWeakAdditive`: depth `log n / (4 log ((q² + 1)/(2 q)))`, up to lower-order terms, is enough.

The circuit has `M = w₁ + w₂ + 1 + ⌈P/2⌉` periods. In the round trip a set passes `1 + ⌈P/2⌉` periods before the turn
and all `M` periods after it. By `wt_grid_le` it has at least `4 D P` conflicts in the bulk of the grid, so `P` is
chosen as for relative error `ε²`.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive

open BlockEquilibration
open GridWeak (box cuts wt rad slab gridGeom wt_grid_le sum_sites_le)
open StrongDesign (brickLayer brickwork IsBrickOrder)
open ApproxDesign (IsWeakDesign circuitLaw)

private theorem log_le_nat {a : ℝ} (ha : 0 < a) (k : ℕ) (h : a ≤ 2.7 ^ k) : Real.log a ≤ k := by
  rw [Real.log_le_iff_le_exp ha, ← mul_one (k : ℝ), Real.exp_nat_mul]
  exact h.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) k)

private theorem exp_neg_le {a b x : ℝ} (hx : 0 < x) (h : a ≤ Real.log x - b) : Real.exp a * Real.exp b ≤ x := by
  rw [← Real.exp_add, ← Real.exp_log hx, Real.exp_le_exp]
  linarith

/-- The exponent of `eta q` for `P` periods and a box that `c` of the `D` directions cut. -/
private def expo (D c P : ℕ) : ℕ := if c = D then D * P else 4 * (D - c) * P

private theorem expo_add (D c P Q : ℕ) : expo D c P + expo D c Q = expo D c (P + Q) := by
  unfold expo
  split_ifs <;> ring

private theorem expo_mono (D c : ℕ) {P Q : ℕ} (h : P ≤ Q) : expo D c P ≤ expo D c Q := by
  unfold expo
  split_ifs <;> exact Nat.mul_le_mul_left _ h

/-- The depth `T = N M` is at most the depth of the theorem. -/
private theorem depth_arith {D ℓ e X y R w₁ w₂ P p T : ℝ} (hD : 2 ≤ D) (he : 0 ≤ e) (hX0 : 0 ≤ X)
    (hy : 0 ≤ y) (hX : X ≤ 8 + D + 2 * y) (hR : 1 / 5 ≤ R) (hT : T = 2 * D * (w₁ + w₂ + (p + 1)))
    (hw₁ : w₁ ≤ 9 * (2 + D * X) + 1) (hw₂ : w₂ ≤ 18 * (2 + D * X) + 1)
    (hP : P ≤ ℓ / (4 * R) + (2 * e + 5 + D * X) / (2 * R) + 1) (hp : 2 * p ≤ P + 1) :
    T ≤ D * ℓ / (4 * R) + D * (5 * e + 57 * (D * X) + 129) ∧
      T ≤ D * ℓ / (4 * R) + 10 * D * e + 500 * D ^ 3 * (1 + y) := by
  have hR0 : 0 < R := by linarith
  have hD0 : 0 < D := by linarith
  have hDX : 0 ≤ D * X := mul_nonneg hD0.le hX0
  have hinv : 1 / R ≤ 5 := by rw [div_le_iff₀ hR0]; linarith
  have h1 : T ≤ D * ℓ / (4 * R) + D * (5 * e + 57 * (D * X) + 129) := by
    have h2 : (2 * e + 5 + D * X) * (1 / R) ≤ (2 * e + 5 + D * X) * 5 :=
      mul_le_mul_of_nonneg_left hinv (by linarith)
    have h3 : w₁ + w₂ + (p + 1) ≤ ℓ / (8 * R) + (2 * e + 5 + D * X) * 5 / 4 + 58 + 27 * (D * X) + 1 / 4 := by
      have e1 : (2 * e + 5 + D * X) / (2 * R) = (2 * e + 5 + D * X) * (1 / R) / 2 := by field_simp
      have e2 : ℓ / (8 * R) = ℓ / (4 * R) / 2 := by
        field_simp
        ring
      linarith only [hw₁, hw₂, hP, hp, h2, e1, e2]
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 2 * D)
    have e3 : D * ℓ / (4 * R) = 2 * D * (ℓ / (8 * R)) := by
      field_simp
      ring
    rw [hT, e3]
    have h5 : 0 ≤ D * (D * X) := mul_nonneg hD0.le hDX
    linarith only [h4, h5, hD0]
  refine ⟨h1, ?_⟩
  have h2 : D * (57 * (D * X)) ≤ 57 * D ^ 2 * (8 + D + 2 * y) := by
    have := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ 57 * D ^ 2)
    linarith only [this]
  have h3 : 2 * D ^ 2 ≤ D ^ 3 := by nlinarith only [mul_nonneg (sq_nonneg D) (sub_nonneg.2 hD)]
  have h4 : 4 * D ≤ D ^ 3 := by nlinarith only [h3, mul_nonneg hD0.le (sub_nonneg.2 hD)]
  have h5 := mul_le_mul_of_nonneg_right h3 hy
  have h6 := mul_nonneg hD0.le he
  have h7 : 0 ≤ D ^ 3 * y := by positivity
  have h8 : 0 ≤ D ^ 3 := by positivity
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8]

/-- The boxes of the round trip have radius at most `B/2`. -/
private theorem radius_arith {D Λ ℓ e X R m T : ℝ} (hD : 2 ≤ D) (hΛ : Λ = 1 + (D * ℓ + e)) (he : 0 ≤ e)
    (hℓ : 6 ≤ ℓ) (hXℓ : X ≤ ℓ) (hR : 1 / 5 ≤ R) (hm : m ≤ 3 + (D * ℓ + 2 * e) + 1) (hT0 : 0 ≤ T)
    (hT : T ≤ D * ℓ / (4 * R) + D * (5 * e + 57 * (D * X) + 129)) :
    2 * (1 + m * (2 * (2 * T) + 2) + 2 * T) + 3 ≤ 2000 * D * Λ ^ 2 := by
  have hR0 : 0 < R := by linarith
  have hD0 : 0 < D := by linarith
  have hDℓ : 12 ≤ D * ℓ := by nlinarith only [hD, hℓ]
  have hΛ13 : 13 ≤ Λ := by linarith only [hΛ, he, hDℓ]
  have hinv : 1 / R ≤ 5 := by rw [div_le_iff₀ hR0]; linarith
  have h1 : D * ℓ / (4 * R) ≤ 5 / 4 * (D * ℓ) := by
    have := mul_le_mul_of_nonneg_left hinv (by linarith : 0 ≤ D * ℓ)
    have e1 : D * ℓ / (4 * R) = D * ℓ * (1 / R) / 4 := by field_simp
    linarith only [this, e1]
  have h2 : T ≤ 70 * (D * Λ) := by
    have h3 : D * (5 * e + 57 * (D * X) + 129) ≤ D * (68 * Λ) := by
      refine mul_le_mul_of_nonneg_left ?_ hD0.le
      have := mul_le_mul_of_nonneg_left hXℓ hD0.le
      linarith only [this, hΛ, hΛ13, he, hDℓ]
    have h4 : D * ℓ ≤ D * Λ := by
      refine mul_le_mul_of_nonneg_left ?_ hD0.le
      have := mul_le_mul_of_nonneg_right hD (by linarith only [hℓ] : 0 ≤ ℓ)
      linarith only [this, hΛ, he, hℓ]
    have h5 : 0 ≤ D * Λ := mul_nonneg hD0.le (by linarith only [hΛ13])
    linarith only [hT, h1, h3, h4, h5]
  have h4 : m ≤ 2 * Λ + 2 := by linarith only [hm, hΛ, hDℓ]
  have h5 : 26 ≤ D * Λ := by nlinarith only [hD, hΛ13]
  have h6 : m * (4 * T + 2) ≤ (2 * Λ + 2) * (4 * (70 * (D * Λ)) + 2) :=
    mul_le_mul h4 (by linarith only [h2]) (by linarith only [hT0]) (by linarith only [hΛ13])
  have h7 : 13 * (D * Λ) ≤ D * Λ * Λ := by nlinarith only [h5, hΛ13]
  have h8 : 2 * Λ ≤ D * Λ := mul_le_mul_of_nonneg_right hD (by linarith only [hΛ13])
  nlinarith only [h2, h5, h6, h7, h8]

/-- The parameters exist. -/
private theorem exists_params {q ε : ℝ} {D L : ℕ} (hq : 2 ≤ q) (hD : 2 ≤ D) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hL : 2000 * D * (1 + Real.log ((L : ℝ) ^ D / ε)) ^ 2 ≤ L) :
    ∃ (w₁ w₂ P p m : ℕ) (B : ℝ), P ≤ 2 * p ∧
      2 * (rad m (2 * (2 * D * (w₁ + w₂ + (p + 1)))) : ℝ) + 3 ≤ B ∧ B ≤ L ∧
      (1 - pPrime q) ^ w₁ * B ^ D ≤ 1 / 3 ∧ 3 * B ^ D * (1 - pPrime q / 2) ^ w₂ ≤ 1 ∧
      (L : ℝ) * eta q ^ (4 * P) ≤ ε ^ 2 / (72 * B ^ D) ∧ eta q ^ (D * P) ≤ ε ^ 2 / (72 * B ^ D) ∧
      (L : ℝ) ^ D * (1 / 3) ^ m ≤ ε ^ 2 / 8 ∧
      ((2 * D * (w₁ + w₂ + (p + 1)) : ℕ) : ℝ) ≤
        Real.log ((L : ℝ) ^ D) / (4 * Real.log ((q ^ 2 + 1) / (2 * q))) + 10 * D * Real.log (1 / ε) +
        500 * D ^ 3 * (1 + Real.log (1 + Real.log ((L : ℝ) ^ D / ε))) := by
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hr0 := eta_pos' hq
  -- `L` is positive, as the logarithm is not `-1`
  have hL0 : (0 : ℝ) < L := by
    rcases (Nat.cast_nonneg L : (0 : ℝ) ≤ L).eq_or_lt with h | h
    · rw [← h, zero_pow (by omega), zero_div, Real.log_zero] at hL
      nlinarith only [hL, hD2]
    · exact h
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (Nat.cast_pos.1 hL0 : 0 < L)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log L := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = Real.log (1 / ε) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = Real.log ((q ^ 2 + 1) / (2 * q)) := ⟨_, rfl⟩
  have he' : Real.log ε = -e := by rw [he, one_div, Real.log_inv, neg_neg]
  have he0 : 0 ≤ e := he ▸ Real.log_nonneg ((one_le_div hε).2 hε1)
  have hℓ0 : 0 ≤ ℓ := hℓ ▸ Real.log_nonneg hL1
  have hlogn : Real.log ((L : ℝ) ^ D / ε) = D * ℓ + e := by
    rw [Real.log_div (by positivity) hε.ne', Real.log_pow, he', hℓ, sub_neg_eq_add]
  have hRr : Real.log (eta q) = -R := by rw [hR, ← Real.log_inv, inv_div, eta]
  have hR5 : 1 / 5 ≤ R := by
    have := Real.log_le_sub_one_of_pos hr0
    linarith [eta_le_four_fifths hq]
  have hR0 : 0 < R := by linarith
  rw [hlogn] at hL ⊢
  rw [Real.log_pow, ← hℓ, ← he, ← hR]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 1 + (D * ℓ + e) := ⟨_, rfl⟩
  rw [← hΛ] at hL ⊢
  have hΛ1 : 1 ≤ Λ := by linarith [mul_nonneg hD0.le hℓ0]
  have hy := Real.log_nonneg hΛ1
  have hB0 : 0 < 2000 * D * Λ ^ 2 := by positivity
  obtain ⟨X, hX⟩ : ∃ X, X = Real.log (2000 * D * Λ ^ 2) := ⟨_, rfl⟩
  have hXℓ : X ≤ ℓ := by rw [hX, hℓ]; exact Real.log_le_log hB0 hL
  have hX6 : 6 ≤ X := by
    rw [hX, Real.le_log_iff_exp_le hB0]
    have h1 : Real.exp 6 ≤ 3 ^ 6 := by
      rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 6
    nlinarith only [h1, hD2, hΛ1]
  have hXle : X ≤ 8 + D + 2 * Real.log Λ := by
    have h1 : Real.log 2000 ≤ 8 := by exact_mod_cast log_le_nat (a := 2000) (by norm_num) 8 (by norm_num)
    have h2 := Real.log_le_sub_one_of_pos hD0
    rw [hX, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hD0.ne', Real.log_pow]
    push_cast
    linarith only [h1, h2]
  have hBD : (2000 * D * Λ ^ 2) ^ D = Real.exp (D * X) := by rw [hX, Real.exp_nat_mul, Real.exp_log hB0]
  have hDX : 0 ≤ D * X := mul_nonneg hD0.le (by linarith only [hX6])
  have hrpow : ∀ k : ℕ, eta q ^ k = Real.exp (-(k * R)) := fun k => by
    rw [← mul_neg, ← hRr, Real.exp_nat_mul, Real.exp_log hr0]
  -- the rate of the partition process
  have hγ : 1 / 9 ≤ pPrime q := by
    have h1 : 1 / 3 ≤ (q - 1) / (q + 1) := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    unfold pPrime
    nlinarith only [h1]
  have hγ1 := pPrime_le_one (by linarith : 1 < q)
  have hdecay : ∀ (a : ℝ) (w : ℕ), 0 ≤ 1 - a → (1 - a) ^ w ≤ Real.exp (-(w * a)) := fun a w ha => by
    rw [← mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ ha (by linarith [Real.add_one_le_exp (-a)]) w
  have hδ : -(2 * e) - 5 - D * X ≤ Real.log (ε ^ 2 / (72 * Real.exp (D * X))) := by
    have h1 : Real.log 72 ≤ 5 := by exact_mod_cast log_le_nat (a := 72) (by norm_num) 5 (by norm_num)
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_pow, he']
    push_cast
    linarith only [h1]
  have hceil : ∀ {a : ℝ}, 0 ≤ a → (⌈a⌉₊ : ℝ) ≤ a + 1 := fun ha => (Nat.ceil_lt_add_one ha).le
  obtain ⟨w₁, h₁, h₁u⟩ : ∃ w : ℕ, 9 * (2 + D * X) ≤ w ∧ (w : ℝ) ≤ 9 * (2 + D * X) + 1 :=
    ⟨_, Nat.le_ceil _, hceil (by positivity)⟩
  obtain ⟨w₂, h₂, h₂u⟩ : ∃ w : ℕ, 18 * (2 + D * X) ≤ w ∧ (w : ℝ) ≤ 18 * (2 + D * X) + 1 :=
    ⟨_, Nat.le_ceil _, hceil (by positivity)⟩
  obtain ⟨P, h₃, h₃u⟩ : ∃ P : ℕ, ℓ / (4 * R) + (2 * e + 5 + D * X) / (2 * R) ≤ P ∧
      (P : ℝ) ≤ ℓ / (4 * R) + (2 * e + 5 + D * X) / (2 * R) + 1 :=
    ⟨_, Nat.le_ceil _, hceil (by positivity)⟩
  obtain ⟨m, h₄, h₄u⟩ : ∃ m : ℕ, 3 + (D * ℓ + 2 * e) ≤ m ∧ (m : ℝ) ≤ 3 + (D * ℓ + 2 * e) + 1 :=
    ⟨_, Nat.le_ceil _, hceil (by positivity)⟩
  obtain ⟨p, hp1, hp2⟩ : ∃ p, P ≤ 2 * p ∧ 2 * p ≤ P + 1 := ⟨(P + 1) / 2, by omega, by omega⟩
  have hp2' : 2 * (p : ℝ) ≤ P + 1 := by exact_mod_cast hp2
  have h₃' : ℓ + 2 * (2 * e + 5 + D * X) ≤ 4 * P * R := by
    have := mul_le_mul_of_nonneg_right h₃ (by linarith : 0 ≤ 4 * R)
    have e2 : (ℓ / (4 * R) + (2 * e + 5 + D * X) / (2 * R)) * (4 * R) = ℓ + 2 * (2 * e + 5 + D * X) := by
      field_simp
      ring
    linarith only [this, e2]
  have h13 : -2 ≤ Real.log (1 / 3) := by
    rw [Real.le_log_iff_exp_le (by norm_num), Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (2 : ℝ)])
  obtain ⟨T, hT⟩ : ∃ T, T = 2 * D * (w₁ + w₂ + (p + 1)) := ⟨_, rfl⟩
  have hTr : (T : ℝ) = 2 * D * (w₁ + w₂ + (p + 1)) := by
    rw [hT]
    push_cast
    ring
  obtain ⟨hTA, hTB⟩ := depth_arith (T := (T : ℝ)) hD2 he0 (by linarith only [hX6]) hy hXle hR5 hTr h₁u h₂u
    h₃u hp2'
  have hrad := radius_arith (m := (m : ℝ)) hD2 hΛ he0 (hX6.trans hXℓ) hXℓ hR5 h₄u
    (Nat.cast_nonneg _) hTA
  subst hT
  refine ⟨w₁, w₂, P, p, m, 2000 * D * Λ ^ 2, hp1, ?_, hL, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold rad
    push_cast at hrad ⊢
    exact hrad
  · rw [hBD]
    refine (mul_le_mul_of_nonneg_right (hdecay _ w₁ (by linarith)) (Real.exp_pos _).le).trans
      (exp_neg_le (by norm_num) ?_)
    have := mul_le_mul_of_nonneg_left hγ (Nat.cast_nonneg w₁ : (0 : ℝ) ≤ w₁)
    linarith only [this, h₁, h13]
  · rw [hBD]
    have h1 : (1 - pPrime q / 2) ^ w₂ * Real.exp (D * X) ≤ 1 / 3 := by
      refine (mul_le_mul_of_nonneg_right (hdecay _ w₂ (by linarith)) (Real.exp_pos _).le).trans
        (exp_neg_le (by norm_num) ?_)
      have := mul_le_mul_of_nonneg_left hγ (Nat.cast_nonneg w₂ : (0 : ℝ) ≤ w₂)
      linarith only [this, h₂, h13]
    linarith only [h1]
  · rw [hBD, hrpow, mul_comm]
    conv_lhs => rw [← Real.exp_log hL0, ← hℓ]
    refine exp_neg_le (by positivity) ?_
    push_cast
    linarith only [hδ, h₃', he0, hDX]
  · rw [hBD, hrpow, ← mul_one (Real.exp _), ← Real.exp_zero]
    refine exp_neg_le (by positivity) ?_
    push_cast
    have := mul_le_mul_of_nonneg_right hD2 (by positivity : 0 ≤ (P : ℝ) * R)
    linarith only [hδ, h₃', hℓ0, this]
  · have h1 : (1 / 3 : ℝ) ^ m ≤ Real.exp (-m) := by
      rw [← mul_neg_one, Real.exp_nat_mul]
      refine pow_le_pow_left₀ (by norm_num) ?_ m
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
    have h2 : (L : ℝ) ^ D = Real.exp (D * ℓ) := by rw [hℓ, Real.exp_nat_mul, Real.exp_log hL0]
    have h8 : Real.log 8 ≤ 3 := by exact_mod_cast log_le_nat (a := 8) (by norm_num) 3 (by norm_num)
    rw [h2, mul_comm]
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (exp_neg_le (by positivity) ?_)
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow, he']
    push_cast
    linarith only [h₄, h8]
  · exact hTB

/-- **The weight of a small set over `P + 1` periods**, forwards from the period `a`, and backwards from the start. -/
private theorem wt_slab_le {q : ℝ} {q' D L ρ P a r : ℕ} {σ : ℕ → Fin D × Fin 2} (hqq : (q' : ℝ) = q) (hq : 1 < q)
    (hD : 2 ≤ D) (hσ : TorusWeak.Paired D σ) (z : Fin (L ^ D)) (hr : ρ + 2 * D * (P + 1) = r)
    (hL : 2 * r + 2 ≤ L) {A : Finset (Fin (L ^ D))} (hA : A ⊆ box z ρ) :
    wt q (slab L D σ (2 * D * a) (2 * D * (P + 1))) A ≤ eta q ^ expo D (cuts z r).card P ∧
      wt q (slab L D σ 0 (2 * D * (P + 1))).reverse A ≤ eta q ^ expo D (cuts z r).card P := by
  subst hr
  refine ⟨wt_grid_le hq hD hσ.brick hσ.pair z hL hA, ?_⟩
  have hrev := paired_revOrder hσ
  have h := wt_grid_le (P := P) (a := 0) hq hD hrev.brick hrev.pair z hL hA
  rw [Nat.mul_zero] at h
  subst hqq
  unfold wt at h ⊢
  rw [schedAct_slab_reverse hσ]
  exact h

/-- Brickwork on the open grid of dimension `D ≥ 2` is a weak 2-design with additive error at this depth. -/
theorem gridWeakAdditive : StrongKDesign.GridWeakAdditive := by
  intro q D L T σ ε hq hD hε hε1 hσ hpair hL hT
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) < q := by linarith
  have hP : TorusWeak.Paired D σ := ⟨hσ, hpair⟩
  obtain ⟨w₁, w₂, P, p, m, B, hPp, hB, hBL, hw₁, hw₂, hP1, hP2, hm, hTT⟩ := exists_params hq2 hD hε hε1 hL
  obtain ⟨M, hM⟩ : ∃ M, M = w₁ + w₂ + (p + 1) := ⟨_, rfl⟩
  rw [← hM] at hB hTT
  have hTT' : 2 * D * M ≤ T := by exact_mod_cast hTT.trans hT
  have hB3 : 3 ≤ B := le_trans (by linarith [(Nat.cast_nonneg (rad m (2 * (2 * D * M))) : (0 : ℝ) ≤ _)]) hB
  have hrL : 2 * rad m (2 * (2 * D * M)) + 3 ≤ L := by exact_mod_cast hB.trans hBL
  have hn2 : 2 ≤ L ^ D := GridD.two_le_pow (by omega) (by omega)
  have hBD : 1 ≤ B ^ D := one_le_pow₀ (by linarith)
  have hr0 := eta_pos' hq2
  set r := rad m (2 * (2 * D * M)) with hr
  have hMr : 2 * D * M ≤ r := by
    rw [hr]
    unfold rad
    omega
  have hpM : 2 * D * (p + 1) ≤ r := le_trans (Nat.mul_le_mul_left _ (by omega)) hMr
  have hM1 : M = w₁ + w₂ + p + 1 := by omega
  -- the bounds on the weights
  set θ₁ : Fin (L ^ D) → ℝ := fun z => eta q ^ expo D (cuts z r).card p with hθ₁
  set θ₂ : Fin (L ^ D) → ℝ := fun z => eta q ^ expo D (cuts z r).card (w₁ + w₂ + p) with hθ₂
  set θ : Fin (L ^ D) → ℝ := fun z => eta q ^ expo D (cuts z r).card P with hθ
  have hθθ : ∀ z, θ₁ z * θ₂ z ≤ θ z := fun z => by
    simp only [hθ₁, hθ₂, hθ, ← pow_add, expo_add]
    exact pow_le_pow_of_le_one hr0.le (by linarith [eta_le_four_fifths hq2]) (expo_mono _ _ (by omega))
  have hθ0 : ∀ z, 0 ≤ θ z := fun z => pow_nonneg hr0.le _
  have hsum : ∑ z, θ z ≤ ε ^ 2 / 72 := by
    have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
    refine (sum_sites_le (δ := ε ^ 2 / (72 * B ^ D)) (by positivity) ?_ (by omega) hr0.le hP1 hP2 hB).trans
      (le_of_eq ?_)
    · rw [div_le_one (by positivity)]
      linarith only [hε2, hBD]
    · field_simp
  have hsum' : ∑ z, θ₁ z * θ₂ z ≤ ε ^ 2 / 72 := (Finset.sum_le_sum fun z _ => hθθ z).trans hsum
  have h16 : ∀ z, θ₁ z * θ₂ z ≤ 1 / 6 := fun z => by
    have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
    refine (hθθ z).trans ((Finset.single_le_sum (fun i _ => hθ0 i) (mem_univ z)).trans (hsum.trans ?_))
    linarith only [hε2]
  have hlamsum : ∑ z, (9 * (θ₁ z * θ₂ z) + (1 / 3) ^ m) ≤ ε ^ 2 / 4 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith only [hsum', hm, sq_nonneg ε]
  -- the two halves
  have h1 : ∀ (z : Fin (L ^ D)) (A : Finset (Fin (L ^ D))), A ⊆ box z (r - 2 * D * (p + 1)) →
      wt q (slab L D σ (2 * D * (w₁ + w₂)) (2 * D * (p + 1))) A ≤ θ₁ z ∧
        wt q (slab L D σ 0 (2 * D * (p + 1))).reverse A ≤ θ₁ z := fun z A hA =>
    wt_slab_le (q' := q) rfl hq1 hD hP z (Nat.sub_add_cancel hpM) (by omega) hA
  have h2 : ∀ (z : Fin (L ^ D)) (A : Finset (Fin (L ^ D))), A ⊆ box z (r - 2 * D * M) →
      wt q (slab L D σ 0 (2 * D * M)) A ≤ θ₂ z ∧ wt q (slab L D σ 0 (2 * D * M)).reverse A ≤ θ₂ z := fun z A hA => by
    have h := wt_slab_le (q' := q) (a := 0) (P := w₁ + w₂ + p) (ρ := r - 2 * D * M) (r := r) rfl hq1 hD hP z
      (by rw [← hM1]; exact Nat.sub_add_cancel hMr) (by omega) hA
    rwa [Nat.mul_zero, ← hM1] at h
  have h0 : (List.range (2 * D * M)).flatMap (gridGeom (L := L) hD hσ).lay = slab L D σ 0 (2 * D * M) := by
    rw [List.range_eq_range']
    rfl
  have h0' : (List.range (2 * D * (p + 1))).flatMap (gridGeom (L := L) hD hσ).lay =
      slab L D σ 0 (2 * D * (p + 1)) := by
    rw [List.range_eq_range']
    rfl
  have h := isWeakDesign_of_shells (gridGeom (L := L) hD hσ) (q := q) (w₁ := w₁) (w₂ := w₂) (P := p + 1) (M := M)
    (m := m) (B := B) (ε := ε) hq hn2 (by omega) (by omega) hM hB hBL hw₁ hw₂ θ₁ θ₂
    (fun z A _ hA => (h1 z A hA).1) (fun z A _ hA => h0' ▸ (h1 z A hA).2)
    (fun z A _ hA => h0 ▸ (h2 z A hA).1) (fun z A _ hA => h0 ▸ (h2 z A hA).2) h16 hε hε1 hlamsum
  -- the remaining layers
  have hsplit : brickwork L D T σ = (List.range (2 * D * M)).flatMap (gridGeom (L := L) hD hσ).lay ++
      (List.range' (2 * D * M) (T - 2 * D * M)).flatMap (gridGeom (L := L) hD hσ).lay := by
    have h := GridWeak.flatMap_range'_add (gridGeom (L := L) hD hσ).lay 0 (2 * D * M) (T - 2 * D * M)
    rw [Nat.zero_add, Nat.add_sub_cancel' hTT', ← List.range_eq_range', ← List.range_eq_range'] at h
    exact h
  rw [hsplit]
  exact isWeakDesign_append (by omega) _ _ h

end StrongDesign.GridAdditive

end
