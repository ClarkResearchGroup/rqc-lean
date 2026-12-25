import Mathlib

/-!
# The support after one layer of disjoint gates

If `o` disjoint gates meet the support, each of them leaves one occupied site with probability `u` and two with
probability `1 - u`, independently. `sizeEx u o h` is the expectation of `h` of the number of occupied sites, and
`invSize u o` that of its inverse.

## Main result

* `invSize_sub_le`: `invSize u o - invSize u o' ≤ ρ (1/o - 1/o')` for `1 ≤ o ≤ o'`, with `ρ = 1/2 + 2u/3 - u²/6`.

Proof. With `y(x) = u x + (1 - u) x²`, `invSize u o = ∫₀¹ y^o dx/x`. The integral of `y^k (1 - y) y'` is
`1/((k + 1)(k + 2))`, and `y/(x y')` decreases in `x` while `y^k` increases, so `(k + 1)(k + 2)` times the difference of
two consecutive terms is largest for `k = 0`.
-/

open Finset intervalIntegral

noncomputable section

namespace StrongDesign.LayerGates

/-- Expectation of `h (o + Bin(o, 1 - u))`. -/
def sizeEx (u : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, h => h 0
  | o + 1, h => u * sizeEx u o (fun w => h (w + 1)) + (1 - u) * sizeEx u o (fun w => h (w + 2))

/-- Expectation of `1 / (o + Bin(o, 1 - u))`. -/
def invSize (u : ℝ) (o : ℕ) : ℝ := sizeEx u o fun w => 1 / (w : ℝ)

/-- The rate `1/2 + 2u/3 - u²/6`. -/
def rate (u : ℝ) : ℝ := 1 / 2 + 2 * u / 3 - u ^ 2 / 6

theorem sizeEx_linear (u a b : ℝ) (o : ℕ) (f g : ℕ → ℝ) :
    sizeEx u o (fun w => a * f w + b * g w) = a * sizeEx u o f + b * sizeEx u o g := by
  induction o generalizing f g with
  | zero => rfl
  | succ o ih =>
    simp only [sizeEx, ih (fun w => f (w + 1)) (fun w => g (w + 1)), ih (fun w => f (w + 2)) (fun w => g (w + 2))]
    ring

theorem sizeEx_pow (u x c : ℝ) (o : ℕ) :
    sizeEx u o (fun w => x ^ w * c) = (u * x + (1 - u) * x ^ 2) ^ o * c := by
  induction o generalizing c with
  | zero => simp [sizeEx]
  | succ o ih =>
    have h1 : (fun w : ℕ => x ^ (w + 1) * c) = fun w => x ^ w * (x * c) := by funext w; ring
    have h2 : (fun w : ℕ => x ^ (w + 2) * c) = fun w => x ^ w * (x ^ 2 * c) := by funext w; ring
    simp only [sizeEx, h1, h2, ih]
    ring

theorem continuous_sizeEx (u : ℝ) (o : ℕ) {G : ℕ → ℝ → ℝ} (hG : ∀ w, Continuous (G w)) :
    Continuous fun x => sizeEx u o fun w => G w x := by
  induction o generalizing G with
  | zero => exact hG 0
  | succ o ih =>
    exact (continuous_const.mul (ih fun w => hG (w + 1))).add (continuous_const.mul (ih fun w => hG (w + 2)))

theorem intervalIntegrable_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable f MeasureTheory.volume 0 1 := hf.intervalIntegrable 0 1

theorem integral_linear (a b : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x in (0 : ℝ)..1, (a * f x + b * g x) = a * (∫ x in (0 : ℝ)..1, f x) + b * ∫ x in (0 : ℝ)..1, g x := by
  rw [integral_add (intervalIntegrable_of_continuous (f := fun x => a * f x) (continuous_const.mul hf))
    (intervalIntegrable_of_continuous (f := fun x => b * g x) (continuous_const.mul hg)), integral_const_mul,
    integral_const_mul]

theorem sizeEx_integral (u : ℝ) (o : ℕ) {G : ℕ → ℝ → ℝ} (hG : ∀ w, Continuous (G w)) :
    sizeEx u o (fun w => ∫ x in (0 : ℝ)..1, G w x) = ∫ x in (0 : ℝ)..1, sizeEx u o fun w => G w x := by
  induction o generalizing G with
  | zero => rfl
  | succ o ih =>
    simp only [sizeEx]
    rw [ih fun w => hG (w + 1), ih fun w => hG (w + 2),
      integral_linear _ _ (continuous_sizeEx u o fun w => hG (w + 1)) (continuous_sizeEx u o fun w => hG (w + 2))]

/-- `u x + (1 - u) x²`. -/
def yy (u x : ℝ) : ℝ := u * x + (1 - u) * x ^ 2

theorem continuous_yy (u : ℝ) : Continuous (yy u) := by unfold yy; fun_prop

theorem invSize_succ (u : ℝ) (k : ℕ) :
    invSize u (k + 1) = ∫ x in (0 : ℝ)..1, yy u x ^ k * (u + (1 - u) * x) := by
  have h1 : invSize u (k + 1) = sizeEx u k fun w => ∫ x in (0 : ℝ)..1, x ^ w * (u + (1 - u) * x) := by
    unfold invSize
    rw [sizeEx, ← sizeEx_linear]
    congr 1
    funext w
    have e : ∀ x : ℝ, x ^ w * (u + (1 - u) * x) = u * x ^ w + (1 - u) * x ^ (w + 1) := fun x => by ring
    simp only [e]
    rw [integral_linear _ _ (continuous_pow w) (continuous_pow (w + 1)), integral_pow, integral_pow]
    push_cast
    simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, sub_zero]
    ring
  rw [h1, sizeEx_integral u k (G := fun w x => x ^ w * (u + (1 - u) * x)) fun w => by fun_prop]
  simp only [sizeEx_pow, yy]

theorem invSize_one_sub_two (u : ℝ) : 2 * (invSize u 1 - invSize u 2) = rate u := by
  simp only [invSize, sizeEx, rate]
  push_cast
  ring

section Integral

variable {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
include hu0 hu1

theorem yy_mono {x x' : ℝ} (hx : 0 ≤ x) (h : x ≤ x') : yy u x ≤ yy u x' := by
  have h1 : x ^ 2 ≤ x' ^ 2 := pow_le_pow_left₀ hx h 2
  have h2 := mul_le_mul_of_nonneg_left h hu0.le
  have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hu1)
  unfold yy
  linarith only [h2, h3]

theorem yy_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ yy u x :=
  add_nonneg (mul_nonneg hu0.le hx) (mul_nonneg (sub_nonneg.2 hu1) (sq_nonneg x))

theorem yy_le_one {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : yy u x ≤ 1 :=
  (yy_mono hu0 hu1 hx hx1).trans_eq (by unfold yy; ring)

omit hu0 hu1 in
/-- `(k + 1)(k + 2) y^k - 2` has integral zero against `(1 - y) y'`. -/
theorem integral_yy_eq_zero (k : ℕ) :
    ∫ x in (0 : ℝ)..1, (((k : ℝ) + 1) * (k + 2) * yy u x ^ k - 2) * (1 - yy u x) * (u + 2 * (1 - u) * x) = 0 := by
  have hd : ∀ x : ℝ, HasDerivAt (yy u) (u + 2 * (1 - u) * x) x := by
    intro x
    have h := ((hasDerivAt_id x).const_mul u).add (((hasDerivAt_id x).pow 2).const_mul (1 - u))
    refine (h.congr_deriv ?_)
    simp only [id]
    push_cast
    ring
  have hF : ∀ x : ℝ, HasDerivAt
      (fun x => ((k : ℝ) + 2) * yy u x ^ (k + 1) - (k + 1) * yy u x ^ (k + 2) - 2 * yy u x + yy u x ^ 2)
      ((((k : ℝ) + 1) * (k + 2) * yy u x ^ k - 2) * (1 - yy u x) * (u + 2 * (1 - u) * x)) x := by
    intro x
    have h := ((((hd x).pow (k + 1)).const_mul ((k : ℝ) + 2)).sub (((hd x).pow (k + 2)).const_mul ((k : ℝ) + 1))).sub
      ((hd x).const_mul 2) |>.add ((hd x).pow 2)
    refine h.congr_deriv ?_
    simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega, show 2 - 1 = 1 by omega]
    push_cast
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    (intervalIntegrable_of_continuous (by have := continuous_yy u; fun_prop))]
  have h1 : yy u 1 = 1 := by unfold yy; ring
  have h0 : yy u 0 = 0 := by unfold yy; ring
  simp only [h1, h0, one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, OfNat.ofNat_ne_zero, and_false,
    not_false_eq_true, zero_pow]
  ring

theorem integral_yy_nonpos (k : ℕ) :
    ∫ x in (0 : ℝ)..1, (((k : ℝ) + 1) * (k + 2) * yy u x ^ k - 2) * (1 - yy u x) * (u + (1 - u) * x) ≤ 0 := by
  have hc := continuous_yy u
  have h0 : yy u 0 = 0 := by unfold yy; ring
  have h1 : yy u 1 = 1 := by unfold yy; ring
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  -- the point where the first factor changes sign
  obtain ⟨z, ⟨hz0, hz1⟩, hz⟩ : ∃ z ∈ Set.Icc (0 : ℝ) 1, ((k : ℝ) + 1) * (k + 2) * yy u z ^ k = 2 := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · have hcont : ContinuousOn (fun x => ((k : ℝ) + 1) * (k + 2) * yy u x ^ k) (Set.Icc 0 1) :=
        (continuous_const.mul (hc.pow k)).continuousOn
      refine intermediate_value_Icc zero_le_one hcont ⟨?_, ?_⟩
      · simp only [h0, zero_pow hpos.ne', mul_zero]
        norm_num
      · simp only [h1, one_pow, mul_one]
        nlinarith only [hk]
  have hs : 0 ≤ 1 - u := sub_nonneg.2 hu1
  have hz' : 0 < u + 2 * (1 - u) * z := by
    have := mul_nonneg hs hz0
    linarith only [this, hu0]
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (u + 2 * (1 - u) * z) * ((((k : ℝ) + 1) * (k + 2) * yy u x ^ k - 2) * (1 - yy u x) * (u + (1 - u) * x)) ≤
      (u + (1 - u) * z) * ((((k : ℝ) + 1) * (k + 2) * yy u x ^ k - 2) * (1 - yy u x) * (u + 2 * (1 - u) * x)) := by
    rintro x ⟨hx0, hx1⟩
    have hy : 0 ≤ 1 - yy u x := sub_nonneg.2 (yy_le_one hu0 hu1 hx0 hx1)
    have hK : 0 ≤ ((k : ℝ) + 1) * (k + 2) := by positivity
    have hsign : (((k : ℝ) + 1) * (k + 2) * yy u x ^ k - 2) * (z - x) ≤ 0 := by
      rcases le_total x z with h | h
      · have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (yy_nonneg hu0 hu1 hx0) (yy_mono hu0 hu1 hx0 h) k) hK
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [this, hz]) (sub_nonneg.2 h)
      · have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (yy_nonneg hu0 hu1 hz0) (yy_mono hu0 hu1 hz0 h) k) hK
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith only [this, hz]) (sub_nonpos.2 h)
    have h2 := mul_nonpos_of_nonpos_of_nonneg hsign (mul_nonneg (mul_nonneg hu0.le hs) hy)
    refine sub_nonpos.1 (le_of_eq_of_le ?_ h2)
    ring
  have hint := integral_mono_on zero_le_one (intervalIntegrable_of_continuous (f := fun x =>
      (u + 2 * (1 - u) * z) * ((((k : ℝ) + 1) * (k + 2) * yy u x ^ k - 2) * (1 - yy u x) * (u + (1 - u) * x)))
      (by fun_prop)) (intervalIntegrable_of_continuous (f := fun x =>
      (u + (1 - u) * z) * ((((k : ℝ) + 1) * (k + 2) * yy u x ^ k - 2) * (1 - yy u x) * (u + 2 * (1 - u) * x)))
      (by fun_prop)) hpt
  rw [integral_const_mul, integral_const_mul, integral_yy_eq_zero k, mul_zero] at hint
  exact nonpos_of_mul_nonpos_right hint hz'

theorem invSize_sub_succ_le (k : ℕ) :
    invSize u (k + 1) - invSize u (k + 2) ≤ rate u * (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) := by
  have hc := continuous_yy u
  have hdiff : ∀ j : ℕ, invSize u (j + 1) - invSize u (j + 2) =
      ∫ x in (0 : ℝ)..1, yy u x ^ j * ((1 - yy u x) * (u + (1 - u) * x)) := by
    intro j
    rw [invSize_succ, invSize_succ, ← integral_sub (intervalIntegrable_of_continuous (by fun_prop))
      (intervalIntegrable_of_continuous (by fun_prop))]
    congr 1
    funext x
    ring
  have h := integral_yy_nonpos hu0 hu1 k
  have e : ∀ x : ℝ, (((k : ℝ) + 1) * (k + 2) * yy u x ^ k - 2) * (1 - yy u x) * (u + (1 - u) * x) =
      ((k : ℝ) + 1) * (k + 2) * (yy u x ^ k * ((1 - yy u x) * (u + (1 - u) * x))) -
        2 * (yy u x ^ 0 * ((1 - yy u x) * (u + (1 - u) * x))) := fun x => by ring
  simp only [e] at h
  rw [integral_sub (intervalIntegrable_of_continuous (by fun_prop)) (intervalIntegrable_of_continuous (by fun_prop)),
    integral_const_mul, integral_const_mul, ← hdiff k, ← hdiff 0, invSize_one_sub_two] at h
  have hK : (0 : ℝ) < ((k : ℝ) + 1) * (k + 2) := by positivity
  have e2 : rate u * (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) = rate u / (((k : ℝ) + 1) * (k + 2)) := by
    push_cast
    field_simp
    ring
  rw [e2, le_div_iff₀ hK]
  linarith only [h]

/-- One layer of disjoint gates reduces differences of the inverse size of the support by the factor `rate u`, compared
with the inverse number of gates that meet the support. -/
theorem invSize_sub_le {o o' : ℕ} (ho : 1 ≤ o) (h : o ≤ o') :
    invSize u o - invSize u o' ≤ rate u * (1 / (o : ℝ) - 1 / (o' : ℝ)) := by
  induction o', h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h2 := invSize_sub_succ_le hu0 hu1 j
    linarith only [ih, h2]

end Integral

end StrongDesign.LayerGates

end
