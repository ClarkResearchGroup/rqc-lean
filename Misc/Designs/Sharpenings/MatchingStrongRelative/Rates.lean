import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Misc.Designs.Sharpenings.MatchingStrongRelative.Statement

/-!
# The largest gate factor on `i` copies, and the rate of the depth

* `rise a t = ∏_{j < t} (a + 2 j)`: the `t`-th moment of a chi-square variable with `a` degrees of freedom.
* `cornerRatio α β γ`: the gate factor of a type of tensors on `α + β + γ` copies.
* `siteMax i`: the largest gate factor on `i` copies of a qubit, `6 / ((K + 1)(K + 2)(2 K + 3))` for `i = 2 K` and a
  quarter of this for `i = 2 K + 1`.

## Proof

`cornerRatio α β γ` is a product of factors `x / (x + 3)`, where `x` runs over `3, 5, …` (`α` numbers), `2, 4, …` (`β`
numbers) and `1, 3, …` (`γ` numbers). The function `x / (x + 3)` increases, so sorting the three numbers and then moving
units from `γ` to the others does not decrease the product; this ends at `(K, K, 0)` or `(K, K, 1)`.

For the rate put `F K = (K + 1)(K + 2)(2 K + 3) / 12 = 1 / (2 evenMax K)` (`invMax`). The largest value of `K / log F K` for
`1 ≤ K ≤ ⌊k/2⌋` is at `K = 1` if `k ≤ 5` and at `K = ⌊k/2⌋` if `k ≥ 6` (`critIdx`, `mul_log_invMax_le`).

## Main results

* **`cornerRatio_le`**: `cornerRatio α β γ ≤ siteMax (α + β + γ)` if each of the three numbers is at most `⌊i/2⌋`.
* **`two_mul_siteMax_le`**: `2 siteMax i ≤ 2 ^ (-i / sharpRate k)` for `1 ≤ i ≤ k`.
-/

noncomputable section

namespace StrongKDesign.MatchingStrongRelative

/-- `∏_{j < t} (a + 2 j)`. -/
def rise (a t : ℕ) : ℝ := ∏ j ∈ Finset.range t, ((a : ℝ) + 2 * j)

theorem rise_pos {a : ℕ} (ha : 1 ≤ a) (t : ℕ) : 0 < rise a t := by
  unfold rise
  refine Finset.prod_pos fun j _ => ?_
  have h : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  linarith only [h, hj]

theorem rise_succ (a t : ℕ) : rise a (t + 1) = rise a t * ((a : ℝ) + 2 * t) := by
  unfold rise
  exact Finset.prod_range_succ _ t

/-- The gate factor of the type `(α, β, γ)`. -/
def cornerRatio (α β γ : ℕ) : ℝ := rise 3 α / rise 6 α * (rise 2 β / rise 5 β) * (rise 1 γ / rise 4 γ)

/-! ## One row of the type -/

/-- The factor of one row: the product of `x / (x + 3)` over `x = a, a + 2, …`, `t` numbers. -/
def rowRatio (a t : ℕ) : ℝ := rise a t / rise (a + 3) t

theorem cornerRatio_eq (α β γ : ℕ) : cornerRatio α β γ = rowRatio 3 α * rowRatio 2 β * rowRatio 1 γ := rfl

theorem rowRatio_pos {a : ℕ} (ha : 1 ≤ a) (t : ℕ) : 0 < rowRatio a t :=
  div_pos (rise_pos ha t) (rise_pos (by omega) t)

/-- The last factor of a row of `t + 1` numbers. -/
def rowStep (a t : ℕ) : ℝ := ((a : ℝ) + 2 * t) / ((a : ℝ) + 3 + 2 * t)

theorem rowRatio_succ (a t : ℕ) : rowRatio a (t + 1) = rowRatio a t * rowStep a t := by
  have e : ((a + 3 : ℕ) : ℝ) = (a : ℝ) + 3 := by norm_num
  unfold rowRatio rowStep
  rw [rise_succ, rise_succ, e, mul_div_mul_comm]

/-- `x / (x + 3)` increases. -/
theorem rowStep_le {a b s t : ℕ} (ha : 1 ≤ a) (h : a + 2 * s ≤ b + 2 * t) :
    rowStep a s ≤ rowStep b t := by
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (a : ℝ) + 2 * s ≤ (b : ℝ) + 2 * t := by exact_mod_cast h
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  unfold rowStep
  rw [div_le_div_iff₀ (by linarith only [h1, hs]) (by linarith only [hb, ht])]
  nlinarith only [h2]

theorem rowStep_nonneg (a s : ℕ) : 0 ≤ rowStep a s := by
  unfold rowStep
  positivity

/-- Moving one unit to a row whose next factor is larger. -/
theorem rowRatio_move {a b s t : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a + 2 * s ≤ b + 2 * t) :
    rowRatio b t * rowRatio a (s + 1) ≤ rowRatio b (t + 1) * rowRatio a s := by
  have h1 := mul_le_mul_of_nonneg_left (rowStep_le ha h) (mul_pos (rowRatio_pos hb t) (rowRatio_pos ha s)).le
  rw [rowRatio_succ a s, rowRatio_succ b t]
  linarith only [h1]

/-- The longer row belongs to the larger number. -/
theorem rowRatio_swap {a b s t : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hst : s ≤ t) :
    rowRatio b s * rowRatio a t ≤ rowRatio b t * rowRatio a s := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih =>
    have hb : 1 ≤ b := ha.trans hab
    have h1 := mul_le_mul ih (rowStep_le (s := t) (t := t) ha (by omega : a + 2 * t ≤ b + 2 * t)) (rowStep_nonneg a t)
      (mul_pos (rowRatio_pos hb t) (rowRatio_pos ha s)).le
    rw [rowRatio_succ a t, rowRatio_succ b t]
    linarith only [h1]

theorem cornerRatio_pos (α β γ : ℕ) : 0 < cornerRatio α β γ := by
  rw [cornerRatio_eq]
  exact mul_pos (mul_pos (rowRatio_pos (by norm_num) α) (rowRatio_pos (by norm_num) β)) (rowRatio_pos le_rfl γ)

theorem cornerRatio_move21 {α β γ : ℕ} (h : γ ≤ β) : cornerRatio α β (γ + 1) ≤ cornerRatio α (β + 1) γ := by
  have h1 := mul_le_mul_of_nonneg_left
    (rowRatio_move (a := 1) (b := 2) (s := γ) (t := β) le_rfl (by norm_num) (by omega))
    (rowRatio_pos (a := 3) (by norm_num) α).le
  rw [cornerRatio_eq α β (γ + 1), cornerRatio_eq α (β + 1) γ]
  linarith only [h1]

theorem cornerRatio_move31 {α β γ : ℕ} (h : γ ≤ α) : cornerRatio α β (γ + 1) ≤ cornerRatio (α + 1) β γ := by
  have h1 := mul_le_mul_of_nonneg_left
    (rowRatio_move (a := 1) (b := 3) (s := γ) (t := α) le_rfl (by norm_num) (by omega))
    (rowRatio_pos (a := 2) (by norm_num) β).le
  rw [cornerRatio_eq α β (γ + 1), cornerRatio_eq (α + 1) β γ]
  linarith only [h1]

theorem cornerRatio_swap32 {α β γ : ℕ} (h : α ≤ β) : cornerRatio α β γ ≤ cornerRatio β α γ := by
  have h1 := mul_le_mul_of_nonneg_left (rowRatio_swap (a := 2) (b := 3) (by norm_num) (by norm_num) h)
    (rowRatio_pos (a := 1) le_rfl γ).le
  rw [cornerRatio_eq α β γ, cornerRatio_eq β α γ]
  linarith only [h1]

theorem cornerRatio_swap21 {α β γ : ℕ} (h : β ≤ γ) : cornerRatio α β γ ≤ cornerRatio α γ β := by
  have h1 := mul_le_mul_of_nonneg_left (rowRatio_swap (a := 1) (b := 2) le_rfl (by norm_num) h)
    (rowRatio_pos (a := 3) (by norm_num) α).le
  rw [cornerRatio_eq α β γ, cornerRatio_eq α γ β]
  linarith only [h1]

/-- The largest type, for sorted numbers. -/
theorem cornerRatio_le_of_sorted {K e : ℕ} (he : e ≤ 1) (γ : ℕ) : ∀ α β : ℕ, α + β + γ = 2 * K + e → γ ≤ β →
    β ≤ α → α ≤ K → cornerRatio α β γ ≤ cornerRatio K K e := by
  induction γ with
  | zero =>
    intro α β h h1 h2 h3
    have e1 : e = 0 := by omega
    have e2 : α = K := by omega
    have e3 : β = K := by omega
    have h4 : cornerRatio α β 0 = cornerRatio K K e := by rw [e1, e2, e3]
    exact h4.le
  | succ γ ih =>
    intro α β h h1 h2 h3
    by_cases hγ : γ + 1 ≤ e
    · have e1 : e = γ + 1 := by omega
      have e2 : α = K := by omega
      have e3 : β = K := by omega
      have h4 : cornerRatio α β (γ + 1) = cornerRatio K K e := by rw [e1, e2, e3]
      exact h4.le
    · by_cases hlt : β < α
      · exact (cornerRatio_move21 (by omega)).trans (ih α (β + 1) (by omega) (by omega) (by omega) h3)
      · exact (cornerRatio_move31 (by omega)).trans (ih (α + 1) β (by omega) (by omega) (by omega) (by omega))

/-! ## The largest gate factor -/

/-- The gate factor `6 / ((K + 1)(K + 2)(2 K + 3))` on `2 K` copies. -/
def evenMax (K : ℕ) : ℝ := 6 / (((K : ℝ) + 1) * (K + 2) * (2 * K + 3))

/-- The largest gate factor on `i` copies. -/
def siteMax (i : ℕ) : ℝ := if Even i then evenMax (i / 2) else evenMax (i / 2) / 4

theorem evenMax_pos (K : ℕ) : 0 < evenMax K := by
  unfold evenMax
  positivity

theorem cornerRatio_even (K : ℕ) : cornerRatio K K 0 = evenMax K := by
  induction K with
  | zero => norm_num [cornerRatio, evenMax, rise]
  | succ K ih =>
    rw [cornerRatio_eq] at ih
    rw [cornerRatio_eq, rowRatio_succ 3 K, rowRatio_succ 2 K]
    have e3 : rowStep 3 K = (3 + 2 * (K : ℝ)) / (3 + 3 + 2 * K) := by
      unfold rowStep
      rw [Nat.cast_ofNat]
    have e2 : rowStep 2 K = (2 + 2 * (K : ℝ)) / (2 + 3 + 2 * K) := by
      unfold rowStep
      rw [Nat.cast_ofNat]
    calc rowRatio 3 K * rowStep 3 K * (rowRatio 2 K * rowStep 2 K) * rowRatio 1 0
        = rowRatio 3 K * rowRatio 2 K * rowRatio 1 0 * (((3 + 2 * (K : ℝ)) / (3 + 3 + 2 * K)) *
            ((2 + 2 * (K : ℝ)) / (2 + 3 + 2 * K))) := by
          rw [e3, e2]
          ring
      _ = 6 / (((K : ℝ) + 1) * (K + 2) * (2 * K + 3)) * (((3 + 2 * (K : ℝ)) / (3 + 3 + 2 * K)) *
            ((2 + 2 * (K : ℝ)) / (2 + 3 + 2 * K))) := by
          rw [ih, evenMax]
      _ = 6 / (((K : ℝ) + 1 + 1) * ((K : ℝ) + 1 + 2) * (2 * ((K : ℝ) + 1) + 3)) := by
          rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
          ring
      _ = evenMax (K + 1) := by
          rw [evenMax, Nat.cast_add_one]

theorem cornerRatio_odd (K : ℕ) : cornerRatio K K 1 = evenMax K / 4 := by
  have h0 : rowRatio 1 0 = 1 := by norm_num [rowRatio, rise]
  have h1 : rowRatio 1 1 = 1 / 4 := by norm_num [rowRatio, rise]
  have h2 := cornerRatio_even K
  rw [cornerRatio_eq, h0] at h2
  rw [cornerRatio_eq, h1]
  linarith only [h2]

theorem siteMax_eq (i : ℕ) : siteMax i = cornerRatio (i / 2) (i / 2) (i % 2) := by
  unfold siteMax
  by_cases h : Even i
  · have h0 : i % 2 = 0 := Nat.even_iff.mp h
    rw [ite_eq_left h, h0, cornerRatio_even]
  · have h1 : i % 2 = 1 := by
      have h2 : i % 2 ≠ 0 := fun h0 => h (Nat.even_iff.mpr h0)
      omega
    rw [ite_eq_right h, h1, cornerRatio_odd]

theorem siteMax_two_mul (K : ℕ) : siteMax (2 * K) = evenMax K := by
  have h1 : 2 * K / 2 = K := by omega
  have h2 : 2 * K % 2 = 0 := by omega
  rw [siteMax_eq, h1, h2, cornerRatio_even]

theorem siteMax_two_mul_add_one (K : ℕ) : siteMax (2 * K + 1) = evenMax K / 4 := by
  have h1 : (2 * K + 1) / 2 = K := by omega
  have h2 : (2 * K + 1) % 2 = 1 := by omega
  rw [siteMax_eq, h1, h2, cornerRatio_odd]

/-- **The largest type.** -/
theorem cornerRatio_le {i α β γ : ℕ} (h : α + β + γ = i) (hα : α ≤ i / 2) (hβ : β ≤ i / 2) (hγ : γ ≤ i / 2) :
    cornerRatio α β γ ≤ siteMax i := by
  have he : i % 2 ≤ 1 := by omega
  have hs : ∀ a b c : ℕ, a + b + c = i → c ≤ b → b ≤ a → a ≤ i / 2 → cornerRatio a b c ≤ siteMax i := by
    intro a b c h0 h1 h2 h3
    rw [siteMax_eq]
    exact cornerRatio_le_of_sorted he c a b (by omega) h1 h2 h3
  rcases le_total γ β with h1 | h1
  · rcases le_total β α with h2 | h2
    · exact hs α β γ h h1 h2 hα
    · refine (cornerRatio_swap32 h2).trans ?_
      rcases le_total γ α with h3 | h3
      · exact hs β α γ (by omega) h3 h2 hβ
      · exact (cornerRatio_swap21 h3).trans (hs β γ α (by omega) h3 h1 hβ)
  · refine (cornerRatio_swap21 h1).trans ?_
    rcases le_total γ α with h3 | h3
    · exact hs α γ β (by omega) h1 h3 hα
    · refine (cornerRatio_swap32 h3).trans ?_
      rcases le_total β α with h4 | h4
      · exact hs γ α β (by omega) h4 h3 hγ
      · exact (cornerRatio_swap21 h4).trans (hs γ β α (by omega) h4 h1 hγ)

theorem siteMax_pos (i : ℕ) : 0 < siteMax i := by
  rw [siteMax_eq]
  exact cornerRatio_pos _ _ _

/-! ## The inverse of twice the largest gate factor -/

/-- `F K = (K + 1)(K + 2)(2 K + 3) / 12`. -/
def invMax (K : ℕ) : ℝ := ((K : ℝ) + 1) * (K + 2) * (2 * K + 3) / 12

theorem invMax_pos (K : ℕ) : 0 < invMax K := by
  unfold invMax
  positivity

theorem two_mul_evenMax (K : ℕ) : 2 * evenMax K = (invMax K)⁻¹ := by
  unfold evenMax invMax
  rw [inv_div, mul_div_assoc']
  norm_num

theorem one_div_two_mul_evenMax (K : ℕ) : 1 / (2 * evenMax K) = invMax K := by
  rw [two_mul_evenMax, one_div, inv_inv]

theorem one_lt_invMax {K : ℕ} (hK : 1 ≤ K) : 1 < invMax K := by
  have h : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : (2 : ℝ) * 3 ≤ ((K : ℝ) + 1) * (K + 2) :=
    mul_le_mul (by linarith only [h]) (by linarith only [h]) (by norm_num) (by linarith only [h])
  have h2 : (2 : ℝ) * 3 * 5 ≤ ((K : ℝ) + 1) * (K + 2) * (2 * K + 3) :=
    mul_le_mul h1 (by linarith only [h]) (by norm_num) (by positivity)
  unfold invMax
  rw [lt_div_iff₀ (by norm_num)]
  linarith only [h2]

theorem log_invMax_pos {K : ℕ} (hK : 1 ≤ K) : 0 < Real.log (invMax K) := Real.log_pos (one_lt_invMax hK)

/-- `F K < 4 ^ K`. -/
theorem invMax_lt_pow {K : ℕ} (hK : 1 ≤ K) : invMax K < 4 ^ K := by
  induction K, hK using Nat.le_induction with
  | base => norm_num [invMax]
  | succ K hK ih =>
    have h : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have h1 : 0 ≤ 6 * (K : ℝ) ^ 2 + 9 * K - 3 := by nlinarith only [h]
    have h2 : 0 ≤ ((K : ℝ) + 2) * (6 * (K : ℝ) ^ 2 + 9 * K - 3) := mul_nonneg (by linarith only [h]) h1
    have h3 : invMax (K + 1) ≤ 4 * invMax K := by
      unfold invMax
      rw [Nat.cast_add_one]
      nlinarith only [h2]
    have h4 : (4 : ℝ) ^ (K + 1) = 4 * 4 ^ K := pow_succ' 4 K
    rw [h4]
    linarith only [h3, ih]

theorem log_four : Real.log 4 = 2 * Real.log 2 := by
  have h : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h, Real.log_pow, Nat.cast_ofNat]

theorem log_invMax_lt {K : ℕ} (hK : 1 ≤ K) : Real.log (invMax K) < 2 * K * Real.log 2 := by
  have h := Real.log_lt_log (invMax_pos K) (invMax_lt_pow hK)
  rw [Real.log_pow, log_four] at h
  linarith only [h]

/-- Logarithms are compared through powers. -/
theorem mul_log_le_mul_log {x y : ℝ} (a b : ℕ) (hx : 0 < x) (h : x ^ a ≤ y ^ b) :
    (a : ℝ) * Real.log x ≤ (b : ℝ) * Real.log y := by
  have h1 := Real.log_le_log (pow_pos hx a) h
  rwa [Real.log_pow, Real.log_pow] at h1

theorem invMax_one : invMax 1 = 5 / 2 := by norm_num [invMax]

theorem invMax_two : invMax 2 = 7 := by norm_num [invMax]

theorem invMax_three : invMax 3 = 15 := by norm_num [invMax]

theorem invMax_four : invMax 4 = 55 / 2 := by norm_num [invMax]

theorem three_le_log_invMax {M : ℕ} (hM : 4 ≤ M) : 3 ≤ Real.log (invMax M) := by
  have h : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have h1 : (5 : ℝ) * 6 ≤ ((M : ℝ) + 1) * (M + 2) :=
    mul_le_mul (by linarith only [h]) (by linarith only [h]) (by norm_num) (by linarith only [h])
  have h2 : (5 : ℝ) * 6 * 11 ≤ ((M : ℝ) + 1) * (M + 2) * (2 * M + 3) :=
    mul_le_mul h1 (by linarith only [h]) (by norm_num) (by positivity)
  have h3 : (55 / 2 : ℝ) ≤ invMax M := by
    unfold invMax
    rw [le_div_iff₀ (by norm_num)]
    linarith only [h2]
  have h4 : Real.exp 1 ^ 3 ≤ 55 / 2 :=
    (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3).trans (by norm_num)
  have h5 := Real.log_le_log (pow_pos (Real.exp_pos 1) 3) (h4.trans h3)
  rw [Real.log_pow, Real.log_exp, Nat.cast_ofNat, mul_one] at h5
  exact h5

/-- `K / log F K` increases from `K = 3` on. -/
theorem mul_log_invMax_succ_le {M : ℕ} (hM : 3 ≤ M) :
    (M : ℝ) * Real.log (invMax (M + 1)) ≤ ((M : ℝ) + 1) * Real.log (invMax M) := by
  rcases Nat.lt_or_ge M 4 with h4 | h4
  · have e : M = 3 := by omega
    have h := mul_log_le_mul_log (x := invMax 4) (y := invMax 3) 3 4 (invMax_pos 4)
      (by rw [invMax_four, invMax_three]; norm_num)
    have e1 : ((3 : ℕ) : ℝ) + 1 = ((4 : ℕ) : ℝ) := by norm_num
    subst e
    rw [e1]
    exact h
  · have h : (4 : ℝ) ≤ M := by exact_mod_cast h4
    have hF := invMax_pos M
    have hF' := invMax_pos (M + 1)
    have h1 : (M : ℝ) * invMax (M + 1) ≤ ((M : ℝ) + 3) * invMax M := by
      have h2 : 0 ≤ ((M : ℝ) + 2) * (M + 3) := by positivity
      unfold invMax
      rw [Nat.cast_add_one]
      nlinarith only [h2]
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = invMax (M + 1) / invMax M := ⟨_, rfl⟩
    have h2 : (M : ℝ) * r ≤ M + 3 := by
      rw [hr, mul_div_assoc', div_le_iff₀ hF]
      exact h1
    have h3 : Real.log (invMax (M + 1)) - Real.log (invMax M) ≤ r - 1 := by
      rw [hr, ← Real.log_div hF'.ne' hF.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hF' hF)
    have h5 := mul_le_mul_of_nonneg_left h3 (by linarith only [h] : (0 : ℝ) ≤ M)
    have h6 := three_le_log_invMax h4
    linarith only [h2, h5, h6]

theorem mul_log_invMax_le_of_three_le {M : ℕ} (hM : 3 ≤ M) : ∀ K : ℕ, 1 ≤ K → K ≤ M →
    (K : ℝ) * Real.log (invMax M) ≤ (M : ℝ) * Real.log (invMax K) := by
  induction M, hM using Nat.le_induction with
  | base =>
    intro K h1 h3
    have h : K = 1 ∨ K = 2 ∨ K = 3 := by omega
    rcases h with rfl | rfl | rfl
    · exact mul_log_le_mul_log 1 3 (invMax_pos 3) (by rw [invMax_three, invMax_one]; norm_num)
    · exact mul_log_le_mul_log 2 3 (invMax_pos 3) (by rw [invMax_three, invMax_two]; norm_num)
    · exact le_rfl
  | succ M hM ih =>
    intro K h1 h3
    rcases Nat.lt_or_ge M K with h4 | h4
    · have e : K = M + 1 := by omega
      subst e
      exact le_rfl
    · have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      have a1 := mul_le_mul_of_nonneg_left (mul_log_invMax_succ_le hM) (Nat.cast_nonneg (α := ℝ) K)
      have a2 := mul_le_mul_of_nonneg_left (ih K h1 h4) (by linarith only [hM0] : (0 : ℝ) ≤ (M : ℝ) + 1)
      rw [Nat.cast_add_one]
      refine le_of_mul_le_mul_left ?_ hM0
      linarith only [a1, a2]

/-! ## The rate -/

/-- The number `K` that gives the rate for `k`. -/
def critIdx (k : ℕ) : ℕ := if k ≤ 5 then 1 else k / 2

theorem one_le_critIdx (k : ℕ) : 1 ≤ critIdx k := by
  unfold critIdx
  split_ifs with h <;> omega

/-- The rate for `k ≥ 6` in terms of `K = ⌊k/2⌋`. -/
theorem sharpRate_of_six_le {k : ℕ} (hk : 6 ≤ k) :
    sharpRate k = 2 * ((k / 2 : ℕ) : ℝ) * Real.log 2 / Real.log (1 / (2 * evenMax (k / 2))) := by
  have h5 : ¬k ≤ 5 := by omega
  have e : ((2 * (k / 2) : ℕ) : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) := by rw [Nat.cast_mul, Nat.cast_ofNat]
  have e2 : (2 * ((k / 2 : ℕ) : ℝ) + 2) * (2 * ((k / 2 : ℕ) : ℝ) + 3) * (2 * ((k / 2 : ℕ) : ℝ) + 4) / 48 =
      invMax (k / 2) := by
    unfold invMax
    ring
  rw [one_div_two_mul_evenMax, sharpRate, ite_eq_right h5, e, e2]

theorem sharpRate_of_le_five {k : ℕ} (hk : k ≤ 5) :
    sharpRate k = 2 * Real.log 2 / Real.log (1 / (2 * evenMax 1)) := by
  rw [one_div_two_mul_evenMax, invMax_one, sharpRate, ite_eq_left hk]

theorem sharpRate_eq (k : ℕ) :
    sharpRate k = 2 * (critIdx k : ℝ) * Real.log 2 / Real.log (invMax (critIdx k)) := by
  by_cases h : k ≤ 5
  · have e : critIdx k = 1 := by
      unfold critIdx
      exact ite_eq_left h
    rw [e, sharpRate_of_le_five h, one_div_two_mul_evenMax, Nat.cast_one, mul_one]
  · have e : critIdx k = k / 2 := by
      unfold critIdx
      exact ite_eq_right h
    rw [e, sharpRate_of_six_le (by omega), one_div_two_mul_evenMax]

theorem one_lt_sharpRate (k : ℕ) : 1 < sharpRate k := by
  rw [sharpRate_eq, lt_div_iff₀ (log_invMax_pos (one_le_critIdx k)), one_mul]
  exact log_invMax_lt (one_le_critIdx k)

/-- **The largest value of `K / log F K`** for `1 ≤ K ≤ ⌊k/2⌋`. -/
theorem mul_log_invMax_le {k K : ℕ} (h1 : 1 ≤ K) (hK : K ≤ k / 2) :
    (K : ℝ) * Real.log (invMax (critIdx k)) ≤ (critIdx k : ℝ) * Real.log (invMax K) := by
  by_cases h : k ≤ 5
  · have e : critIdx k = 1 := by
      unfold critIdx
      exact ite_eq_left h
    rw [e]
    have h2 : K = 1 ∨ K = 2 := by omega
    rcases h2 with rfl | rfl
    · exact le_rfl
    · exact mul_log_le_mul_log 2 1 (invMax_pos 1) (by rw [invMax_one, invMax_two]; norm_num)
  · have e : critIdx k = k / 2 := by
      unfold critIdx
      exact ite_eq_right h
    rw [e]
    exact mul_log_invMax_le_of_three_le (by omega) K h1 hK

/-- The factor per copy at the critical depth, `2 ^ (-1 / sharpRate k)`. -/
def rateBase (k : ℕ) : ℝ := (2 : ℝ) ^ (-(1 / sharpRate k))

theorem log_rateBase (k : ℕ) :
    Real.log (rateBase k) = -(Real.log (invMax (critIdx k)) / (2 * (critIdx k : ℝ))) := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [rateBase, Real.log_rpow two_pos, sharpRate_eq, one_div_div, neg_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ hl]

/-- **Every order is at least as fast as the critical one.** -/
theorem two_mul_siteMax_le {k i : ℕ} (_hk : 2 ≤ k) (h1 : 1 ≤ i) (hi : i ≤ k) : 2 * siteMax i ≤ rateBase k ^ i := by
  have hr : 0 < rateBase k := Real.rpow_pos_of_pos two_pos _
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM1 := one_le_critIdx k
  have hM : (0 : ℝ) < critIdx k := by exact_mod_cast (by omega : 0 < critIdx k)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.log (invMax (critIdx k)) / (2 * (critIdx k : ℝ)) := ⟨_, rfl⟩
  have hL : Real.log (invMax (critIdx k)) = 2 * (critIdx k : ℝ) * x := by
    rw [hx, mul_div_cancel₀ _ (mul_pos two_pos hM).ne']
  have hx2 : x < Real.log 2 := by
    rw [hx, div_lt_iff₀ (mul_pos two_pos hM)]
    have := log_invMax_lt hM1
    linarith only [this]
  have hcrit : ∀ K : ℕ, 1 ≤ K → K ≤ k / 2 → 2 * (K : ℝ) * x ≤ Real.log (invMax K) := by
    intro K hK1 hK2
    have h := mul_log_invMax_le hK1 hK2
    rw [hL] at h
    refine le_of_mul_le_mul_left ?_ hM
    linarith only [h]
  have hpos : 0 < 2 * siteMax i := mul_pos two_pos (siteMax_pos i)
  rw [← Real.log_le_log_iff hpos (pow_pos hr i), Real.log_pow, log_rateBase, ← hx]
  obtain ⟨K, hK⟩ : ∃ K : ℕ, i = 2 * K ∨ i = 2 * K + 1 := ⟨i / 2, by omega⟩
  have hev : Real.log (2 * evenMax K) = -Real.log (invMax K) := by rw [two_mul_evenMax, Real.log_inv]
  rcases hK with hK | hK
  · have h2 := hcrit K (by omega) (by omega)
    rw [hK, siteMax_two_mul, hev, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h2]
  · have h2 : 2 * (K : ℝ) * x ≤ Real.log (invMax K) + Real.log 2 := by
      rcases Nat.eq_zero_or_pos K with h0 | h0
      · have e : invMax K = 2⁻¹ := by
          rw [h0]
          norm_num [invMax]
        rw [e, Real.log_inv, h0, Nat.cast_zero]
        exact le_of_eq (by ring)
      · have h3 := hcrit K h0 (by omega)
        linarith only [h3, hl]
    have hodd : Real.log (2 * (evenMax K / 4)) = -Real.log (invMax K) - 2 * Real.log 2 := by
      rw [mul_div_assoc', Real.log_div (mul_pos two_pos (evenMax_pos K)).ne' (by norm_num), hev, log_four]
    rw [hK, siteMax_two_mul_add_one, hodd, Nat.cast_add_one, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h2, hx2]

end StrongKDesign.MatchingStrongRelative

end
