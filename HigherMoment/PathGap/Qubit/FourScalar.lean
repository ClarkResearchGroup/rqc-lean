import PathGap.Qubit.FourWeights
import RqcLean.Matrix.Projections.SpinTriangle

/-!
# Four qubits: the scalar part of the bound on the pair defect

For a unit vector `v` that is fixed by the Clifford group and has the Casimir eigenvalue `4 C`, the pair defect
`r₀ = ⟨v, ∑ F p F q v⟩` and the defect `h = ⟨v, H v⟩` are integrals of functions of the types `(k, u, v₄)` and of the
joint eigenvalues `(q, x)` of the two operators of a site triangle. `Moments` collects the identities between these
integrals and the restrictions on their supports.

* `Moments.pairs_ge`: if `28 ≤ C`, then `252 ≤ r₀`;
* `Moments.pairs_eq`: if `C < 28`, then `r₀ = 9 C`, and `26 ≤ C` unless `C = 0` (`Moments.le_of_ne_zero`).

For `36 ≤ C ≤ 50` the bound follows from three linear certificates (`Moments.scalar_cert`), for `50 ≤ C` from the
inequality `64 q (x - 1) + (96/5) x ≥ (176/5) q` on the support of `(q, x)`.
-/

open Rqc Finset

noncomputable section

namespace PathGap.Qubit

/-- The possible joint eigenvalues `q = j (j + 1) / 16` and `x` of the two operators of a site triangle. -/
def LocalPair (C q x : ℝ) : Prop :=
  ∃ j : ℕ, q = j * (j + 1) / 16 ∧ 16 * (j : ℝ) + j ^ 2 / 4 ≤ 4 * C ∧
    ((j = 0 ∧ x = 0) ∨ (4 ≤ j ∧ j ≤ 7 ∧ x = q) ∨ (8 ≤ j ∧ x = 3) ∨
      ∃ k : ℕ, j = 2 * k ∧ 4 ≤ k ∧ x = 2 - 2 * legendreZero k)

/-- The identities between the integrals over the entry distribution (weights `w`) and over the joint spectral measure
of the site triangle (weights `ω`). -/
structure Moments {ι κ : Type*} [Fintype ι] [Fintype κ] (C r₀ h : ℝ) (w : ι → ℝ) (k u v₄ : ι → ℕ)
    (ω q x : κ → ℝ) : Prop where
  w_nonneg : ∀ i, 0 ≤ w i
  ω_nonneg : ∀ i, 0 ≤ ω i
  mass : ∑ i, w i = 17
  sum_k : ∑ i, w i * k i = h
  sum_x : ∑ i, ω i * x i = h
  sum_u : ∑ i, w i * u i = C
  sum_q : ∑ i, ω i * q i = C
  pairs : r₀ = 9 * ∑ i, w i * (k i * (k i - 1))
  I1 : ∀ h₀ : ℝ, 2 * h₀ * h - h₀ ^ 2 ≤ 17 * h + 64 * ∑ i, ω i * (x i * (x i - 5 / 4)) + r₀
  I2 : C * h = C + 64 * ∑ i, ω i * (q i * (x i - 1)) + 9 * ∑ i, w i * (u i * (k i - 1))
  I3 : C ^ 2 = 64 * ∑ i, ω i * q i ^ 2 + ∑ i, w i * (9 * (u i : ℝ) ^ 2 - 72 * v₄ i)
  adm : ∀ i, w i ≠ 0 → AdmType C (k i) (u i) (v₄ i)
  loc : ∀ i, ω i ≠ 0 → LocalPair C (q i) (x i)

/-- A weighted sum of a function that is nonnegative on the support is nonnegative. -/
theorem weighted_nonneg {ι : Type*} [Fintype ι] {w f : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, w i ≠ 0 → 0 ≤ f i) :
    0 ≤ ∑ i, w i * f i := sum_nonneg fun i _ => by
  by_cases h : w i = 0
  · rw [h, zero_mul]
  · exact mul_nonneg (hw i) (hf i h)

theorem legendreZero_four : legendreZero 4 = 35 / 128 := by
  rw [legendreZero, show Nat.centralBinom 4 = 70 by decide]; norm_num

theorem legendreZero_five : legendreZero 5 = -(63 / 256) := by
  rw [legendreZero, show Nat.centralBinom 5 = 252 by decide]; norm_num

theorem legendreZero_six : legendreZero 6 = 231 / 1024 := by
  rw [legendreZero, show Nat.centralBinom 6 = 924 by decide]; norm_num

theorem abs_legendreZero_le_of_seven_le {k : ℕ} (hk : 7 ≤ k) : |legendreZero k| ≤ 9 / 40 := by
  induction k, hk using Nat.le_induction with
  | base => rw [abs_legendreZero, show Nat.centralBinom 7 = 3432 by decide]; norm_num
  | succ k _ ih => exact (abs_legendreZero_succ_le k).trans ih

/-- The inequality on the joint eigenvalues of the site triangle that is used for `50 ≤ C`. -/
theorem LocalPair.star {C q x : ℝ} (h : LocalPair C q x) : 176 / 5 * q ≤ 64 * (q * (x - 1)) + 96 / 5 * x := by
  obtain ⟨j, hq, -, hj⟩ := h
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  rcases hj with ⟨rfl, rfl⟩ | ⟨h4, -, rfl⟩ | ⟨-, rfl⟩ | ⟨k, rfl, hk, rfl⟩
  · simp [hq]
  · have : (4 : ℝ) ≤ j := by exact_mod_cast h4
    have h5 : 5 / 4 ≤ x := by rw [hq]; nlinarith
    nlinarith
  · linarith
  · rcases (by omega : k = 4 ∨ k = 5 ∨ k = 6 ∨ 7 ≤ k) with rfl | rfl | rfl | h7
    · rw [legendreZero_four, hq]; norm_num
    · rw [legendreZero_five, hq]; norm_num
    · rw [legendreZero_six, hq]; norm_num
    · have := (abs_le.mp (abs_legendreZero_le_of_seven_le h7)).2
      nlinarith

/-- For `4 C < 185` a joint eigenvalue pair with `x ≠ q` has `j = 8` or `j = 9`, and for `4 C < 206` also `j = 10`. -/
theorem LocalPair.cases {C q x : ℝ} (h : LocalPair C q x) (hC : C ≤ 50) :
    x = q ∨ (q = 9 / 2 ∧ (x = 93 / 64 ∨ x = 3)) ∨ (q = 45 / 8 ∧ x = 3 ∧ 657 / 16 ≤ C) ∨
      (q = 55 / 8 ∧ (x = 319 / 128 ∨ x = 3) ∧ 185 / 4 ≤ C) := by
  obtain ⟨j, hq, hjC, hj⟩ := h
  have hj11 : j < 11 := by
    by_contra hge
    have : (11 : ℝ) ≤ j := by exact_mod_cast not_lt.mp hge
    nlinarith
  rcases hj with ⟨rfl, rfl⟩ | ⟨h4, -, rfl⟩ | ⟨h8, rfl⟩ | ⟨k, rfl, hk, rfl⟩
  · left; simp [hq]
  · left; rfl
  · right
    interval_cases j
    · left; rw [hq]; norm_num
    · right; left; rw [hq]; norm_num at hjC ⊢; linarith
    · right; right; rw [hq]; norm_num at hjC ⊢; linarith
  · right
    rcases (by omega : k = 4 ∨ k = 5) with rfl | rfl
    · left; rw [legendreZero_four, hq]; norm_num
    · right; right; rw [legendreZero_five, hq]; norm_num at hjC ⊢; linarith

namespace Moments

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {C r₀ h : ℝ} {w : ι → ℝ} {k u v₄ : ι → ℕ} {ω q x : κ → ℝ}

/-- The linear certificate: multipliers `γ, l, g, a, b, t, T, h₀` for which two functions are nonnegative on the
supports give a lower bound for `r₀`. -/
theorem scalar_cert (M : Moments C r₀ h w k u v₄ ω q x) (γ l g a b t T h₀ : ℝ) (hγ : 0 ≤ γ)
    (hS : ∀ i, ω i ≠ 0 → 0 ≤ (b - t) * q i + a * x i - 64 * l * (q i * (x i - 1)) - 64 * g * q i ^ 2 -
      γ * (64 * (x i * (x i - 5 / 4)) - (2 * h₀ - 17) * x i))
    (hT : ∀ i, w i ≠ 0 → 0 ≤ (1 - γ) * 9 * (k i * (k i - 1)) - 9 * l * (u i * (k i - 1)) -
      g * (9 * (u i : ℝ) ^ 2 - 72 * v₄ i) - (a - l * C) * k i - (b - g * C + l) * u i - T) :
    17 * T + t * C - γ * h₀ ^ 2 ≤ r₀ := by
  have h1 := weighted_nonneg M.ω_nonneg hS
  have h2 := weighted_nonneg M.w_nonneg hT
  have e1 : ∑ i, ω i * ((b - t) * q i + a * x i - 64 * l * (q i * (x i - 1)) - 64 * g * q i ^ 2 -
      γ * (64 * (x i * (x i - 5 / 4)) - (2 * h₀ - 17) * x i)) = (b - t) * ∑ i, ω i * q i + a * ∑ i, ω i * x i -
      64 * l * ∑ i, ω i * (q i * (x i - 1)) - 64 * g * ∑ i, ω i * q i ^ 2 -
      γ * (64 * ∑ i, ω i * (x i * (x i - 5 / 4)) - (2 * h₀ - 17) * ∑ i, ω i * x i) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, w i * ((1 - γ) * 9 * (k i * (k i - 1)) - 9 * l * (u i * (k i - 1)) -
      g * (9 * (u i : ℝ) ^ 2 - 72 * v₄ i) - (a - l * C) * k i - (b - g * C + l) * u i - T) =
      (1 - γ) * 9 * ∑ i, w i * (k i * (k i - 1)) - 9 * l * ∑ i, w i * (u i * (k i - 1)) -
      g * ∑ i, w i * (9 * (u i : ℝ) ^ 2 - 72 * v₄ i) - (a - l * C) * ∑ i, w i * k i -
      (b - g * C + l) * ∑ i, w i * u i - T * ∑ i, w i := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e1, M.sum_x, M.sum_q] at h1
  rw [e2, M.sum_k, M.sum_u, M.mass] at h2
  have i1 := mul_le_mul_of_nonneg_left (M.I1 h₀) hγ
  have i2 := congrArg (l * ·) M.I2
  have i3 := congrArg (g * ·) M.I3
  have i4 := M.pairs
  have i5 := congrArg (γ * ·) M.pairs
  linarith

/-- The case `36 ≤ C ≤ 39`. -/
theorem ge_of_le_39 (M : Moments C r₀ h w k u v₄ ω q x) (h1 : 36 ≤ C) (h2 : C ≤ 39) : 252 ≤ r₀ := by
  have key := M.scalar_cert 2 (-8) 6 (-1788) (1751 + 10 * C) (-303 + 10 * C) (864 - 24 * C) 30 (by norm_num)
    (fun i hi => by
      rcases (M.loc i hi).cases (by linarith) with e | ⟨e, e' | e'⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩
      · rw [e]; exact le_of_eq (by ring)
      · rw [e, e']; exact le_of_eq (by ring)
      · rw [e, e']; norm_num
      · linarith
      · linarith)
    (fun i hi => by
      rcases (M.adm i hi).le_45 (by linarith) with ⟨e1, e2, e3⟩ | ⟨he, hk, e2, e3⟩
      · rw [e1, e2, e3]; push_cast; linarith
      · rw [e2, e3]
        obtain ⟨r, hr⟩ := he
        have hr7 : r ≤ 7 := by omega
        rw [hr]
        interval_cases r <;> push_cast <;> linarith)
  nlinarith

/-- The case `39 ≤ C ≤ 45`. -/
theorem ge_of_le_45 (M : Moments C r₀ h w k u v₄ ω q x) (h1 : 39 ≤ C) (h2 : C ≤ 45) : 252 ≤ r₀ := by
  have key := M.scalar_cert 2 (-4) 2 (-640) (635 + 2 * C) (-11 + 2 * C) (288 - 8 * C) 31 (by norm_num)
    (fun i hi => by
      rcases (M.loc i hi).cases (by linarith) with e | ⟨e, e' | e'⟩ | ⟨e, e', -⟩ | ⟨-, -, e⟩
      · rw [e]; exact le_of_eq (by ring)
      · rw [e, e']; exact le_of_eq (by ring)
      · rw [e, e']; norm_num
      · rw [e, e']; norm_num
      · linarith)
    (fun i hi => by
      rcases (M.adm i hi).le_45 (by linarith) with ⟨e1, e2, e3⟩ | ⟨he, hk, e2, e3⟩
      · rw [e1, e2, e3]; push_cast; linarith
      · rw [e2, e3]
        obtain ⟨r, hr⟩ := he
        have hr7 : r ≤ 7 := by omega
        rw [hr]
        interval_cases r <;> push_cast <;> linarith)
  nlinarith

/-- The case `45 ≤ C ≤ 50`. -/
theorem ge_of_le_50 (M : Moments C r₀ h w k u v₄ ω q x) (h1 : 45 ≤ C) (h2 : C ≤ 50) : 252 ≤ r₀ := by
  have key := M.scalar_cert 2 (-12 / 5) (2 / 5) (-916 / 5) (132 + 2 / 5 * C) (246 / 5 + 2 / 5 * C)
    (174 - 24 / 5 * C) 32 (by norm_num)
    (fun i hi => by
      rcases (M.loc i hi).cases (by linarith) with e | ⟨e, e' | e'⟩ | ⟨e, e', -⟩ | ⟨e, e' | e', -⟩
      · rw [e]; exact le_of_eq (by ring)
      · rw [e, e']; norm_num
      · rw [e, e']; norm_num
      · rw [e, e']; norm_num
      · rw [e, e']; norm_num
      · rw [e, e']; norm_num)
    (fun i hi => by
      rcases (M.adm i hi).le_50 (by linarith) with (⟨e1, e2, e3⟩ | ⟨he, hk, e2, e3⟩) | hmid
      · rw [e1, e2, e3]; push_cast; linarith
      · rw [e2, e3]
        obtain ⟨r, hr⟩ := he
        have hr7 : r ≤ 7 := by omega
        rw [hr]
        interval_cases r <;> push_cast <;> linarith
      · rcases hmid with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
          rw [e1, e2, e3] <;> push_cast <;> linarith)
  nlinarith

/-- The lower bound for the defect `h` that is used for `50 ≤ C`. -/
theorem defect_ge (M : Moments C r₀ h w k u v₄ ω q x) :
    181 / 5 * C + 9 * ∑ i, w i * (u i * (k i - 1) : ℝ) ≤ (C + 96 / 5) * h := by
  have h1 := weighted_nonneg (f := fun i => 64 * (q i * (x i - 1)) + 96 / 5 * x i - 176 / 5 * q i) M.ω_nonneg
    fun i hi => sub_nonneg.mpr (M.loc i hi).star
  have e1 : ∑ i, ω i * (64 * (q i * (x i - 1)) + 96 / 5 * x i - 176 / 5 * q i) =
      64 * ∑ i, ω i * (q i * (x i - 1)) + 96 / 5 * ∑ i, ω i * x i - 176 / 5 * ∑ i, ω i * q i := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e1, M.sum_x, M.sum_q] at h1
  have := M.I2
  linarith

/-- The case `50 ≤ C ≤ 66`. -/
theorem ge_of_le_66 (M : Moments C r₀ h w k u v₄ ω q x) (h1 : 50 ≤ C) (h2 : C ≤ 66) : 252 ≤ r₀ := by
  have hT := weighted_nonneg (f := fun i => 83 * 9 * (k i * (k i - 1) : ℝ) - 45 * ((C + 96 / 5) * k i -
      9 * (u i * (k i - 1)) + 9 * u i - (2 * C + 26 / 5))) M.w_nonneg fun i hi => by
    have A := M.adm i hi
    rcases (by omega : k i = 0 ∨ k i = 1 ∨ k i = 2 ∨ 3 ≤ k i) with e | e | e | e
    · rw [A.zero e, e]; push_cast; linarith
    · rw [A.lt_80 (by linarith) e, e]; push_cast; linarith
    · rw [e]; push_cast; linarith
    · have hu : (k i : ℝ) ≤ u i := by exact_mod_cast A.le
      have hk : (3 : ℝ) ≤ k i := by exact_mod_cast e
      have h3 : 0 ≤ ((u i : ℝ) - k i) * (k i - 2) := mul_nonneg (by linarith) (by linarith)
      have h4 : 0 ≤ ((k i : ℝ) - 2) * (1152 * k i - 117 - 45 * C) := mul_nonneg (by linarith) (by linarith)
      linarith
  have e1 : ∑ i, w i * (83 * 9 * (k i * (k i - 1) : ℝ) - 45 * ((C + 96 / 5) * k i -
      9 * (u i * (k i - 1)) + 9 * u i - (2 * C + 26 / 5))) = 83 * 9 * ∑ i, w i * (k i * (k i - 1) : ℝ) -
      45 * ((C + 96 / 5) * ∑ i, w i * k i - 9 * ∑ i, w i * (u i * (k i - 1) : ℝ) + 9 * ∑ i, w i * u i -
        (2 * C + 26 / 5) * ∑ i, w i) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e1, M.sum_k, M.sum_u, M.mass] at hT
  have := M.defect_ge
  have := M.pairs
  linarith

/-- The case `66 ≤ C`. -/
theorem ge_of_ge_66 (M : Moments C r₀ h w k u v₄ ω q x) (h1 : 66 ≤ C) : 252 ≤ r₀ := by
  have hT := weighted_nonneg (f := fun i => (C + 6 / 5) * 9 * (k i * (k i - 1) : ℝ) - 18 * ((C + 96 / 5) * k i -
      (C + 96 / 5) - 9 * (u i * (k i - 1)))) M.w_nonneg fun i hi => by
    have A := M.adm i hi
    rcases (by omega : k i = 0 ∨ k i = 1 ∨ 2 ≤ k i) with e | e | e
    · rw [A.zero e, e]; push_cast; linarith
    · rw [e]; push_cast; linarith
    · have hu : (k i : ℝ) ≤ u i := by exact_mod_cast A.le
      have hk : (2 : ℝ) ≤ k i := by exact_mod_cast e
      have h3 : 0 ≤ ((u i : ℝ) - 2) * (k i - 1) := mul_nonneg (by linarith) (by linarith)
      have h4 : 0 ≤ (((k i : ℝ) - 2) * (k i - 1)) * (C + 6 / 5) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
  have e1 : ∑ i, w i * ((C + 6 / 5) * 9 * (k i * (k i - 1) : ℝ) - 18 * ((C + 96 / 5) * k i -
      (C + 96 / 5) - 9 * (u i * (k i - 1)))) = (C + 6 / 5) * 9 * ∑ i, w i * (k i * (k i - 1) : ℝ) -
      18 * ((C + 96 / 5) * ∑ i, w i * k i - (C + 96 / 5) * ∑ i, w i -
        9 * ∑ i, w i * (u i * (k i - 1) : ℝ)) := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e1, M.sum_k, M.mass] at hT
  have h2 := M.defect_ge
  have h3 : (C + 6 / 5) * r₀ = (C + 6 / 5) * 9 * ∑ i, w i * (k i * (k i - 1) : ℝ) := by rw [M.pairs]; ring
  refine le_of_mul_le_mul_left (?_ : (C + 6 / 5) * 252 ≤ (C + 6 / 5) * r₀) (by linarith)
  linarith

/-- The case `28 ≤ C ≤ 36`. -/
theorem ge_of_lt_36 (M : Moments C r₀ h w k u v₄ ω q x) (h1 : 28 ≤ C) (h2 : C < 36) : 252 ≤ r₀ := by
  have hT := weighted_nonneg (f := fun i => (k i * (k i - 1) : ℝ) - u i) M.w_nonneg fun i hi => by
    obtain ⟨⟨r, hr⟩, e⟩ := (M.adm i hi).lt_36 h2
    rw [e]
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · rw [hr]; norm_num
    · have : (2 : ℝ) ≤ k i := by exact_mod_cast (by omega : 2 ≤ k i)
      nlinarith
  simp only [mul_sub (w _), sum_sub_distrib, M.sum_u] at hT
  have := M.pairs
  linarith

/-- The pair defect is at least `252` if `28 ≤ C`. -/
theorem pairs_ge (M : Moments C r₀ h w k u v₄ ω q x) (hC : 28 ≤ C) : 252 ≤ r₀ := by
  rcases lt_or_ge C 36 with h1 | h1
  · exact M.ge_of_lt_36 hC h1
  rcases le_total C 39 with h2 | h2
  · exact M.ge_of_le_39 h1 h2
  rcases le_total C 45 with h3 | h3
  · exact M.ge_of_le_45 h2 h3
  rcases le_total C 50 with h4 | h4
  · exact M.ge_of_le_50 h3 h4
  rcases le_total C 66 with h5 | h5
  · exact M.ge_of_le_66 h4 h5
  · exact M.ge_of_ge_66 h5

/-- The pair defect is `9 C` if `C < 28`. -/
theorem pairs_eq (M : Moments C r₀ h w k u v₄ ω q x) (hC : C < 28) : r₀ = 9 * C := by
  rw [M.pairs, ← M.sum_u]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : w i = 0
  · rw [hi, zero_mul, zero_mul]
  · obtain ⟨e | e, e'⟩ := (M.adm i hi).lt_28 hC <;> rw [e', e] <;> norm_num

/-- The Casimir eigenvalue is `0` or at least `4 · 26`. -/
theorem le_of_ne_zero (M : Moments C r₀ h w k u v₄ ω q x) (hC : C ≠ 0) : 26 ≤ C := by
  rw [← M.sum_u] at hC
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hC
  exact (M.adm i (left_ne_zero_of_mul hi)).low fun h0 => right_ne_zero_of_mul hi (by rw [h0, Nat.cast_zero])

end Moments

end PathGap.Qubit

end
