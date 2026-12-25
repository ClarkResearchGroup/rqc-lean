import Mathlib
import Designs.Strong.Additive.SecondMoments.Trees.FillStatement

/-!
# The size of the time scales `U_k` of the tree fill-time bound

Proposition 2 of `Notes/13_12_tree_upper_bound_proof.tex`, for `treeU q d k = U_k` and `treeD q d = D`
(`Designs/Strong/Additive/SecondMoments/Trees/FillStatement.lean`).

* `treeU_one`, `treeU_succ_succ_le`, `treeU_succ_succ_eq`: `U_1 = d`; for `j ≤ k`,
  `U_{k+2} ≤ U_{k+1} + U_{k+1-j} + 20 d D^j + 2`, with equality for some `j ≤ k`.
* `one_le_treeD`, `le_treeU`, `treeU_le_succ`, `treeU_mono`: `1 ≤ D`, `d ≤ U_k`, and `U_k` is monotone.
* `treeU_le_two_pow`: `U_k ≤ 2^(k-1) (21 d + 2)` for `k ≥ 1`.
* `treeU_block`, `treeU_block_of_le`, `treeU_block_four`: block step. If `h ≥ 1`, `U_h ≤ T` and
  `20 d D^(r-1) ≤ T`, then `U_{h+r} ≤ (2r+1) T + 2r`; this is `≤ (2r+2) T` when `2r ≤ T`, and `≤ 4 r T` when
  `d ≥ 1`, `r ≥ 1`.
* `treeU_le_exp13`, `treeU_le_exp`: for `q ≥ 2`, `q² ≤ d + 1`, `d ≥ 1`, `H ≥ 1` and `λ = log D`,
  `U_H ≤ 20 d exp(13 √(λ H log(2 + H/λ)))`, hence also with the constant `55` of the note.

The closed form is proved with blocks of one fixed length `R = ⌈√(H log(2 + H/λ)/λ)⌉` started at level `1`
(`treeU_one_add_mul_le`: `U_{1+mR} ≤ (4R)^m · 20 d D^(R-1)`), instead of the adaptive block lengths of the note.
-/

namespace StrongDesign

open Finset

theorem treeU_zero (q d : ℕ) : treeU q d 0 = d := by rw [treeU]

theorem treeU_one (q d : ℕ) : treeU q d 1 = d := by rw [treeU]

theorem treeU_succ_succ (q d k : ℕ) : treeU q d (k + 2) = treeU q d (k + 1)
    + (range (k + 1)).inf' ⟨0, by simp⟩
        (fun j => treeU q d (k + 1 - j) + 20 * d * treeD q d ^ j) + 2 := by
  rw [treeU]

/-- Every choice `j ≤ k` (that is `m = j + 1`) bounds `U_{k+2}`. -/
theorem treeU_succ_succ_le (q d : ℕ) {k j : ℕ} (hj : j ≤ k) :
    treeU q d (k + 2) ≤ treeU q d (k + 1) + treeU q d (k + 1 - j) + 20 * d * treeD q d ^ j + 2 := by
  rw [treeU_succ_succ]
  have h : (range (k + 1)).inf' ⟨0, by simp⟩
      (fun j => treeU q d (k + 1 - j) + 20 * d * treeD q d ^ j)
      ≤ treeU q d (k + 1 - j) + 20 * d * treeD q d ^ j :=
    Finset.inf'_le _ (Finset.mem_range.2 (by omega))
  linarith

/-- Some `j ≤ k` attains the minimum. -/
theorem treeU_succ_succ_eq (q d k : ℕ) : ∃ j ≤ k,
    treeU q d (k + 2) = treeU q d (k + 1) + treeU q d (k + 1 - j) + 20 * d * treeD q d ^ j + 2 := by
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' (s := range (k + 1)) ⟨0, by simp⟩
    (fun j => treeU q d (k + 1 - j) + 20 * d * treeD q d ^ j)
  refine ⟨j, by have := Finset.mem_range.1 hj; omega, ?_⟩
  rw [treeU_succ_succ, he]
  ring

theorem one_le_treeD (q d : ℕ) : 1 ≤ treeD q d := by
  unfold treeD
  have : 0 ≤ ((d : ℝ) + 1) / (q : ℝ) ^ 2 := by positivity
  linarith

theorem treeD_pos (q d : ℕ) : 0 < treeD q d := by linarith [one_le_treeD q d]

theorem treeU_inf'_nonneg (q d k : ℕ) (h : ∀ i ≤ k + 1, (d : ℝ) ≤ treeU q d i) :
    0 ≤ (range (k + 1)).inf' ⟨0, by simp⟩
      (fun j => treeU q d (k + 1 - j) + 20 * d * treeD q d ^ j) := by
  apply Finset.le_inf'
  intro j _
  have h1 := h (k + 1 - j) (by omega)
  have h2 : 0 ≤ 20 * (d : ℝ) * treeD q d ^ j :=
    mul_nonneg (by positivity) (pow_nonneg (treeD_pos q d).le _)
  have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith

theorem le_treeU (q d : ℕ) (k : ℕ) : (d : ℝ) ≤ treeU q d k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · rw [treeU_zero]
    · show (d : ℝ) ≤ treeU q d 1
      rw [treeU_one]
    · show (d : ℝ) ≤ treeU q d (k + 2)
      rw [treeU_succ_succ]
      have h0 := treeU_inf'_nonneg q d k (fun i hi => ih i (by omega))
      have h1 := ih (k + 1) (by omega)
      linarith

theorem treeU_le_succ (q d k : ℕ) : treeU q d k ≤ treeU q d (k + 1) := by
  rcases k with _ | k
  · show treeU q d 0 ≤ treeU q d 1
    rw [treeU_zero, treeU_one]
  · show treeU q d (k + 1) ≤ treeU q d (k + 2)
    rw [treeU_succ_succ q d k]
    have := treeU_inf'_nonneg q d k (fun i _ => le_treeU q d i)
    linarith

theorem treeU_mono (q d : ℕ) : Monotone (treeU q d) :=
  monotone_nat_of_le_succ (treeU_le_succ q d)

theorem treeU_add_le_two_pow (q d n : ℕ) :
    treeU q d (n + 1) + 20 * d + 2 ≤ 2 ^ n * (21 * d + 2) := by
  induction n with
  | zero =>
    simp only [zero_add, pow_zero, one_mul, treeU_one]
    linarith
  | succ n ih =>
    have h := treeU_succ_succ_le q d (k := n) (j := 0) (Nat.zero_le _)
    simp only [Nat.sub_zero, pow_zero, mul_one] at h
    show treeU q d (n + 2) + 20 * d + 2 ≤ 2 ^ (n + 1) * (21 * d + 2)
    have e : (2 : ℝ) ^ (n + 1) * (21 * d + 2) = 2 * (2 ^ n * (21 * d + 2)) := by ring
    rw [e]
    linarith

theorem treeU_le_two_pow (q d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    treeU q d k ≤ 2 ^ (k - 1) * (21 * d + 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have h := treeU_add_le_two_pow q d n
  simp only [Nat.add_sub_cancel]
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith

theorem treeU_block_aux (q d : ℕ) {h r : ℕ} (hh : 1 ≤ h) {T : ℝ} (hT : treeU q d h ≤ T)
    (hD : 20 * d * treeD q d ^ (r - 1) ≤ T) :
    ∀ i ≤ r, treeU q d (h + i) ≤ (2 * i + 1) * T + 2 * i := by
  intro i
  induction i with
  | zero => intro _; simpa using hT
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    obtain ⟨k, hk⟩ : ∃ k, h + i = k + 1 := ⟨h + i - 1, by omega⟩
    have h2 := treeU_succ_succ_le q d (k := k) (j := i) (by omega)
    have e1 : h + (i + 1) = k + 2 := by omega
    have e2 : k + 1 - i = h := by omega
    rw [e2, ← hk] at h2
    rw [e1]
    have h3 : treeD q d ^ i ≤ treeD q d ^ (r - 1) :=
      pow_le_pow_right₀ (one_le_treeD q d) (by omega)
    have h4 : 20 * (d : ℝ) * treeD q d ^ i ≤ 20 * d * treeD q d ^ (r - 1) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    push_cast
    linarith

/-- Block step: `r` levels above `h` cost at most a factor `2r + 1` plus `2r`. -/
theorem treeU_block (q d : ℕ) {h r : ℕ} (hh : 1 ≤ h) {T : ℝ} (hT : treeU q d h ≤ T)
    (hD : 20 * d * treeD q d ^ (r - 1) ≤ T) :
    treeU q d (h + r) ≤ (2 * r + 1) * T + 2 * r :=
  treeU_block_aux q d hh hT hD r le_rfl

theorem treeU_block_of_le (q d : ℕ) {h r : ℕ} (hh : 1 ≤ h) {T : ℝ} (hT : treeU q d h ≤ T)
    (hD : 20 * d * treeD q d ^ (r - 1) ≤ T) (hrT : 2 * (r : ℝ) ≤ T) :
    treeU q d (h + r) ≤ (2 * r + 2) * T := by
  have := treeU_block q d hh hT hD
  linarith

theorem treeU_block_four (q d : ℕ) (hd : 1 ≤ d) {h r : ℕ} (hh : 1 ≤ h) (hr : 1 ≤ r) {T : ℝ}
    (hT : treeU q d h ≤ T) (hD : 20 * d * treeD q d ^ (r - 1) ≤ T) :
    treeU q d (h + r) ≤ 4 * r * T := by
  have hb := treeU_block q d hh hT hD
  have hD1 : 1 ≤ treeD q d ^ (r - 1) := one_le_pow₀ (one_le_treeD q d)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : (1 : ℝ) ≤ d * treeD q d ^ (r - 1) := by nlinarith
  have hT2 : 20 ≤ T := by linarith
  nlinarith [mul_nonneg (sub_nonneg.2 hr') (sub_nonneg.2 hT2)]

/-- Blocks of fixed length `R` started at level `1`. -/
theorem treeU_one_add_mul_le (q d : ℕ) (hd : 1 ≤ d) {R : ℕ} (hR : 1 ≤ R) (m : ℕ) :
    treeU q d (1 + m * R) ≤ (4 * R : ℝ) ^ m * (20 * d * treeD q d ^ (R - 1)) := by
  have hD1 : 1 ≤ treeD q d ^ (R - 1) := one_le_pow₀ (one_le_treeD q d)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hB : 0 ≤ 20 * (d : ℝ) * treeD q d ^ (R - 1) :=
    mul_nonneg (by positivity) (pow_nonneg (treeD_pos q d).le _)
  induction m with
  | zero =>
    simp only [zero_mul, add_zero, pow_zero, one_mul, treeU_one]
    nlinarith
  | succ m ih =>
    have hpow : 1 ≤ (4 * R : ℝ) ^ m := one_le_pow₀ (by linarith)
    have hTB : 20 * (d : ℝ) * treeD q d ^ (R - 1) ≤
        (4 * R : ℝ) ^ m * (20 * d * treeD q d ^ (R - 1)) := le_mul_of_one_le_left hB hpow
    have hb := treeU_block_four q d hd (h := 1 + m * R) (r := R) (by omega) hR ih hTB
    rw [show 1 + (m + 1) * R = 1 + m * R + R by ring, pow_succ]
    calc treeU q d (1 + m * R + R)
        ≤ 4 * R * ((4 * R : ℝ) ^ m * (20 * d * treeD q d ^ (R - 1))) := hb
      _ = (4 * R : ℝ) ^ m * (4 * R) * (20 * d * treeD q d ^ (R - 1)) := by ring

/-- Closed form of Proposition 2 with the constant `13`. -/
theorem treeU_le_exp13 (q d H : ℕ) (hq : 2 ≤ q) (hqd : q ^ 2 ≤ d + 1) (hd : 1 ≤ d) (hH : 1 ≤ H) :
    treeU q d H ≤ 20 * d * Real.exp (13 * Real.sqrt (Real.log (treeD q d) * H
      * Real.log (2 + H / Real.log (treeD q d)))) := by
  obtain ⟨lam, hlam⟩ : ∃ l, l = Real.log (treeD q d) := ⟨_, rfl⟩
  rw [← hlam]
  -- `D ≥ 2`, so `λ ≥ log 2`
  have hq2 : (0 : ℝ) < (q : ℝ) ^ 2 := by
    have : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    exact pow_pos this 2
  have hD2 : 2 ≤ treeD q d := by
    unfold treeD
    have h1 : (q : ℝ) ^ 2 ≤ d + 1 := by exact_mod_cast hqd
    have h2 : 1 ≤ ((d : ℝ) + 1) / (q : ℝ) ^ 2 := (one_le_div hq2).mpr h1
    linarith
  have hlam0 : 0.69 < lam := by
    rw [hlam]
    have := Real.log_le_log (by norm_num) hD2
    have := Real.log_two_gt_d9
    linarith
  have hlampos : 0 < lam := by linarith
  have hlamne : lam ≠ 0 := hlampos.ne'
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  -- `y = H/λ`, `ℓ = log(2 + y)`, `S = √(λ H ℓ)`
  obtain ⟨y, hy⟩ : ∃ y, y = (H : ℝ) / lam := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log (2 + y) := ⟨_, rfl⟩
  rw [← hy, ← hl]
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hlpos : 0 < l := by rw [hl]; exact Real.log_pos (by linarith)
  have hl1 : l ≤ 1 + y := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 + y)
    rw [hl]; linarith
  have hlamy : lam * y = H := by rw [hy]; field_simp
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sqrt (lam * H * l) := ⟨_, rfl⟩
  rw [← hS]
  have hS2 : S ^ 2 = lam * H * l := by rw [hS]; exact Real.sq_sqrt (by positivity)
  have hSpos : 0 < S := by rw [hS]; exact Real.sqrt_pos.2 (by positivity)
  -- `S ≤ H + λ`
  have hSle : S ≤ H + lam := by
    have h1 : lam * H * l ≤ (H + lam) ^ 2 := by
      have : lam * H * l ≤ lam * H * (1 + y) :=
        mul_le_mul_of_nonneg_left hl1 (by positivity)
      have e : lam * H * (1 + y) = lam * H + H * H := by linear_combination (H : ℝ) * hlamy
      nlinarith
    rw [hS]
    calc Real.sqrt (lam * H * l) ≤ Real.sqrt ((H + lam) ^ 2) := Real.sqrt_le_sqrt h1
      _ = H + lam := Real.sqrt_sq (by positivity)
  -- `ℓ ≤ 3 S`
  have hl3 : l ≤ 3 * S := by
    have hyH : y ≤ 1.5 * H := by
      rw [hy, div_le_iff₀ hlampos]; nlinarith
    have h1 : l ≤ 5 * lam * H := by nlinarith
    have h2 : l ^ 2 ≤ 5 * S ^ 2 := by
      rw [hS2]; nlinarith
    nlinarith
  -- the block length `R`
  obtain ⟨R, hRdef⟩ : ∃ R, R = ⌈S / lam⌉₊ := ⟨_, rfl⟩
  have hSl : 0 < S / lam := div_pos hSpos hlampos
  have hRge : S / lam ≤ R := by rw [hRdef]; exact Nat.le_ceil _
  have hRlt : (R : ℝ) < S / lam + 1 := by rw [hRdef]; exact Nat.ceil_lt_add_one hSl.le
  have hR1 : 1 ≤ R := by
    rw [hRdef]; exact Nat.succ_le_of_lt (Nat.ceil_pos.2 hSl)
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hSlam : S / lam * lam = S := div_mul_cancel₀ S hlampos.ne'
  -- `(R - 1) λ ≤ S`
  have hA : (((R - 1 : ℕ) : ℝ)) * lam ≤ S := by
    rw [Nat.cast_sub hR1, Nat.cast_one]
    have : ((R : ℝ) - 1) * lam ≤ S / lam * lam :=
      mul_le_mul_of_nonneg_right (by linarith) hlampos.le
    linarith
  -- `log (4R) ≤ 3 ℓ`
  have hlog4R0 : 0 ≤ Real.log (4 * R) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    linarith)
  have hlog4R : Real.log (4 * R) ≤ 3 * l := by
    have h1 : S / lam ≤ y + 1 := by
      rw [div_le_iff₀ hlampos]; nlinarith
    have h2 : (4 * R : ℝ) ≤ (2 + y) ^ 3 := by
      nlinarith [mul_nonneg hy0 hy0, mul_nonneg (mul_nonneg hy0 hy0) hy0]
    calc Real.log (4 * R) ≤ Real.log ((2 + y) ^ 3) := Real.log_le_log (by positivity) h2
      _ = 3 * l := by rw [Real.log_pow, hl]; push_cast; ring
  -- `(H/R) ℓ ≤ S`
  have hHR : (H : ℝ) / R * l ≤ S := by
    have h1 : S * (S / lam) = H * l := by
      have : S * (S / lam) = S ^ 2 / lam := by ring
      rw [this, hS2]; field_simp
    have h2 : (H : ℝ) * l ≤ S * R := by
      rw [← h1]; exact mul_le_mul_of_nonneg_left hRge hSpos.le
    rw [div_mul_eq_mul_div, div_le_iff₀ hRpos]
    linarith
  -- the number of blocks `m`
  obtain ⟨m, hmdef⟩ : ∃ m, m = H / R + 1 := ⟨_, rfl⟩
  have hm : H ≤ 1 + m * R := by
    have e1 := Nat.div_add_mod H R
    have e2 := Nat.mod_lt H (by omega : 0 < R)
    have e3 : (H / R + 1) * R = R * (H / R) + R := by ring
    rw [hmdef, e3]
    omega
  have hmR : (m : ℝ) ≤ H / R + 1 := by
    rw [hmdef]; push_cast
    linarith [Nat.cast_div_le (α := ℝ) (m := H) (n := R)]
  -- the exponent
  have hE : (m : ℝ) * Real.log (4 * R) + ((R - 1 : ℕ) : ℝ) * lam ≤ 13 * S := by
    have h1 : (m : ℝ) * Real.log (4 * R) ≤ (H / R + 1) * Real.log (4 * R) :=
      mul_le_mul_of_nonneg_right hmR hlog4R0
    have h2 : ((H : ℝ) / R + 1) * Real.log (4 * R) ≤ (H / R + 1) * (3 * l) :=
      mul_le_mul_of_nonneg_left hlog4R (by positivity)
    nlinarith
  -- assemble
  have hmain := treeU_one_add_mul_le q d hd hR1 m
  have hexp : (4 * R : ℝ) ^ m * (20 * d * treeD q d ^ (R - 1))
      = 20 * d * Real.exp ((m : ℝ) * Real.log (4 * R) + ((R - 1 : ℕ) : ℝ) * lam) := by
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by positivity : (0 : ℝ) < 4 * R), hlam,
      Real.exp_log (treeD_pos q d)]
    ring
  calc treeU q d H ≤ treeU q d (1 + m * R) := treeU_mono q d hm
    _ ≤ _ := hmain
    _ = _ := hexp
    _ ≤ 20 * d * Real.exp (13 * S) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hE) (by positivity)

/-- Closed form of Proposition 2: `U_H ≤ 20 d exp(55 √(λ H log(2 + H/λ)))` with `λ = log D`. -/
theorem treeU_le_exp (q d H : ℕ) (hq : 2 ≤ q) (hqd : q ^ 2 ≤ d + 1) (hd : 1 ≤ d) (hH : 1 ≤ H) :
    treeU q d H ≤ 20 * d * Real.exp (55 * Real.sqrt (Real.log (treeD q d) * H
      * Real.log (2 + H / Real.log (treeD q d)))) := by
  refine (treeU_le_exp13 q d H hq hqd hd hH).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  have := Real.sqrt_nonneg (Real.log (treeD q d) * H * Real.log (2 + H / Real.log (treeD q d)))
  linarith

end StrongDesign
