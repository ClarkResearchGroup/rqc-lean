import Mathlib
import Designs.Strong.Additive.SecondMoments.Trees.FillStatement

/-!
# The size of the time scales `V_k` with general parameters

Bounds on `treeV D b a k = V_k` (`Designs/Strong/Additive/SecondMoments/Trees/FillStatement.lean`): `V_0 = V_1 = b` and,
for `k ≥ 2`, `V_k = V_{k-1} + min_{1 ≤ m ≤ k-1} (V_{k-m} + a D^m)`. The proofs adapt those of
`Misc/Designs/Architectures/RandomEdges/TreeTime.lean` for `treeU`.

* `treeV_succ_succ_le`, `treeV_succ_succ_eq`: for `j ≤ k`,
  `V_{k+2} ≤ V_{k+1} + V_{k+1-j} + a D^(j+1)`, with equality for some `j ≤ k`.
* `treeV_le_of_m`, `treeV_eq_of_m`: the same with `m = j + 1`: for `1 ≤ m ≤ k - 1`,
  `V_k ≤ V_{k-1} + V_{k-m} + a D^m`, with equality for some such `m` when `k ≥ 2`.
* `le_treeV`, `treeV_le_succ`, `treeV_mono`, `treeV_mono_param`: `b ≤ V_k`, `V_k` is monotone in `k`, and
  monotone in `b` and `a`.
* `treeV_le_two_pow`: `V_k ≤ 2^(k-1) (b + a D)` for `k ≥ 1`.
* `treeV_block`: block step. If `h ≥ 1` and `max (V_h) (a D^r) ≤ T`, then `V_{h+r} ≤ (2r+1) T`.
* `treeV_majorize`: a sequence `u` with `u_1 ≤ c b` and `u_k ≤ c u_{k-1} + c^m u_{k-m} + a D^m`
  (`k ≥ 2`, `1 ≤ m ≤ k-1`, `c ≥ 1`) satisfies `u_k ≤ c^k V_k` for `k ≥ 1`.
* `treeV_le_exp13`: for `D ≥ 2`, `H ≥ 1` and `λ = log D`,
  `V_H ≤ max(b, a D) exp(13 √(λ H log(2 + H/λ)))`.
* `treeV_two_le_treeD`: `2 ≤ treeD q d` for `q ≥ 2`, `q² ≤ d + 1`, so `treeV_le_exp13` applies to `D = treeD q d`.
-/

namespace StrongDesign

open Finset

theorem treeV_zero (D b a : ℝ) : treeV D b a 0 = b := by rw [treeV]

theorem treeV_one (D b a : ℝ) : treeV D b a 1 = b := by rw [treeV]

theorem treeV_succ_succ (D b a : ℝ) (k : ℕ) : treeV D b a (k + 2) = treeV D b a (k + 1)
    + (range (k + 1)).inf' ⟨0, by simp⟩ (fun j => treeV D b a (k + 1 - j) + a * D ^ (j + 1)) := by
  rw [treeV]

/-- Every choice `j ≤ k` (that is `m = j + 1`) bounds `V_{k+2}`. -/
theorem treeV_succ_succ_le (D b a : ℝ) {k j : ℕ} (hj : j ≤ k) :
    treeV D b a (k + 2) ≤ treeV D b a (k + 1) + treeV D b a (k + 1 - j) + a * D ^ (j + 1) := by
  rw [treeV_succ_succ]
  have h : (range (k + 1)).inf' ⟨0, by simp⟩ (fun j => treeV D b a (k + 1 - j) + a * D ^ (j + 1))
      ≤ treeV D b a (k + 1 - j) + a * D ^ (j + 1) :=
    Finset.inf'_le _ (Finset.mem_range.2 (by omega))
  linarith

/-- Some `j ≤ k` attains the minimum. -/
theorem treeV_succ_succ_eq (D b a : ℝ) (k : ℕ) : ∃ j ≤ k,
    treeV D b a (k + 2) = treeV D b a (k + 1) + treeV D b a (k + 1 - j) + a * D ^ (j + 1) := by
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' (s := range (k + 1)) ⟨0, by simp⟩
    (fun j => treeV D b a (k + 1 - j) + a * D ^ (j + 1))
  refine ⟨j, by have := Finset.mem_range.1 hj; omega, ?_⟩
  rw [treeV_succ_succ, he]
  ring

/-- The recursion bound with `m = j + 1`: for `1 ≤ m ≤ k - 1`, `V_k ≤ V_{k-1} + V_{k-m} + a D^m`. -/
theorem treeV_le_of_m (D b a : ℝ) {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k - 1) :
    treeV D b a k ≤ treeV D b a (k - 1) + treeV D b a (k - m) + a * D ^ m := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have e1 : n + 2 - 1 = n + 1 := by omega
  have e2 : n + 2 - (j + 1) = n + 1 - j := by omega
  rw [e1, e2]
  exact treeV_succ_succ_le D b a (by omega)

/-- For `k ≥ 2` some `m` with `1 ≤ m ≤ k - 1` attains the minimum. -/
theorem treeV_eq_of_m (D b a : ℝ) {k : ℕ} (hk : 2 ≤ k) : ∃ m, 1 ≤ m ∧ m ≤ k - 1 ∧
    treeV D b a k = treeV D b a (k - 1) + treeV D b a (k - m) + a * D ^ m := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  obtain ⟨j, hj, he⟩ := treeV_succ_succ_eq D b a n
  refine ⟨j + 1, by omega, by omega, ?_⟩
  have e1 : n + 2 - 1 = n + 1 := by omega
  have e2 : n + 2 - (j + 1) = n + 1 - j := by omega
  rw [e1, e2]
  exact he

theorem le_treeV {D b a : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) : b ≤ treeV D b a k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · rw [treeV_zero]
    · show b ≤ treeV D b a 1
      rw [treeV_one]
    · obtain ⟨j, hj, he⟩ := treeV_succ_succ_eq D b a k
      rw [he]
      have h1 := ih (k + 1) (by omega)
      have h2 := ih (k + 1 - j) (by omega)
      have h3 : 0 ≤ a * D ^ (j + 1) := mul_nonneg ha (pow_nonneg hD _)
      linarith

theorem treeV_le_succ {D b a : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    treeV D b a k ≤ treeV D b a (k + 1) := by
  rcases k with _ | k
  · show treeV D b a 0 ≤ treeV D b a 1
    rw [treeV_zero, treeV_one]
  · obtain ⟨j, _, he⟩ := treeV_succ_succ_eq D b a k
    show treeV D b a (k + 1) ≤ treeV D b a (k + 2)
    rw [he]
    have h2 := le_treeV hD ha hb (k + 1 - j)
    have h3 : 0 ≤ a * D ^ (j + 1) := mul_nonneg ha (pow_nonneg hD _)
    linarith

theorem treeV_mono {D b a : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a) (hb : 0 ≤ b) : Monotone (treeV D b a) :=
  monotone_nat_of_le_succ (treeV_le_succ hD ha hb)

/-- `V_k` is monotone in the base `b` and the cost `a`. -/
theorem treeV_mono_param {D b b' a a' : ℝ} (hD : 0 ≤ D) (hb : b ≤ b') (ha : a ≤ a') (k : ℕ) :
    treeV D b a k ≤ treeV D b' a' k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · rw [treeV_zero, treeV_zero]; exact hb
    · show treeV D b a 1 ≤ treeV D b' a' 1
      rw [treeV_one, treeV_one]; exact hb
    · obtain ⟨j, hj, he⟩ := treeV_succ_succ_eq D b' a' k
      rw [he]
      have h0 := treeV_succ_succ_le D b a hj
      have h1 := ih (k + 1) (by omega)
      have h2 := ih (k + 1 - j) (by omega)
      have h3 : a * D ^ (j + 1) ≤ a' * D ^ (j + 1) := mul_le_mul_of_nonneg_right ha (pow_nonneg hD _)
      linarith

theorem treeV_add_le_two_pow {D b a : ℝ} (n : ℕ) :
    treeV D b a (n + 1) + a * D ≤ 2 ^ n * (b + a * D) := by
  induction n with
  | zero => simp [treeV_one]
  | succ n ih =>
    have h := treeV_succ_succ_le D b a (k := n) (j := 0) (Nat.zero_le _)
    simp only [Nat.sub_zero, zero_add, pow_one] at h
    show treeV D b a (n + 2) + a * D ≤ 2 ^ (n + 1) * (b + a * D)
    have e : (2 : ℝ) ^ (n + 1) * (b + a * D) = 2 * (2 ^ n * (b + a * D)) := by ring
    rw [e]
    linarith

/-- Crude bound (the choice `m = 1` at every level): `V_k ≤ 2^(k-1) (b + a D)`. -/
theorem treeV_le_two_pow {D b a : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a) {k : ℕ} (hk : 1 ≤ k) :
    treeV D b a k ≤ 2 ^ (k - 1) * (b + a * D) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have h := treeV_add_le_two_pow (D := D) (b := b) (a := a) n
  simp only [Nat.add_sub_cancel]
  have : 0 ≤ a * D := mul_nonneg ha hD
  linarith

theorem treeV_block_aux {D b a : ℝ} (hD : 1 ≤ D) (ha : 0 ≤ a) {h r : ℕ} (hh : 1 ≤ h) {T : ℝ}
    (hT : treeV D b a h ≤ T) (hDT : a * D ^ r ≤ T) :
    ∀ i ≤ r, treeV D b a (h + i) ≤ (2 * i + 1) * T := by
  intro i
  induction i with
  | zero => intro _; simpa using hT
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    obtain ⟨k, hk⟩ : ∃ k, h + i = k + 1 := ⟨h + i - 1, by omega⟩
    have h2 := treeV_succ_succ_le D b a (k := k) (j := i) (by omega)
    have e1 : h + (i + 1) = k + 2 := by omega
    have e2 : k + 1 - i = h := by omega
    rw [e2, ← hk] at h2
    rw [e1]
    have h3 : D ^ (i + 1) ≤ D ^ r := pow_le_pow_right₀ hD (by omega)
    have h4 : a * D ^ (i + 1) ≤ a * D ^ r := mul_le_mul_of_nonneg_left h3 ha
    push_cast
    linarith

/-- Block step: if `h ≥ 1` and `max (V_h) (a D^r) ≤ T`, then `V_{h+r} ≤ (2r+1) T`. -/
theorem treeV_block {D b a : ℝ} (hD : 1 ≤ D) (ha : 0 ≤ a) {h r : ℕ} (hh : 1 ≤ h) {T : ℝ}
    (hT : max (treeV D b a h) (a * D ^ r) ≤ T) :
    treeV D b a (h + r) ≤ (2 * r + 1) * T :=
  treeV_block_aux hD ha hh ((le_max_left _ _).trans hT) ((le_max_right _ _).trans hT) r le_rfl

/-- Majorization: a sequence obeying the recursion inequality with a factor `c ≥ 1` is at most `c^k V_k`. -/
theorem treeV_majorize {D b a c : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a) (hc : 1 ≤ c) (u : ℕ → ℝ)
    (h1 : u 1 ≤ c * b)
    (hrec : ∀ k m : ℕ, 2 ≤ k → 1 ≤ m → m ≤ k - 1 →
      u k ≤ c * u (k - 1) + c ^ m * u (k - m) + a * D ^ m) :
    ∀ k : ℕ, 1 ≤ k → u k ≤ c ^ k * treeV D b a k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · obtain rfl : k = 1 := by omega
      rw [treeV_one, pow_one]; exact h1
    · obtain ⟨m, hm1, hmk, he⟩ := treeV_eq_of_m D b a hk2
      have hu := hrec k m hk2 hm1 hmk
      have i1 := ih (k - 1) (by omega) (by omega)
      have i2 := ih (k - m) (by omega) (by omega)
      have hc0 : 0 ≤ c := by linarith
      have p1 : c * u (k - 1) ≤ c ^ k * treeV D b a (k - 1) := by
        have : c ^ k = c * c ^ (k - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [this, mul_assoc]
        exact mul_le_mul_of_nonneg_left i1 hc0
      have p2 : c ^ m * u (k - m) ≤ c ^ k * treeV D b a (k - m) := by
        have : c ^ k = c ^ m * c ^ (k - m) := by
          rw [← pow_add]; congr 1; omega
        rw [this, mul_assoc]
        exact mul_le_mul_of_nonneg_left i2 (pow_nonneg hc0 _)
      have p3 : a * D ^ m ≤ c ^ k * (a * D ^ m) :=
        le_mul_of_one_le_left (mul_nonneg ha (pow_nonneg hD _)) (one_le_pow₀ hc)
      rw [he]
      linarith

/-- Blocks of fixed length `R` started at level `1`: `V_{1+mR} ≤ (4R)^m max(b, a D) D^(R-1)`. -/
theorem treeV_one_add_mul_le {D b a : ℝ} (hD : 1 ≤ D) (ha : 0 ≤ a) (hb : 0 ≤ b) {R : ℕ} (hR : 1 ≤ R)
    (m : ℕ) : treeV D b a (1 + m * R) ≤ (4 * R : ℝ) ^ m * (max b (a * D) * D ^ (R - 1)) := by
  have hD1 : 1 ≤ D ^ (R - 1) := one_le_pow₀ hD
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hM : 0 ≤ max b (a * D) := le_max_of_le_left hb
  have hB : 0 ≤ max b (a * D) * D ^ (R - 1) := mul_nonneg hM (by linarith)
  have hbB : b ≤ max b (a * D) * D ^ (R - 1) :=
    (le_max_left _ _).trans (le_mul_of_one_le_right hM hD1)
  have haB : a * D ^ R ≤ max b (a * D) * D ^ (R - 1) := by
    have e : a * D ^ R = a * D * D ^ (R - 1) := by
      rw [mul_assoc, ← pow_succ']; congr 2; omega
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  induction m with
  | zero =>
    simp only [zero_mul, add_zero, pow_zero, one_mul, treeV_one]
    exact hbB
  | succ m ih =>
    have hpow : 1 ≤ (4 * R : ℝ) ^ m := one_le_pow₀ (by linarith)
    have hTB : max b (a * D) * D ^ (R - 1) ≤ (4 * R : ℝ) ^ m * (max b (a * D) * D ^ (R - 1)) :=
      le_mul_of_one_le_left hB hpow
    have hT0 : 0 ≤ (4 * R : ℝ) ^ m * (max b (a * D) * D ^ (R - 1)) := by linarith
    have hb' := treeV_block hD ha (h := 1 + m * R) (r := R) (by omega) (max_le ih (haB.trans hTB))
    rw [show 1 + (m + 1) * R = 1 + m * R + R by ring, pow_succ]
    calc treeV D b a (1 + m * R + R)
        ≤ (2 * R + 1) * ((4 * R : ℝ) ^ m * (max b (a * D) * D ^ (R - 1))) := hb'
      _ ≤ 4 * R * ((4 * R : ℝ) ^ m * (max b (a * D) * D ^ (R - 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) hT0
      _ = (4 * R : ℝ) ^ m * (4 * R) * (max b (a * D) * D ^ (R - 1)) := by ring

/-- Closed form with the constant `13`: for `D ≥ 2`, `H ≥ 1` and `λ = log D`,
`V_H ≤ max(b, a D) exp(13 √(λ H log(2 + H/λ)))`. -/
theorem treeV_le_exp13 {D b a : ℝ} (hD2 : 2 ≤ D) (ha : 0 ≤ a) (hb : 0 ≤ b) {H : ℕ} (hH : 1 ≤ H) :
    treeV D b a H ≤ max b (a * D) * Real.exp (13 * Real.sqrt (Real.log D * H
      * Real.log (2 + H / Real.log D))) := by
  have hD1 : 1 ≤ D := by linarith
  have hDpos : 0 < D := by linarith
  have hM : 0 ≤ max b (a * D) := le_max_of_le_left hb
  obtain ⟨lam, hlam⟩ : ∃ l, l = Real.log D := ⟨_, rfl⟩
  rw [← hlam]
  have hlam0 : 0.69 < lam := by
    rw [hlam]
    have := Real.log_le_log (by norm_num) hD2
    have := Real.log_two_gt_d9
    linarith
  have hlampos : 0 < lam := by linarith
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
  have hmain := treeV_one_add_mul_le hD1 ha hb hR1 m
  have hexp : (4 * R : ℝ) ^ m * (max b (a * D) * D ^ (R - 1))
      = max b (a * D) * Real.exp ((m : ℝ) * Real.log (4 * R) + ((R - 1 : ℕ) : ℝ) * lam) := by
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by positivity : (0 : ℝ) < 4 * R), hlam, Real.exp_log hDpos]
    ring
  calc treeV D b a H ≤ treeV D b a (1 + m * R) := treeV_mono hDpos.le ha hb hm
    _ ≤ _ := hmain
    _ = _ := hexp
    _ ≤ max b (a * D) * Real.exp (13 * S) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hE) hM

/-- The instance used later: `2 ≤ treeD q d` for `q ≥ 2` and `q² ≤ d + 1`. -/
theorem treeV_two_le_treeD {q d : ℕ} (hq : 2 ≤ q) (hqd : q ^ 2 ≤ d + 1) : 2 ≤ treeD q d := by
  have hq2 : (0 : ℝ) < (q : ℝ) ^ 2 := by
    have : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    exact pow_pos this 2
  unfold treeD
  have h1 : (q : ℝ) ^ 2 ≤ d + 1 := by exact_mod_cast hqd
  have h2 : 1 ≤ ((d : ℝ) + 1) / (q : ℝ) ^ 2 := (one_le_div hq2).mpr h1
  linarith

end StrongDesign
