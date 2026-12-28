import Designs.Weak.Relative.HigherMoments.Matchings.CopyRecursion
import Designs.Weak.Relative.HigherMoments.Matchings.Proof

/-!
# Weak relative-error `k`-designs from `O(k + log n)` random matchings

`relMatchingRate` needs a number of layers with the summands `k min(L, n)` and `L log n`, where `L = log (2 k)`. This file
removes the factor `L` for `k^8 ≤ q^n`.

## Main results

* `hsN_partCE_matchOut_flat`: after `O(log n)` further layers the bound `exp (b + a crossPot P)` becomes `exp (b + 1)`,
  for all partitions `P`.
* **`exists_hsN_matchOut_le`**: there are `a ≤ C (k + log n)` layers after which the squared norm of a PSD matrix is at
  most twice its squared norm after the global Haar twirl. `C` depends on `q` only.
* **`relMatchingLinear : RelMatchingLinear`**.

**Proof idea.** The recursion in the number of copies (`hsN_partCE_matchOut_le_of_profile`) gives the bound
`exp (C₁ k + a crossPot P)` after `O(k + log n)` layers. Further `O(log n)` layers remove the potential from the exponent.
The iteration for a single scale (`singlesP_le_of_start`) starts from the bound `exp (C₁ k + 1)` and needs `O(k + log n)`
layers. The last `O(k)` layers replace the twirls of the single sites (`hsN_matchOut_succ_le`).
-/

open Finset
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign scheduleLaw)

variable {n q : ℕ}

/-! ## The potential is removed from the exponent -/

/-- After `i` further layers the weight of the potential is smaller by the factor `(1 - 1/40000)^i`, and the constant in
the exponent grows by at most `1/10000`. -/
theorem hsN_partCE_matchOut_decay (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q) (hn : 1 ≤ n)
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (s : ℕ) {b N : ℝ} (hN : 0 < N)
    (h : ∀ P, ValidP P →
      hsN (partCE t α P (matchOut t 0 α n s Y)) ≤ Real.exp (b + 1 / 200000 * crossPot P) * N) (i : ℕ) :
    ∀ P, ValidP P → hsN (partCE t α P (matchOut t 0 α n (s + i) Y)) ≤
      Real.exp (b + 1 / 10000 * (1 - (1 - 1 / 40000) ^ i) + 1 / 200000 * (1 - 1 / 40000) ^ i * crossPot P) * N := by
  induction i with
  | zero =>
    intro P hP
    rw [pow_zero, sub_self, mul_zero, add_zero, mul_one, add_zero]
    exact h P hP
  | succ i ih =>
    intro P hP
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (1 - 1 / 40000) ^ i := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by
      rw [hx]
      exact pow_nonneg (by norm_num) i
    have hx1 : x ≤ 1 := by
      rw [hx]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    rw [← hx] at ih
    have h1 := hsN_partCE_matchOut_succ_le t α hq hn Y (s + i) (by linarith only [hx0] : 0 ≤ 1 / 200000 * x)
      (by linarith only [hx1]) hN ih hP
    refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hN.le)
    have h2 := mul_le_mul_of_nonneg_left (crossPot_le hP hn) hx0
    rw [pow_succ, ← hx]
    linarith only [h2]

/-- After `i ≥ 40000 log n` further layers the bound no longer depends on the partition. -/
theorem hsN_partCE_matchOut_flat (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q) (hn : 1 ≤ n)
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (s : ℕ) {b N : ℝ} (hN : 0 < N)
    (h : ∀ P, ValidP P →
      hsN (partCE t α P (matchOut t 0 α n s Y)) ≤ Real.exp (b + 1 / 200000 * crossPot P) * N) {i : ℕ}
    (hi : 40000 * Real.log n ≤ i) {P : List (Finset (Fin n))} (hP : ValidP P) :
    hsN (partCE t α P (matchOut t 0 α n (s + i) Y)) ≤ Real.exp (b + 1) * N := by
  refine (hsN_partCE_matchOut_decay t α hq hn Y s hN h i P hP).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hN.le)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn1]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (1 - 1 / 40000) ^ i := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact pow_nonneg (by norm_num) i
  have hxn : x * n ≤ 1 := by
    have h1 : x ≤ Real.exp (-Real.log n) := by
      rw [hx]
      refine iter_pow_le (by norm_num) (by norm_num) ?_
      rw [div_le_iff₀ (by norm_num)]
      linarith only [hi]
    rw [Real.exp_neg, Real.exp_log hn0] at h1
    calc x * n ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_right h1 hn0.le
      _ = 1 := inv_mul_cancel₀ hn0.ne'
  have hψ : crossPot P ≤ 22 * n := by linarith only [crossPot_le hP hn, sepRho_le P, hn1]
  have h2 := mul_le_mul_of_nonneg_left hψ hx0
  rw [← hx]
  linarith only [h2, hxn, hx0]

/-! ## The number of layers -/

/-- The number of layers for one copy in the recursion. -/
def linJ (q : ℕ) : ℕ := ⌈2 * dropC q / gainK⌉₊

theorem linJ_spec (q : ℕ) : 2 * dropC q ≤ gainK * linJ q := by
  have h : 2 * dropC q / gainK ≤ linJ q := Nat.le_ceil _
  rw [div_le_iff₀ gainK_pos] at h
  linarith only [h]

/-- **A start of the recursion.** There are `E` and `L ≤ J (k + 2 log n) + 16 k log q / κ + 1` that satisfy the hypotheses
of `hsN_partCE_matchOut_le_of_profile`. -/
theorem exists_linProfile (q k J : ℕ) (hn : 4 ≤ n) :
    ∃ E L : ℕ, 4 * 2 ^ E ≤ n ∧ 2 * n * k * Real.log q ≤ profH k J E L ∧
      (L : ℝ) ≤ J * (k + 2 * Real.log n) + 16 * k * Real.log q / gainK + 1 := by
  obtain ⟨E, hE⟩ : ∃ E, E = Nat.log 2 (n / 4) := ⟨_, rfl⟩
  have hE1 : 2 ^ E ≤ n / 4 := by
    rw [hE]
    exact Nat.pow_log_le_self 2 (by omega)
  have hE2 : n / 4 < 2 ^ (E + 1) := by
    rw [hE]
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hn8 : (n : ℝ) ≤ 8 * 2 ^ E := by
    have h : n ≤ 8 * 2 ^ E := by
      rw [pow_succ] at hE2
      omega
    exact_mod_cast h
  have hκ := gainK_pos
  have hu : 0 ≤ 16 * (k : ℝ) * Real.log q := mul_nonneg (by positivity) (Real.log_natCast_nonneg q)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈16 * k * Real.log q / gainK⌉₊ := ⟨_, rfl⟩
  have hm1 : 16 * k * Real.log q / gainK ≤ m := by
    rw [hm]
    exact Nat.le_ceil _
  have hm2 : (m : ℝ) < 16 * k * Real.log q / gainK + 1 := by
    rw [hm]
    exact Nat.ceil_lt_add_one (div_nonneg hu hκ.le)
  refine ⟨E, J * (k + E) + m, by omega, ?_, ?_⟩
  · have h1 := profH_add_ge (k := k) (J := J) (E := E) (x := J * (k + E)) (e := E)
      (fun i hi => le_profLev le_rfl ((profS_le k J E).trans hi)) m
    have h2 := profH_nonneg k J E (J * (k + E))
    rw [div_le_iff₀ hκ] at hm1
    have h3 := mul_le_mul_of_nonneg_right hm1 (by positivity : (0 : ℝ) ≤ 2 ^ E)
    have h4 := mul_le_mul_of_nonneg_right hn8
      (mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg k)) (Real.log_natCast_nonneg q))
    linarith only [h1, h2, h3, h4]
  · have h1 : (E : ℝ) ≤ 2 * Real.log n := by
      have h2 : ((2 : ℝ) ^ E) ≤ n := by
        have h : 2 ^ E ≤ n := by omega
        exact_mod_cast h
      have h3 := Real.log_le_log (by positivity) h2
      rw [Real.log_pow] at h3
      have h4 := mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_gt_d9] : 1 / 2 ≤ Real.log 2)
        (Nat.cast_nonneg E : (0 : ℝ) ≤ E)
      linarith only [h3, h4]
    have h5 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg J : (0 : ℝ) ≤ J)
    push_cast
    linarith only [h5, hm2]

/-- **The burn-in.** For `k^8 ≤ q^n` there are `a ≤ C (k + log n)` layers after which the squared norm of every PSD matrix
on at most `k` copies is at most twice its squared norm after the global Haar twirl. `C` depends on `q` only. -/
theorem exists_hsN_matchOut_le (hq : 2 ≤ q) : ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 4 ≤ n → 1 ≤ k → k ^ 8 ≤ q ^ n →
    ∃ a : ℕ, (a : ℝ) ≤ C * (k + Real.log n) ∧ ∀ t ≤ k, ∀ (α : Type) [Fintype α] [DecidableEq α]
      (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ), Y.PosSemidef →
      hsN (matchOut t 0 α n a Y) ≤ (1 + 1) * hsN (haarCE t 0 α Y) := by
  have hκ := gainK_pos
  have hC1 := dropC_pos q
  have hlq := Real.log_natCast_nonneg q
  have hu : 0 ≤ 16 * Real.log q / gainK := div_nonneg (by linarith only [hlq]) hκ.le
  refine ⟨3 * linJ q + 16 * Real.log q / gainK + 8800000 * dropC q + 4 * Real.log q + 50000000,
    by linarith only [hu, hC1, hlq, (Nat.cast_nonneg (linJ q) : (0 : ℝ) ≤ linJ q)], fun n k hn hk hkn => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by linarith only [hk1]
  have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have h3 : Real.log 3 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (three_pos : (0 : ℝ) < 3)
    linarith only [h]
  have h30 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  obtain ⟨E, L, hE, hL, hLle⟩ := exists_linProfile q k (linJ q) hn
  -- the four phases
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = L + linJ q * k := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i : ℕ, i = ⌈40000 * Real.log n⌉₊ := ⟨_, rfl⟩
  have hi1 : 40000 * Real.log n ≤ i := by
    rw [hi]
    exact Nat.le_ceil _
  have hi2 : (i : ℝ) < 40000 * Real.log n + 1 := by
    rw [hi]
    exact Nat.ceil_lt_add_one (by linarith only [hln])
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 8800000 * (dropC q * k + 1 + (1 + Real.log n) + Real.log 3) := ⟨_, rfl⟩
  have hB0 : 0 ≤ dropC q * k + 1 := by
    have h := mul_nonneg hC1.le hk0
    linarith only [h]
  have hw0 : 0 ≤ w := by linarith only [hw, hB0, hln, h30]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈w⌉₊ := ⟨_, rfl⟩
  have hN1 : w ≤ N := by
    rw [hN]
    exact Nat.le_ceil _
  have hN2 : (N : ℝ) < w + 1 := by
    rw [hN]
    exact Nat.ceil_lt_add_one hw0
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2 * k * Real.log q + Real.log 3 + Real.log (1 / 1) := ⟨_, rfl⟩
  have hD' : D = 2 * (k * Real.log q) + Real.log 3 := by
    rw [hD, div_one, Real.log_one]
    ring
  have hklq := mul_nonneg hk0 hlq
  have hD0 : 0 ≤ D := by linarith only [hD', hklq, h30]
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈D / Real.log 2⌉₊ := ⟨_, rfl⟩
  have hm1 : D / Real.log 2 ≤ m := by
    rw [hm]
    exact Nat.le_ceil _
  have hm2 : (m : ℝ) < 2 * D + 1 := by
    have h1 : (m : ℝ) < D / Real.log 2 + 1 := by
      rw [hm]
      exact Nat.ceil_lt_add_one (div_nonneg hD0 hl2.le)
    have h2 : D / Real.log 2 ≤ 2 * D := by
      rw [div_le_iff₀ hl2]
      have h := mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_gt_d9] : 1 / 2 ≤ Real.log 2) hD0
      linarith only [h]
    linarith only [h1, h2]
  refine ⟨s + i + N + (m + 1), ?_, fun t ht α _ _ Y hY => ?_⟩
  · -- the count
    have hJ0 : (0 : ℝ) ≤ linJ q := Nat.cast_nonneg _
    have e1 := mul_nonneg hJ0 hk0
    have e2 := mul_nonneg hJ0 hln
    have e3 := mul_nonneg hu hln
    have e4 := mul_nonneg hC1.le hln
    have e5 := mul_nonneg hlq hln
    have e6 : 16 * k * Real.log q / gainK = 16 * Real.log q / gainK * k := by ring
    rw [e6] at hLle
    rw [hs]
    push_cast
    linarith only [hLle, hi2, hN2, hm2, hw, hD', h3, hk1, hln, e1, e2, e3, e4, e5]
  · have hq1 : 1 ≤ q := by omega
    have hn1 : 1 ≤ n := by omega
    have hH0 := hsN_nonneg (haarCE t 0 α Y)
    -- the twirls of the single sites
    have hsing : hsN (partCE t α (singlesP n) (matchOut t 0 α n (s + i + N) Y)) ≤
        (1 + 1 / 3) * hsN (haarCE t 0 α Y) := by
      rcases hH0.eq_or_lt with h0 | h0
      · have h := hsN_partCE_le_pow α hq1 ht (validP_singlesP n) (posSemidef_matchOut t 0 α (s + i + N) hY)
        rw [haarCE_matchOut, ← h0, mul_zero] at h
        rw [← h0, mul_zero]
        exact h
      have hrec : ∀ P, ValidP P → hsN (partCE t α P (matchOut t 0 α n s Y)) ≤
          Real.exp (dropC q * t + 1 / 200000 * crossPot P) * hsN (haarCE t 0 α Y) := by
        intro P hP
        have h := hsN_partCE_matchOut_le_of_profile hq (by omega) hkn hE (linJ_spec q) hL t ht α Y hY s P hP
        have e : L + linJ q * t - s = 0 := by
          have h1 := Nat.mul_le_mul_left (linJ q) ht
          omega
        rwa [e, profH_zero, add_zero] at h
      have hflat := fun P (hP : ValidP P) => hsN_partCE_matchOut_flat t α hq hn1 Y s h0 hrec hi1 hP
      have hR : RateScales n 0 (fun l => if l = 0 then 1 else n) (fun _ => 1 / 8)
          ((1 + Real.log n) / (1 / 8)) := RateScales.single hn1 (by norm_num) (by norm_num)
      have hbound : 1100000 * ((dropC q * k + 1) / (1 / 8) + (((0 : ℕ) : ℝ) + 1) * ((1 + Real.log n) / (1 / 8)) +
          Real.log (1 / (1 / 3)) / (1 / 8)) ≤ (N : ℝ) := by
        rw [one_div_one_div, Nat.cast_zero]
        linarith only [hw, hN1]
      obtain ⟨F, hF⟩ : ∃ F : ℕ → List (Finset (Fin n)) → ℝ, F = fun j P =>
          (hsN (haarCE t 0 α Y))⁻¹ * hsN (partCE t α P (matchOut t 0 α n (s + i + j) Y)) + 0 := ⟨_, rfl⟩
      -- partitions with one block
      have hF1 : ∀ j P, ValidP P → nBlocks P = 1 → F j P ≤ 1 := by
        intro j P hP hP1
        have h2 := hsN_partCE_le α hq ht hP (posSemidef_matchOut t 0 α (s + i + j) hY)
        rw [hP1, Nat.sub_self, pow_zero, one_mul, haarCE_matchOut] at h2
        rw [hF]
        show (hsN (haarCE t 0 α Y))⁻¹ * hsN (partCE t α P (matchOut t 0 α n (s + i + j) Y)) + 0 ≤ 1
        rw [add_zero, inv_mul_le_iff₀ h0, mul_one]
        exact h2
      -- the start
      have hF0 : ∀ P, ValidP P → F 0 P ≤ Real.exp (dropC q * k + 1 + 1 / 200000 * potPhi P) := by
        intro P hP
        rw [hF]
        show (hsN (haarCE t 0 α Y))⁻¹ * hsN (partCE t α P (matchOut t 0 α n (s + i) Y)) + 0 ≤ _
        rw [add_zero, inv_mul_le_iff₀ h0, mul_comm (hsN (haarCE t 0 α Y))]
        refine (hflat P hP).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) h0.le)
        have h2 : dropC q * t ≤ dropC q * k := mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hC1.le
        linarith only [h2, iter_potPhi_nonneg P]
      -- the gain of a step
      have hFs : ∀ j < N, ∀ l ≤ 0, StepGain (1 / 8) (2 * if l = 0 then 1 else n) (F j) (F (j + 1)) := by
        intro j _ l hl
        obtain rfl : l = 0 := by omega
        rw [ite_eq_left rfl, mul_one, hF]
        exact (stepGain_matchOut t α hq Y (s + i + j)).affine (inv_pos.2 h0).le 0
      have h := singlesP_le_of_start (J := 0) (N := N) hn1 hR hF1 hB0 hF0 hFs (by norm_num : (0 : ℝ) < 1 / 3)
        (by norm_num) hbound
      rw [hF] at h
      have h' : (hsN (haarCE t 0 α Y))⁻¹ * hsN (partCE t α (singlesP n) (matchOut t 0 α n (s + i + N) Y)) ≤
          1 + 1 / 3 := le_of_eq_of_le (add_zero _).symm h
      rwa [inv_mul_le_iff₀ h0, mul_comm (hsN (haarCE t 0 α Y))] at h'
    -- the last layers
    have h2 := hsN_matchOut_succ_le t α hq1 ht hn1 (posSemidef_matchOut t 0 α (s + i + N) hY) m
    have h4 : (q : ℝ) ^ (2 * k) / (n : ℝ) ^ m ≤ 1 / 3 := by
      rw [hD] at hm1
      exact pow_div_pow_le_third hq1 (by omega) one_pos hm1
    rw [matchOut_add]
    refine h2.trans ((mul_le_mul (by linarith only [h4] : _ ≤ (1 + 1 / 3 : ℝ)) hsing (hsN_nonneg _)
      (by norm_num)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) hH0

/-- **`O(k + log n)` random matchings are a weak `k`-design with relative error**: the proof of `RelMatchingLinear`. -/
theorem relMatchingLinear : RelMatchingLinear := by
  intro q hq
  obtain ⟨C, hC, hburn⟩ := exists_hsN_matchOut_le hq
  refine ⟨2 * C, by linarith only [hC], fun r hr hr1 => ?_⟩
  have hr0 : 0 < r := lt_of_le_of_lt (by positivity) hr
  have hρ : 0 < Real.log (1 / r) := Real.log_pos ((one_lt_div hr0).2 hr1)
  obtain ⟨n₁, hnorm⟩ := exists_layerAvg_norm hq hr
  refine ⟨max n₁ 4, fun n k T ε hn hk hkn hε hε1 hT => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨a, haC, ha⟩ := hburn n k hn4 hk hkn
  have hE : 0 ≤ Real.log (1 / ε) / Real.log (1 / r) :=
    div_nonneg (Real.log_nonneg (by rwa [one_le_div hε])) hρ.le
  have haT : a + a ≤ T := by
    have h : ((a + a : ℕ) : ℝ) ≤ T := by
      push_cast
      linarith only [haC, hT, hE]
    exact_mod_cast h
  obtain ⟨j, rfl⟩ : ∃ j, T = a + (j + a) := ⟨T - (a + a), by omega⟩
  have hj : Real.log (1 / ε) / Real.log (1 / r) ≤ j := by
    push_cast at hT
    linarith only [haC, hT]
  have hrj : r ^ j ≤ ε := by
    refine (Real.log_le_log_iff (pow_pos hr0 j) hε).1 ?_
    rw [div_le_iff₀ hρ, one_div, one_div, Real.log_inv, Real.log_inv] at hj
    rw [Real.log_pow]
    linarith only [hj]
  refine isRelativeDesign_matchingSchedule_of (by omega) fun t ht => ?_
  exact matchOut_sandwich_of_rate hr0.le hrj (hnorm n hn1 t 0 (PReg n q t 0))
    (fun _ hX => ha t ht (PReg n q t 0) _ hX) (posSemidef_bellOmega (PReg n q t 0))

end StrongKDesign

end
