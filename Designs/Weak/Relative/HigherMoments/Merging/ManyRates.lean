import Designs.Weak.Relative.HigherMoments.Merging.CappedCuts
import Designs.Weak.Relative.HigherMoments.Merging.LevelRecursion
import Results.Weak.Relative.HigherMoments

/-!
# The norm bound for channels that contract at different rates on different scales

## Main results

* **`hsN_partCE_singlesP_le_of_rates`**: the norm bound with the factor `1 + ε / 3` at the partition into single
  sites, for any sequence of channels with the gain `r l` for partitions with at least `2 R l` blocks (`RateScales`).
* **`hsN_partCE_singlesP_le_of_rate`**: the same for a single rate `r`, with `3 · 10⁵ log(q) relCount k n ε / r` steps.

**Proof idea.** On at least `2 R l` blocks a step lowers the exponent by `r l · nBlocks P / 58`, for the potential
`potPhi`, and `restCap m B P` is at most `m` times the number of blocks, with `m = capLen q k ≤ 5 log (2k)`. So the step
has the gains `g e = ρ e / (58 m)` in the sense of `LevelGain`, where `ρ e` is the largest of the rates `r l` with
`l = 0` or `2 R l · m ≤ 2^e` (`levelGain_of_stepGain`). `start_of_levelGain` gives the bound
`exp (100 log(q) k + potPhi P)`, and `hsN_partCE_singlesP_le_of_scales` gives the partition into single sites. If
`k⁸ > qⁿ`, `n ≤ 3` or `n < log (2k)`, then the bound `q^(2 n k)` is used in place of the recursion
(`trivial_exponent_le`). At most `1.45 (1 + log R (l + 1))` of the powers `2^e` belong to the scale `l`, so the sum of
the `1 / ρ e` is at most of order `log (2 m) / r 0 + (J + 1) X` (`sum_inv_rate_le`). For a single rate all gains are
equal, and there are at most `2 log n` of them.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## The number of blocks -/

/-- `restCap m B P` is at most `m` times the number of nonempty blocks other than `B`. -/
theorem restCap_le_mul_nBlocks_erase (m : ℕ) (B : Finset (Fin n)) (P : List (Finset (Fin n))) :
    restCap m B P ≤ m * nBlocks (P.erase B) := by
  unfold restCap
  generalize P.erase B = Q
  induction Q with
  | nil => simp
  | cons A Q ih =>
    rw [List.map_cons, List.sum_cons, nBlocks_cons, Nat.mul_add, Nat.add_comm (m * _)]
    refine Nat.add_le_add ?_ ih
    split_ifs with hA
    · rw [hA, Finset.card_empty, Nat.zero_min, Nat.mul_zero]
    · rw [Nat.mul_one]
      exact min_le_right _ _

/-- For a largest block `B` with `restCap m B P ≥ 1` there are at least two nonempty blocks, and `restCap m B P` is at
most `m` times their number. -/
theorem two_le_nBlocks_of_restCap {m : ℕ} {P : List (Finset (Fin n))} {B : Finset (Fin n)} (hB : B ∈ P)
    (hmax : ∀ A ∈ P, A.card ≤ B.card) (h : 1 ≤ restCap m B P) :
    2 ≤ nBlocks P ∧ restCap m B P ≤ m * nBlocks P := by
  have h1 := restCap_le_mul_nBlocks_erase m B P
  have h2 : nBlocks P = nBlocks (P.erase B) + if B = ∅ then 0 else 1 := by
    rw [← nBlocks_cons]
    exact (List.perm_cons_erase hB).countP_eq _
  have h3 : B ≠ ∅ := by
    rintro rfl
    have h4 : restCap m ∅ P = 0 := by
      unfold restCap
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hx
      have h5 := hmax A (List.mem_of_mem_erase hA)
      rw [Finset.card_empty] at h5
      rw [Nat.le_zero.1 h5, Nat.zero_min]
    omega
  rw [ite_eq_right h3] at h2
  have h4 : 1 ≤ nBlocks (P.erase B) := by
    by_contra h5
    rw [Nat.lt_one_iff.1 (not_le.1 h5), Nat.mul_zero] at h1
    omega
  exact ⟨by omega, h1.trans (Nat.mul_le_mul_left m (by omega))⟩

/-- `capLen q k` is at least `1`. -/
theorem one_le_capLen (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) : 1 ≤ capLen q k := by
  by_contra h
  have h1 := le_pow_capLen hq k
  rw [Nat.lt_one_iff.1 (not_le.1 h), pow_zero] at h1
  nlinarith only [h1, hk]

/-! ## The gains -/

/-- If a step improves exponential bounds at the rate `r l` for partitions with at least `2 R l` blocks, for all scales
`l ≤ J`, then it has the gains `g e` for the potential `potPhi`, provided that `g e = r l / (58 m)` for a scale `l` with
`l = 0` or `2 R l · m ≤ 2^e`. -/
theorem levelGain_of_stepGain {m J : ℕ} (hm : 1 ≤ m) {R : ℕ → ℕ} {r g : ℕ → ℝ} (hR0 : R 0 = 1)
    (hr : ∀ l ≤ J, 0 < r l) (hg : ∀ e, ∃ l ≤ J, g e = r l / (58 * m) ∧ (l = 0 ∨ 2 * R l * m ≤ 2 ^ e))
    {Ψ Ψ' : CopyMaps n q}
    (hstep : ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
      ∀ l ≤ J, StepGain (r l) (2 * R l) (fun P => hsN (partCE t α P (Ψ t α Y)))
        fun P => hsN (partCE t α P (Ψ' t α Y))) :
    LevelGain m g potPhi potPhi Ψ Ψ' := by
  intro t α _ _ Y _ b N hN h P hP B hB hmax e he
  obtain ⟨l, hl, hge, hle⟩ := hg e
  obtain ⟨h2, hcap⟩ := two_le_nBlocks_of_restCap hB hmax (Nat.one_le_two_pow.trans he)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hblocks : 2 * R l ≤ nBlocks P := by
    rcases hle with rfl | hle
    · rwa [hR0, mul_one]
    · have h3 := (hle.trans he).trans hcap
      rw [Nat.mul_comm m] at h3
      exact Nat.le_of_mul_le_mul_right h3 hm
  have h4 := hstep t α Y l hl N⁻¹ 0 1 b (inv_pos.2 hN).le zero_le_one le_rfl
    (fun P hP => by
      rw [add_zero, one_mul, inv_mul_le_iff₀ hN, mul_comm N]
      exact h P hP) P hP hblocks
  rw [add_zero, one_mul, inv_mul_le_iff₀ hN, mul_comm N] at h4
  refine h4.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hN.le)
  have h5 : (2 : ℝ) ^ e ≤ m * nBlocks P := by exact_mod_cast he.trans hcap
  have h6 := mul_le_mul_of_nonneg_left h5 (div_pos (hr l hl) (by positivity : (0 : ℝ) < 58 * m)).le
  have e1 : r l / (58 * m) * (m * nBlocks P) = r l * (1 / 58) * nBlocks P := by field_simp
  rw [hge]
  linarith only [h6, e1]

/-- **The exponent of the trivial bound.** If one of `4 ≤ n`, `k⁸ ≤ qⁿ`, `log (2k) ≤ n` fails, then `2 n k log q` is at
most `24 log(q) k min(log (2k), n)`. -/
theorem trivial_exponent_le {k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (h : ¬ (4 ≤ n ∧ k ^ 8 ≤ q ^ n ∧ Real.log (2 * k) ≤ n)) :
    2 * n * k * Real.log q ≤ 24 * (Real.log q * (k * min (Real.log (2 * k)) n)) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlq := log_natCast_ge hq
  have hlq0 : 0 ≤ Real.log q := by linarith only [hlq]
  have hL : 69 / 100 ≤ Real.log (2 * k) := by linarith only [log_two_le_log_two_mul hk, Real.log_two_gt_d9]
  rcases le_total (n : ℝ) (Real.log (2 * k)) with h1 | h1
  · rw [min_eq_right h1]
    have h2 : 0 ≤ Real.log q * (k * n) := by positivity
    linarith only [h2]
  rw [min_eq_left h1]
  by_cases h4 : 4 ≤ n
  · have h5 : q ^ n < k ^ 8 := not_le.1 fun h5 => h ⟨h4, h5, h1⟩
    have h6 : (q : ℝ) ^ n ≤ k ^ 8 := by exact_mod_cast h5.le
    have h7 := Real.log_le_log (by positivity) h6
    rw [Real.log_pow, Real.log_pow] at h7
    push_cast at h7
    have h8 : Real.log k ≤ Real.log (2 * k) := Real.log_le_log (by linarith only [hk1]) (by linarith only [hk1])
    have h9 := mul_le_mul_of_nonneg_left (h7.trans (mul_le_mul_of_nonneg_left h8 (by norm_num)))
      (by positivity : (0 : ℝ) ≤ 2 * k)
    have h10 := mul_le_mul_of_nonneg_right hlq (by positivity : (0 : ℝ) ≤ k * Real.log (2 * k))
    linarith only [h9, h10, mul_nonneg hk0 (by linarith only [hL] : 0 ≤ Real.log (2 * k))]
  · have h5 : (n : ℝ) ≤ 3 := by exact_mod_cast (by omega : n ≤ 3)
    have h6 := mul_le_mul_of_nonneg_left (h5.trans (by linarith only [hL] : 3 ≤ 12 * Real.log (2 * k)))
      (by positivity : (0 : ℝ) ≤ 2 * (Real.log q * k))
    linarith only [h6]

/-! ## The norm bound -/

/-- **The norm bound, with the number of steps in terms of the gains.** The gains `g e = r l / (58 m)`, with
`m = capLen q k`, and `S` are as in `levelGain_of_stepGain` and `start_of_levelGain`. -/
theorem hsN_partCE_singlesP_le_of_gains {k J N : ℕ} {R : ℕ → ℕ} {r g : ℕ → ℝ} {X S : ℝ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hn : 1 ≤ n) (hR : RateScales n J R r X) {Ψ : ℕ → CopyMaps n q} (hΨ : ∀ j, DropChan (Ψ j))
    (hstep : ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
      ∀ j < N, ∀ l ≤ J, StepGain (r l) (2 * R l) (fun P => hsN (partCE t α P (Ψ j t α Y)))
        fun P => hsN (partCE t α P (Ψ (j + 1) t α Y)))
    (hg : ∀ e, ∃ l ≤ J, g e = r l / (58 * capLen q k) ∧ (l = 0 ∨ 2 * R l * capLen q k ≤ 2 ^ e)) (hmono : Monotone g)
    (hS0 : 0 ≤ S) (hS : ∀ E : ℕ, 4 * 2 ^ E ≤ n → ∑ e ∈ Finset.range E, 1 / g e ≤ S) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hN1 : Real.log (2 * k) ≤ n → 500 * Real.log q * (k / g 0 + S) + 1 +
      (120 * (100 * Real.log q * k / r 0 + Real.log (1 / (ε / 3)) / r 0) + 600 * ((J + 1) * X)) ≤ N)
    (hN2 : 120 * (24 * (Real.log q * (k * min (Real.log (2 * k)) n)) / r 0 + Real.log (1 / (ε / 3)) / r 0) +
      600 * ((J + 1) * X) ≤ N)
    {t : ℕ} (ht : t ≤ k) (α : Type) [Fintype α] [DecidableEq α]
    {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hY : Y.PosSemidef) :
    hsN (partCE t α (singlesP n) (Ψ N t α Y)) ≤ (1 + ε / 3) * hsN (haarCE t 0 α Y) := by
  have hlq := log_natCast_ge hq
  have hr0 := hR.rate_pos 0 (Nat.zero_le _)
  have hm1 := one_le_capLen hq hk
  have hm0 : (1 : ℝ) ≤ capLen q k := by exact_mod_cast hm1
  have hgp : ∀ e, 0 < g e := by
    intro e
    obtain ⟨l, hl, hge, -⟩ := hg e
    rw [hge]
    exact div_pos (hR.rate_pos l hl) (by linarith only [hm0])
  have hg1 : ∀ e, g e ≤ 1 := by
    intro e
    obtain ⟨l, hl, hge, -⟩ := hg e
    rw [hge, div_le_one (by linarith only [hm0])]
    linarith only [hm0, hR.rate_le l hl]
  by_cases hcase : 4 ≤ n ∧ k ^ 8 ≤ q ^ n ∧ Real.log (2 * k) ≤ n
  · obtain ⟨hn4, hkn, hLn⟩ := hcase
    have hN1 := hN1 hLn
    obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, N₁ = ⌈500 * Real.log q * (k / g 0 + S)⌉₊ := ⟨_, rfl⟩
    have h0 : 0 ≤ 500 * Real.log q * (k / g 0 + S) :=
      mul_nonneg (by linarith only [hlq]) (add_nonneg (div_nonneg (Nat.cast_nonneg k) (hgp 0).le) hS0)
    have h1 : 500 * Real.log q * (k / g 0 + S) ≤ N₁ := by
      rw [hN₁]
      exact Nat.le_ceil _
    have h2 : (N₁ : ℝ) < 500 * Real.log q * (k / g 0 + S) + 1 := by
      rw [hN₁]
      exact Nat.ceil_lt_add_one h0
    have hX := hR.one_le_X
    have h3 : 0 ≤ 120 * (100 * Real.log q * k / r 0 + Real.log (1 / (ε / 3)) / r 0) + 600 * ((J + 1) * X) := by
      have h4 : 0 ≤ Real.log (1 / (ε / 3)) :=
        Real.log_nonneg ((one_le_div (by linarith only [hε])).2 (by linarith only [hε1]))
      have h5 : 0 ≤ 100 * Real.log q * k := mul_nonneg (by linarith only [hlq]) (Nat.cast_nonneg k)
      have h6 : 0 ≤ ((J : ℝ) + 1) * X := mul_nonneg (by positivity) (by linarith only [hX])
      have h7 := div_nonneg h4 hr0.le
      have h8 := div_nonneg h5 hr0.le
      linarith only [h6, h7, h8]
    obtain ⟨N₂, rfl⟩ : ∃ N₂, N = N₁ + N₂ := Nat.exists_eq_add_of_le (by
      exact_mod_cast (by linarith only [h2, h3, hN1] : (N₁ : ℝ) ≤ N))
    push_cast at hN1
    refine hsN_partCE_singlesP_le_of_scales (Z := fun j => Ψ (N₁ + j) t α Y) (B := 100 * Real.log q * k) hq hn hR
      (fun j => (hΨ _).pos t α Y hY) (fun j => (hΨ _).haar t α Y) (mul_nonneg (by linarith only [hlq])
      (Nat.cast_nonneg k)) (by linarith only [hε]) (by linarith only [hε1]) (fun P hP => ?_)
      (fun j hj l hl => hstep t α Y (N₁ + j) (by omega) l hl) (by linarith only [h2, hN1])
    exact start_of_levelGain (ψ := fun _ => potPhi) hq hn4 hk hkn (le_pow_capLen hq k) (hgp 0) hmono hg1 hS0 hS
      (fun _ P _ => potPhi_nonneg P) hΨ
      (fun j hj => levelGain_of_stepGain hm1 hR.first hR.rate_pos hg
        fun t α _ _ Y l hl => hstep t α Y j (by omega) l hl) h1 ht α hY hP
  · refine hsN_partCE_singlesP_le_of_scales (Z := fun j => Ψ j t α Y) (B := 2 * n * k * Real.log q) hq hn hR
      (fun j => (hΨ _).pos t α Y hY) (fun j => (hΨ _).haar t α Y) (mul_nonneg (by positivity)
      (by linarith only [hlq])) (by linarith only [hε]) (by linarith only [hε1]) (fun P hP => ?_)
      (fun j hj l hl => hstep t α Y j hj l hl) ?_
    · have h := hsN_partCE_le_pow α (by omega : 1 ≤ q) ht hP ((hΨ 0).pos t α Y hY)
      rw [(hΨ 0).haar] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (hsN_nonneg _))
      have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      rw [← Real.exp_log (pow_pos hq0 (2 * n * k)), Real.log_pow]
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith only [potPhi_nonneg P]
    · have h1 := div_le_div_of_nonneg_right (trivial_exponent_le hq hk hcase) hr0.le
      linarith only [h1, hN2]

/-! ## The sum of the inverse rates -/

/-- At most `1.45 (1 + log y)` powers of two lie between `c` and `c y`. -/
theorem card_two_pow_between_le {c y : ℝ} (hy : 1 ≤ y) (E : ℕ) :
    (((Finset.range E).filter fun e => c ≤ (2 : ℝ) ^ e ∧ (2 : ℝ) ^ e < c * y).card : ℝ) ≤
      29 / 20 * (1 + Real.log y) := by
  have hly := Real.log_nonneg hy
  rcases Finset.eq_empty_or_nonempty
    ((Finset.range E).filter fun e => c ≤ (2 : ℝ) ^ e ∧ (2 : ℝ) ^ e < c * y) with h | h
  · rw [h, Finset.card_empty, Nat.cast_zero]
    linarith only [hly]
  generalize hs : (Finset.range E).filter (fun e => c ≤ (2 : ℝ) ^ e ∧ (2 : ℝ) ^ e < c * y) = s at h ⊢
  have ha := s.min'_mem h
  have hb := s.max'_mem h
  have hab := s.min'_le_max' h
  have hsub : s ⊆ Finset.Icc (s.min' h) (s.max' h) := fun x hx =>
    Finset.mem_Icc.2 ⟨s.min'_le x hx, s.le_max' x hx⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  generalize s.min' h = a at *
  generalize s.max' h = b at *
  rw [← hs] at ha hb
  have ha := (Finset.mem_filter.1 ha).2.1
  have hb := (Finset.mem_filter.1 hb).2.2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have h1 : (2 : ℝ) ^ d ≤ y := by
    have h2 : (2 : ℝ) ^ a * 2 ^ d ≤ 2 ^ a * y := by
      rw [← pow_add]
      exact hb.le.trans (mul_le_mul_of_nonneg_right ha (zero_le_one.trans hy))
    exact le_of_mul_le_mul_left h2 (by positivity)
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 := mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_gt_d9] : 20 / 29 ≤ Real.log 2)
    (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have h4 : (s.card : ℝ) ≤ d + 1 := by exact_mod_cast (by omega : s.card ≤ d + 1)
  linarith only [h2, h3, h4]

/-- **The sum of the inverse rates.** Let `ρ e` be at least `r l` for every scale `l ≤ J` with `l = 0` or
`2 R l · m ≤ 2^e`. Then the sum of `1 / ρ e` over the `e < E` is at most `1.45 (1 + log (2 m)) / r 0 + 1.45 (J + 1) X`
for `2^E ≤ n`. -/
theorem sum_inv_rate_le {J m E : ℕ} {R : ℕ → ℕ} {r ρ : ℕ → ℝ} {X : ℝ} (hR : RateScales n J R r X) (hm : 1 ≤ m)
    (hρ : ∀ e, ∀ l ≤ J, l = 0 ∨ 2 * R l * m ≤ 2 ^ e → r l ≤ ρ e) (hE : 2 ^ E ≤ n) :
    ∑ e ∈ Finset.range E, 1 / ρ e ≤
      29 / 20 * (1 + Real.log (2 * m)) / r 0 + 29 / 20 * ((J + 1) * X) := by
  classical
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr0 := hR.rate_pos 0 (Nat.zero_le _)
  have hinv : ∀ e, ∀ l ≤ J, l = 0 ∨ 2 * R l * m ≤ 2 ^ e → 1 / ρ e ≤ 1 / r l := fun e l hl h =>
    one_div_le_one_div_of_le (hR.rate_pos l hl) (hρ e l hl h)
  -- every `e` belongs to a scale
  have hpt : ∀ e ∈ Finset.range E, 1 / ρ e ≤
      (if (1 : ℝ) ≤ 2 ^ e ∧ (2 : ℝ) ^ e < 1 * (2 * m) then 1 / r 0 else 0) +
      ∑ l ∈ Finset.range (J + 1),
        if (2 * m : ℝ) ≤ 2 ^ e ∧ (2 : ℝ) ^ e < 2 * m * R (l + 1) then 1 / r l else 0 := by
    intro e he
    have hnn : ∀ l ∈ Finset.range (J + 1),
        0 ≤ if (2 * m : ℝ) ≤ 2 ^ e ∧ (2 : ℝ) ^ e < 2 * m * R (l + 1) then 1 / r l else 0 := by
      intro l hl
      split_ifs
      · exact (one_div_pos.2 (hR.rate_pos l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)))).le
      · exact le_rfl
    by_cases h1 : 2 ^ e < 2 * m
    · have h2 : (2 : ℝ) ^ e < 1 * (2 * m) := by
        rw [one_mul]
        exact_mod_cast h1
      rw [ite_eq_left ⟨one_le_pow₀ one_le_two, h2⟩]
      linarith only [hinv e 0 (Nat.zero_le _) (Or.inl rfl), Finset.sum_nonneg hnn]
    · have h1 := not_lt.1 h1
      obtain ⟨l, hl⟩ : ∃ l, l = Nat.findGreatest (fun l => 2 * R l * m ≤ 2 ^ e) J := ⟨_, rfl⟩
      have hlJ : l ≤ J := by
        rw [hl]
        exact Nat.findGreatest_le J
      have h2 : 2 * R l * m ≤ 2 ^ e := by
        rw [hl]
        exact Nat.findGreatest_spec (P := fun l => 2 * R l * m ≤ 2 ^ e) (Nat.zero_le J)
          (by rwa [hR.first, mul_one])
      have h3 : 2 ^ e < 2 * m * R (l + 1) := by
        rcases hlJ.eq_or_lt with h4 | h4
        · rw [h4, hR.last]
          have h5 : 2 ^ e < 2 ^ E := Nat.pow_lt_pow_right (by norm_num) (Finset.mem_range.1 he)
          have h6 : 1 * n ≤ 2 * m * n := Nat.mul_le_mul_right n (by omega)
          omega
        · have h5 := Nat.findGreatest_is_greatest (P := fun l => 2 * R l * m ≤ 2 ^ e) (n := J) (k := l + 1)
            (by omega) h4
          rw [Nat.mul_right_comm]
          exact not_le.1 h5
      have h6 := Finset.single_le_sum hnn (Finset.mem_range.2 (Nat.lt_succ_iff.2 hlJ))
      rw [ite_eq_left ⟨by exact_mod_cast h1, by exact_mod_cast h3⟩] at h6
      have h7 : (0 : ℝ) ≤ if (1 : ℝ) ≤ 2 ^ e ∧ (2 : ℝ) ^ e < 1 * (2 * m) then 1 / r 0 else 0 := by
        split_ifs
        · exact (one_div_pos.2 hr0).le
        · exact le_rfl
      linarith only [hinv e l hlJ (Or.inr h2), h6, h7]
  have hcount : ∀ (c y x : ℝ), 1 ≤ y → 0 < x →
      ∑ e ∈ Finset.range E, (if c ≤ (2 : ℝ) ^ e ∧ (2 : ℝ) ^ e < c * y then 1 / x else 0) ≤
        29 / 20 * (1 + Real.log y) / x := by
    intro c y x hy hx
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    exact div_le_div_of_nonneg_right (card_two_pow_between_le hy E) hx.le
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  refine add_le_add (hcount 1 (2 * m) (r 0) (by linarith only [hm0]) hr0) ?_
  have h1 : ∀ l ∈ Finset.range (J + 1), ∑ e ∈ Finset.range E,
      (if (2 * m : ℝ) ≤ 2 ^ e ∧ (2 : ℝ) ^ e < 2 * m * R (l + 1) then 1 / r l else 0) ≤ 29 / 20 * X := by
    intro l hl
    have hl := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have hrl := hR.rate_pos l hl
    refine (hcount (2 * m) (R (l + 1)) (r l) (by exact_mod_cast hR.one_le _) hrl).trans ?_
    rw [div_le_iff₀ hrl]
    linarith only [hR.log_le l hl]
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-! ## The theorems -/

/-- `log (1 / (ε / 3)) ≤ log (1 / ε) + 1.1`. -/
theorem log_one_div_third_le {ε : ℝ} (hε : 0 < ε) : Real.log (1 / (ε / 3)) ≤ Real.log (1 / ε) + 11 / 10 := by
  have h1 : 1 / (ε / 3) = 1 / ε * 3 := by field_simp
  have h2 : Real.log 3 ≤ 11 / 10 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 10) 6
    refine le_trans ?_ h3
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [h1, Real.log_mul (by positivity) (by norm_num)]
  linarith only [h2]

/-- **The norm bound for several rates.** Let `Ψ 0, Ψ 1, …` be channels that act in the same way on every number of
copies, such that each of the first `N` steps improves exponential bounds at the rate `r l` for partitions with at least
`2 R l` blocks, for all scales `l ≤ J`. If
`N ≥ 10⁶ log(q) (k min(L, n) / r 0 + L (J + 1) X + log (1/ε) / r 0)` with `L = log (2k)`, then for every `t ≤ k` and
every positive semidefinite `Y` the squared norm of `Ψ N Y` after the twirls of all single sites is at most `1 + ε / 3`
times the squared norm of `Y` after the global Haar twirl. -/
theorem hsN_partCE_singlesP_le_of_rates {k J N : ℕ} {R : ℕ → ℕ} {r : ℕ → ℝ} {X : ℝ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hn : 1 ≤ n) (hR : RateScales n J R r X) {Ψ : ℕ → CopyMaps n q} (hΨ : ∀ j, DropChan (Ψ j))
    (hstep : ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
      ∀ j < N, ∀ l ≤ J, StepGain (r l) (2 * R l) (fun P => hsN (partCE t α P (Ψ j t α Y)))
        fun P => hsN (partCE t α P (Ψ (j + 1) t α Y)))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hN : 10 ^ 6 * Real.log q * (k * min (Real.log (2 * k)) n / r 0 + Real.log (2 * k) * ((J + 1) * X) +
      Real.log (1 / ε) / r 0) ≤ N)
    {t : ℕ} (ht : t ≤ k) (α : Type) [Fintype α] [DecidableEq α]
    {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hY : Y.PosSemidef) :
    hsN (partCE t α (singlesP n) (Ψ N t α Y)) ≤ (1 + ε / 3) * hsN (haarCE t 0 α Y) := by
  have hlq := log_natCast_ge hq
  have hlq0 : 0 ≤ Real.log q := by linarith only [hlq]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr0 := hR.rate_pos 0 (Nat.zero_le _)
  have hm1 := one_le_capLen hq hk
  have hm0 : (1 : ℝ) ≤ capLen q k := by exact_mod_cast hm1
  have hmL := capLen_le hq hk
  have hL : 69 / 100 ≤ Real.log (2 * k) := by linarith only [log_two_le_log_two_mul hk, Real.log_two_gt_d9]
  have hX1 := hR.one_le_X
  have hJX : 1 ≤ ((J : ℝ) + 1) * X :=
    one_le_mul_of_one_le_of_one_le (by linarith only [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]) hX1
  have hlε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  -- the largest rate that is available at the threshold `2^e`
  have hne : ∀ e, ((Finset.range (J + 1)).filter fun l => l = 0 ∨ 2 * R l * capLen q k ≤ 2 ^ e).Nonempty := fun e =>
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos J), Or.inl rfl⟩⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℝ, ρ = fun e => Finset.sup' _ (hne e) r := ⟨_, rfl⟩
  have hρle : ∀ e, ∀ l ≤ J, l = 0 ∨ 2 * R l * capLen q k ≤ 2 ^ e → r l ≤ ρ e := by
    intro e l hl h
    rw [hρ]
    exact Finset.le_sup' r (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_iff.2 hl), h⟩)
  have hρmem : ∀ e, ∃ l ≤ J, ρ e = r l ∧ (l = 0 ∨ 2 * R l * capLen q k ≤ 2 ^ e) := by
    intro e
    obtain ⟨l, hl, he⟩ := Finset.exists_mem_eq_sup' (hne e) r
    obtain ⟨hl, h⟩ := Finset.mem_filter.1 hl
    refine ⟨l, Nat.lt_succ_iff.1 (Finset.mem_range.1 hl), ?_, h⟩
    rw [hρ]
    exact he
  have hρmono : Monotone ρ := by
    intro e e' hee
    obtain ⟨l, hl, he, h⟩ := hρmem e
    rw [he]
    exact hρle e' l hl (h.imp id fun h => h.trans (Nat.pow_le_pow_right (by norm_num) hee))
  have hρ0 : r 0 ≤ ρ 0 := hρle 0 0 (Nat.zero_le _) (Or.inl rfl)
  have h58 : (0 : ℝ) < 58 * capLen q k := by linarith only [hm0]
  -- `1 + log (2 m) ≤ 3.8 k`
  have hlm : 1 + Real.log (2 * capLen q k) ≤ 19 / 5 * k := by
    have h1 : Real.log (2 * capLen q k) ≤ Real.log (10 * k) :=
      Real.log_le_log (by linarith only [hm0]) (by linarith only [hmL, log_two_mul_le_natCast hk])
    have h2 : Real.log (10 * k) ≤ 4 * Real.log 2 + (k - 1) := by
      have h3 : Real.log 10 ≤ 4 * Real.log 2 := by
        have h4 : Real.log 10 ≤ Real.log (2 ^ 4) := Real.log_le_log (by norm_num) (by norm_num)
        rwa [Real.log_pow, Nat.cast_ofNat] at h4
      rw [Real.log_mul (by norm_num) (by linarith only [hk1])]
      linarith only [h3, Real.log_le_sub_one_of_pos (by linarith only [hk1] : (0 : ℝ) < k)]
    linarith only [h1, h2, hk1, Real.log_two_lt_d9]
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 29 / 20 * (19 / 5 * k) / r 0 + 29 / 20 * ((J + 1) * X) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    have h1 : 0 ≤ 29 / 20 * (19 / 5 * k) / r 0 := by positivity
    linarith only [hT, h1, hJX]
  -- the quantities in the count
  have hkr : 1 ≤ k / r 0 := (one_le_div hr0).2 ((hR.rate_le 0 (Nat.zero_le _)).trans hk1)
  have hkr0 := zero_le_one.trans hkr
  have hEr : 0 ≤ Real.log (1 / ε) / r 0 := div_nonneg hlε hr0.le
  have h3ε : Real.log (1 / (ε / 3)) / r 0 ≤ Real.log (1 / ε) / r 0 + 11 / 10 * (k / r 0) := by
    rw [mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [log_one_div_third_le hε, hk1]) hr0.le
  have u1 : 69 / 100 * (Real.log (1 / ε) / r 0) ≤ Real.log q * (Real.log (1 / ε) / r 0) :=
    mul_le_mul_of_nonneg_right hlq hEr
  have u2 : 69 / 100 * (69 / 100 * ((J + 1) * X)) ≤ Real.log q * (Real.log (2 * k) * ((J + 1) * X)) :=
    mul_le_mul hlq (mul_le_mul_of_nonneg_right hL (zero_le_one.trans hJX))
      (by linarith only [hJX]) hlq0
  refine hsN_partCE_singlesP_le_of_gains (g := fun e => ρ e / (58 * capLen q k)) (S := 58 * capLen q k * T) hq hk hn hR
    hΨ hstep (fun e => ?_) (fun e e' h => div_le_div_of_nonneg_right (hρmono h) h58.le) (mul_nonneg h58.le hT0)
    (fun E hE => ?_) hε hε1 (fun hLn => ?_) ?_ ht α hY
  · obtain ⟨l, hl, he, h⟩ := hρmem e
    exact ⟨l, hl, by rw [he], h⟩
  · have h1 := sum_inv_rate_le hR hm1 hρle (by omega : 2 ^ E ≤ n)
    have e1 : ∀ e, 1 / (ρ e / (58 * capLen q k)) = 58 * capLen q k * (1 / ρ e) := fun e => by
      rw [one_div_div, mul_one_div]
    simp only [e1]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) h58.le
    rw [hT]
    have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlm (by norm_num : (0 : ℝ) ≤ 29 / 20)) hr0.le
    linarith only [h2]
  · -- the count, first case
    refine le_trans ?_ hN
    rw [min_eq_left hLn]
    have h1 : k / (ρ 0 / (58 * capLen q k)) ≤ 58 * capLen q k * (k / r 0) := by
      rw [div_div_eq_mul_div, mul_comm (k : ℝ), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by linarith only [hk1]) hr0 hρ0) h58.le
    have h2 : k / (ρ 0 / (58 * capLen q k)) + 58 * capLen q k * T ≤ 290 * Real.log (2 * k) * (k / r 0 + T) := by
      have h3 := mul_le_mul_of_nonneg_right hmL (add_nonneg hkr0 hT0)
      linarith only [h1, h3]
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith only [hlq0] : 0 ≤ 500 * Real.log q)
    have e1 : 500 * Real.log q * (290 * Real.log (2 * k) * (k / r 0 + T)) =
        943950 * (Real.log q * (Real.log (2 * k) * (k / r 0))) +
          210250 * (Real.log q * (Real.log (2 * k) * ((J + 1) * X))) := by
      rw [hT]
      ring
    have e2 : 10 ^ 6 * Real.log q * (k * Real.log (2 * k) / r 0 + Real.log (2 * k) * ((J + 1) * X) +
        Real.log (1 / ε) / r 0) = 10 ^ 6 * (Real.log q * (Real.log (2 * k) * (k / r 0))) +
          10 ^ 6 * (Real.log q * (Real.log (2 * k) * ((J + 1) * X))) +
          10 ^ 6 * (Real.log q * (Real.log (1 / ε) / r 0)) := by ring
    have e3 : 100 * Real.log q * k / r 0 = 100 * (Real.log q * (k / r 0)) := by ring
    rw [e1] at h3
    rw [e2, e3]
    have u3 : 69 / 100 * (Real.log q * (k / r 0)) ≤ Real.log q * (Real.log (2 * k) * (k / r 0)) := by
      have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL hkr0) hlq0
      linarith only [h4]
    have u4 : 69 / 100 * (k / r 0) ≤ Real.log q * (k / r 0) := mul_le_mul_of_nonneg_right hlq hkr0
    linarith only [h3, u1, u2, u3, u4, h3ε, hkr, hEr, hJX]
  · -- the count, second case
    refine le_trans ?_ hN
    have h1 := natCast_le_two_mul_mul_min hk hn
    have h2 := div_le_div_of_nonneg_right h1 hr0.le
    generalize (k : ℝ) * min (Real.log (2 * k)) n = M at *
    have e1 : 24 * (Real.log q * M) / r 0 = 24 * (Real.log q * (M / r 0)) := by ring
    have e2 : 10 ^ 6 * Real.log q * (M / r 0 + Real.log (2 * k) * ((J + 1) * X) + Real.log (1 / ε) / r 0) =
        10 ^ 6 * (Real.log q * (M / r 0)) + 10 ^ 6 * (Real.log q * (Real.log (2 * k) * ((J + 1) * X))) +
          10 ^ 6 * (Real.log q * (Real.log (1 / ε) / r 0)) := by ring
    rw [mul_div_assoc] at h2
    rw [e1, e2]
    have u4 : 69 / 100 * (M / r 0) ≤ Real.log q * (M / r 0) :=
      mul_le_mul_of_nonneg_right hlq (by linarith only [h2, hkr0])
    linarith only [h2, u1, u2, u4, h3ε, hkr, hEr, hJX]

/-- **The norm bound for a single rate.** Let `Ψ 0, Ψ 1, …` be channels that act in the same way on every number of
copies, such that each of the first `N` steps improves exponential bounds at the rate `r` for partitions with at least
two blocks. If `N ≥ 3 · 10⁵ log(q) relCount k n ε / r`, then for every `t ≤ k` and every positive semidefinite `Y` the
squared norm of `Ψ N Y` after the twirls of all single sites is at most `1 + ε / 3` times the squared norm of `Y` after
the global Haar twirl. -/
theorem hsN_partCE_singlesP_le_of_rate {k N : ℕ} {r : ℝ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 1 ≤ n) (hr : 0 < r)
    (hr1 : r ≤ 1) {Ψ : ℕ → CopyMaps n q} (hΨ : ∀ j, DropChan (Ψ j))
    (hstep : ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
      ∀ j < N, StepGain r 2 (fun P => hsN (partCE t α P (Ψ j t α Y))) fun P => hsN (partCE t α P (Ψ (j + 1) t α Y)))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hN : 3 * 10 ^ 5 * Real.log q * relCount k n ε / r ≤ N) {t : ℕ} (ht : t ≤ k)
    (α : Type) [Fintype α] [DecidableEq α] {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hY : Y.PosSemidef) :
    hsN (partCE t α (singlesP n) (Ψ N t α Y)) ≤ (1 + ε / 3) * hsN (haarCE t 0 α Y) := by
  have hlq := log_natCast_ge hq
  have hlq0 : 0 ≤ Real.log q := by linarith only [hlq]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm1 := one_le_capLen hq hk
  have hm0 : (1 : ℝ) ≤ capLen q k := by exact_mod_cast hm1
  have hmL := capLen_le hq hk
  have hL : 69 / 100 ≤ Real.log (2 * k) := by linarith only [log_two_le_log_two_mul hk, Real.log_two_gt_d9]
  have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hlε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  have h58 : (0 : ℝ) < 58 * capLen q k := by linarith only [hm0]
  have hg0 : 0 < r / (58 * capLen q k) := div_pos hr h58
  have h1r : 1 ≤ 1 / r := (one_le_div hr).2 hr1
  have h3ε := log_one_div_third_le hε
  -- products with `log q`
  have hM := natCast_le_two_mul_mul_min hk hn
  have hMn : 0 ≤ k * min (Real.log (2 * k)) n := mul_min_log_nonneg k n
  have hLn0 := log_two_mul_mul_log_nonneg k n
  have v1 : 69 / 100 * Real.log (1 / ε) ≤ Real.log q * Real.log (1 / ε) := mul_le_mul_of_nonneg_right hlq hlε
  have v2 : 69 / 100 * (69 / 100 * Real.log n) ≤ Real.log q * (Real.log (2 * k) * Real.log n) :=
    mul_le_mul hlq (mul_le_mul_of_nonneg_right hL hln) (by linarith only [hln]) hlq0
  have v3 : 69 / 100 * (k * min (Real.log (2 * k)) n) ≤ Real.log q * (k * min (Real.log (2 * k)) n) :=
    mul_le_mul_of_nonneg_right hlq hMn
  have v4 : Real.log q * k ≤ Real.log q * (2 * (k * min (Real.log (2 * k)) n)) := mul_le_mul_of_nonneg_left hM hlq0
  refine hsN_partCE_singlesP_le_of_gains (J := 0) (g := fun _ => r / (58 * capLen q k))
    (S := 2 * Real.log n / (r / (58 * capLen q k))) hq hk hn (RateScales.single hn hr hr1) hΨ
    (fun t α _ _ Y j hj l hl => ?_) (fun _ => ⟨0, le_rfl, rfl, Or.inl rfl⟩) monotone_const (by positivity)
    (fun E hE => ?_) hε hε1 (fun hLn => ?_) ?_ ht α hY
  · obtain rfl : l = 0 := by omega
    rw [ite_eq_left rfl, mul_one]
    exact hstep t α Y j hj
  · have h2 : ((2 : ℝ) ^ E) ≤ n := by
      have h : 2 ^ E ≤ n := by omega
      exact_mod_cast h
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 := mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_gt_d9] : 1 / 2 ≤ Real.log 2)
      (Nat.cast_nonneg E : (0 : ℝ) ≤ E)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith only [h3, h4]) hg0.le
  · -- the count, first case
    refine le_trans ?_ hN
    have h2 : 58 * capLen q k * (k + 2 * Real.log n) ≤ 290 * Real.log (2 * k) * (k + 2 * Real.log n) :=
      mul_le_mul_of_nonneg_right (by linarith only [hmL]) (by linarith only [hk1, hln])
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith only [hlq0] : 0 ≤ 500 * Real.log q)
    have e1 : 500 * Real.log q * (k / (r / (58 * capLen q k)) + 2 * Real.log n / (r / (58 * capLen q k))) + 1 +
        (120 * (100 * Real.log q * k / r + Real.log (1 / (ε / 3)) / r) +
          600 * ((((0 : ℕ) : ℝ) + 1) * ((1 + Real.log n) / r))) =
        (500 * Real.log q * (58 * capLen q k * (k + 2 * Real.log n)) + r +
          (120 * (100 * (Real.log q * k) + Real.log (1 / (ε / 3))) + 600 * (1 + Real.log n))) / r := by
      field_simp
      push_cast
      ring
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ hr.le
    rw [relCount]
    rw [min_eq_left hLn] at hM v3 v4 ⊢
    linarith only [h3, v1, v2, v3, v4, h3ε, hlε, hln, hk1, hr1, hM, hLn0]
  · -- the count, second case
    refine le_trans ?_ hN
    have e1 : 120 * (24 * (Real.log q * (k * min (Real.log (2 * k)) n)) / r + Real.log (1 / (ε / 3)) / r) +
        600 * ((((0 : ℕ) : ℝ) + 1) * ((1 + Real.log n) / r)) =
        (120 * (24 * (Real.log q * (k * min (Real.log (2 * k)) n)) + Real.log (1 / (ε / 3))) +
          600 * (1 + Real.log n)) / r := by
      push_cast
      ring
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ hr.le
    rw [relCount]
    linarith only [v1, v2, v3, v4, h3ε, hlε, hln, hk1, hM, hMn]

end StrongKDesign

end
