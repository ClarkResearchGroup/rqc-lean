import Misc.Designs.Sharpenings.SlowestGraphConstants.Statement
import Misc.Designs.Sharpenings.SlowestGraphConstants.WeakAdditiveTest
import Misc.Designs.Sharpenings.SlowestGraphWeak.Proof

/-!
# Weak additive error on a lollipop: the lower bound

* `lollipopWeakAddLower : LollipopWeakAddLower`: `(1 - δ) n² log n / (4 weakGap q)` gates on random edges of a lollipop
  are not enough for any additive error below `1`.
-/

open Finset

noncomputable section

namespace StrongKDesign.SlowestGraphConstants

open StrongDesign StrongDesign.SlowestGraphWeak
open BlockEquilibration (cWall)
open ApproxDesign (DiamondLe IsWeakDesign randomEdgeLaw)

/-! ## Parameters -/

/-- A small `a` and a constant `m` for which the rate `1 - cWall (2 m) q` is at most `(1 + a) weakGap q`. -/
theorem exists_lollipop_params (q : ℕ) (δ : ℝ) (hq : 2 ≤ q) (hδ : 0 < δ) :
    ∃ (a : ℝ) (m : ℕ), 0 < a ∧ a ≤ 1 / 16 ∧ 16 * a ≤ δ ∧ 1 ≤ m ∧ 0 ≤ 1 - cWall (2 * m) (q : ℝ) ∧
      1 - cWall (2 * m) (q : ℝ) ≤ 1 ∧ 1 - cWall (2 * m) (q : ℝ) ≤ (1 + a) * weakGap q := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hg := weakGap_pos hq
  obtain ⟨a, ha⟩ : ∃ a, a = min δ 1 / 16 := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact div_pos (lt_min hδ one_pos) (by norm_num)
  have ha1 : a ≤ 1 / 16 := by
    rw [ha]
    linarith only [min_le_right δ 1]
  have haδ : 16 * a ≤ δ := by
    rw [ha]
    linarith only [min_le_left δ 1]
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / (a * weakGap q))
  obtain ⟨m, hm⟩ : ∃ m, m = N + 1 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hNm : (N : ℝ) ≤ m := Nat.cast_le.2 (by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  refine ⟨a, m, ha0, ha1, haδ, hm1, sub_nonneg.2 (BlockEquilibration.cWall_le_one hq' _),
    sub_le_self _ (BlockEquilibration.cWall_nonneg hq' (by omega)), ?_⟩
  have h1 := one_sub_cWall_le hq hm1
  have h2 : 2 / (m : ℝ) ≤ a * weakGap q := by
    have h3 := hN.trans hNm
    rw [div_le_iff₀ (mul_pos ha0 hg)] at h3
    rw [div_le_iff₀ hm0]
    linarith only [h3]
  linarith only [h1, h2]

/-- The complete graph of the lollipop alone has at least two edges. -/
theorem two_le_reE_lollipop {n L : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 16) (hn4 : (4 : ℝ) ≤ n)
    (han : 2 ≤ a * n) (hL : L ≤ n) (hLa : (L : ℝ) ≤ a * n) : (2 : ℝ) ≤ (reE (lollipop n L) : ℝ) := by
  have h1 : (1 : ℝ) ≤ n := by linarith only [hn4]
  have hκ : (0 : ℝ) ≤ (1 + a) * 0 := by simp
  have hT : (0 : ℝ) * (2 * 0) ≤ (1 - 16 * a) * ((n : ℝ) ^ 2 * 0) := by simp
  obtain ⟨g1, -⟩ := gates_arith ha0 ha1 hκ le_rfl h1 han hLa (SlowestGraph.le_two_mul_reE_lollipop hL) le_rfl hT
  have h4 : (16 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn4]
  have h5 : (11 / 16 : ℝ) * 16 ≤ (1 - 5 * a) * (n : ℝ) ^ 2 :=
    mul_le_mul (by linarith only [ha1]) h4 (by norm_num) (by linarith only [ha1])
  linarith only [g1, h5]

/-! ## The number of gates -/

/-- The last step for real numbers; `N` stands for `L - 2 m`, `P` for the power and `x` for `log n`. -/
theorem test_numbers {ε K L N P n x : ℝ} (hc : 0 < 1 - ε) (hcK : (1 - ε) * K = 2560 + 64 * (1 - ε)) (hK : 64 ≤ K)
    (hx : 0 < x) (hL : 4 ≤ L) (hN : L / 2 ≤ N) (hnL : n ≤ 4 * x * L) (hP : 0 ≤ P) (hPn : K * x ≤ n * P ^ 2) :
    2 < N * P ∧ 40 * L < (1 - ε) * (N * P - 2) ^ 2 := by
  have hL0 : 0 < L := by linarith only [hL]
  have h1 : K ≤ 4 * L * P ^ 2 := by
    have h2 := hPn.trans (mul_le_mul_of_nonneg_right hnL (sq_nonneg P))
    have h3 : K * x ≤ 4 * L * P ^ 2 * x := by linarith only [h2]
    exact le_of_mul_le_mul_right h3 hx
  obtain ⟨S, hS⟩ : ∃ S, S = N * P := ⟨_, rfl⟩
  rw [← hS]
  have hLP : 0 ≤ L / 2 * P := mul_nonneg (by linarith only [hL0]) hP
  have hLS : L / 2 * P ≤ S := by
    rw [hS]
    exact mul_le_mul_of_nonneg_right hN hP
  have hS0 : 0 ≤ S := hLP.trans hLS
  have h2 : L * K / 16 ≤ S ^ 2 := by
    have h3 := pow_le_pow_left₀ hLP hLS 2
    have h4 := mul_le_mul_of_nonneg_left h1 hL0.le
    have h5 : (L / 2 * P) ^ 2 = L * (4 * L * P ^ 2) / 16 := by ring
    rw [h5] at h3
    linarith only [h3, h4]
  have hS4 : 4 ≤ S := by
    by_contra h
    have h3 : 0 ≤ S * (4 - S) := mul_nonneg hS0 (by linarith only [h])
    have h4 : (4 : ℝ) * 64 ≤ L * K := mul_le_mul hL hK (by norm_num) hL0.le
    have h5 : S * (4 - S) = 4 * S - S ^ 2 := by ring
    linarith only [h, h2, h3, h4, h5]
  have h3 : (S / 2) ^ 2 ≤ (S - 2) ^ 2 := pow_le_pow_left₀ (by linarith only [hS0]) (by linarith only [hS4]) 2
  have h4 : L * K / 16 / 4 ≤ (S - 2) ^ 2 := by
    have h5 : (S / 2) ^ 2 = S ^ 2 / 4 := by ring
    linarith only [h2, h3, h5]
  have h5 := mul_le_mul_of_nonneg_left h4 hc.le
  have h6 : (1 - ε) * (L * K / 16 / 4) = 40 * L + L * (1 - ε) := by
    calc (1 - ε) * (L * K / 16 / 4) = L * ((1 - ε) * K) / 64 := by ring
      _ = L * (2560 + 64 * (1 - ε)) / 64 := by rw [hcK]
      _ = 40 * L + L * (1 - ε) := by ring
  have h7 := mul_pos hL0 hc
  exact ⟨by linarith only [hS4], by linarith only [h5, h6, h7]⟩

/-- **The number of gates.** For `T ≤ (1 - δ) n² log n / (4 weakGap q)` the finite bound of `lollipop_test_finite` fails
with the fixed error `ε < 1`. `m` depends on `q` and `δ` only. -/
theorem lollipop_test_arith (q : ℕ) (ε δ : ℝ) (hq : 2 ≤ q) (hε1 : ε < 1) (hδ : 0 < δ) :
    ∃ m n₀ : ℕ, 1 ≤ m ∧ ∀ n : ℕ, n₀ ≤ n → 1 ≤ n ∧ n / Nat.log 2 n < n ∧
      2 ≤ reE (lollipop n (n / Nat.log 2 n)) ∧
      ∀ T : ℕ, (T : ℝ) ≤ (1 - δ) * ((n : ℝ) ^ 2 * Real.log n / (4 * weakGap q)) →
        2 < ((n / Nat.log 2 n - 2 * m : ℕ) : ℝ) *
            (1 - (1 - cWall (2 * m) (q : ℝ)) / (reE (lollipop n (n / Nat.log 2 n)) : ℝ)) ^ T ∧
        40 * ((n / Nat.log 2 n : ℕ) : ℝ) < (1 - ε) * (((n / Nat.log 2 n - 2 * m : ℕ) : ℝ) *
            (1 - (1 - cWall (2 * m) (q : ℝ)) / (reE (lollipop n (n / Nat.log 2 n)) : ℝ)) ^ T - 2) ^ 2 := by
  have hg := weakGap_pos hq
  have hc : 0 < 1 - ε := sub_pos.2 hε1
  obtain ⟨a, m, ha0, ha1, haδ, hm1, hκ0, hκ2, hκ1⟩ := exists_lollipop_params q δ hq hδ
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2560 / (1 - ε) + 64 := ⟨_, rfl⟩
  have hcK : (1 - ε) * K = 2560 + 64 * (1 - ε) := by
    have h1 : 2560 / (1 - ε) * (1 - ε) = 2560 := div_mul_cancel₀ _ hc.ne'
    rw [hK]
    linear_combination h1
  have hK64 : 64 ≤ K := by
    rw [hK]
    linarith only [div_pos (by norm_num : (0 : ℝ) < 2560) hc]
  -- the number of sites
  obtain ⟨x₁, hx₁⟩ := TorusWeak.poly_le_exp one_pos (16 * m) 1
  obtain ⟨x₂, hx₂⟩ := TorusWeak.poly_le_exp (mul_pos (by norm_num : (0 : ℝ) < 8) ha0) K 1
  obtain ⟨n₁, h₁⟩ := path_length ha0
  obtain ⟨n₂, h₂⟩ := exists_nat_ge (2 / a)
  obtain ⟨n₃, h₃⟩ := exists_log_ge (max 1 (max x₁ x₂))
  refine ⟨m, max (max n₁ n₂) (max n₃ 4), hm1, fun n hn => ?_⟩
  obtain ⟨hn₁, hn₂⟩ : n₁ ≤ n ∧ n₂ ≤ n := max_le_iff.1 ((le_max_left _ _).trans hn)
  obtain ⟨hn₃, hn4⟩ : n₃ ≤ n ∧ 4 ≤ n := max_le_iff.1 ((le_max_right _ _).trans hn)
  obtain ⟨hL, hLa, hnL⟩ := h₁ n hn₁
  obtain ⟨L, hLe⟩ : ∃ L, L = n / Nat.log 2 n := ⟨_, rfl⟩
  rw [← hLe] at hL hLa hnL ⊢
  have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hn0 : (0 : ℝ) < n := by linarith only [hn4']
  have hxm := h₃ n hn₃
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log n := ⟨_, rfl⟩
  rw [← hx] at hxm hnL
  have hexp : Real.exp x = n := by rw [hx, Real.exp_log hn0]
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hxm
  have hx0 : 0 < x := by linarith only [hx1]
  have hb1 : 16 * m * x ≤ n := by
    have h4 := hx₁ x ((le_max_left _ _).trans ((le_max_right _ _).trans hxm))
    rwa [pow_one, one_mul, hexp] at h4
  have hb2 : K * x ≤ Real.exp (8 * a * x) := by
    have h4 := hx₂ x ((le_max_right _ _).trans ((le_max_right _ _).trans hxm))
    rwa [pow_one] at h4
  have han : 2 ≤ a * n := by
    have h4 : 2 / a ≤ (n : ℝ) := h₂.trans (Nat.cast_le.2 hn₂)
    rw [div_le_iff₀ ha0] at h4
    linarith only [h4]
  have hE2 := two_le_reE_lollipop ha0 ha1 hn4' han hL.le hLa
  -- the path is long compared with `m`
  have hL4 : 4 * (m : ℝ) ≤ L := by
    have h4 : 4 * (m : ℝ) * (4 * x) ≤ L * (4 * x) := by linarith only [hb1, hnL]
    exact le_of_mul_le_mul_right h4 (by linarith only [hx0])
  have hL4' : 2 * m ≤ L := by
    have h4 : 4 * m ≤ L := by exact_mod_cast hL4
    omega
  have hN : (L : ℝ) / 2 ≤ ((L - 2 * m : ℕ) : ℝ) := by
    rw [Nat.cast_sub hL4', Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hL4]
  refine ⟨by omega, hL, by exact_mod_cast hE2, fun T hT => ?_⟩
  rw [← hx] at hT
  -- the number of gates
  have hT2 : (T : ℝ) * (2 * weakGap q) ≤ (1 - 16 * a) * ((n : ℝ) ^ 2 * (x / 2)) := by
    have h4 := mul_le_mul_of_nonneg_right hT (mul_pos two_pos hg).le
    have h5 : (n : ℝ) ^ 2 * x / (4 * weakGap q) * (2 * weakGap q) = (n : ℝ) ^ 2 * (x / 2) := by
      rw [div_mul_eq_mul_div, div_eq_iff (mul_pos (by norm_num) hg).ne']
      ring
    rw [mul_assoc (1 - δ), h5] at h4
    exact h4.trans (mul_le_mul_of_nonneg_right (by linarith only [haδ])
      (mul_nonneg (sq_nonneg _) (by linarith only [hx0])))
  have hx2 : 0 ≤ x / 2 := by linarith only [hx0]
  obtain ⟨-, g2⟩ := gates_arith ha0 ha1 hκ1 hx2 (by linarith only [hn4']) han hLa
    (SlowestGraph.le_two_mul_reE_lollipop hL.le) (Nat.cast_nonneg T) hT2
  have p1 := exp_neg_le_pow hκ0 hκ2 hE2 g2
  obtain ⟨P, hP⟩ : ∃ P, P = (1 - (1 - cWall (2 * m) (q : ℝ)) / (reE (lollipop n L) : ℝ)) ^ T := ⟨_, rfl⟩
  rw [← hP] at p1 ⊢
  have hP0 : 0 ≤ P := (Real.exp_pos _).le.trans p1
  have hPn : K * x ≤ n * P ^ 2 := by
    have h4 : Real.exp (-((1 - 8 * a) * (x / 2))) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le p1 2
    have h5 : (n : ℝ) * Real.exp (-((1 - 8 * a) * (x / 2))) ^ 2 = Real.exp (8 * a * x) := by
      rw [← hexp, sq, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    exact hb2.trans (h5.symm.le.trans (mul_le_mul_of_nonneg_left h4 hn0.le))
  exact test_numbers hc hcK hK64 hx0 (by linarith only [hL4, hm1']) hN (by linarith only [hnL]) hP0 hPn

/-- **The lower bound on a lollipop** (`LollipopWeakAddLower`). -/
theorem lollipopWeakAddLower : LollipopWeakAddLower := by
  intro q ε δ hq hε hε1 hδ
  have : NeZero q := ⟨by omega⟩
  obtain ⟨m, n₀, hm, h⟩ := lollipop_test_arith q ε δ hq hε1 hδ
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨hn1, hL, hE, hT⟩ := h n hn
  refine ⟨SlowestGraph.lollipop_connected hn1, fun T hT' => ?_⟩
  obtain ⟨h2, h3⟩ := hT T hT'
  have h0 := reW_nonneg (lollipop n (n / Nat.log 2 n))
  have h1 := sum_reW (G := lollipop n (n / Nat.log 2 n)) (by omega)
  refine ⟨fun hD => ?_, fun k hk hD => ?_⟩
  · rw [← ApproxDesign.scheduleLaw_iidSchedule _ h0 h1 T] at hD
    have h4 := tv_siteTest_le_of_diamondLe _ hD
    rw [mul_div_cancel_left₀ ε (two_ne_zero' ℝ)] at h4
    exact absurd (lollipop_test_finite hq hL hm hE h0 h1 h4 h2) (not_le.2 h3)
  · rw [← ApproxDesign.scheduleLaw_iidSchedule _ h0 h1 T] at hD
    have h4 := GateCount.tv_siteTest_le _
      (ApproxDesign.weakErrLe_randLaw_of_isWeakDesign (by omega) hD 2 hk)
    exact absurd (lollipop_test_finite hq hL hm hE h0 h1 h4 h2) (not_le.2 h3)

end StrongKDesign.SlowestGraphConstants

end
