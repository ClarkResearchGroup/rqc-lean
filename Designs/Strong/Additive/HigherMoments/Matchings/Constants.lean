import Designs.Strong.Additive.HigherMoments.Matchings.CountOneState
import Designs.Strong.Additive.HigherMoments.Matchings.OneState
import Designs.KCopies.Step7CloseRecursion.Constants

/-!
# Random matchings: constants of the `Q`-sector decay

The sets have `3 B` sites with `B = mqB = O(log(2k))`, large enough that the coefficient `β = lem7C / q^{3B}` of the
convolution in `match_count_seed` satisfies `β (c k² + 1) ≤ 1/6000`. The rate of the closing recursion is `1/mqM`,
`mqM = O(k log(2k))`, the Bell weights are needed on at most `mqL = O(log(2nk/t))` sites, and `mqN` layers suffice.

## Main results

* `mq_small`: the smallness of the convolution coefficient;
* `mq_term1`, `mq_term2`: each of the two terms of the decay bound is at most `t/2`;
* **`mq_bounds`**: `mqB ≤ mqCL log(2k)`, `mqL ≤ mqCL log(2nk/t)`, `mqN ≤ mqCN k log(2k) log(2nk/t)`, where `mqCL` and
  `mqCN` are explicit functions of `q` and `γ`;
* **`mqC_fifth`**: at `γ = 1/5`, `mqCL ≤ 2000 (1 + log q)` and `mqCN ≤ 2.05 · 10¹² (1 + log q)²`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten

variable {n q k r r' : ℕ} {γ t : ℝ}

/-! ## The constants -/

/-- The threshold `K`, with `q^{mqB} ≥ K k³`. -/
def mqK (q : ℕ) (γ : ℝ) : ℕ := ⌈6000 * (6 * (10 + 63 * Real.log q)) * (matchCountC q γ + 1)⌉₊

/-- The block length. -/
def mqB (q k : ℕ) (γ : ℝ) : ℕ := max (pfW q k) (Nat.clog q (mqK q γ * k ^ 3))

/-- The inverse rate per layer. -/
def mqM (q k : ℕ) (γ : ℝ) : ℝ := 10 * (staticC q γ * k * mqB q k γ) + 40

/-- The part of the initial value that depends only on `k`. -/
def mqW (q k : ℕ) (γ : ℝ) : ℝ :=
  4 * (3 * (staticC q γ * k * mqB q k γ) * k * Real.log q + rsBk q k + 2 * k * Real.log q)

/-- The part of the cutoff quantity that depends only on `k`. -/
def mqV (q k : ℕ) (γ : ℝ) : ℝ := 8 * rsBk q k * (mqM q k γ + 1)

/-- The cutoff on the sizes of the Bell weights. -/
def mqL (n q k : ℕ) (γ t : ℝ) : ℕ := 2 * max ⌈Real.logb q (2 * n * mqV q k γ / t)⌉₊ (3 * mqB q k γ + 1)

/-- The number of layers. -/
def mqN (n q k : ℕ) (γ t : ℝ) : ℕ := max 1 ⌈2 * mqM q k γ * Real.log (2 * n * mqW q k γ / t)⌉₊

/-! ## Positivity -/

theorem five_le_mqB (q k : ℕ) (γ : ℝ) : 5 ≤ mqB q k γ := le_trans (le_max_left 5 _) (le_max_left _ _)

theorem pfW_le_mqB (q k : ℕ) (γ : ℝ) : pfW q k ≤ mqB q k γ := le_max_left _ _

theorem three_mqB_lt_mqL (n q k : ℕ) (γ t : ℝ) : 3 * mqB q k γ < mqL n q k γ t := by
  unfold mqL
  have := le_max_right ⌈Real.logb q (2 * n * mqV q k γ / t)⌉₊ (3 * mqB q k γ + 1)
  omega

theorem one_le_mqN (n q k : ℕ) (γ t : ℝ) : 1 ≤ mqN n q k γ t := le_max_left _ _

theorem forty_le_mqM (hq : 1 ≤ q) : 40 ≤ mqM q k γ := by
  unfold mqM
  have := staticC_nonneg hq γ
  have : 0 ≤ staticC q γ * k * mqB q k γ := by positivity
  linarith

theorem two_le_rsBk (hq : 2 ≤ q) (k : ℕ) : 2 ≤ rsBk q k := by
  unfold rsBk rsB0 rsR
  have := rs_log_q_nonneg hq
  have h1 : 0 ≤ (6 * (k : ℝ) + 6 + 2 * (2 ^ 97 - 1) * k) * Real.log q := by
    have : (0 : ℝ) ≤ 2 ^ 97 - 1 := by norm_num
    positivity
  have h2 : 0 ≤ 296 * (128 * (k : ℝ) * Real.log q) := by positivity
  linarith

theorem mqV_pos (hq : 2 ≤ q) : 0 < mqV q k γ := by
  unfold mqV
  have := two_le_rsBk hq k
  have := forty_le_mqM (k := k) (γ := γ) (by omega : 1 ≤ q)
  have h1 : (0 : ℝ) < 8 * rsBk q k := by linarith
  exact mul_pos h1 (by linarith)

theorem mqW_ge (hq : 2 ≤ q) : 8 ≤ mqW q k γ := by
  unfold mqW
  have := two_le_rsBk hq k
  have := rs_log_q_nonneg hq
  have := staticC_nonneg (by omega : 1 ≤ q) γ
  have h1 : 0 ≤ 3 * (staticC q γ * k * mqB q k γ) * k * Real.log q := by positivity
  have h2 : 0 ≤ 2 * (k : ℝ) * Real.log q := by positivity
  linarith

/-! ## Smallness of the convolution coefficient -/

/-- `β (c k² + 1) ≤ 1/6000`. -/
theorem mq_small (hq : 2 ≤ q) (hk : 2 ≤ k) (hrk : (r + 1) + (r' + 1) ≤ k) :
    lem7C q r r' (3 * mqB q k γ) / (q : ℝ) ^ (3 * mqB q k γ) * (matchCountC q γ * (k : ℝ) ^ 2 + 1) ≤
      1 / 6000 := by
  have hlq := rs_log_q_nonneg hq
  have hC := matchCountC_nonneg hq γ
  set B := mqB q k γ with hB
  set E : ℝ := 6 * (10 + 63 * Real.log q) with hE
  set C := matchCountC q γ with hCd
  have hE0 : 0 < E := by positivity
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast le_trans (by norm_num : 1 ≤ 5) (five_le_mqB q k γ)
  have h7 : lem7C q r r' (3 * B) ≤ E * (k : ℝ) ^ 3 * B := by
    have hK : bellK0 r r' ≤ k := bellK0_le_k hrk
    have hK0 := bellK0_nonneg r r'
    have hrr : ((r : ℝ) + 1) * ((r' : ℝ) + 1) * 4 ≤ (k : ℝ) ^ 2 := by
      have h : ((r : ℝ) + 1) + ((r' : ℝ) + 1) ≤ k := by exact_mod_cast hrk
      have h0 : (0 : ℝ) ≤ ((r : ℝ) + 1) + ((r' : ℝ) + 1) := by positivity
      nlinarith [sq_nonneg ((r : ℝ) - r'), mul_le_mul h h h0 (le_trans h0 h)]
    have h2 : 10 + 52 / 5 * (2 * bellK0 r r' * ((3 * B : ℕ) : ℝ) * Real.log q) ≤
        (10 + 63 * Real.log q) * k * B := by
      have h3 : bellK0 r r' * ((3 * B : ℕ) : ℝ) * Real.log q ≤ k * (3 * B) * Real.log q := by
        push_cast
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by positivity)) hlq
      have h4 : 1 ≤ (k : ℝ) * B := one_le_mul_of_one_le_of_one_le hk1 hB1
      have h5 : 0 ≤ (k : ℝ) * B * Real.log q := by positivity
      nlinarith only [h3, h4, h5]
    have h6 : 0 ≤ 10 + 52 / 5 * (2 * bellK0 r r' * ((3 * B : ℕ) : ℝ) * Real.log q) := by
      have : 0 ≤ bellK0 r r' * ((3 * B : ℕ) : ℝ) * Real.log q := by positivity
      linarith
    unfold lem7C
    have h8 : 24 * ((r : ℝ) + 1) * ((r' : ℝ) + 1) ≤ 6 * (k : ℝ) ^ 2 := by linarith
    refine (mul_le_mul h8 h2 h6 (by positivity)).trans (le_of_eq ?_)
    rw [hE]
    ring
  have hqB : mqK q γ * k ^ 3 ≤ q ^ B := by
    exact (Nat.le_pow_clog (by omega) _).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hBq : B ≤ q ^ B := (Nat.lt_pow_self (by omega : 1 < q)).le
  set Q : ℝ := (q : ℝ) ^ B with hQ
  have hQ0 : 0 < Q := by
    have : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    positivity
  have hQB : (B : ℝ) ≤ Q := by rw [hQ]; exact_mod_cast hBq
  have hQK : (mqK q γ : ℝ) * (k : ℝ) ^ 3 ≤ Q := by rw [hQ]; exact_mod_cast hqB
  have hK : 6000 * E * (C + 1) ≤ (mqK q γ : ℝ) := Nat.le_ceil _
  have hK0 : 0 < (mqK q γ : ℝ) := lt_of_lt_of_le (by positivity) hK
  have h9 : (q : ℝ) ^ (3 * B) = Q * (Q * Q) := by
    rw [hQ, show 3 * B = B + (B + B) by ring, pow_add, pow_add]
  have hCk : C * (k : ℝ) ^ 2 + 1 ≤ (C + 1) * (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
    nlinarith
  have h10 : 6000 * (E * (C + 1)) * (k : ℝ) ^ 5 ≤ Q * Q := by
    have h11 : 6000 * E * (C + 1) * (k : ℝ) ^ 5 ≤ (mqK q γ : ℝ) * (mqK q γ : ℝ) * (k : ℝ) ^ 6 := by
      have h12 : (1 : ℝ) ≤ mqK q γ := by
        have : 0 < mqK q γ := by exact_mod_cast hK0
        exact_mod_cast this
      have h13 : (mqK q γ : ℝ) ≤ (mqK q γ : ℝ) * (mqK q γ : ℝ) := le_mul_of_one_le_left hK0.le h12
      exact mul_le_mul (hK.trans h13) (pow_le_pow_right₀ hk1 (by norm_num)) (by positivity) (by positivity)
    have h14 := mul_le_mul hQK hQK (by positivity) hQ0.le
    have e : (mqK q γ : ℝ) * (mqK q γ : ℝ) * (k : ℝ) ^ 6 =
        (mqK q γ : ℝ) * (k : ℝ) ^ 3 * ((mqK q γ : ℝ) * (k : ℝ) ^ 3) := by ring
    linarith
  rw [h9, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h7' : lem7C q r r' (3 * B) * (C * (k : ℝ) ^ 2 + 1) ≤ E * (k : ℝ) ^ 3 * B * ((C + 1) * (k : ℝ) ^ 2) :=
    mul_le_mul h7 hCk (by positivity) (by positivity)
  have e : E * (k : ℝ) ^ 3 * B * ((C + 1) * (k : ℝ) ^ 2) = E * (C + 1) * (k : ℝ) ^ 5 * B := by ring
  have h15 : E * (C + 1) * (k : ℝ) ^ 5 * B ≤ E * (C + 1) * (k : ℝ) ^ 5 * Q :=
    mul_le_mul_of_nonneg_left hQB (by positivity)
  have h16 := mul_le_mul_of_nonneg_right h10 hQ0.le
  have e2 : 6000 * (E * (C + 1)) * (k : ℝ) ^ 5 * Q = 6000 * (E * (C + 1) * (k : ℝ) ^ 5 * Q) := by ring
  have e3 : 1 / 6000 * (Q * (Q * Q)) = 1 / 6000 * (Q * Q * Q) := by ring
  rw [e3]
  linarith

/-! ## The two terms of the decay bound -/

theorem mq_term1 (hn : 1 ≤ n) (hq : 2 ≤ q) (ht : 0 < t) {T : ℕ} (hT : mqN n q k γ t ≤ T) :
    n * mqW q k γ / (1 + 1 / mqM q k γ) ^ T ≤ t / 2 := by
  have hq1 : 1 ≤ q := by omega
  have h40 := forty_le_mqM (k := k) (γ := γ) hq1
  have hM : 0 < mqM q k γ := by linarith
  have hu0 : 0 < 1 / mqM q k γ := one_div_pos.2 hM
  have hu1 : 1 / mqM q k γ ≤ 1 := by rw [div_le_one hM]; linarith
  have hW := mqW_ge (k := k) (γ := γ) hq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hX : 0 < 2 * n * mqW q k γ / t := by
    have : 0 < mqW q k γ := by linarith
    positivity
  have hT' : 2 / (1 / mqM q k γ) * Real.log (2 * n * mqW q k γ / t) ≤ T := by
    have e : 2 / (1 / mqM q k γ) = 2 * mqM q k γ := by field_simp
    rw [e]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hT)
  have hmain := le_one_add_pow hu0 hu1 hX hT'
  rw [div_le_iff₀ (by positivity)]
  have := (div_le_iff₀ ht).mp hmain
  linarith

theorem mq_term2 (hn : 1 ≤ n) (hq : 2 ≤ q) (ht : 0 < t) :
    4 * n * rsBk q k * (((mqL n q k γ t : ℝ) + 1) / (q : ℝ) ^ mqL n q k γ t) * (mqM q k γ + 1) ≤ t := by
  have hV := mqV_pos (k := k) (γ := γ) hq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set Y : ℝ := 2 * n * mqV q k γ / t with hY
  have hY0 : 0 < Y := by positivity
  have h2 : 2 * ⌈Real.logb q Y⌉₊ ≤ mqL n q k γ t := by
    unfold mqL
    have := le_max_left ⌈Real.logb q (2 * n * mqV q k γ / t)⌉₊ (3 * mqB q k γ + 1)
    rw [hY]
    omega
  have hdiv : ((mqL n q k γ t : ℝ) + 1) / (q : ℝ) ^ mqL n q k γ t ≤ 2 / Y :=
    (succ_div_pow_le hq h2).trans
      (div_le_div_of_nonneg_left (by norm_num) hY0 (pow_le_of_logb_le hq hY0 le_rfl))
  have hb := two_le_rsBk hq k
  have h40 := forty_le_mqM (k := k) (γ := γ) (by omega : 1 ≤ q)
  have h3 := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 4 * n * rsBk q k by
    have : 0 ≤ rsBk q k := by linarith
    positivity)
  refine (mul_le_mul_of_nonneg_right h3 (by linarith)).trans
    ((le_of_eq (?_ : _ = t / 2)).trans (by linarith))
  have hr : rsBk q k ≠ 0 := by intro h; rw [h] at hb; linarith
  have hm : mqM q k γ + 1 ≠ 0 := by intro h; linarith
  rw [hY]
  unfold mqV
  field_simp
  ring

/-! ## Sizes -/

/-- The coefficient of `log(2k)` in the bound on the block length. -/
def mqCB (q : ℕ) (γ : ℝ) : ℝ := 20 + 2 * Real.log (mqK q γ)

/-- The coefficient of `k log(2k)` in the bound on the inverse rate. -/
def mqCM (q : ℕ) (γ : ℝ) : ℝ := 10 * staticC q γ * mqCB q γ + 40

/-- The coefficient of `log(2k)` in the bounds on `log mqV` and `log mqW`. -/
def mqCV (q : ℕ) (γ : ℝ) : ℝ := Real.log (2 ^ 104 * ((1 + Real.log q) * mqCM q γ)) + 3

/-- The coefficient of the logarithm in the bounds on the block length and on the cutoff. -/
def mqCL (q : ℕ) (γ : ℝ) : ℝ := 4 * (1 + mqCV q γ) + 6 * mqCB q γ + 4

/-- The coefficient of `k log(2k) log(2nk/t)` in the bound on the number of layers. -/
def mqCN (q : ℕ) (γ : ℝ) : ℝ := 2 * mqCM q γ * (1 + mqCV q γ) + 1

theorem one_le_mqK (hq : 2 ≤ q) (γ : ℝ) : 1 ≤ mqK q γ := by
  have hlq := rs_log_q_nonneg hq
  have := matchCountC_nonneg hq γ
  exact Nat.ceil_pos.2 (by positivity)

theorem twenty_le_mqCB (hq : 2 ≤ q) (γ : ℝ) : 20 ≤ mqCB q γ := by
  have : 0 ≤ Real.log (mqK q γ) := Real.log_nonneg (by exact_mod_cast one_le_mqK hq γ)
  unfold mqCB
  linarith

theorem forty_le_mqCM (hq : 2 ≤ q) (γ : ℝ) : 40 ≤ mqCM q γ := by
  have := twenty_le_mqCB hq γ
  have := staticC_nonneg (by omega : 1 ≤ q) γ
  have : 0 ≤ 10 * staticC q γ * mqCB q γ := mul_nonneg (by positivity) (by linarith)
  unfold mqCM
  linarith

theorem one_le_log_arg (hq : 2 ≤ q) (γ : ℝ) : 1 ≤ 2 ^ 104 * ((1 + Real.log q) * mqCM q γ) := by
  have := rs_log_q_nonneg hq
  have := forty_le_mqCM hq γ
  exact one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))

theorem three_le_mqCV (hq : 2 ≤ q) (γ : ℝ) : 3 ≤ mqCV q γ := by
  have := Real.log_nonneg (one_le_log_arg hq γ)
  unfold mqCV
  linarith

theorem mqCL_pos (hq : 2 ≤ q) (γ : ℝ) : 0 < mqCL q γ := by
  have := three_le_mqCV hq γ
  have := twenty_le_mqCB hq γ
  unfold mqCL
  linarith

theorem mqCN_pos (hq : 2 ≤ q) (γ : ℝ) : 0 < mqCN q γ := by
  have := three_le_mqCV hq γ
  have := forty_le_mqCM hq γ
  have : 0 ≤ 2 * mqCM q γ * (1 + mqCV q γ) := mul_nonneg (by linarith) (by linarith)
  unfold mqCN
  linarith

theorem mqB_le_log (hq : 2 ≤ q) (γ : ℝ) (hk : 2 ≤ k) : (mqB q k γ : ℝ) ≤ mqCB q γ * Real.log (2 * k) := by
  have hK1 := one_le_mqK hq γ
  have hlK : 0 ≤ Real.log (mqK q γ) := Real.log_nonneg (by exact_mod_cast hK1)
  have hl := one_le_log_two_mul hk
  have h2 := Real.log_two_gt_d9
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hK0 : (0 : ℝ) < mqK q γ := by exact_mod_cast hK1
  have hlKl := mul_le_mul_of_nonneg_left hl hlK
  have hclog : (Nat.clog q (mqK q γ * k ^ 3) : ℝ) ≤ (20 + 2 * Real.log (mqK q γ)) * Real.log (2 * k) := by
    rw [← Real.natCeil_logb_natCast]
    set X : ℝ := ((mqK q γ * k ^ 3 : ℕ) : ℝ) with hX
    have hX1 : (1 : ℝ) ≤ X := by
      rw [hX]
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (pow_ne_zero 3 (by omega)))
    have hx0 : 0 ≤ Real.logb q X := Real.logb_nonneg (by exact_mod_cast (by omega : 1 < q)) hX1
    have hb : Real.logb q X ≤ 2 * (Real.log (mqK q γ) + 3 * Real.log (2 * k)) := by
      have hlq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
      have hlk : Real.log k ≤ Real.log (2 * k) := Real.log_le_log hk0 (by linarith)
      have hlX : Real.log X = Real.log (mqK q γ) + 3 * Real.log k := by
        rw [hX]
        push_cast
        rw [Real.log_mul hK0.ne' (by positivity), Real.log_pow]
        norm_num
      unfold Real.logb
      rw [div_le_iff₀ (by linarith), hlX]
      have h3 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * Real.log q by linarith)
        (show 0 ≤ Real.log (mqK q γ) + 3 * Real.log (2 * k) by linarith)
      nlinarith only [h3, hlk]
    have := Nat.ceil_lt_add_one hx0
    nlinarith only [this, hb, hl, hlKl]
  have hpf := pfW_le_twelve_log hq hk
  unfold mqB mqCB
  rw [Nat.cast_max]
  refine max_le (hpf.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))) hclog

theorem mqM_le (hq : 2 ≤ q) (γ : ℝ) (hk : 2 ≤ k) : mqM q k γ ≤ mqCM q γ * (k * Real.log (2 * k)) := by
  have hs := staticC_nonneg (by omega : 1 ≤ q) γ
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkl : 1 ≤ (k : ℝ) * Real.log (2 * k) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_log_two_mul hk)
  have h1 := mul_le_mul_of_nonneg_left (mqB_le_log hq γ hk) (show 0 ≤ 10 * staticC q γ * k by positivity)
  unfold mqM mqCM
  linarith only [h1, hkl]

theorem rsBk_le (hq : 2 ≤ q) (hk : 2 ≤ k) : rsBk q k ≤ 2 ^ 99 * (k * (1 + Real.log q)) := by
  have hx := rs_log_q_nonneg hq
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  unfold rsBk rsB0
  set x := Real.log q
  have hR : (40000 : ℝ) ≤ rsR := by unfold rsR; norm_num
  have e : (2 : ℝ) ^ 99 = 4 * rsR + 4 := by unfold rsR; norm_num
  rw [e]
  have h1 : 2 * x ≤ k * x := mul_le_mul_of_nonneg_right hk' hx
  have h2 : 0 ≤ (rsR - 40000) * (k * x) := mul_nonneg (by linarith) (by positivity)
  have h3 : 0 ≤ (rsR - 40000) * k := mul_nonneg (by linarith) (by linarith)
  linarith only [h1, h2, h3, hk', hx]

/-- Both parts of the arguments of the logarithms that depend on `k` are at most `2¹⁰⁴ (1 + log q) mqCM k³`. -/
theorem mqV_mqW_le (hq : 2 ≤ q) (γ : ℝ) (hk : 2 ≤ k) :
    mqV q k γ ≤ 2 ^ 104 * ((1 + Real.log q) * mqCM q γ) * (k : ℝ) ^ 3 ∧
      mqW q k γ ≤ 2 ^ 104 * ((1 + Real.log q) * mqCM q γ) * (k : ℝ) ^ 3 := by
  have hx := rs_log_q_nonneg hq
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hCM := forty_le_mqCM hq γ
  have hb := rsBk_le hq hk
  have hM := mqM_le hq γ hk
  have hM0 := forty_le_mqM (k := k) (γ := γ) (by omega : 1 ≤ q)
  have hMd : mqM q k γ = 10 * (staticC q γ * k * mqB q k γ) + 40 := rfl
  have hVd : mqV q k γ = 8 * rsBk q k * (mqM q k γ + 1) := rfl
  have hWd : mqW q k γ =
      4 * (3 * (staticC q γ * k * mqB q k γ) * k * Real.log q + rsBk q k + 2 * k * Real.log q) := rfl
  rw [hVd, hWd]
  set M := mqM q k γ
  set CM := mqCM q γ
  set x := Real.log q
  have hCk : 1 ≤ CM * (k : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
  have hM2 : M ≤ 2 * (CM * (k : ℝ) ^ 2) := by
    have h1 := Real.log_le_self (show (0 : ℝ) ≤ 2 * k by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ CM * k from mul_nonneg (by linarith) hk0.le)
    linarith only [hM, h2]
  set Z : ℝ := (1 + x) * CM * (k : ℝ) ^ 3 with hZ
  have hkZ : k * (1 + x) ≤ Z := by
    have h := mul_le_mul_of_nonneg_left hCk (show 0 ≤ k * (1 + x) by positivity)
    rw [hZ]
    linarith only [h]
  have hZ0 : 0 ≤ Z := le_trans (by positivity) hkZ
  have e : 2 ^ 104 * ((1 + x) * CM) * (k : ℝ) ^ 3 = 32 * 2 ^ 99 * Z := by
    rw [hZ]
    ring
  rw [e]
  constructor
  · have h1 : M + 1 ≤ 3 * (CM * (k : ℝ) ^ 2) := by linarith only [hM2, hCk]
    have h2 := mul_le_mul hb h1 (by linarith) (by positivity)
    have e2 : 2 ^ 99 * (k * (1 + x)) * (3 * (CM * (k : ℝ) ^ 2)) = 3 * (2 ^ 99 * Z) := by
      rw [hZ]
      ring
    have h3 : 0 ≤ 2 ^ 99 * Z := by positivity
    rw [e2] at h2
    linarith only [h2, h3]
  · have h1 : staticC q γ * k * mqB q k γ ≤ CM * (k : ℝ) ^ 2 := by
      linarith only [hMd, hM2, hCk]
    have h2 : 3 * (staticC q γ * k * mqB q k γ) * k * x ≤ 3 * Z := by
      have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ k * x by positivity)
      have h4 : 0 ≤ CM * (k : ℝ) ^ 3 := mul_nonneg (by linarith) (by positivity)
      rw [hZ]
      linarith only [h3, h4]
    have h5 : k * x ≤ Z := by linarith only [hkZ, hk0]
    have h6 : 2 ^ 99 * (k * (1 + x)) ≤ 2 ^ 99 * Z := mul_le_mul_of_nonneg_left hkZ (by positivity)
    have h7 : 1 * Z ≤ 2 ^ 99 * Z := mul_le_mul_of_nonneg_right (by norm_num) hZ0
    linarith only [h2, hb, h5, h6, h7]

theorem log_le_mqCV (hq : 2 ≤ q) (γ : ℝ) (hk : 2 ≤ k) {f : ℝ} (hf0 : 0 < f)
    (hf : f ≤ 2 ^ 104 * ((1 + Real.log q) * mqCM q γ) * (k : ℝ) ^ 3) : Real.log f ≤ mqCV q γ * Real.log (2 * k) := by
  have hE := one_le_log_arg hq γ
  unfold mqCV
  set E := 2 ^ 104 * ((1 + Real.log q) * mqCM q γ)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlk : Real.log k ≤ Real.log (2 * k) := Real.log_le_log hk0 (by linarith)
  have h1 := Real.log_le_log hf0 hf
  rw [Real.log_mul (by linarith : 0 < E).ne' (by positivity), Real.log_pow] at h1
  push_cast at h1
  have h2 := mul_le_mul_of_nonneg_left (one_le_log_two_mul hk) (Real.log_nonneg hE)
  linarith only [h1, h2, hlk]

/-- **The sizes of the block length, the cutoff and the number of layers.** -/
theorem mq_bounds (γ : ℝ) (hq : 2 ≤ q) (hk2 : 2 ≤ k) (hn : 1 ≤ n) (ht : 0 < t) (ht1 : t ≤ 1) :
    (mqB q k γ : ℝ) ≤ mqCL q γ * Real.log (2 * k) ∧
      (mqL n q k γ t : ℝ) ≤ mqCL q γ * Real.log (2 * n * k / t) ∧
      (mqN n q k γ t : ℝ) ≤ mqCN q γ * k * Real.log (2 * k) * Real.log (2 * n * k / t) := by
  have hq1 : 1 ≤ q := by omega
  have hCB := twenty_le_mqCB hq γ
  have hCV := three_le_mqCV hq γ
  have hCM0 : 0 ≤ mqCM q γ := by linarith [forty_le_mqCM hq γ]
  have HB := mqB_le_log hq γ hk2
  have hMle := mqM_le hq γ hk2
  have hlV := log_le_mqCV hq γ hk2 (mqV_pos hq) (mqV_mqW_le hq γ hk2).1
  have hlW := log_le_mqCV hq γ hk2 (by linarith [mqW_ge (k := k) (γ := γ) hq]) (mqV_mqW_le hq γ hk2).2
  unfold mqCL mqCN
  set CB := mqCB q γ
  set CV := mqCV q γ
  set CM := mqCM q γ
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hl2k := one_le_log_two_mul hk2
  set Lam : ℝ := Real.log (2 * n * k / t) with hLam
  have h2nt : (2 : ℝ) ≤ 2 * n / t := by
    rw [le_div_iff₀ ht]
    nlinarith
  have h2k : (2 * k : ℝ) ≤ 2 * n * k / t := by
    rw [le_div_iff₀ ht]
    have h1 := mul_le_mul_of_nonneg_left (ht1.trans hnr) (show (0 : ℝ) ≤ 2 * k by positivity)
    linarith
  have hLk : Real.log (2 * k) ≤ Lam := Real.log_le_log (by positivity) h2k
  have hLn : Real.log (2 * n / t) ≤ Lam := by
    refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ ht.le)
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have hLn0 : 0 ≤ Real.log (2 * n / t) := Real.log_nonneg (by linarith)
  have hLam1 : 1 ≤ Lam := hl2k.trans hLk
  have hBΛ : (mqB q k γ : ℝ) ≤ CB * Lam := HB.trans (mul_le_mul_of_nonneg_left hLk (by linarith))
  refine ⟨HB.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith)), ?_, ?_⟩
  · have hVpos := mqV_pos (k := k) (γ := γ) hq
    set Y : ℝ := 2 * n * mqV q k γ / t with hY
    have hY0 : 0 < Y := by positivity
    have hlY : Real.log Y ≤ (1 + CV) * Lam := by
      have e : Y = 2 * n / t * mqV q k γ := by rw [hY]; ring
      rw [e, Real.log_mul (by positivity) hVpos.ne']
      have h3 := hlV.trans (mul_le_mul_of_nonneg_left hLk (by linarith))
      linarith
    have hX0 : 0 ≤ (1 + CV) * Lam := mul_nonneg (by linarith) (by linarith)
    have hlb : Real.logb q Y ≤ 2 * ((1 + CV) * Lam) := by
      have hlq2 : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
      have h2 := Real.log_two_gt_d9
      unfold Real.logb
      rw [div_le_iff₀ (by linarith)]
      have h4 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * Real.log q by linarith) hX0
      nlinarith only [hlY, h4]
    have hceil : (⌈Real.logb q Y⌉₊ : ℝ) ≤ 2 * ((1 + CV) * Lam) + 1 := by
      have h6 := Nat.ceil_le_ceil hlb
      have h7 := Nat.ceil_lt_add_one (show 0 ≤ 2 * ((1 + CV) * Lam) by positivity)
      have h8 : (⌈Real.logb q Y⌉₊ : ℝ) ≤ (⌈2 * ((1 + CV) * Lam)⌉₊ : ℝ) := by exact_mod_cast h6
      linarith
    have hmax : max ⌈Real.logb q Y⌉₊ (3 * mqB q k γ + 1) ≤ ⌈Real.logb q Y⌉₊ + (3 * mqB q k γ + 1) :=
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have h9 : (mqL n q k γ t : ℝ) ≤ 2 * ((⌈Real.logb q Y⌉₊ : ℝ) + (3 * (mqB q k γ : ℝ) + 1)) := by
      unfold mqL
      rw [← hY]
      exact_mod_cast Nat.mul_le_mul_left 2 hmax
    linarith only [h9, hceil, hBΛ, hLam1]
  · have hW8 := mqW_ge (k := k) (γ := γ) hq
    have hMpos : 0 ≤ mqM q k γ := by
      have := forty_le_mqM (k := k) (γ := γ) hq1
      linarith
    have hkl : 1 ≤ (k : ℝ) * Real.log (2 * k) := one_le_mul_of_one_le_of_one_le (by linarith) hl2k
    have hlX : Real.log (2 * n * mqW q k γ / t) ≤ (1 + CV) * Lam := by
      have e : 2 * n * mqW q k γ / t = 2 * n / t * mqW q k γ := by ring
      have hWpos : 0 < mqW q k γ := by linarith
      rw [e, Real.log_mul (by positivity) hWpos.ne']
      have h3 := hlW.trans (mul_le_mul_of_nonneg_left hLk (by linarith))
      linarith
    have hX0 : 0 ≤ (1 + CV) * Lam := mul_nonneg (by linarith) (by linarith)
    have hklL : 1 ≤ (k : ℝ) * Real.log (2 * k) * Lam := one_le_mul_of_one_le_of_one_le hkl hLam1
    have hprod : 2 * mqM q k γ * Real.log (2 * n * mqW q k γ / t) ≤
        2 * CM * (1 + CV) * ((k : ℝ) * Real.log (2 * k) * Lam) := by
      have h1 := mul_le_mul_of_nonneg_left hlX (show 0 ≤ 2 * mqM q k γ by positivity)
      have h2' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMle zero_le_two) hX0
      exact h1.trans (h2'.trans (le_of_eq (by ring)))
    have hZ0 : 0 ≤ 2 * CM * (1 + CV) * ((k : ℝ) * Real.log (2 * k) * Lam) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    have e : (2 * CM * (1 + CV) + 1) * k * Real.log (2 * k) * Lam =
        2 * CM * (1 + CV) * ((k : ℝ) * Real.log (2 * k) * Lam) + (k : ℝ) * Real.log (2 * k) * Lam := by ring
    have h6 := Nat.ceil_le_ceil hprod
    have h7 := Nat.ceil_lt_add_one hZ0
    have h8 : (⌈2 * mqM q k γ * Real.log (2 * n * mqW q k γ / t)⌉₊ : ℝ) ≤
        2 * CM * (1 + CV) * ((k : ℝ) * Real.log (2 * k) * Lam) + 1 := by
      refine le_trans ?_ h7.le
      exact_mod_cast h6
    rw [e]
    unfold mqN
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith only [hZ0, hklL]) (by linarith only [h8, hklL])

/-! ## The constants at `γ = 1/5` -/

theorem locC_fifth (hq : 2 ≤ q) : locC q (1 / 5) ≤ 3200 * (1 + Real.log q) := by
  have := rs_log_q_nonneg hq
  have e : locC q (1 / 5) = 1128 + 3200 * Real.log q := by
    unfold locC
    ring
  rw [e]
  linarith

theorem staticC_fifth (hq : 2 ≤ q) : staticC q (1 / 5) ≤ 4665600 * (1 + Real.log q) := by
  have := locC_fifth hq
  unfold staticC
  linarith

theorem crossC_le (hq : 2 ≤ q) : crossC q ≤ 2 ^ 101 * (1 + Real.log q) := by
  have hx := rs_log_q_nonneg hq
  have e : crossC q = (1 + sdR) * (6 + 8 * Real.log q) + 128 * 36 * 66 * (131 / 65) * Real.log q := by
    unfold crossC
    ring
  have e2 : (2 : ℝ) ^ 101 = 16 * (1 + sdR) := by
    unfold sdR
    norm_num
  have hP : (1000000 : ℝ) ≤ 1 + sdR := by
    unfold sdR
    norm_num
  rw [e, e2]
  have h := mul_nonneg (sub_nonneg.2 hP) hx
  linarith only [h, hP, hx]

/-- `log mqK ≤ 142 log 2 + 3 log (1 + log q)`, in terms of `s = √(1 + log q)`. -/
theorem log_mqK_fifth (hq : 2 ≤ q) {s : ℝ} (hs : 1 ≤ s) (hsq : 1 + Real.log q = s ^ 2) :
    Real.log (mqK q (1 / 5)) ≤ 142 * Real.log 2 + 6 * Real.log s := by
  have hx := rs_log_q_nonneg hq
  have hl := locC_fifth hq
  have hc := crossC_le hq
  have hm0 := matchCountC_nonneg hq (1 / 5)
  have hl0 := locC_nonneg (by omega : 1 ≤ q) (1 / 5)
  have hs0 : 0 < s := by linarith
  rw [hsq] at hl hc
  have h1 : matchCountC q (1 / 5) + 1 ≤ 2 ^ 120 * s ^ 4 := by
    have h2 := mul_le_mul hc hl hl0 (by positivity)
    have h3 : 1 ≤ s ^ 4 := one_le_pow₀ hs
    unfold matchCountC
    rw [show (2 : ℝ) ^ 120 = 524288 * 2 ^ 101 by norm_num]
    have h4 : 1 * s ^ 4 ≤ 2 ^ 101 * s ^ 4 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith only [h2, h3, h4]
  have h5 : 6000 * (6 * (10 + 63 * Real.log q)) ≤ 2268000 * s ^ 2 := by linarith only [hsq, hx]
  have h6 := mul_le_mul h5 h1 (by linarith) (by positivity)
  have hK : (mqK q (1 / 5) : ℝ) ≤ 2 ^ 142 * s ^ 6 := by
    have h7 : (mqK q (1 / 5) : ℝ) ≤ 6000 * (6 * (10 + 63 * Real.log q)) * (matchCountC q (1 / 5) + 1) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h8 : 1 ≤ s ^ 6 := one_le_pow₀ hs
    have h9 : 1 * s ^ 6 ≤ 2 ^ 120 * s ^ 6 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    rw [show (2 : ℝ) ^ 142 = 4194304 * 2 ^ 120 by norm_num]
    linarith only [h6, h7, h8, h9]
  have hK0 : (0 : ℝ) < mqK q (1 / 5) := by exact_mod_cast one_le_mqK hq (1 / 5)
  have h := Real.log_le_log hK0 hK
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  exact_mod_cast h

/-- **The constants of `mq_bounds` at `γ = 1/5`.** -/
theorem mqC_fifth (hq : 2 ≤ q) :
    mqCL q (1 / 5) ≤ 2000 * (1 + Real.log q) ∧ mqCN q (1 / 5) ≤ 205 * 10 ^ 10 * (1 + Real.log q) ^ 2 := by
  have hx := rs_log_q_nonneg hq
  obtain ⟨s, hs, hsq⟩ : ∃ s : ℝ, 1 ≤ s ∧ 1 + Real.log q = s ^ 2 :=
    ⟨√(1 + Real.log q), Real.one_le_sqrt.2 (by linarith), (Real.sq_sqrt (by linarith)).symm⟩
  have hs0 : 0 < s := by linarith
  have hls := Real.log_le_sub_one_of_pos hs0
  have hl2 := Real.log_two_lt_d9
  have hS := staticC_fifth hq
  have hB20 := twenty_le_mqCB hq (1 / 5)
  have hM40 := forty_le_mqCM hq (1 / 5)
  have hV3 := three_le_mqCV hq (1 / 5)
  rw [hsq] at hS
  have hB : mqCB q (1 / 5) ≤ 217 * s := by
    have h := log_mqK_fifth hq hs hsq
    unfold mqCB
    linarith only [h, hls, hl2, hs]
  have hs3 : 1 ≤ s ^ 3 := one_le_pow₀ hs
  have hM : mqCM q (1 / 5) ≤ 102 * 10 ^ 8 * s ^ 3 := by
    have h := mul_le_mul hS hB (by linarith) (by positivity)
    unfold mqCM
    linarith only [h, hs3]
  have hV : 1 + mqCV q (1 / 5) ≤ 100 * s := by
    have h0 := one_le_log_arg hq (1 / 5)
    have h1 : 2 ^ 104 * ((1 + Real.log q) * mqCM q (1 / 5)) ≤ 2 ^ 138 * s ^ 5 := by
      rw [hsq]
      have h2 : mqCM q (1 / 5) ≤ 2 ^ 34 * s ^ 3 :=
        hM.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
      calc 2 ^ 104 * (s ^ 2 * mqCM q (1 / 5)) ≤ 2 ^ 104 * (s ^ 2 * (2 ^ 34 * s ^ 3)) := by gcongr
        _ = 2 ^ 138 * s ^ 5 := by ring
    have h := Real.log_le_log (by linarith) h1
    have e : Real.log (2 ^ 138 * s ^ 5) = 138 * Real.log 2 + 5 * Real.log s := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      norm_num
    rw [e] at h
    unfold mqCV
    linarith only [h, hls, hl2, hs]
  rw [hsq]
  constructor
  · have h : 1 * s ≤ s * s := mul_le_mul_of_nonneg_right hs hs0.le
    unfold mqCL
    linarith only [hB, hV, hs, h]
  · have h := mul_le_mul hM hV (by linarith) (by positivity)
    have h4 : 1 ≤ s ^ 4 := one_le_pow₀ hs
    unfold mqCN
    linarith only [h, h4]

end StrongKDesign

end
