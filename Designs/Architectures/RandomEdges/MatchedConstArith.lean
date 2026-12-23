import Architectures.RandomEdges.MatchedConstStatement
import Architectures.RandomEdges.RandomEdgeGraphFree
import Architectures.RandomEdges.RandomEdgeSingleFree
import StrongKDesign.RandomEdge.Matched.ConeLower
import StrongKDesign.RandomEdge.Matched.Convert
import StrongKDesign.RandomEdge.Matched.CutLower
import StrongKDesign.RandomEdge.Matched.Submult

/-!
# Matched strong additive reduction, bounded degree: arithmetic and assembly

Proofs of the two propositions of `Architectures/RandomEdges/MatchedConstStatement.lean`. Notation: `L = log (1/θ)`,
`s = log n + L`, `D = diam G`, `E` the number of edges, `R = mcR`.

* **Large systems**, `R s ≤ n`: the single-log middle applies and the cells of the pair-removal levels fit, so one
  level costs `O(E L)` gates. With the bounded-degree seed at accuracy `exp (−mcEta s)` the forward error is `θ` after
  `O(E (D + s))` gates (`mc_mid_large`).
* **Very small `θ`**, `R s > n`: start from the accuracy `exp (−n/(2R))`, which costs `O(E n)` gates, and iterate
  `O(L R/n)` times (`mc_amplify`, submultiplicativity of the forward error); the total is `O(E L)`. If `n ≤ mcN0`, so
  that this start is not available, iterate from the accuracy `1/4`, which costs `O(E)` gates (`mc_mid_any`).
* Since `n ≤ (d + 1)^D` at maximum degree `d` (`mc_card_le_pow_diam`), `log n = O(D)`.
* **Lower bound**: light cone and one-site cut give `E (D + L) ≤ 36 d T₂` on at least three sites (`mc_lower`). On
  two sites one gate is Haar (`mc_two_sites`).

## Main results

* `mc_mid`: forward error `θ ≤ 1/2` after `mcMid E (D + L)` gates, at every `n`;
* `randomEdgeUpperDeg : RandomEdgeUpperDeg`;
* `randomEdgeMatchedDeg : RandomEdgeMatchedDeg`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign MeasureTheory

variable {n q k E : ℕ} {Δ θ : ℝ}

/-! ## Elementary facts -/

theorem mc_ceil_le {x y : ℝ} (h : x ≤ y) (hy : 0 ≤ y) : (⌈x⌉₊ : ℝ) ≤ y + 1 := by
  rcases le_or_gt 0 x with hx | hx
  · exact ((Nat.ceil_lt_add_one hx).le).trans (by linarith)
  · rw [Nat.ceil_eq_zero.mpr hx.le]
    simpa using by linarith

theorem mc_log_inv_ge (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) : Real.log 2 ≤ Real.log (1 / θ) := by
  refine Real.log_le_log (by norm_num) ?_
  rw [le_div_iff₀ hθ]
  linarith

theorem mc_log_two_le_log (hn : 2 ≤ n) : Real.log 2 ≤ Real.log n :=
  Real.log_le_log (by norm_num) (by exact_mod_cast hn)

/-- `s = log n + log (1/θ) ≥ 1`. -/
theorem mc_one_le_s (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) : 1 ≤ Real.log n + Real.log (1 / θ) := by
  have h1 := mc_log_inv_ge hθ hθ2
  have h2 := mc_log_two_le_log hn
  have h3 := Real.log_two_gt_d9
  norm_num at h3
  linarith

theorem mcT_ge_two (k : ℕ) : 2 ≤ mcT k := by
  unfold mcT
  have : (0 : ℝ) ≤ midJ k := Nat.cast_nonneg _
  linarith

/-- `log (2/tmin) ≤ mcT log (1/θ)`. -/
theorem mc_log_two_div_tmin (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    Real.log (2 / midTmin k θ) ≤ mcT k * Real.log (1 / θ) := by
  have h1 := mc_log_inv_ge hθ hθ2
  have h : 2 / midTmin k θ = 4 ^ midJ k * (1 / θ) ^ 2 := by
    unfold midTmin midT
    field_simp
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [h, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, h4]
  unfold mcT
  have hJ : (0 : ℝ) ≤ midJ k := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left h1 hJ
  push_cast
  linarith

theorem mc_log_two_div_tmin_ge (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) : 1 ≤ Real.log (2 / midTmin k θ) := by
  have h := midTmin_le_half (k := k) hθ hθ2
  have h0 := midTmin_pos (k := k) hθ
  have h4 : (4 : ℝ) ≤ 2 / midTmin k θ := by
    rw [le_div_iff₀ h0]
    linarith
  have h5 := Real.log_le_log (by norm_num) h4
  have h6 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h3 := Real.log_two_gt_d9
  norm_num at h3
  linarith

theorem mc_log_inv_tmin (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    Real.log (1 / midTmin k θ) ≤ mcT k * Real.log (1 / θ) := by
  refine le_trans (Real.log_le_log ?_ ?_) (mc_log_two_div_tmin hθ hθ2)
  · exact one_div_pos.mpr (midTmin_pos hθ)
  · exact div_le_div_of_nonneg_right (by norm_num) (midTmin_pos hθ).le

/-! ## The constants of the ordinary and `Q` sectors -/

theorem mc_arbLam (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    arbLam n q k θ ≤ mcLam q k * (Real.log n + Real.log (1 / θ)) := by
  have hs := mc_one_le_s hn hθ hθ2
  have hln := mc_log_two_le_log hn
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL := mc_log_inv_ge hθ hθ2
  have ht := midTmin_pos (k := k) hθ
  have hlq := rs_log_q_pos hq
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hT := mcT_ge_two k
  have e : 4 * (k : ℝ) * n * Real.log q / midTmin k θ = n * (2 * k * Real.log q) * (2 / midTmin k θ) := by ring
  have h1 : Real.log (2 * k * Real.log q) ≤ 2 * k * q := by
    refine (Real.log_le_self (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.log_le_self hq0.le) (by positivity)
  have h2 := mc_log_two_div_tmin (k := k) hθ hθ2
  unfold arbLam
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  unfold mcLam
  have h3 : 2 * (k : ℝ) * q ≤ 2 * k * q * (Real.log n + Real.log (1 / θ)) :=
    le_mul_of_one_le_right (by positivity) hs
  have h4 : 0 ≤ mcT k * Real.log n := mul_nonneg (by linarith) (by linarith)
  linarith

theorem mc_rsZ0_eq : rsZ0 n q k Δ = (n : ℝ) ^ 4 * rsZ0 1 q k Δ := by
  unfold rsZ0
  push_cast
  ring

theorem mc_rsZ0_one_pos (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) : 0 < rsZ0 1 q k Δ := by
  have h := rsZ0_pos (n := 2) le_rfl hq hk hΔ
  rw [mc_rsZ0_eq] at h
  exact (pos_iff_pos_of_mul_pos h).mp (by positivity)

theorem mc_log_rsZ0 (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    Real.log (2 * rsZ0 n q k Δ / midTmin k θ) ≤ mcZ q k Δ * (Real.log n + Real.log (1 / θ)) := by
  have hs := mc_one_le_s hn hθ hθ2
  have hln := mc_log_two_le_log hn
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL := mc_log_inv_ge hθ hθ2
  have ht := midTmin_pos (k := k) hθ
  have hZ := mc_rsZ0_one_pos hq hk hΔ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hT := mcT_ge_two k
  have e : 2 * rsZ0 n q k Δ / midTmin k θ = (n : ℝ) ^ 4 * rsZ0 1 q k Δ * (2 / midTmin k θ) := by
    rw [mc_rsZ0_eq]; ring
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h2 := mc_log_two_div_tmin (k := k) hθ hθ2
  unfold mcZ
  have h3 : |Real.log (rsZ0 1 q k Δ)| ≤ |Real.log (rsZ0 1 q k Δ)| * (Real.log n + Real.log (1 / θ)) :=
    le_mul_of_one_le_right (abs_nonneg _) hs
  have h4 : 0 ≤ mcT k * Real.log n := mul_nonneg (by linarith) (by linarith)
  have h5 := le_abs_self (Real.log (rsZ0 1 q k Δ))
  push_cast
  linarith

theorem mcY1_pos (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) : 0 < mcY1 q k Δ := by
  have h1 := rsC0_pos q k Δ
  have h2 := rsC7k_pos hq hk (rsM q k Δ)
  have h3 := rsMuInv_pos hq k hΔ
  have h4 := rsBk_pos hq k
  unfold mcY1
  positivity

/-- `log_q x ≤ (3/2) log x` for `x ≥ 1`. -/
theorem mc_logb_le (hq : 2 ≤ q) {x y : ℝ} (hy : Real.log x ≤ y) (hy0 : 0 ≤ y) : Real.logb q x ≤ 3 / 2 * y := by
  have hlq := rs_log_q_ge hq
  unfold Real.logb
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem mc_log_rsY (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    Real.log (rsY n q k Δ θ) ≤
      (4 + mcT k + |Real.log (mcY1 q k Δ)|) * (Real.log n + Real.log (1 / θ)) := by
  have hs := mc_one_le_s hn hθ hθ2
  have hln := mc_log_two_le_log hn
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL := mc_log_inv_ge hθ hθ2
  have ht := midTmin_pos (k := k) hθ
  have hY := mcY1_pos hq hk hΔ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hT := mcT_ge_two k
  have e : rsY n q k Δ θ = (n : ℝ) ^ 4 * mcY1 q k Δ * (1 / midTmin k θ) := by
    unfold rsY mcY1; ring
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h2 := mc_log_inv_tmin (k := k) hθ hθ2
  have h3 : |Real.log (mcY1 q k Δ)| ≤ |Real.log (mcY1 q k Δ)| * (Real.log n + Real.log (1 / θ)) :=
    le_mul_of_one_le_right (abs_nonneg _) hs
  have h4 : 0 ≤ mcT k * Real.log n := mul_nonneg (by linarith) (by linarith)
  have h5 := le_abs_self (Real.log (mcY1 q k Δ))
  push_cast
  linarith

theorem mc_rsL (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    (rsL n q k Δ θ : ℝ) ≤ mcL q k Δ * (Real.log n + Real.log (1 / θ)) := by
  have hs := mc_one_le_s hn hθ hθ2
  have hT := mcT_ge_two k
  have hA : 0 ≤ (4 + mcT k + |Real.log (mcY1 q k Δ)|) * (Real.log n + Real.log (1 / θ)) :=
    mul_nonneg (by have := abs_nonneg (Real.log (mcY1 q k Δ)); linarith) (by linarith)
  have h1 := mc_ceil_le (mc_logb_le hq (mc_log_rsY hq hk hΔ hn hθ hθ2) hA) (by linarith)
  have hM : (0 : ℝ) ≤ rsM q k Δ := Nat.cast_nonneg _
  have h2 : (rsL n q k Δ θ : ℝ) ≤ 2 * ((⌈Real.logb q (rsY n q k Δ θ)⌉₊ : ℝ) + (5 * rsM q k Δ + 1)) := by
    unfold rsL
    push_cast
    refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by norm_num)
    · linarith
    · have : (0 : ℝ) ≤ (⌈Real.logb q (rsY n q k Δ θ)⌉₊ : ℝ) := Nat.cast_nonneg _
      linarith
  unfold mcL
  have h3 : 10 * (rsM q k Δ : ℝ) + 4 ≤ (10 * (rsM q k Δ : ℝ) + 4) * (Real.log n + Real.log (1 / θ)) :=
    le_mul_of_one_le_right (by linarith) hs
  linarith

theorem mc_arbEll (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    (arbEll n q k θ : ℝ) ≤ mcEll k * (Real.log n + Real.log (1 / θ)) := by
  have hs := mc_one_le_s hn hθ hθ2
  have hln := mc_log_two_le_log hn
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' := Real.log_two_lt_d9
  norm_num at hl2'
  have hL := mc_log_inv_ge hθ hθ2
  have ht := midTmin_pos (k := k) hθ
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hT := mcT_ge_two k
  have e : 64 * (k : ℝ) ^ 2 * n / midTmin k θ = 2 ^ 6 * (k : ℝ) ^ 2 * n * (1 / midTmin k θ) := by ring
  have h2 := mc_log_inv_tmin (k := k) hθ hθ2
  have h6 := Real.log_le_self hk0.le
  have h4 : 0 ≤ mcT k * Real.log n := mul_nonneg (by linarith) (by linarith)
  have hl : Real.log (64 * (k : ℝ) ^ 2 * n / midTmin k θ) ≤
      (6 + 2 * (k : ℝ) + mcT k) * (Real.log n + Real.log (1 / θ)) := by
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h5 : 5 + 2 * (k : ℝ) ≤ (5 + 2 * (k : ℝ)) * (Real.log n + Real.log (1 / θ)) :=
      le_mul_of_one_le_right (by linarith) hs
    push_cast
    linarith
  have hA : 0 ≤ (6 + 2 * (k : ℝ) + mcT k) * (Real.log n + Real.log (1 / θ)) :=
    mul_nonneg (by linarith) (by linarith)
  have h1 := mc_ceil_le (mc_logb_le hq hl hA) (by linarith)
  unfold arbEll mcEll
  linarith

theorem mcEll_pos (k : ℕ) : 0 < mcEll k := by
  have := mcT_ge_two k
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  unfold mcEll
  linarith

theorem mc_arbKblk (hq : 2 ≤ q) (hk : 1 ≤ k) (hΔ : 0 < Δ) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    arbKblk n q k Δ θ ≤ mcK q k Δ * (Real.log n + Real.log (1 / θ)) := by
  have hs := mc_one_le_s hn hθ hθ2
  have hE := mc_arbEll hq hk hn hθ hθ2
  have hE0 := mcEll_pos k
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlq := rs_log_q_pos hq
  have hlq' := Real.log_le_self hq0.le
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  set s := Real.log n + Real.log (1 / θ) with hsdef
  have h1 : 12 * (k : ℝ) * (arbEll n q k θ : ℝ) * Real.log q + 3 ≤ (12 * (k : ℝ) * mcEll k * q + 3) * s := by
    have h2 : 12 * (k : ℝ) * (arbEll n q k θ : ℝ) * Real.log q ≤ 12 * (k : ℝ) * (mcEll k * s) * q := by
      gcongr
    linarith
  unfold arbKblk mcK
  rw [add_mul, div_mul_eq_mul_div]
  exact add_le_add (div_le_div_of_nonneg_right h1 hΔ.le) (by linarith)

theorem mc_lvlS (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    (lvlS k θ : ℝ) ≤ 2 * mcT k * Real.log (1 / θ) := by
  have ht := midTmin_pos (k := k) hθ
  have h1 := mc_log_two_div_tmin_ge (k := k) hθ hθ2
  have h2 := mc_log_two_div_tmin (k := k) hθ hθ2
  have hl2 := Real.log_two_gt_d9
  norm_num at hl2
  have hl2' := Real.log_two_lt_d9
  norm_num at hl2'
  have e : 8 / midTmin k θ ^ 2 = 2 * (2 / midTmin k θ) ^ 2 := by ring
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have h : Real.logb 16 (8 / midTmin k θ ^ 2) ≤ 2 * Real.log (2 / midTmin k θ) - 1 := by
    unfold Real.logb
    rw [e, Real.log_mul (by norm_num) (by positivity), Real.log_pow, h16, div_le_iff₀ (by linarith)]
    push_cast
    nlinarith
  have h3 := mc_ceil_le h (by linarith)
  unfold lvlS
  linarith

theorem mc_lvlN {a A : ℝ} (hA : 0 ≤ A) (ha : a ≤ A) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    (lvlN a k θ : ℝ) ≤ (1 + A) * (mcT k * Real.log (1 / θ)) + 1 := by
  have h1 := mc_log_two_div_tmin_ge (k := k) hθ hθ2
  have h2 := mc_log_two_div_tmin (k := k) hθ hθ2
  unfold lvlN
  refine mc_ceil_le ?_ (mul_nonneg (by linarith) (by linarith))
  calc (1 + a) * Real.log (2 / midTmin k θ) ≤ (1 + A) * Real.log (2 / midTmin k θ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by linarith)

/-! ## Large systems -/

theorem mcL_pos (q k : ℕ) (Δ : ℝ) : 0 < mcL q k Δ := by
  have := mcT_ge_two k
  have h1 := abs_nonneg (Real.log (mcY1 q k Δ))
  have h2 : (0 : ℝ) ≤ rsM q k Δ := Nat.cast_nonneg _
  unfold mcL
  linarith

theorem mcR_ge (q k : ℕ) (Δ : ℝ) :
    mcL q k Δ ≤ mcR q k Δ ∧ 2 * mcEll k ≤ mcR q k Δ ∧ 2 * mcT k * lvlM q k ≤ mcR q k Δ ∧ 4 ≤ mcR q k Δ := by
  have h1 := mcL_pos q k Δ
  have h2 := mcEll_pos k
  have h3 := mcT_ge_two k
  have h4 : (0 : ℝ) ≤ lvlM q k := Nat.cast_nonneg _
  have h5 : 0 ≤ 2 * mcT k * lvlM q k := by positivity
  have h6 : 4 ≤ 2 * mcEll k := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    unfold mcEll
    linarith
  unfold mcR
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- If `mcR s ≤ n`, then `RsLarge` holds and the level cells fit. -/
theorem mc_large (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (h : mcR q k Δ * (Real.log n + Real.log (1 / θ)) ≤ n) :
    RsLarge n q k Δ θ ∧ lvlS k θ * lvlM q k ≤ n := by
  have hs := mc_one_le_s hn hθ hθ2
  obtain ⟨h1, h2, h3, -⟩ := mcR_ge q k Δ
  have hs0 : 0 ≤ Real.log n + Real.log (1 / θ) := by linarith
  have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have := (mc_rsL hq hk hΔ hn hθ hθ2).trans ((mul_le_mul_of_nonneg_right h1 hs0).trans h)
    exact_mod_cast this
  · have h4 := mc_arbEll hq (by omega : 1 ≤ k) hn hθ hθ2
    have h5 := (mul_le_mul_of_nonneg_right h2 hs0).trans h
    have : 2 * (arbEll n q k θ : ℝ) ≤ n := by linarith
    exact_mod_cast this
  · have h4 := mc_lvlS (k := k) hθ hθ2
    have hM : (0 : ℝ) ≤ lvlM q k := Nat.cast_nonneg _
    have hT := mcT_ge_two k
    have h5 := (mul_le_mul_of_nonneg_right h3 hs0).trans h
    have h6 := mul_le_mul_of_nonneg_right h4 hM
    have h7 : 0 ≤ 2 * mcT k * lvlM q k * Real.log n := by positivity
    have : (lvlS k θ : ℝ) * lvlM q k ≤ n := by linarith
    exact_mod_cast this

/-- The per-gate rate of a pair-removal level on large systems is `O(E)`. -/
theorem mc_reAlvlArb (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (h : mcR q k Δ * (Real.log n + Real.log (1 / θ)) ≤ n) :
    reAlvlArb n q k E Δ θ ≤ 33 * sleKJ q k * lvlK q k Δ * E := by
  obtain ⟨-, hfit⟩ := mc_large hq hk hΔ hn hθ hθ2 h
  have hL := one_le_reL hθ hθ2 hfit
  have hKJ := ten_le_sleKJ (q := q) (k := k)
  have hK := lvlK_nonneg (q := q) (k := k) hΔ
  have hE : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hL' : (1 : ℝ) ≤ reL n q k θ := by exact_mod_cast hL
  have hX : 0 ≤ 33 * sleKJ q k * lvlK q k Δ * (E : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hK) hE
  rw [reAlvlArb_of_fit hfit]
  refine (min_le_left _ _).trans ?_
  unfold reAlvl
  exact div_le_self hX hL'

/-! ## The middle counts -/

theorem mcLam_nonneg (q k : ℕ) : 0 ≤ mcLam q k := by
  have := mcT_ge_two k
  have h : (0 : ℝ) ≤ 2 * k * q := by positivity
  unfold mcLam
  linarith

theorem mcZ_nonneg (q k : ℕ) (Δ : ℝ) : 0 ≤ mcZ q k Δ := by
  have := mcT_ge_two k
  have := abs_nonneg (Real.log (rsZ0 1 q k Δ))
  unfold mcZ
  linarith

theorem mcK_nonneg (q k : ℕ) (hΔ : 0 < Δ) : 0 ≤ mcK q k Δ := by
  have := mcEll_pos k
  unfold mcK
  positivity

/-- On large systems the single-log middle takes `O(E s)` gates. -/
theorem mc_rsNstar (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hn : 2 ≤ n) (hE : 1 ≤ E) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (h : mcR q k Δ * (Real.log n + Real.log (1 / θ)) ≤ n) :
    (rsNstar n q k E Δ θ : ℝ) ≤ mcN q k Δ * (E * (Real.log n + Real.log (1 / θ))) := by
  have hs := mc_one_le_s hn hθ hθ2
  have hE1 : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hL0 : 0 ≤ Real.log (1 / θ) :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans (mc_log_inv_ge hθ hθ2)
  have hZ := mc_log_rsZ0 hq hk hΔ hn hθ hθ2
  have hLam := mc_arbLam hq (by omega : 1 ≤ k) hn hθ hθ2
  have hμ := rsMuInv_pos hq k hΔ
  have hr := randTreeC_pos (k := k) hq hΔ
  have hZ0 := mcZ_nonneg q k Δ
  have hLam0 := mcLam_nonneg q k
  have hT := mcT_ge_two k
  have hKJ := ten_le_sleKJ (q := q) (k := k)
  have hKJ0 : 0 ≤ sleKJ q k := by linarith
  have hK := lvlK_nonneg (q := q) (k := k) hΔ
  have hJ : (0 : ℝ) ≤ midJ k := Nat.cast_nonneg _
  have hlv := mc_lvlN (k := k) (by positivity) (mc_reAlvlArb (E := E) hq hk hΔ hn hθ hθ2 h) hθ hθ2
  set s := Real.log n + Real.log (1 / θ) with hsdef
  have hs0 : 0 ≤ s := by linarith
  have hLs : Real.log (1 / θ) ≤ s := by linarith
  have hEs : (E : ℝ) ≤ E * s := le_mul_of_one_le_right (by linarith) hs
  have hsE : s ≤ E * s := le_mul_of_one_le_left hs0 hE1
  have h1E : 1 ≤ E * s := hs.trans hsE
  have hNQ : (rsNQ n q k E Δ θ : ℝ) ≤ 2 * rsMuInv q k Δ * mcZ q k Δ * (E * s) + 1 := by
    unfold rsNQ
    refine mc_ceil_le ?_ (by positivity)
    calc 2 * (E : ℝ) * rsMuInv q k Δ * Real.log (2 * rsZ0 n q k Δ / midTmin k θ)
        ≤ 2 * (E : ℝ) * rsMuInv q k Δ * (mcZ q k Δ * s) := mul_le_mul_of_nonneg_left hZ (by positivity)
      _ = _ := by ring
  have hO : (⌈(1 + reAord q k E Δ) * arbLam n q k θ⌉₊ : ℝ) ≤ (1 + randTreeC q k Δ) * mcLam q k * (E * s) + 1 := by
    refine mc_ceil_le ?_ (by positivity)
    calc (1 + reAord q k E Δ) * arbLam n q k θ ≤ (1 + reAord q k E Δ) * (mcLam q k * s) :=
          mul_le_mul_of_nonneg_left hLam (by unfold reAord; positivity)
      _ ≤ ((1 + randTreeC q k Δ) * E) * (mcLam q k * s) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          unfold reAord
          linarith
      _ = _ := by ring
  have hN0 : (rsN0 n q k E Δ θ : ℝ) ≤
      (2 * rsMuInv q k Δ * mcZ q k Δ + (1 + randTreeC q k Δ) * mcLam q k + 1) * (E * s) := by
    have e1 : 0 ≤ 2 * rsMuInv q k Δ * mcZ q k Δ * (E * s) := by positivity
    have e2 : 0 ≤ (1 + randTreeC q k Δ) * mcLam q k * (E * s) := by positivity
    unfold rsN0
    rw [Nat.cast_max]
    exact max_le (by linarith) (by linarith)
  have hlv' : (lvlN (reAlvlArb n q k E Δ θ) k θ : ℝ) ≤
      ((1 + 33 * sleKJ q k * lvlK q k Δ) * mcT k + 1) * (E * s) := by
    refine hlv.trans ?_
    calc (1 + 33 * sleKJ q k * lvlK q k Δ * E) * (mcT k * Real.log (1 / θ)) + 1
        ≤ ((1 + 33 * sleKJ q k * lvlK q k Δ) * E) * (mcT k * s) + E * s := by
          refine add_le_add (mul_le_mul ?_ ?_ (by positivity) (by positivity)) h1E
          · linarith
          · exact mul_le_mul_of_nonneg_left hLs (by linarith)
      _ = _ := by ring
  have := mul_le_mul_of_nonneg_left hlv' hJ
  unfold rsNstar mcN
  push_cast
  linarith

/-- On every system the middle count `reNarb` is `O(E s²)`. -/
theorem mc_reNarb (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hn : 2 ≤ n) (hE : 1 ≤ E) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    (reNarb n q k E Δ θ : ℝ) ≤ mcA q k Δ * (E * (Real.log n + Real.log (1 / θ)) ^ 2) := by
  have hs := mc_one_le_s hn hθ hθ2
  have hE1 : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hL0 : 0 ≤ Real.log (1 / θ) :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans (mc_log_inv_ge hθ hθ2)
  have hLam := mc_arbLam hq (by omega : 1 ≤ k) hn hθ hθ2
  have hKb := mc_arbKblk hq (by omega : 1 ≤ k) hΔ hn hθ hθ2
  have hr := randTreeC_pos (k := k) hq hΔ
  have hLam0 := mcLam_nonneg q k
  have hT := mcT_ge_two k
  have hKJ := ten_le_sleKJ (q := q) (k := k)
  have hKJ0 : 0 ≤ sleKJ q k := by linarith
  have hK := mcK_nonneg q k hΔ
  have hJ : (0 : ℝ) ≤ midJ k := Nat.cast_nonneg _
  set s := Real.log n + Real.log (1 / θ) with hsdef
  have hs0 : 0 ≤ s := by linarith
  have hLs : Real.log (1 / θ) ≤ s := by linarith
  have hEs : (E : ℝ) ≤ E * s := le_mul_of_one_le_right (by linarith) hs
  have h1E : 1 ≤ E * s := hE1.trans hEs
  have h1E2 : 1 ≤ E * s ^ 2 := by
    have : E * s ≤ E * s * s := le_mul_of_one_le_right (by positivity) hs
    calc (1 : ℝ) ≤ E * s * s := h1E.trans this
      _ = _ := by ring
  have hA0 := arbKblk_ge_four (n := n) (k := k) (θ := θ) hq hΔ
  have hreg : reAlvlArb n q k E Δ θ ≤ 33 * sleKJ q k * mcK q k Δ * (E * s) := by
    have h1 : reAlvlArb n q k E Δ θ ≤ reAreg n q k E Δ θ := by
      by_cases hf : lvlS k θ * lvlM q k ≤ n
      · rw [reAlvlArb_of_fit hf]; exact min_le_right _ _
      · rw [reAlvlArb_of_not_fit hf]
    refine h1.trans ?_
    unfold reAreg
    calc 33 * sleKJ q k * arbKblk n q k Δ θ * (E : ℝ) ≤ 33 * sleKJ q k * (mcK q k Δ * s) * E := by gcongr
      _ = _ := by ring
  have hlv := mc_lvlN (k := k) (by positivity) hreg hθ hθ2
  have hlv' : (lvlN (reAlvlArb n q k E Δ θ) k θ : ℝ) ≤
      ((1 + 33 * sleKJ q k * mcK q k Δ) * mcT k + 1) * (E * s ^ 2) := by
    refine hlv.trans ?_
    calc (1 + 33 * sleKJ q k * mcK q k Δ * (E * s)) * (mcT k * Real.log (1 / θ)) + 1
        ≤ ((1 + 33 * sleKJ q k * mcK q k Δ) * (E * s)) * (mcT k * s) + E * s ^ 2 := by
          refine add_le_add (mul_le_mul ?_ ?_ (by positivity) (by positivity)) h1E2
          · linarith
          · exact mul_le_mul_of_nonneg_left hLs (by linarith)
      _ = _ := by ring
  have hAarb : reAarb n q k E Δ θ ≤ (66 * sleKJ q k * mcK q k Δ + randTreeC q k Δ) * (E * s) := by
    unfold reAarb
    have h1 : max (66 * sleKJ q k * arbKblk n q k Δ θ) (randTreeC q k Δ) ≤
        (66 * sleKJ q k * mcK q k Δ + randTreeC q k Δ) * s := by
      have e1 : 66 * sleKJ q k * arbKblk n q k Δ θ ≤ 66 * sleKJ q k * (mcK q k Δ * s) :=
        mul_le_mul_of_nonneg_left hKb (by positivity)
      have e2 : randTreeC q k Δ ≤ randTreeC q k Δ * s := le_mul_of_one_le_right hr.le hs
      have e3 : 0 ≤ 66 * sleKJ q k * mcK q k Δ * s := by positivity
      have e4 : 0 ≤ randTreeC q k Δ * s := by positivity
      exact max_le (by linarith) (by linarith)
    calc (E : ℝ) * max (66 * sleKJ q k * arbKblk n q k Δ θ) (randTreeC q k Δ)
        ≤ E * ((66 * sleKJ q k * mcK q k Δ + randTreeC q k Δ) * s) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = _ := by ring
  have hQ : (reNarbQ n q k E Δ θ : ℝ) ≤
      ((1 + 66 * sleKJ q k * mcK q k Δ + randTreeC q k Δ) * mcLam q k + 1) * (E * s ^ 2) := by
    have h0 := reAarb_nonneg (n := n) (k := k) (E := E) (θ := θ) hq hΔ
    have : (reNarbQ n q k E Δ θ : ℝ) ≤
        (1 + 66 * sleKJ q k * mcK q k Δ + randTreeC q k Δ) * mcLam q k * (E * s ^ 2) + 1 := by
      unfold reNarbQ
      refine mc_ceil_le ?_ (by positivity)
      calc (1 + reAarb n q k E Δ θ) * arbLam n q k θ
          ≤ (1 + reAarb n q k E Δ θ) * (mcLam q k * s) := mul_le_mul_of_nonneg_left hLam (by linarith)
        _ ≤ ((1 + 66 * sleKJ q k * mcK q k Δ + randTreeC q k Δ) * (E * s)) * (mcLam q k * s) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith
        _ = _ := by ring
    linarith
  have := mul_le_mul_of_nonneg_left hlv' hJ
  unfold reNarb mcA
  push_cast
  linarith

/-! ## Seed accuracies -/

theorem mc_log_inv_etaArb (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    Real.log (1 / etaArb n q k θ) ≤ (5 * k + q + 12) * (Real.log n + Real.log (1 / θ)) := by
  have hs := mc_one_le_s hn hθ hθ2
  have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlq := rs_log_q_pos hq
  have hl2' := Real.log_two_lt_d9
  norm_num at hl2'
  have e : 1 / etaArb n q k θ = 2 ^ 6 * (2 ^ 2) ^ k * (k : ℝ) ^ 3 * n * Real.log q * (1 / θ) ^ 4 := by
    unfold etaArb
    rw [one_div_div, div_pow, one_pow]
    norm_num
    ring
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow]
  have h1 := Real.log_le_self hk0.le
  have h2 : Real.log (Real.log q) ≤ q := (Real.log_le_self hlq.le).trans (Real.log_le_self hq0.le)
  have h3 : 5 * (k : ℝ) + q + 8 ≤ (5 * k + q + 8) * (Real.log n + Real.log (1 / θ)) :=
    le_mul_of_one_le_right (by positivity) hs
  have h4 : (k : ℝ) * (2 * Real.log 2) ≤ k * 2 := mul_le_mul_of_nonneg_left (by linarith) hk0.le
  push_cast
  linarith

theorem mc_log_inv_etaLvl (hk : 2 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    Real.log (1 / etaLvl k θ) ≤ (2 * mcT k * ((k : ℝ) ^ 2 + 1) + 3) * (Real.log n + Real.log (1 / θ)) := by
  have hs := mc_one_le_s hn hθ hθ2
  have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hL0 : 0 ≤ Real.log (1 / θ) :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans (mc_log_inv_ge hθ hθ2)
  have hl2' := Real.log_two_lt_d9
  norm_num at hl2'
  have ht := midTmin_pos (k := k) hθ
  have hT := mcT_ge_two k
  have hP1 : (1 : ℝ) ≤ ((k ^ 2 / 4 : ℕ) : ℝ) := by exact_mod_cast one_le_pairsMax hk
  have hP2 : 2 * ((k ^ 2 / 4 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : 2 * (k ^ 2 / 4) ≤ k ^ 2 := by omega
    exact_mod_cast this
  have e : 1 / etaLvl k θ = 2 ^ 3 * (2 * ((k ^ 2 / 4 : ℕ) : ℝ)) ^ lvlS k θ * (1 / midTmin k θ) ^ 2 := by
    unfold etaLvl
    rw [one_div_div, div_pow, one_pow]
    norm_num
    ring
  have h1 := mc_log_inv_tmin (k := k) hθ hθ2
  have h2 := mc_lvlS (k := k) hθ hθ2
  have h3 : Real.log (2 * ((k ^ 2 / 4 : ℕ) : ℝ)) ≤ (k : ℝ) ^ 2 := (Real.log_le_self (by positivity)).trans hP2
  have h3' : 0 ≤ Real.log (2 * ((k ^ 2 / 4 : ℕ) : ℝ)) := Real.log_nonneg (by linarith)
  have h4 : (lvlS k θ : ℝ) * Real.log (2 * ((k ^ 2 / 4 : ℕ) : ℝ)) ≤ 2 * mcT k * Real.log (1 / θ) * (k : ℝ) ^ 2 :=
    mul_le_mul h2 h3 h3' (by positivity)
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]
  have h5 : 0 ≤ 2 * mcT k * ((k : ℝ) ^ 2 + 1) * Real.log n := by positivity
  push_cast
  linarith

theorem mc_log_inv_etaArbP (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    Real.log (1 / etaArbP n q k θ) ≤ mcEta q k Δ * (Real.log n + Real.log (1 / θ)) := by
  have hs := mc_one_le_s hn hθ hθ2
  have hs0 : 0 ≤ Real.log n + Real.log (1 / θ) := by linarith
  have hT := mcT_ge_two k
  have hL := mcL_pos q k Δ
  have h1 := mc_log_inv_etaArb hq hk hn hθ hθ2
  have h2 := mc_log_inv_etaLvl hk hn hθ hθ2
  have h3 : 0 ≤ 2 * mcT k * ((k : ℝ) ^ 2 + 1) := by positivity
  have h4 : 0 ≤ 2 * (q : ℝ) * mcL q k Δ := by positivity
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  unfold etaArbP
  rcases min_choice (etaArb n q k θ) (etaLvl k θ) with h | h <;> rw [h]
  · refine h1.trans (mul_le_mul_of_nonneg_right ?_ hs0)
    unfold mcEta
    linarith
  · refine h2.trans (mul_le_mul_of_nonneg_right ?_ hs0)
    unfold mcEta
    linarith

theorem mc_log_inv_rsEtaStar (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    Real.log (1 / rsEtaStar n q k Δ θ) ≤ mcEta q k Δ * (Real.log n + Real.log (1 / θ)) := by
  have hs := mc_one_le_s hn hθ hθ2
  have hs0 : 0 ≤ Real.log n + Real.log (1 / θ) := by linarith
  have hT := mcT_ge_two k
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  unfold rsEtaStar
  rcases min_choice (rsEta n q k Δ θ) (etaArbP n q k θ) with h | h <;> rw [h]
  · have h1 := mc_rsL hq hk hΔ hn hθ hθ2
    have hL := mcL_pos q k Δ
    unfold rsEta
    rw [one_div_one_div, Real.log_pow]
    have h2 : (2 * (rsL n q k Δ θ : ℝ)) * Real.log q ≤
        (2 * (mcL q k Δ * (Real.log n + Real.log (1 / θ)))) * q :=
      mul_le_mul (by linarith) (Real.log_le_self hq0.le) (rs_log_q_nonneg hq) (by positivity)
    have h3 : 0 ≤ (2 * mcT k * ((k : ℝ) ^ 2 + 1) + 5 * k + q + 12) * (Real.log n + Real.log (1 / θ)) := by
      positivity
    unfold mcEta
    push_cast
    linarith
  · exact mc_log_inv_etaArbP hq hk hn hθ hθ2

/-! ## The bounded-degree seed -/

theorem mcLm_facts (hq : 2 ≤ q) :
    1 ≤ mcLm q ∧ ((q ^ 2 : ℕ) : ℝ) - 1 < mcLm q ∧ mcLm q < (q : ℝ) ^ 2 ∧
      omegaDeg (mcLm q) (q ^ 2) = 1 + 2 * (q : ℝ) ^ 2 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  unfold mcLm omegaDeg
  push_cast
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have : (q : ℝ) ^ 2 - 1 / 2 - (q : ℝ) ^ 2 + 1 = 1 / 2 := by ring
  rw [this]
  ring

/-- The rate of the bounded-degree seed at unit weight. -/
theorem mc_rate_pos (hq : 2 ≤ q) :
    0 < cU q (mcLm q) * kappaB q (mcLm q) 1 (omegaDeg (mcLm q) (q ^ 2)) := by
  obtain ⟨h1, -, h3, h4⟩ := mcLm_facts hq
  have hc := cU_pos q (mcLm q) h3
  have hm := m0U_pos q (mcLm q) h3
  have hl : 0 < mcLm q := by linarith
  rw [h4]
  unfold kappaB
  have : 0 < min 1 (mcLm q / (m0U q (mcLm q) + 1)) := lt_min one_pos (by positivity)
  positivity

theorem mcS_facts (hq : 2 ≤ q) : 0 ≤ Real.log (mcLm q) + 2 * Real.log (omegaDeg (mcLm q) (q ^ 2)) ∧ 1 ≤ mcS q := by
  obtain ⟨h1, -, -, h4⟩ := mcLm_facts hq
  have hr := mc_rate_pos hq
  have h5 := Real.log_nonneg h1
  have h6 : 0 ≤ Real.log (omegaDeg (mcLm q) (q ^ 2)) := by
    rw [h4]
    exact Real.log_nonneg (by have : 0 ≤ (q : ℝ) ^ 2 := by positivity
                              linarith)
  refine ⟨by linarith, ?_⟩
  unfold mcS
  have h7 : 0 ≤ (Real.log (mcLm q) + 2 * Real.log (omegaDeg (mcLm q) (q ^ 2)) + 1) /
      (cU q (mcLm q) * kappaB q (mcLm q) 1 (omegaDeg (mcLm q) (q ^ 2))) := div_nonneg (by linarith) hr.le
  have h8 : 0 ≤ 8 * (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 := by positivity
  linarith

/-- The bounded-degree seed at accuracy `η` takes `O(E (D + log (n/η)))` gates. -/
theorem mc_rgT2Deg (hq : 2 ≤ q) (hn : 2 ≤ n) (hE : 1 ≤ E) {D : ℕ} (hD : 1 ≤ D) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    (rgT2Deg n q (q ^ 2) E D (mcLm q) η : ℝ) ≤ mcS q * (E * (D + (Real.log n + Real.log (1 / η)))) := by
  obtain ⟨hA, -⟩ := mcS_facts hq
  have hr := mc_rate_pos hq
  have hE1 : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hE0 : (0 : ℝ) < E := by linarith
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hln := mc_log_two_le_log hn
  have hl2 := Real.log_two_gt_d9
  norm_num at hl2
  have hl2' := Real.log_two_lt_d9
  norm_num at hl2'
  have hη2 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have hX : Real.log ((n : ℝ) / η) = Real.log n + Real.log (1 / η) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; ring
  have h35 : Real.log (35 * n / η) ≤ 5 + (Real.log n + Real.log (1 / η)) := by
    have h1 : Real.log 35 ≤ 5 := by
      have : Real.log 35 ≤ Real.log (2 ^ 6) := Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    rw [show 35 * (n : ℝ) / η = 35 * (n / η) by ring, Real.log_mul (by norm_num) (by positivity), hX]
    linarith
  set X := Real.log n + Real.log (1 / η) with hXdef
  have hX0 : 69 / 100 ≤ X := by linarith
  set A := Real.log (mcLm q) + 2 * Real.log (omegaDeg (mcLm q) (q ^ 2)) with hAdef
  set R := cU q (mcLm q) * kappaB q (mcLm q) 1 (omegaDeg (mcLm q) (q ^ 2)) with hRdef
  set B := (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 with hBdef
  have hB0 : 0 ≤ B := by positivity
  have h5 := Real.log_nonneg (mcLm_facts hq).1
  have hΩ : 0 ≤ Real.log (omegaDeg (mcLm q) (q ^ 2)) := by
    rw [(mcLm_facts hq).2.2.2]
    exact Real.log_nonneg (by have : 0 ≤ (q : ℝ) ^ 2 := by positivity
                              linarith)
  have hS : mcS q = (A + 1) / R + 8 * B + 1 := rfl
  have hDX : 1 ≤ D + X := by linarith
  have h1E : 1 ≤ E * (D + X) := one_le_mul_of_one_le_of_one_le hE1 hDX
  have hP0 : 0 ≤ (A + 1) / R * (E * (D + X)) := mul_nonneg (div_nonneg (by linarith) hr.le) (by linarith)
  have hP1 : 0 ≤ 8 * B * (E * (D + X)) := mul_nonneg (by positivity) (by linarith)
  have hk : cU q (mcLm q) * kappaB q (mcLm q) (1 / (E : ℝ)) (omegaDeg (mcLm q) (q ^ 2)) = R / E := by
    rw [hRdef]; unfold kappaB; ring
  have hfirst : ((D : ℝ) * Real.log (mcLm q) + 2 * Real.log (omegaDeg (mcLm q) (q ^ 2)) +
      Real.log ((n : ℝ) / η)) / (cU q (mcLm q) * kappaB q (mcLm q) (1 / (E : ℝ)) (omegaDeg (mcLm q) (q ^ 2))) ≤
      (A + 1) / R * (E * (D + X)) := by
    rw [hk, hX, div_div_eq_mul_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hr.le
    rw [mul_comm (E : ℝ), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hE0.le
    have e1 : Real.log (omegaDeg (mcLm q) (q ^ 2)) ≤ Real.log (omegaDeg (mcLm q) (q ^ 2)) * D :=
      le_mul_of_one_le_right hΩ hD1
    have e2 : 0 ≤ A * X := mul_nonneg hA (by linarith)
    rw [hAdef] at e2 ⊢
    linarith
  have hsecond : randSameTimeCut n q (1 / (E : ℝ)) η ≤ 8 * B * (E * (D + X)) := by
    unfold randSameTimeCut
    rw [← hBdef, div_div_eq_mul_div, div_one]
    have e1 : Real.log (35 * n / η) ≤ 4 * (D + X) + 1 := by linarith
    have e2 : Real.log (35 * n / η) ≤ 4 * (D + X) := by linarith
    calc 2 * B * Real.log (35 * n / η) * E ≤ 2 * B * (4 * (D + X)) * E := by gcongr
      _ = _ := by ring
  unfold rgT2Deg
  refine (mc_ceil_le (max_le (hfirst.trans (le_add_of_nonneg_right hP1))
    (hsecond.trans (le_add_of_nonneg_left hP0))) (by linarith)).trans ?_
  rw [hS]
  linarith

/-! ## Diameter and size -/

/-- A connected graph of maximum degree `d` has at most `(d + 1)^diam` sites. -/
theorem mc_card_le_pow_diam (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) : n ≤ (d + 1) ^ G.diam := by
  classical
  let x : Fin n := ⟨0, by omega⟩
  have : Nonempty (Fin n) := ⟨x⟩
  have key : ∀ r : ℕ, (Finset.univ.filter fun v => G.dist x v ≤ r).card ≤ (d + 1) ^ r := by
    intro r
    induction r with
    | zero =>
      rw [pow_zero, Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_zero] at ha hb
      rw [← (hconn x a).dist_eq_zero_iff.mp ha, ← (hconn x b).dist_eq_zero_iff.mp hb]
    | succ r ih =>
      have hsub : (Finset.univ.filter fun v => G.dist x v ≤ r + 1) ⊆
          (Finset.univ.filter fun v => G.dist x v ≤ r).biUnion fun u => insert u (G.neighborFinset u) := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          SimpleGraph.mem_neighborFinset]
        by_cases h : G.dist x v ≤ r
        · exact ⟨v, h, Or.inl rfl⟩
        · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v x
          rw [SimpleGraph.dist_comm] at hp
          cases p with
          | nil => simp at h
          | @cons _ u _ hadj p' =>
            refine ⟨u, ?_, Or.inr hadj.symm⟩
            have h1 := SimpleGraph.dist_le p'
            rw [SimpleGraph.dist_comm] at h1
            simp only [SimpleGraph.Walk.length_cons] at hp
            omega
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      refine (Finset.sum_le_card_nsmul _ _ (d + 1) fun u _ => ?_).trans ?_
      · refine (Finset.card_insert_le _ _).trans ?_
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact Nat.succ_le_succ (hdeg u)
      · rw [smul_eq_mul, pow_succ]
        exact Nat.mul_le_mul_right _ ih
  have h := key G.diam
  rwa [Finset.filter_true_of_mem fun v _ =>
    SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hconn), Finset.card_univ,
    Fintype.card_fin] at h

theorem mc_one_le_diam (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} (hconn : G.Connected) : 1 ≤ G.diam := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact Nat.one_le_iff_ne_zero.mpr (SimpleGraph.connected_iff_diam_ne_zero.mp hconn)

theorem mc_diam_le (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} (hconn : G.Connected) : G.diam ≤ n := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨x, y, hxy⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp, hl⟩ := (hconn x y).exists_path_of_dist
  have := hp.length_lt
  rw [Fintype.card_fin] at this
  omega

/-- `log n ≤ q² diam` at maximum degree `q²`. -/
theorem mc_log_le_diam (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg : ∀ v, G.degree v ≤ q ^ 2) : Real.log n ≤ (q : ℝ) ^ 2 * G.diam := by
  have h := mc_card_le_pow_diam hn hconn hdeg
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : (n : ℝ) ≤ ((q : ℝ) ^ 2 + 1) ^ G.diam := by exact_mod_cast h
  have h2 := Real.log_le_log hn0 h1
  rw [Real.log_pow] at h2
  have h3 : Real.log ((q : ℝ) ^ 2 + 1) ≤ (q : ℝ) ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < (q : ℝ) ^ 2 + 1 by positivity)
    linarith
  calc Real.log n ≤ G.diam * Real.log ((q : ℝ) ^ 2 + 1) := h2
    _ ≤ G.diam * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    _ = _ := mul_comm _ _

/-! ## The forward middle bound at every accuracy -/

theorem mcEta_nonneg (q k : ℕ) (Δ : ℝ) : 0 ≤ mcEta q k Δ := by
  have h1 := mcT_ge_two k
  have h2 := mcL_pos q k Δ
  unfold mcEta
  positivity

theorem mcN_nonneg (hq : 2 ≤ q) (hΔ : 0 < Δ) : 0 ≤ mcN q k Δ := by
  have h1 := rsMuInv_pos hq k hΔ
  have h2 := mcZ_nonneg q k Δ
  have h3 := randTreeC_pos (k := k) hq hΔ
  have h4 := mcLam_nonneg q k
  have h5 := mcT_ge_two k
  have h6 : 0 ≤ sleKJ q k := by have := ten_le_sleKJ (q := q) (k := k); linarith
  have h7 := lvlK_nonneg (q := q) (k := k) hΔ
  unfold mcN
  positivity

theorem mcA_nonneg (hq : 2 ≤ q) (hΔ : 0 < Δ) : 0 ≤ mcA q k Δ := by
  have h2 := mcK_nonneg q k hΔ
  have h3 := randTreeC_pos (k := k) hq hΔ
  have h4 := mcLam_nonneg q k
  have h5 := mcT_ge_two k
  have h6 : 0 ≤ sleKJ q k := by have := ten_le_sleKJ (q := q) (k := k); linarith
  unfold mcA
  positivity

theorem mcU1_nonneg (hq : 2 ≤ q) (hΔ : 0 < Δ) : 0 ≤ mcU1 q k Δ := by
  have h1 := mcN_nonneg (k := k) hq hΔ
  have h2 := mcEta_nonneg q k Δ
  have h3 := (mcS_facts hq).2
  unfold mcU1
  positivity

theorem mcU2_nonneg (hq : 2 ≤ q) (hΔ : 0 < Δ) : 0 ≤ mcU2 q k Δ := by
  have h1 := mcA_nonneg (k := k) hq hΔ
  have h2 := mcEta_nonneg q k Δ
  have h3 := (mcS_facts hq).2
  unfold mcU2
  positivity

/-- The seed at an accuracy `η ≥ exp (−c s)`. -/
theorem mc_seed_count (hq : 2 ≤ q) (hn : 2 ≤ n) (hE : 1 ≤ E) {D : ℕ} (hD : 1 ≤ D) {η c s : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (hc : 0 ≤ c) (hs : Real.log n ≤ s) (h : Real.log (1 / η) ≤ c * s) :
    (rgT2Deg n q (q ^ 2) E D (mcLm q) η : ℝ) ≤ mcS q * (1 + c) * (E * (D + s)) := by
  have h1 := mc_rgT2Deg hq hn hE hD hη hη1
  have hS := (mcS_facts hq).2
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  refine h1.trans ?_
  have h2 : (D : ℝ) + (Real.log n + Real.log (1 / η)) ≤ (1 + c) * (D + s) := by
    have : 0 ≤ c * D := mul_nonneg hc hD0
    linarith
  calc mcS q * (E * (D + (Real.log n + Real.log (1 / η)))) ≤ mcS q * (E * ((1 + c) * (D + s))) := by gcongr
    _ = _ := by ring

section Graph

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- The bounded-degree seed in the form used below. -/
theorem mc_seed (hq : 2 ≤ q) (hn : 2 ≤ n) (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ q ^ 2) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) {m : ℕ} (hm : rgT2Deg n q (q ^ 2) (reE G) G.diam (mcLm q) η ≤ m) :
    SErrLe (iidLawW n q (reW G) m) 2 η ∧ ParErrLe (iidLawW n q (reW G) m) 1 1 η := by
  obtain ⟨h1, h2, h3, -⟩ := mcLm_facts hq
  have hE : (0 : ℝ) < 1 / (reE G : ℝ) := by
    have := reE_pos hn hconn
    positivity
  exact k2_iidLawW_deg hq hn hconn (reW_isSampling hn hconn) hdeg h1 h2 h3 hE (fun _ he => reW_add_swap he) hη hη1 hm

theorem mc_etaArbP_le_one (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    etaArbP n q k θ ≤ 1 :=
  etaArbP_le_etaArb.trans (etaArb_le_one hq (by omega) hn hθ hθ2)

/-- Large systems: `mcU1 E (D + s)` gates. -/
theorem mc_mid_large (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 ≤ n)
    (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ q ^ 2) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (h : mcR q k Δ * (Real.log n + Real.log (1 / θ)) ≤ n) :
    ∃ T₁ : ℕ, (T₁ : ℝ) ≤ mcU1 q k Δ * (reE G * (G.diam + (Real.log n + Real.log (1 / θ)))) ∧
      AFwdLe (iidLawW n q (reW G) T₁) k θ := by
  have hE := reE_pos hn hconn
  have hs := mc_one_le_s hn hθ hθ2
  have hL0 : 0 ≤ Real.log (1 / θ) :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans (mc_log_inv_ge hθ hθ2)
  have hη : 0 < rsEtaStar n q k Δ θ := by
    unfold rsEtaStar rsEta
    refine lt_min ?_ (etaArbP_pos hq hk hn hθ)
    have : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    positivity
  have hη1 : rsEtaStar n q k Δ θ ≤ 1 := (min_le_right _ _).trans (mc_etaArbP_le_one hq hk hn hθ hθ2)
  refine ⟨rgT2Deg n q (q ^ 2) (reE G) G.diam (mcLm q) (rsEtaStar n q k Δ θ) + rsNstar n q k (reE G) Δ θ, ?_, ?_⟩
  · have h1 := mc_seed_count hq hn hE (mc_one_le_diam hn hconn) hη hη1 (mcEta_nonneg q k Δ)
      (by linarith : Real.log n ≤ Real.log n + Real.log (1 / θ)) (mc_log_inv_rsEtaStar hq hk hΔ hn hθ hθ2)
    have h2 := mc_rsNstar hq hk hΔ hn hE hθ hθ2 h
    have hN := mcN_nonneg (k := k) hq hΔ
    have h3 : 0 ≤ mcN q k Δ * (reE G * (G.diam : ℝ)) := by positivity
    unfold mcU1
    push_cast
    linarith
  · exact middleRE_single hq hk hn hΔ hgap hθ hθ2 hconn (mc_large hq hk hΔ hn hθ hθ2 h).1
      (mc_seed hq hn hconn hdeg hη hη1 le_rfl).2 le_rfl

/-- Every system: `mcU2 E (D + s²)` gates. -/
theorem mc_mid_any (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 ≤ n)
    (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ q ^ 2) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    ∃ T₁ : ℕ, (T₁ : ℝ) ≤ mcU2 q k Δ * (reE G * (G.diam + (Real.log n + Real.log (1 / θ)) ^ 2)) ∧
      AFwdLe (iidLawW n q (reW G) T₁) k θ := by
  have hE := reE_pos hn hconn
  have hs := mc_one_le_s hn hθ hθ2
  have hL0 : 0 ≤ Real.log (1 / θ) :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans (mc_log_inv_ge hθ hθ2)
  have hη := etaArbP_pos hq hk hn hθ
  have hη1 := mc_etaArbP_le_one hq hk hn hθ hθ2
  refine ⟨rgT2Deg n q (q ^ 2) (reE G) G.diam (mcLm q) (etaArbP n q k θ) + reNarb n q k (reE G) Δ θ, ?_, ?_⟩
  · have hs2 : Real.log n + Real.log (1 / θ) ≤ (Real.log n + Real.log (1 / θ)) ^ 2 := le_self_pow₀ hs (by norm_num)
    have h1 := mc_seed_count hq hn hE (mc_one_le_diam hn hconn) hη hη1 (mcEta_nonneg q k Δ)
      (by linarith : Real.log n ≤ (Real.log n + Real.log (1 / θ)) ^ 2)
      ((mc_log_inv_etaArbP (Δ := Δ) hq hk hn hθ hθ2).trans (mul_le_mul_of_nonneg_left hs2 (mcEta_nonneg q k Δ)))
    have h2 := mc_reNarb hq hk hΔ hn hE hθ hθ2
    have hN := mcA_nonneg (k := k) hq hΔ
    have h3 : 0 ≤ mcA q k Δ * (reE G * (G.diam : ℝ)) := by positivity
    unfold mcU2
    push_cast
    linarith
  · exact middleRE_arb hq hk hn hΔ hgap hθ hθ2 hconn (mc_seed hq hn hconn hdeg hη hη1 le_rfl).2 le_rfl

/-- Amplification: from error `θ₁ ≤ 1/4` at `T₁` gates to error `θ ≤ θ₁` at `3 T₁ log (1/θ)/log (1/θ₁)` gates. -/
theorem mc_amplify {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {θ₁ : ℝ} (hθ1 : 0 < θ₁)
    (hθ14 : θ₁ ≤ 1 / 4) (hθ : 0 < θ) (hle : θ ≤ θ₁) {T₁ : ℕ} (h : AFwdLe (iidLawW n q w T₁) k θ₁) :
    ∃ T : ℕ, (T : ℝ) ≤ 3 * (Real.log (1 / θ) / Real.log (1 / θ₁)) * T₁ ∧ AFwdLe (iidLawW n q w T) k θ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ℓ := Real.log (1 / θ₁) with hℓ
  set L := Real.log (1 / θ) with hL
  have h4 : 2 * Real.log 2 ≤ ℓ := by
    have : Real.log (2 ^ 2) ≤ ℓ := Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hθ1]; linarith)
    rwa [Real.log_pow] at this
  have hLℓ : ℓ ≤ L := Real.log_le_log (by positivity) (one_div_le_one_div_of_le hθ hle)
  have hℓ0 : 0 < ℓ := by linarith
  have hr : 1 ≤ L / ℓ := by rwa [le_div_iff₀ hℓ0, one_mul]
  have hj1 : 2 * (L / ℓ) ≤ (⌈2 * (L / ℓ)⌉₊ : ℝ) := Nat.le_ceil _
  have hj2 : (⌈2 * (L / ℓ)⌉₊ : ℝ) ≤ 3 * (L / ℓ) := (mc_ceil_le le_rfl (by linarith)).trans (by linarith)
  set j := ⌈2 * (L / ℓ)⌉₊ with hj
  have hj0 : 1 ≤ j := by
    have : (1 : ℝ) ≤ j := by linarith
    exact_mod_cast this
  refine ⟨j * T₁, ?_, ?_⟩
  · push_cast
    exact mul_le_mul_of_nonneg_right hj2 (Nat.cast_nonneg _)
  · have hit := aFwdLe_iidLawW_iterate hw0 hw1 h hj0 le_rfl
    refine fun p p' hp => parErrLe_mono (hit p p' hp) ?_
    have hpos : 0 < (2 * θ₁) ^ j / 2 := by positivity
    rw [← Real.log_le_log_iff hpos hθ, Real.log_div (by positivity) (by norm_num), Real.log_pow,
      Real.log_mul (by norm_num) hθ1.ne']
    have e1 : Real.log θ₁ = -ℓ := by rw [hℓ, one_div, Real.log_inv, neg_neg]
    have e2 : Real.log θ = -L := by rw [hL, one_div, Real.log_inv, neg_neg]
    rw [e1, e2]
    have h5 : L ≤ j * (ℓ - Real.log 2) := by
      calc L = 2 * (L / ℓ) * (ℓ / 2) := by field_simp
        _ ≤ j * (ℓ - Real.log 2) := mul_le_mul hj1 (by linarith) (by linarith) (Nat.cast_nonneg _)
    linarith

/-- `n ≤ mcN0` when `n < 2 mcR (log n + 2 log 2)`. -/
theorem mc_small {R x : ℝ} (hR : 4 ≤ R) (hx : 0 < x) (h : x < 2 * R * (Real.log x + 2 * Real.log 2)) :
    x ≤ 4 * R * (Real.log (4 * R) + 1) := by
  have hl2' := Real.log_two_lt_d9
  norm_num at hl2'
  have h1 := Real.log_le_sub_one_of_pos (show 0 < x / (4 * R) by positivity)
  rw [Real.log_div hx.ne' (by positivity)] at h1
  have h2 : 2 * R * (Real.log x + 2 * Real.log 2) ≤ 2 * R * (x / (4 * R) + Real.log (4 * R) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : 2 * R * (x / (4 * R) + Real.log (4 * R) + 1) = x / 2 + 2 * R * (Real.log (4 * R) + 1) := by
    field_simp
    ring
  linarith

/-- **Forward error at every system size and accuracy `θ ≤ 1/2`**: `mcMid E (diam G + log (1/θ))` gates. -/
theorem mc_mid (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 ≤ n)
    (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ q ^ 2) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    ∃ T₁ : ℕ, (T₁ : ℝ) ≤ mcMid q k Δ * (reE G * (G.diam + Real.log (1 / θ))) ∧
      AFwdLe (iidLawW n q (reW G) T₁) k θ := by
  have hE : (1 : ℝ) ≤ reE G := by exact_mod_cast reE_pos hn hconn
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (reE_pos hn hconn)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2g := Real.log_two_gt_d9
  norm_num at hl2g
  have hl2' := Real.log_two_lt_d9
  norm_num at hl2'
  have hL := mc_log_inv_ge hθ hθ2
  have hln := mc_log_two_le_log hn
  have hD0 : (0 : ℝ) ≤ G.diam := Nat.cast_nonneg _
  have hDn : (G.diam : ℝ) ≤ n := by exact_mod_cast mc_diam_le hn hconn
  have hlogD := mc_log_le_diam hn hconn hdeg
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hU1 := mcU1_nonneg (k := k) hq hΔ
  have hU2 := mcU2_nonneg (k := k) hq hΔ
  have hR := (mcR_ge q k Δ).2.2.2
  set R := mcR q k Δ with hRdef
  set L := Real.log (1 / θ) with hLdef
  have hLpos : 0 < L := by linarith
  have hEL : 0 ≤ (reE G : ℝ) * L := by positivity
  have hEDL : (reE G : ℝ) * L ≤ reE G * (G.diam + L) := by gcongr; linarith
  have hEDL0 : 0 ≤ (reE G : ℝ) * (G.diam + L) := hEL.trans hEDL
  have c1 : 0 ≤ (1 + (q : ℝ) ^ 2) * mcU1 q k Δ := by positivity
  have c2 : 0 ≤ 12 * R * mcU1 q k Δ := by positivity
  have c3 : 0 ≤ 3 * mcU2 q k Δ * (mcN0 q k Δ + 2) ^ 2 := by positivity
  have hmid : mcMid q k Δ = (1 + (q : ℝ) ^ 2) * mcU1 q k Δ + 12 * R * mcU1 q k Δ +
      3 * mcU2 q k Δ * (mcN0 q k Δ + 2) ^ 2 := rfl
  have fin : ∀ {c x : ℝ}, c ≤ mcMid q k Δ → x ≤ c * (reE G * (G.diam + L)) →
      x ≤ mcMid q k Δ * (reE G * (G.diam + L)) := fun hc hx => hx.trans (mul_le_mul_of_nonneg_right hc hEDL0)
  by_cases hbig : R * (Real.log n + L) ≤ n
  · obtain ⟨T₁, hT, hA⟩ := mc_mid_large hq hk hΔ hgap hn hconn hdeg hθ hθ2 hbig
    refine ⟨T₁, fin (c := (1 + (q : ℝ) ^ 2) * mcU1 q k Δ) (by linarith) (hT.trans ?_), hA⟩
    have h1 : (G.diam : ℝ) + (Real.log n + L) ≤ (1 + (q : ℝ) ^ 2) * (G.diam + L) := by
      have : 0 ≤ (q : ℝ) ^ 2 * L := by positivity
      linarith
    calc mcU1 q k Δ * (reE G * (G.diam + (Real.log n + L)))
        ≤ mcU1 q k Δ * (reE G * ((1 + (q : ℝ) ^ 2) * (G.diam + L))) := by gcongr
      _ = _ := by ring
  · push Not at hbig
    by_cases hmed : 2 * R * (Real.log n + 2 * Real.log 2) ≤ n
    · -- amplify from the accuracy `exp (−n/(2R))`
      set ℓ := (n : ℝ) / (2 * R) with hℓ
      have hℓR : 2 * R * ℓ = n := by rw [hℓ]; field_simp
      have hℓ2 : Real.log n + 2 * Real.log 2 ≤ ℓ := by
        rw [hℓ, le_div_iff₀ (by positivity)]; linarith
      have hℓL : ℓ ≤ L := by
        have h1 : R * (Real.log n) ≤ R * ℓ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h2 : R * ℓ < R * L := by linarith
        exact (lt_of_mul_lt_mul_left h2 (by linarith)).le
      have hθ1 : 0 < Real.exp (-ℓ) := Real.exp_pos _
      have hlog1 : Real.log (1 / Real.exp (-ℓ)) = ℓ := by rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
      have hθ14 : Real.exp (-ℓ) ≤ 1 / 4 := by
        have : Real.exp (-ℓ) ≤ Real.exp (-(2 * Real.log 2)) := Real.exp_le_exp.mpr (by linarith)
        refine this.trans (le_of_eq ?_)
        rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (by norm_num)]
        norm_num
      have hle : θ ≤ Real.exp (-ℓ) := by
        rw [← Real.log_le_iff_le_exp hθ]
        have : L = -Real.log θ := by rw [hLdef, one_div, Real.log_inv]
        linarith
      obtain ⟨T₁, hT, hA⟩ := mc_mid_large (θ := Real.exp (-ℓ)) hq hk hΔ hgap hn hconn hdeg hθ1 (by linarith)
        (by rw [hlog1, ← hRdef]
            have : R * Real.log n ≤ R * ℓ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
            linarith)
      obtain ⟨T, hT', hA'⟩ := mc_amplify hw0 hw1 hθ1 hθ14 hθ hle hA
      refine ⟨T, fin (c := 12 * R * mcU1 q k Δ) (by linarith) (hT'.trans ?_), hA'⟩
      rw [hlog1] at hT ⊢
      have hℓ0 : 0 < ℓ := by linarith
      have hℓn : Real.log n + ℓ ≤ n := by
        have : 8 * ℓ ≤ 2 * R * ℓ := mul_le_mul_of_nonneg_right (by linarith) hℓ0.le
        linarith
      have h1 : (T₁ : ℝ) ≤ mcU1 q k Δ * (reE G * (4 * R * ℓ)) :=
        hT.trans (by gcongr; linarith)
      calc 3 * (L / ℓ) * (T₁ : ℝ) ≤ 3 * (L / ℓ) * (mcU1 q k Δ * (reE G * (4 * R * ℓ))) := by gcongr
        _ = 12 * R * mcU1 q k Δ * (reE G * L) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hEDL c2
    · -- bounded size: amplify from the accuracy `1/4`
      push Not at hmed
      have hnN : (n : ℝ) ≤ mcN0 q k Δ := mc_small hR hn0 hmed
      have hlog4 : Real.log (1 / (1 / 4 : ℝ)) = 2 * Real.log 2 := by
        rw [show (1 / (1 / 4 : ℝ)) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      obtain ⟨T₁, hT, hA⟩ := mc_mid_any (θ := 1 / 4) hq hk hΔ hgap hn hconn hdeg (by norm_num) (by norm_num)
      rw [hlog4] at hT
      have hs : Real.log n + 2 * Real.log 2 ≤ n + 1 := by
        have := Real.log_le_sub_one_of_pos hn0
        linarith
      have h1 : (G.diam : ℝ) + (Real.log n + 2 * Real.log 2) ^ 2 ≤ (mcN0 q k Δ + 2) ^ 2 := by
        have e1 : (Real.log n + 2 * Real.log 2) ^ 2 ≤ (n + 1 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hs 2
        have e2 : ((n : ℝ) + 2) ^ 2 ≤ (mcN0 q k Δ + 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        nlinarith
      have h2 : (T₁ : ℝ) ≤ mcU2 q k Δ * (reE G * (mcN0 q k Δ + 2) ^ 2) := hT.trans (by gcongr)
      have h3 : 0 ≤ mcU2 q k Δ * (reE G * (mcN0 q k Δ + 2) ^ 2) := by positivity
      have done : ∃ T : ℕ, (T : ℝ) ≤ 3 * mcU2 q k Δ * (mcN0 q k Δ + 2) ^ 2 * (reE G * L) ∧
          AFwdLe (iidLawW n q (reW G) T) k θ := by
        rcases le_or_gt θ (1 / 4) with hθ4 | hθ4
        · obtain ⟨T, hT', hA'⟩ := mc_amplify hw0 hw1 (by norm_num) le_rfl hθ hθ4 hA
          refine ⟨T, hT'.trans ?_, hA'⟩
          rw [hlog4]
          have h4 : L / (2 * Real.log 2) ≤ L := div_le_self (by linarith) (by linarith)
          calc 3 * (L / (2 * Real.log 2)) * (T₁ : ℝ)
              ≤ 3 * L * (mcU2 q k Δ * (reE G * (mcN0 q k Δ + 2) ^ 2)) := by gcongr
            _ = _ := by ring
        · refine ⟨T₁, h2.trans ?_, fun p p' hp => parErrLe_mono (hA p p' hp) hθ4.le⟩
          have h5 : 1 ≤ 3 * L := by linarith
          calc mcU2 q k Δ * (reE G * (mcN0 q k Δ + 2) ^ 2)
              ≤ mcU2 q k Δ * (reE G * (mcN0 q k Δ + 2) ^ 2) * (3 * L) := le_mul_of_one_le_right h3 h5
            _ = _ := by ring
      obtain ⟨T, hT', hA'⟩ := done
      exact ⟨T, fin (c := 3 * mcU2 q k Δ * (mcN0 q k Δ + 2) ^ 2) (by linarith)
        (hT'.trans (mul_le_mul_of_nonneg_left hEDL c3)), hA'⟩

end Graph

/-! ## The ladder and the upper bound -/

/-- `log (1/(136 (θ/136)^(2^j))) ≤ 5 · 2^j · log (1/θ)` for `θ ≤ 1/4`. -/
theorem mc_log_ladder (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (j : ℕ) :
    Real.log (1 / (136 * (θ / 136) ^ 2 ^ j)) + Real.log 2 ≤ 5 * 2 ^ j * Real.log (1 / θ) := by
  have hl2g := Real.log_two_gt_d9
  norm_num at hl2g
  have hL : 2 * Real.log 2 ≤ Real.log (1 / θ) := by
    have : Real.log (2 ^ 2) ≤ Real.log (1 / θ) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hθ]; linarith)
    rwa [Real.log_pow] at this
  have h136 : Real.log 136 ≤ 8 * Real.log 2 := by
    have : Real.log 136 ≤ Real.log (2 ^ 8) := Real.log_le_log (by norm_num) (by norm_num)
    rwa [Real.log_pow] at this
  have h136' : Real.log 2 ≤ Real.log 136 := Real.log_le_log (by norm_num) (by norm_num)
  have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have e : Real.log (1 / (136 * (θ / 136) ^ 2 ^ j)) = 2 ^ j * (Real.log (1 / θ) + Real.log 136) - Real.log 136 := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_div hθ.ne' (by norm_num), one_div, Real.log_inv]
    push_cast
    ring
  rw [e]
  have h3 : (2 : ℝ) ^ j * (Real.log (1 / θ) + Real.log 136) ≤ 2 ^ j * (5 * Real.log (1 / θ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

theorem mc_log_kEpsTwo (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) :
    Real.log (1 / kEpsTwo 136 θ k) ≤ 5 * 2 ^ k * Real.log (1 / θ) := by
  have h := mc_log_ladder hθ hθ4 (k - 2)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL := mc_log_inv_ge hθ (by linarith : θ ≤ 1 / 2)
  have h2 : (2 : ℝ) ^ (k - 2) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ Real.log (1 / θ))
  unfold kEpsTwo
  linarith

theorem mc_log_kTheta (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) :
    Real.log (1 / kTheta 136 θ k) ≤ 5 * 2 ^ k * Real.log (1 / θ) := by
  have h := mc_log_ladder hθ hθ4 (k - 3)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL := mc_log_inv_ge hθ (by linarith : θ ≤ 1 / 2)
  have h2 : (2 : ℝ) ^ (k - 3) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ Real.log (1 / θ))
  have e : 1 / kTheta 136 θ k = 1 / (136 * (θ / 136) ^ 2 ^ (k - 3)) * 2 := by
    unfold kTheta
    field_simp
  rw [e, Real.log_mul (by positivity) (by norm_num)]
  linarith

theorem mcMid_nonneg (hq : 2 ≤ q) (hΔ : 0 < Δ) : 0 ≤ mcMid q k Δ := by
  have h1 := mcU1_nonneg (k := k) hq hΔ
  have h2 := mcU2_nonneg (k := k) hq hΔ
  have h3 := (mcR_ge q k Δ).2.2.2
  unfold mcMid
  positivity

theorem mcUp_ge_one (hq : 2 ≤ q) (hk : 3 ≤ k) (hΔ : 0 < Δ) : 1 ≤ mcUp q k Δ := by
  have h1 := mcMid_nonneg (k := k) hq hΔ
  have h2 := (mcS_facts hq).2
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  unfold mcUp
  refine one_le_mul_of_one_le_of_one_le hk1 ?_
  have : 0 ≤ mcS q * (1 + (q : ℝ) ^ 2 + 5 * 2 ^ k) + 5 * 2 ^ k * mcMid q k Δ := by positivity
  linarith

/-- **The upper bound**, given a lower bound `Δ` on the path gap. -/
theorem mc_upper {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hq : 2 ≤ q) (hk : 3 ≤ k) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hn : 2 ≤ n) (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ q ^ 2) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) {T : ℕ} (hT : mcUp q k Δ * reE G * (G.diam + Real.log (1 / θ)) ≤ T) :
    SErrLe (iidLawW n q (reW G) T) k θ := by
  have hE := reE_pos hn hconn
  have hE1 : (1 : ℝ) ≤ reE G := by exact_mod_cast hE
  have hw0 := reW_nonneg G
  have hw1 := sum_reW hE
  have hK := kEpsTwo_mem (k := k) (κ := 136) (ε := θ) le_rfl hθ (by linarith)
  have hθ0 : 0 < kTheta 136 θ k := kTheta_pos (by norm_num) hθ k
  have hθ2 : kTheta 136 θ k ≤ 1 / 2 := kTheta_136_le_half hk hθ (by linarith)
  have hL := mc_log_inv_ge hθ (by linarith : θ ≤ 1 / 2)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogD := mc_log_le_diam hn hconn hdeg
  have hD1 : (1 : ℝ) ≤ G.diam := by exact_mod_cast mc_one_le_diam hn hconn
  obtain ⟨T₁, hT1, hA⟩ := mc_mid hq (by omega) hΔ hgap hn hconn hdeg hθ0 hθ2
  have hS := (mcS_facts hq).2
  have hM := mcMid_nonneg (k := k) hq hΔ
  have hseed := mc_rgT2Deg hq hn hE (mc_one_le_diam hn hconn) hK.1 hK.2
  have hl1 := mc_log_kEpsTwo (k := k) hθ hθ4
  have hl3 := mc_log_kTheta (k := k) hθ hθ4
  set L := Real.log (1 / θ) with hLdef
  have hLpos : 0 < L := by linarith
  set X := (reE G : ℝ) * (G.diam + L) with hX
  have hX1 : 0 ≤ X := by positivity
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  set TL := rgT2Deg n q (q ^ 2) (reE G) G.diam (mcLm q) (kEpsTwo 136 θ k) with hTL
  have b1 : (TL : ℝ) ≤ mcS q * (1 + (q : ℝ) ^ 2 + 5 * 2 ^ k) * X := by
    have : (G.diam : ℝ) + (Real.log n + Real.log (1 / kEpsTwo 136 θ k)) ≤
        (1 + (q : ℝ) ^ 2 + 5 * 2 ^ k) * (G.diam + L) := by
      have e1 : 0 ≤ (1 + (q : ℝ) ^ 2) * L := by positivity
      have e2 : 0 ≤ 5 * (2 : ℝ) ^ k * G.diam := by positivity
      linarith
    calc (TL : ℝ) ≤ _ := hseed
      _ ≤ mcS q * (reE G * ((1 + (q : ℝ) ^ 2 + 5 * 2 ^ k) * (G.diam + L))) := by gcongr
      _ = _ := by rw [hX]; ring
  have b2 : (T₁ : ℝ) ≤ 5 * 2 ^ k * mcMid q k Δ * X := by
    have : (G.diam : ℝ) + Real.log (1 / kTheta 136 θ k) ≤ 5 * 2 ^ k * (G.diam + L) := by
      have e1 : (G.diam : ℝ) ≤ 5 * 2 ^ k * G.diam := le_mul_of_one_le_left (by linarith) (by linarith)
      linarith
    calc (T₁ : ℝ) ≤ _ := hT1
      _ ≤ mcMid q k Δ * (reE G * (5 * 2 ^ k * (G.diam + L))) := by gcongr
      _ = _ := by rw [hX]; ring
  refine sErrLe_iidLawW_of_blocks (iidLevelW hw0 hw1) hk (κ := 136) le_rfl hθ (by linarith) (TL := TL) (TM := T₁)
    (fun m hm => (mc_seed hq hn hconn hdeg hK.1 hK.2 hm).1) (fun m hm => ?_) ?_
  · have := aFwdLe_iidLawW_iterate hw0 hw1 hA (j := 1) (m := m) le_rfl (by omega)
    refine fun p p' hp => parErrLe_mono (this p p' hp) (le_of_eq ?_)
    ring
  · have h1 : (((k - 1) * TL + (k - 2) * T₁ : ℕ) : ℝ) ≤ k * (TL + T₁) := by
      have : (k - 1) * TL + (k - 2) * T₁ ≤ k * (TL + T₁) := by
        rw [Nat.mul_add]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
      exact_mod_cast this
    have h2 : (k : ℝ) * (TL + T₁) ≤ mcUp q k Δ * X := by
      have : (TL : ℝ) + T₁ ≤ (mcS q * (1 + (q : ℝ) ^ 2 + 5 * 2 ^ k) + 5 * 2 ^ k * mcMid q k Δ + 1) * X := by linarith
      calc (k : ℝ) * (TL + T₁) ≤ k * ((mcS q * (1 + (q : ℝ) ^ 2 + 5 * 2 ^ k) + 5 * 2 ^ k * mcMid q k Δ + 1) * X) := by
            gcongr
        _ = _ := by unfold mcUp; ring
    have h3 : (((k - 1) * TL + (k - 2) * T₁ : ℕ) : ℝ) ≤ T := by
      refine h1.trans (h2.trans (le_trans (le_of_eq ?_) hT))
      rw [hX]; ring
    exact_mod_cast h3

/-- **Upper bound at every accuracy `θ ≤ 1/4`, maximum degree at most `q²`, path-gap form.** -/
theorem randomEdgeUpperDeg : RandomEdgeUpperDeg := by
  intro _ q k _ _ _ _ hn hq hk hΔ hconn hdeg hθ hθ4 hT
  exact mc_upper hq hk hΔ (pathGapGe_pathGap q k) hn hconn hdeg hθ hθ4 hT

/-! ## The lower bound on `T₂` -/

/-- **Lower bound at `k = 2`** on at least three sites of maximum degree `d`: `E (diam G + log (1/θ)) ≤ 36 d T₂`. -/
theorem mc_lower {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hq : 2 ≤ q) (hn : 3 ≤ n) (hconn : G.Connected)
    {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) (hθ4 : θ ≤ 1 / 4) {T₂ : ℕ}
    (h : AFwdLe (iidLawW n q (reW G) T₂) 2 θ) :
    (reE G : ℝ) * (G.diam + Real.log (1 / θ)) ≤ 36 * d * T₂ := by
  classical
  have hE : (0 : ℝ) < reE G := by exact_mod_cast reE_pos (by omega) hconn
  let x : Fin n := ⟨0, by omega⟩
  have hT : (0 : ℝ) ≤ T₂ := Nat.cast_nonneg _
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hdx : 0 < G.degree x := hconn.preconnected.degree_pos_of_nontrivial x
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hdx.trans_le (hdeg x)
  have hmd : MaxDegLe G d := fun v => by
    refine le_trans (le_of_eq ?_) (hdeg v)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  have h1 := ConeLower.cone_lower_diam hq (by omega) hconn hmd hθ4 (h 1 1 (by norm_num))
  have hl2 := Real.log_two_gt_d9
  norm_num at hl2
  have hcone : (reE G : ℝ) * G.diam ≤ 12 * d * T₂ := by
    have e : Real.log 2 / 8 * ((reE G : ℝ) / d) * G.diam = Real.log 2 * (reE G * G.diam) / (8 * d) := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ (reE G : ℝ) * G.diam := by positivity
    have h3 := mul_le_mul_of_nonneg_right hl2.le h2
    linarith
  have hne : ({x} : Finset (Fin n)) ≠ Finset.univ := fun h => by
    have := congrArg Finset.card h
    simp at this
    omega
  have hbd : (SetChain.bd G {x}).card ≤ d := by
    refine le_trans ?_ (hdeg x)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro p hp
      obtain ⟨hp1, -, hp3⟩ := SetChain.mem_bd.1 hp
      rw [Finset.mem_singleton] at hp1
      simpa [hp1] using hp3
    · intro p hp p' hp' hpp
      have h1 := Finset.mem_singleton.1 (SetChain.mem_bd.1 hp).1
      have h2 := Finset.mem_singleton.1 (SetChain.mem_bd.1 hp').1
      exact Prod.ext (h1.trans h2.symm) hpp
  have h4 := log_le_of_parErrLe hq hn (reW_nonneg G) (sum_reW (reE_pos (by omega) hconn))
    (Finset.singleton_nonempty x) hne hθ4 (h 2 0 (by norm_num))
  rw [cutW_reW_eq_bd] at h4
  have hcut : (reE G : ℝ) * Real.log (1 / θ) ≤ 24 * d * T₂ := by
    have hbd' : ((SetChain.bd G {x}).card : ℝ) ≤ d := by exact_mod_cast hbd
    calc (reE G : ℝ) * Real.log (1 / θ)
        ≤ reE G * (24 * (((SetChain.bd G {x}).card : ℝ) / reE G) * T₂) := mul_le_mul_of_nonneg_left h4 hE.le
      _ = 24 * ((SetChain.bd G {x}).card : ℝ) * T₂ := by field_simp
      _ ≤ _ := by gcongr
  linarith

/-! ## Two sites -/

/-- The register of two sites, read on the pair of sites of an ordered edge. -/
def mcPairEquiv (q : ℕ) (e : Edge 2) : Fin q × Fin q ≃ Reg 2 q where
  toFun p := fun i => if i = e.1.1 then p.1 else p.2
  invFun x := (x e.1.1, x e.1.2)
  left_inv p := by simp [e.2.symm]
  right_inv x := by
    funext i
    have he := e.2
    by_cases h : i = e.1.1
    · simp [h]
    · have : i = e.1.2 := by
        have h1 := i.2; have h2 := e.1.1.2; have h3 := e.1.2.2
        rw [Fin.ext_iff] at h ⊢
        have : (e.1.1 : ℕ) ≠ e.1.2 := fun h' => he (Fin.ext h')
        omega
      simp [this, e.2.symm]

/-- On two sites one gate is Haar on the whole register. -/
theorem mc_lawAvg_two (e : Edge 2) (f : Matrix (Reg 2 q) (Reg 2 q) ℂ → ℝ) :
    lawAvg (q := q) (fun _ : Fin 1 => e) f = haarLaw f := by
  have hgate : ∀ u : UG (Fin q × Fin q), embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) =
      ((Rqc.reindexUG (mcPairEquiv q e) u : UG (Reg 2 q)) : Matrix (Reg 2 q) (Reg 2 q) ℂ) := by
    intro u
    rw [Rqc.coe_reindexUG]
    ext x y
    have : ∀ k : Fin 2, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k := by
      intro k h1 h2
      exfalso
      have he : (e.1.1 : ℕ) ≠ e.1.2 := fun h' => e.2 (Fin.ext h')
      have h3 := k.2; have h4 := e.1.1.2; have h5 := e.1.2.2
      rw [Ne, Fin.ext_iff] at h1 h2
      omega
    simp only [embedGate, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [ite_eq_left this]
    rfl
  unfold lawAvg haarLaw gateMeasure
  have hc : ∀ g : Fin 1 → UG (Fin q × Fin q), circuit (fun _ : Fin 1 => e) g = embedGate e (g 0 : Matrix _ _ ℂ) := by
    intro g
    simp [circuit]
  simp only [hc, hgate]
  have hpi := (measurePreserving_funUnique (haar (Fin q × Fin q)) (Fin 1)).integral_comp
    (MeasurableEquiv.measurableEmbedding _)
    (fun u => f ((Rqc.reindexUG (mcPairEquiv q e) u : UG (Reg 2 q)) : Matrix (Reg 2 q) (Reg 2 q) ℂ))
  refine Eq.trans hpi ?_
  exact Rqc.integral_reindexUG (mcPairEquiv q e)
    (fun U : UG (Reg 2 q) => f (U : Matrix (Reg 2 q) (Reg 2 q) ℂ))

/-- On two sites every positive number of gates has error `0`. -/
theorem mc_two_sites {w : Edge 2 → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (hθ : 0 ≤ θ) {T : ℕ} (hT : 1 ≤ T) :
    SErrLe (iidLawW 2 q w T) k θ := by
  have hsum : ∑ S : Fin 1 → Edge 2, w (S 0) = 1 :=
    ((Equiv.funUnique (Fin 1) (Edge 2)).sum_comp fun e => w e).trans hw1
  have h1 : iidLawW 2 q w 1 = haarLaw := by
    funext f
    unfold iidLawW
    have : ∀ S : Fin 1 → Edge 2, schedWeight w S * lawAvg (q := q) S f = w (S 0) * haarLaw f := by
      intro S
      have hS : S = fun _ => S 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [hS, mc_lawAvg_two]
      simp [schedWeight]
    simp only [this]
    rw [← Finset.sum_mul, hsum, one_mul]
  refine sErrLe_iidLawW_of_le hw0 hw1 (T := 1) ?_ hT
  rw [h1]
  intro r _ wd α κ Ω _ _ _ _ _ c
  simpa [wordErr, tv] using hθ

/-! ## The matched reduction -/

/-- Strong 2-error at most `1/4` needs at least one gate. -/
theorem mc_one_le_T₂ {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hq : 2 ≤ q) (hn : 2 ≤ n) (hconn : G.Connected)
    (hdeg : ∀ v, G.degree v ≤ q ^ 2) (hθ4 : θ ≤ 1 / 4) {T₂ : ℕ} (h : AFwdLe (iidLawW n q (reW G) T₂) 2 θ) :
    1 ≤ T₂ := by
  have hE : (0 : ℝ) < reE G := by exact_mod_cast reE_pos hn hconn
  have hmd : MaxDegLe G (q ^ 2) := fun v => by
    refine le_trans (le_of_eq ?_) (hdeg v)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  have h1 := ConeLower.cone_lower_diam hq hn hconn hmd hθ4 (h 1 1 (by norm_num))
  have hD : (1 : ℝ) ≤ G.diam := by exact_mod_cast mc_one_le_diam hn hconn
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq0 : (0 : ℝ) < ((q ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < q ^ 2)
  have h2 : 0 < Real.log 2 / 8 * ((reE G : ℝ) / ((q ^ 2 : ℕ) : ℝ)) * G.diam := by positivity
  exact_mod_cast h2.trans_le h1

/-- **Matched strong additive reduction at every accuracy `θ ≤ 1/4`, maximum degree at most `q²`.** -/
theorem randomEdgeMatchedDeg : RandomEdgeMatchedDeg := by
  intro n q k θ G _ T₂ T hn hq hk hΔ hconn hdeg hθ hθ4 h2 hT
  have := nonempty_reg (n := n) (by omega : 1 ≤ q)
  have hA := aFwdLe_of_sErrLe h2
  have hUp := mcUp_ge_one hq hk hΔ
  have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
  rcases hn.eq_or_lt with rfl | hn3
  · have h1 := mc_one_le_T₂ hq hn hconn hdeg hθ4 hA
    have h1' : (1 : ℝ) ≤ T₂ := by exact_mod_cast h1
    have hF : 1 ≤ mcF q k (pathGap q k) := by
      unfold mcF
      exact one_le_mul_of_one_le_of_one_le (by linarith) hUp
    have : (1 : ℝ) ≤ T := (one_le_mul_of_one_le_of_one_le hF h1').trans hT
    exact mc_two_sites (reW_nonneg G) (sum_reW (reE_pos hn hconn)) hθ.le (by exact_mod_cast this)
  · refine randomEdgeUpperDeg n q k θ G T hn hq hk hΔ hconn hdeg hθ hθ4 (le_trans ?_ hT)
    have h3 := mc_lower hq hn3 hconn hdeg hθ4 hA
    push_cast at h3
    calc mcUp q k (pathGap q k) * reE G * (G.diam + Real.log (1 / θ))
        = mcUp q k (pathGap q k) * (reE G * (G.diam + Real.log (1 / θ))) := by ring
      _ ≤ mcUp q k (pathGap q k) * (36 * (q : ℝ) ^ 2 * T₂) := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = _ := by unfold mcF; ring

end StrongKDesign

end
