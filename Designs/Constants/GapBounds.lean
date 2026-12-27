import Designs.Constants.PairDefect
import Designs.Constants.PathFactor
import Designs.Constants.PolynomialBounds
import Designs.KCopies.Step2GatesToRegion.ConnectedRegion

/-!
# Numerical bounds of the constants for path gap at least `1/5`

Bounds by powers of `k`, `1 + log q` and `log (2k)` of the constants of the entropy method, for every lower bound
`Δ ≥ 1/5` on the path gap. All these constants decrease in `Δ`, so `Δ = 1/5` is the worst case. They are used for the
explicit constants of the theorems on random edges (`randomEdgePolyC`) and on sweeps (`sweepC`).

The derivation is in the docstring of
`Designs/Strong/Additive/HigherMoments/RandomEdges/PolynomialInK/ConstantBounds.lean`.

## Main results

* `pk_rsM_le`, `pk_block_le`: the block scale and the number of sites of a block;
* `pk_locC_le`: the cost per site of a connected block;
* `pk_rsC7k_le`, `pk_rsBk_le`: the constants of the remainder terms.
-/

noncomputable section

namespace StrongKDesign

variable {q k : ℕ} {Δ : ℝ}

/-! ## The factors of `rsP1` -/

/-- `N/Δ ≤ 5 N` for `N ≥ 0` and `Δ ≥ 1/5`. -/
theorem pk_div_le {N : ℝ} (hN : 0 ≤ N) (hΔ : 1 / 5 ≤ Δ) : N / Δ ≤ 5 * N := by
  have h0 : 0 < Δ := lt_of_lt_of_le (by norm_num) hΔ
  rw [div_le_iff₀ h0]
  have h := mul_le_mul_of_nonneg_left hΔ hN
  linarith only [h]

/-- `arbK4 ≤ 80 k (1 + log q)`. -/
theorem pk_arbK4_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 1 / 5 ≤ Δ) :
    arbK4 q k Δ ≤ 80 * ((k : ℝ) * (1 + Real.log q)) := by
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hx := rs_log_q_nonneg hq
  have hKx : 0 ≤ (k : ℝ) * Real.log q := mul_nonneg (by linarith only [hK]) hx
  obtain ⟨h4, h4'⟩ := ma_log_four
  have hN : 0 ≤ 2 * Real.log 4 + 16 * (k : ℝ) * Real.log q := by linarith only [h4, hKx]
  have h := pk_div_le hN hΔ
  unfold arbK4
  refine (add_le_add h (le_refl (4 : ℝ))).trans ?_
  linarith only [h4', hK, hKx]

/-- `lcC ≤ 15360 k² (1 + log q)` on `32 pfW` sites. -/
theorem pk_lcC_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 1 / 5 ≤ Δ) :
    lcC q k Δ (32 * pfW q k) ≤ 15360 * ((k : ℝ) ^ 2 * (1 + Real.log q)) := by
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hx := rs_log_q_nonneg hq
  have hKx : 0 ≤ (k : ℝ) * Real.log q := mul_nonneg hK0 hx
  have hK2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by linarith only [hK])
  obtain ⟨h4, h4'⟩ := ma_log_four
  have hB : ((32 * pfW q k : ℕ) : ℝ) ≤ 768 * k := by
    have h1 := pfW_le_twelve_log hq hk
    have h2 := Real.log_le_self (show (0 : ℝ) ≤ 2 * k by linarith only [hK])
    push_cast
    linarith only [h1, h2]
  have hB0 : (0 : ℝ) ≤ ((32 * pfW q k : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold lcC
  generalize ((32 * pfW q k : ℕ) : ℝ) = B at hB hB0 ⊢
  have hBx := mul_le_mul_of_nonneg_right hB hKx
  have hBx0 := mul_nonneg hB0 hKx
  have hN : 0 ≤ 2 * Real.log 4 + 4 * B * (k : ℝ) * Real.log q := by nlinarith only [h4, hBx0]
  refine (add_le_add (pk_div_le hN hΔ) (le_refl (4 : ℝ))).trans ?_
  nlinarith only [h4', hK2, hBx]

/-- `lcF ≤ 2²⁷ k³ (1 + log q)²`. -/
theorem pk_lcF_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 1 / 5 ≤ Δ) :
    lcF q k Δ ≤ 2 ^ 27 * ((k : ℝ) ^ 3 * (1 + Real.log q) ^ 2) := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by norm_num) hΔ
  have hK0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hx := rs_log_q_nonneg hq
  have hq1 : 1 ≤ q := by omega
  have hG : pfGamma ≤ 3 := pfGamma_le.trans (by norm_num)
  have hE : lcE q k Δ (32 * pfW q k) ≤ 2457600 * ((k : ℝ) ^ 3 * (1 + Real.log q) ^ 2) := by
    unfold lcE
    calc 2 * arbK4 q k Δ * lcC q k Δ (32 * pfW q k)
        ≤ 2 * (80 * ((k : ℝ) * (1 + Real.log q))) * (15360 * ((k : ℝ) ^ 2 * (1 + Real.log q))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pk_arbK4_le hq hk hΔ) (by norm_num)) (pk_lcC_le hq hk hΔ)
            (lcC_nonneg hq1 k hΔ0 _) (by positivity)
      _ = 2457600 * ((k : ℝ) ^ 3 * (1 + Real.log q) ^ 2) := by ring
  unfold lcF
  calc 2 * pfGamma * lcE q k Δ (32 * pfW q k)
      ≤ 2 * 3 * (2457600 * ((k : ℝ) ^ 3 * (1 + Real.log q) ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hG (by norm_num)) hE (lcE_nonneg hq1 k hΔ0 _) (by norm_num)
    _ = 14745600 * ((k : ℝ) ^ 3 * (1 + Real.log q) ^ 2) := by ring
    _ ≤ 2 ^ 27 * ((k : ℝ) ^ 3 * (1 + Real.log q) ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- `rsCSk ≤ 2¹⁰¹ k (1 + log q)`. -/
theorem pk_rsCSk_le (hq : 2 ≤ q) (hk : 2 ≤ k) : rsCSk q k ≤ 2 ^ 101 * ((k : ℝ) * (1 + Real.log q)) := by
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hx := rs_log_q_nonneg hq
  have hKx : 0 ≤ (k : ℝ) * Real.log q := mul_nonneg (by linarith only [hK]) hx
  have e1 : (2 : ℝ) ^ 97 = 158456325028528675187087900672 := by norm_num
  have e2 : (2 : ℝ) ^ 101 = 2535301200456458802993406410752 := by norm_num
  unfold rsCSk rsB0
  rw [e1, e2]
  linarith only [hK, hKx]

/-- `rsP1 ≤ 2¹⁷³ k⁷ (1 + log q)⁴`. -/
theorem pk_rsP1_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 1 / 5 ≤ Δ) :
    rsP1 q k Δ ≤ 2 ^ 173 * ((k : ℝ) ^ 7 * (1 + Real.log q) ^ 4) := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by norm_num) hΔ
  have hK0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hx := rs_log_q_nonneg hq
  have hF0 := (lcF_pos' hq k hΔ0).le
  have hC0 := (rsCSk_pos hq k).le
  have h1 : rsCSk q k * lcF q k Δ ≤
      2 ^ 101 * ((k : ℝ) * (1 + Real.log q)) * (2 ^ 27 * ((k : ℝ) ^ 3 * (1 + Real.log q) ^ 2)) :=
    mul_le_mul (pk_rsCSk_le hq hk) (pk_lcF_le hq hk hΔ) hF0 (by positivity)
  have h2 : 13200 * (k : ℝ) ^ 3 * Real.log q ≤ 13200 * (k : ℝ) ^ 3 * (1 + Real.log q) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  have h3 : 0 ≤ rsCSk q k * lcF q k Δ * 2700000 * 600 := by positivity
  unfold rsP1
  calc 13200 * (k : ℝ) ^ 3 * Real.log q * (rsCSk q k * lcF q k Δ * 2700000 * 600)
      ≤ 13200 * (k : ℝ) ^ 3 * (1 + Real.log q) *
          (2 ^ 101 * ((k : ℝ) * (1 + Real.log q)) * (2 ^ 27 * ((k : ℝ) ^ 3 * (1 + Real.log q) ^ 2)) *
            2700000 * 600) :=
        mul_le_mul h2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by norm_num)) (by norm_num)) h3
          (by positivity)
    _ = 13200 * 2 ^ 101 * 2 ^ 27 * 2700000 * 600 * ((k : ℝ) ^ 7 * (1 + Real.log q) ^ 4) := by ring
    _ ≤ 2 ^ 173 * ((k : ℝ) ^ 7 * (1 + Real.log q) ^ 4) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- `r = √(1 + log q)` is at least `13/10`, and `r² = 1 + log q`. -/
theorem pk_root_facts (hq : 2 ≤ q) :
    13 / 10 ≤ √(1 + Real.log q) ∧ √(1 + Real.log q) ^ 2 = 1 + Real.log q := by
  have hx := rs_log_q_ge hq
  have h : (13 / 10 : ℝ) ^ 2 ≤ 1 + Real.log q := by
    rw [show (13 / 10 : ℝ) ^ 2 = 169 / 100 by norm_num]
    linarith only [hx]
  exact ⟨(Real.le_sqrt' (by norm_num)).2 h, Real.sq_sqrt (by linarith only [hx])⟩

/-- `log ℓ = 2 log r ≤ 2 (r − 1)` for `ℓ = 1 + log q` and `r = √ℓ`. -/
theorem pk_log_root_le (hq : 2 ≤ q) : Real.log (1 + Real.log q) ≤ 2 * (√(1 + Real.log q) - 1) := by
  obtain ⟨hr, hr2⟩ := pk_root_facts hq
  have hr0 : 0 < √(1 + Real.log q) := by linarith only [hr]
  have h1 : Real.log (√(1 + Real.log q) ^ 2) = 2 * Real.log (√(1 + Real.log q)) := by
    rw [Real.log_pow, Nat.cast_ofNat]
  rw [hr2] at h1
  linarith only [h1, Real.log_le_sub_one_of_pos hr0]

/-- `log₂ rsP1 ≤ 154 + (21/2) log (2k) + 12 √(1 + log q)`. -/
theorem pk_logb_rsP1_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 1 / 5 ≤ Δ) :
    Real.logb 2 (rsP1 q k Δ) ≤ 154 + 21 / 2 * Real.log (2 * k) + 12 * √(1 + Real.log q) := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by norm_num) hΔ
  have hK0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hx := rs_log_q_nonneg hq
  have hl0 : 0 < 1 + Real.log q := by linarith only [hx]
  have hL := one_le_log_two_mul hk
  have h2 : 693 / 1000 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hKL : Real.log (2 * k) = Real.log 2 + Real.log k := Real.log_mul two_ne_zero hK0.ne'
  obtain ⟨hr, -⟩ := pk_root_facts hq
  have hr0 : 0 < √(1 + Real.log q) := by linarith only [hr]
  have hll := pk_log_root_le hq
  have h := Real.log_le_log (rsP1_pos hq hk hΔ0) (pk_rsP1_le hq hk hΔ)
  rw [Real.log_mul (by positivity : (2 : ℝ) ^ 173 ≠ 0) (by positivity : (k : ℝ) ^ 7 * (1 + Real.log q) ^ 4 ≠ 0),
    Real.log_mul (pow_pos hK0 7).ne' (pow_pos hl0 4).ne', Real.log_pow,
    Real.log_pow, Real.log_pow] at h
  push_cast at h
  have ha := mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hL)
  have hb := mul_le_mul_of_nonneg_left h2 hr0.le
  unfold Real.logb
  rw [div_le_iff₀ (by linarith only [h2])]
  linarith only [h, hKL, hll, ha, hb, hL, hr, Real.log_two_lt_d9]

/-! ## The bounds -/

/-- The block scale: `rsM ≤ 400 (1 + log q) log (2k)`. -/
theorem pk_rsM_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 1 / 5 ≤ Δ) :
    (rsM q k Δ : ℝ) ≤ 400 * (1 + Real.log q) * Real.log (2 * k) := by
  have hx := rs_log_q_nonneg hq
  have hL := one_le_log_two_mul hk
  have hxL : 0 ≤ Real.log q * (Real.log (2 * k) - 1) := mul_nonneg hx (by linarith only [hL])
  unfold rsM
  rw [Nat.cast_max]
  refine max_le ?_ ?_
  · have h := pfW_le_twelve_log hq hk
    push_cast
    nlinarith only [h, hx, hL, hxL]
  · obtain ⟨hr, hr2⟩ := pk_root_facts hq
    have hr1 : √(1 + Real.log q) ≤ 1 + Real.log q := by
      have h1 : √(1 + Real.log q) * 1 ≤ √(1 + Real.log q) * √(1 + Real.log q) :=
        mul_le_mul_of_nonneg_left (by linarith only [hr]) (by linarith only [hr])
      linarith only [h1, hr2]
    refine (ma_ceil_le (pk_logb_rsP1_le hq hk hΔ) (by linarith only [hr, hL])).trans ?_
    linarith only [hx, hL, hxL, hr1]

/-- The number of sites of a block: `9 rsM + 1 ≤ 4000 (1 + log q) log (2k)`. -/
theorem pk_block_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 1 / 5 ≤ Δ) :
    ((9 * rsM q k Δ + 1 : ℕ) : ℝ) ≤ 4000 * ((1 + Real.log q) * Real.log (2 * k)) := by
  have h := pk_rsM_le hq hk hΔ
  have h1 : 1 ≤ (1 + Real.log q) * Real.log (2 * k) :=
    one_le_mul_of_one_le_of_one_le (by linarith only [rs_log_q_nonneg hq]) (one_le_log_two_mul hk)
  push_cast
  nlinarith only [h, h1]

/-- The cost per site of a connected block: `locC ≤ 1128 + 3200 log q`. -/
theorem pk_locC_le_add (hq : 2 ≤ q) (hΔ : 1 / 5 ≤ Δ) : locC q Δ ≤ 1128 + 3200 * Real.log q := by
  have hx := rs_log_q_nonneg hq
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by norm_num) hΔ
  have h25 : 1 / 25 ≤ Δ ^ 2 := by nlinarith only [hΔ]
  have hN : 0 ≤ 64 * (7 / 10 + 2 * Real.log q) := by linarith only [hx]
  have h : 64 * (7 / 10 + 2 * Real.log q) / Δ ^ 2 ≤ 25 * (64 * (7 / 10 + 2 * Real.log q)) := by
    rw [div_le_iff₀ (pow_pos hΔ0 2)]
    have h1 := mul_le_mul_of_nonneg_left h25 hN
    linarith only [h1]
  unfold locC
  refine (add_le_add h (le_refl (8 : ℝ))).trans ?_
  linarith only [hx]

/-- The cost per site of a connected block: `locC ≤ 3200 (1 + log q)`. -/
theorem pk_locC_le (hq : 2 ≤ q) (hΔ : 1 / 5 ≤ Δ) : locC q Δ ≤ 3200 * (1 + Real.log q) := by
  linarith only [pk_locC_le_add hq hΔ]

/-- The arithmetic of `pk_rsC7k_le`, for `x = log q`, `L = log (2k)` and block length `b`. -/
theorem pk_c7_arith {K x L b : ℝ} (hK : 1 ≤ K) (hx : 0 ≤ x) (hL : 1 ≤ L) (hb : b ≤ 4000 * ((1 + x) * L)) :
    6 * K ^ 2 * (10 + 104 / 5 * K * b * x) ≤ 504000 * (1 + x) ^ 2 * L * K ^ 3 := by
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hL0 : 0 ≤ L := by linarith only [hL]
  have hW : 1 ≤ K * (1 + x) ^ 2 * L :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (by linarith only [hx]))) hL
  have h1 : K * b * x ≤ 4000 * (K * (1 + x) ^ 2 * L) := by
    calc K * b * x ≤ K * (4000 * ((1 + x) * L)) * (1 + x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hb hK0) (le_add_of_nonneg_left zero_le_one) hx (by positivity)
      _ = 4000 * (K * (1 + x) ^ 2 * L) := by ring
  have h2 : 10 + 104 / 5 * K * b * x ≤ 84000 * (K * (1 + x) ^ 2 * L) := by
    have e : 104 / 5 * K * b * x = 104 / 5 * (K * b * x) := by ring
    rw [e]
    linarith only [h1, hW]
  calc 6 * K ^ 2 * (10 + 104 / 5 * K * b * x) ≤ 6 * K ^ 2 * (84000 * (K * (1 + x) ^ 2 * L)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 504000 * (1 + x) ^ 2 * L * K ^ 3 := by ring

/-- `C₇ ≤ 504000 (1 + log q)² log (2k) k³`. -/
theorem pk_rsC7k_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 1 / 5 ≤ Δ) :
    rsC7k q k (rsM q k Δ) ≤ 504000 * (1 + Real.log q) ^ 2 * Real.log (2 * k) * (k : ℝ) ^ 3 := by
  unfold rsC7k
  exact pk_c7_arith (by exact_mod_cast (by omega : 1 ≤ k)) (rs_log_q_nonneg hq) (one_le_log_two_mul hk)
    (pk_block_le hq hk hΔ)

/-- `B ≤ 2⁹⁹ (1 + log q) k`. -/
theorem pk_rsBk_le (hq : 2 ≤ q) (hk : 2 ≤ k) : rsBk q k ≤ 2 ^ 99 * (1 + Real.log q) * k := by
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hx := rs_log_q_nonneg hq
  have hKx := mul_le_mul_of_nonneg_right hK hx
  have e1 : (2 : ℝ) ^ 97 = 158456325028528675187087900672 := by norm_num
  have e2 : (2 : ℝ) ^ 99 = 633825300114114700748351602688 := by norm_num
  unfold rsBk rsR rsB0
  rw [e1, e2]
  nlinarith only [hK, hx, hKx]

end StrongKDesign

end
