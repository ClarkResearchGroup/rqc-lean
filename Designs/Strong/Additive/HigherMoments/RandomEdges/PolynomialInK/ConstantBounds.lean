import Designs.Constants.PairDefect
import Designs.Constants.PathFactor
import Designs.Constants.PolynomialBounds
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.CountDefs

/-!
# Bounds of the constants by `q` and `k`

Bounds of the block scale `rsM`, of the static coefficient `pkA` and of the constants `rsC7k`, `rsBk` of the remainder
terms, for every path gap `Δ ≥ 1/5`. All these constants decrease in `Δ`, so `Δ = 1/5` is the worst case.

Notation of the comments: `ℓ = 1 + log q ≥ 1.69`, `λ = log (2k) ≥ log 4 ≥ 1.38`.

## Derivation

* `pfW ≤ 12 λ` (`pfW_le_twelve_log`), so `32 pfW ≤ 384 λ`, and `32 pfW ≤ 768 k` because `λ ≤ 2 k`.
* `N/Δ ≤ 5 N`. Hence `arbK4 ≤ 18 + 80 k log q ≤ 80 k ℓ`, `lcC ≤ 18 + 15360 k² log q ≤ 15360 k² ℓ` on `32 pfW` sites, and
  `lcF = 2 pfGamma · 2 arbK4 · lcC ≤ 2²⁷ k³ ℓ²` with `pfGamma ≤ 3`.
* `rsCSk = 2⁹⁷ (3 + 8 k log q) + 128 k log q · 36 · 66 · 131/65 ≤ 2¹⁰¹ k ℓ`.
* `rsP1 = 13200 k³ log q · rsCSk · lcF · 2700000 · 600 ≤ 2¹⁷³ k⁷ ℓ⁴`, so
  `⌈log₂ rsP1⌉ ≤ 174 + 14 λ + 8 ℓ ≤ 400 ℓ λ`, because `log₂ x ≤ 2 log x` for `x ≥ 1`, `log k ≤ λ` and `log ℓ ≤ ℓ`.
  So `rsM ≤ 400 ℓ λ` and `b = 9 rsM + 1 ≤ 4000 ℓ λ`.
* `locC ≤ 1600 (7/10 + 2 log q) + 8 = 1128 + 3200 log q ≤ 3200 ℓ`.
* `pkA = 3 locC k b ≤ 3 · 3200 · 4000 ℓ² k λ ≤ 4·10⁷ ℓ² k λ`.
* `rsC7k = 6 k² (10 + (104/5) k b log q) ≤ 504000 ℓ² λ k³`: the second term gives `6 · 20.8 · 4000 = 499200`, the first
  `60 k² ≤ 4800 ℓ² λ k³`.
* `rsBk = (6 k + 6 + 2 (2⁹⁷ − 1) k) log q + 2 + 296 · 128 k log q ≤ 2⁹⁹ k ℓ`.

## Main results

* `pk_rsM_le`, `pk_block_le`, `pk_locC_le`, `pkA_le`, `pk_rsC7k_le`, `pk_rsBk_le`; `five_le_pkA`. Positivity
  of `rsC7k`, `rsBk` is in `Designs/Constants/PairDefect.lean`.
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

/-- `log₂ rsP1 ≤ 173 + 14 log (2k) + 8 (1 + log q)`. -/
theorem pk_logb_rsP1_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 1 / 5 ≤ Δ) :
    Real.logb 2 (rsP1 q k Δ) ≤ 173 + 14 * Real.log (2 * k) + 8 * (1 + Real.log q) := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by norm_num) hΔ
  have hK0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hx := rs_log_q_nonneg hq
  have hl0 : 0 < 1 + Real.log q := by linarith only [hx]
  have hL : 0 ≤ Real.log (2 * k) := zero_le_one.trans (one_le_log_two_mul hk)
  have h2 : 1 / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hKL : Real.log k ≤ Real.log (2 * k) := Real.log_le_log hK0 (by linarith only [hK0])
  have hll := Real.log_le_sub_one_of_pos hl0
  have h := Real.log_le_log (rsP1_pos hq hk hΔ0) (pk_rsP1_le hq hk hΔ)
  rw [Real.log_mul (by positivity : (2 : ℝ) ^ 173 ≠ 0) (by positivity : (k : ℝ) ^ 7 * (1 + Real.log q) ^ 4 ≠ 0),
    Real.log_mul (by positivity : (k : ℝ) ^ 7 ≠ 0) (by positivity : (1 + Real.log q) ^ 4 ≠ 0), Real.log_pow,
    Real.log_pow, Real.log_pow] at h
  push_cast at h
  have ha := mul_le_mul_of_nonneg_left h2 hL
  have hb := mul_le_mul_of_nonneg_left h2 hl0.le
  unfold Real.logb
  rw [div_le_iff₀ (by linarith only [h2])]
  nlinarith only [h, hKL, hll, ha, hb]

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
  · refine (ma_ceil_le (pk_logb_rsP1_le hq hk hΔ) (by linarith only [hx, hL])).trans ?_
    nlinarith only [hx, hL, hxL]

/-- The number of sites of a block: `9 rsM + 1 ≤ 4000 (1 + log q) log (2k)`. -/
theorem pk_block_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 1 / 5 ≤ Δ) :
    ((9 * rsM q k Δ + 1 : ℕ) : ℝ) ≤ 4000 * ((1 + Real.log q) * Real.log (2 * k)) := by
  have h := pk_rsM_le hq hk hΔ
  have h1 : 1 ≤ (1 + Real.log q) * Real.log (2 * k) :=
    one_le_mul_of_one_le_of_one_le (by linarith only [rs_log_q_nonneg hq]) (one_le_log_two_mul hk)
  push_cast
  nlinarith only [h, h1]

/-- The cost per site of a connected block: `locC ≤ 3200 (1 + log q)`. -/
theorem pk_locC_le (hq : 2 ≤ q) (hΔ : 1 / 5 ≤ Δ) : locC q Δ ≤ 3200 * (1 + Real.log q) := by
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

/-- The static coefficient: `a ≤ 4·10⁷ (1 + log q)² k log (2k)`. -/
theorem pkA_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 1 / 5 ≤ Δ) :
    pkA q k Δ ≤ 4 * 10 ^ 7 * (1 + Real.log q) ^ 2 * (k * Real.log (2 * k)) := by
  have hK0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hx := rs_log_q_nonneg hq
  have hL : 0 ≤ Real.log (2 * k) := zero_le_one.trans (one_le_log_two_mul hk)
  unfold pkA
  calc 3 * locC q Δ * k * ((9 * rsM q k Δ + 1 : ℕ) : ℝ)
      ≤ 3 * (3200 * (1 + Real.log q)) * k * (4000 * ((1 + Real.log q) * Real.log (2 * k))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pk_locC_le hq hΔ) (by norm_num)) hK0)
          (pk_block_le hq hk hΔ) (Nat.cast_nonneg _) (by positivity)
    _ = 38400000 * ((1 + Real.log q) ^ 2 * (k * Real.log (2 * k))) := by ring
    _ ≤ 4 * 10 ^ 7 * ((1 + Real.log q) ^ 2 * (k * Real.log (2 * k))) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 4 * 10 ^ 7 * (1 + Real.log q) ^ 2 * (k * Real.log (2 * k)) := by ring

/-- `a ≥ 5`; no condition on `Δ`, because `locC ≥ 8`. -/
theorem five_le_pkA (hq : 2 ≤ q) (hk : 2 ≤ k) (Δ : ℝ) : 5 ≤ pkA q k Δ := by
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hx := rs_log_q_nonneg hq
  have h8 : 8 ≤ locC q Δ := by
    have h : 0 ≤ 64 * (7 / 10 + 2 * Real.log q) / Δ ^ 2 := div_nonneg (by linarith only [hx]) (sq_nonneg Δ)
    unfold locC
    exact le_add_of_nonneg_left h
  have hb : (1 : ℝ) ≤ ((9 * rsM q k Δ + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ 9 * rsM q k Δ + 1)
  have h1 : 48 ≤ 3 * locC q Δ * k := by
    have h := mul_le_mul h8 hK (by norm_num) (by linarith only [h8])
    linarith only [h]
  have h2 := mul_le_mul h1 hb (by norm_num) (by linarith only [h1])
  unfold pkA
  exact le_trans (by norm_num) h2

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
