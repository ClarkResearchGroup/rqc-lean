import Designs.Constants.GapBounds
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.CountDefs

/-!
# Bounds of the constants by `q` and `k`

Bounds of the block scale `rsM`, of the static coefficient `pkA` and of the constants `rsC7k`, `rsBk` of the remainder
terms, for every path gap `Δ ≥ 1/5`. All these constants decrease in `Δ`, so `Δ = 1/5` is the worst case.

Notation of the comments: `x = log q`, `ℓ = 1 + x ≥ 1.69`, `r = √ℓ ≥ 1.3`, `λ = log (2k) ≥ log 4 ≥ 1.386`,
`M = rsM`, `b = 9 M + 1`.

## Derivation

* `pfW ≤ 12 λ` (`pfW_le_twelve_log`), so `32 pfW ≤ 384 λ`, and `32 pfW ≤ 768 k` because `λ ≤ 2 k`.
* `N/Δ ≤ 5 N`. Hence `arbK4 ≤ 18 + 80 k log q ≤ 80 k ℓ`, `lcC ≤ 18 + 15360 k² log q ≤ 15360 k² ℓ` on `32 pfW` sites, and
  `lcF = 2 pfGamma · 2 arbK4 · lcC ≤ 2²⁷ k³ ℓ²` with `pfGamma ≤ 3`.
* `rsCSk = 2⁹⁷ (3 + 8 k log q) + 128 k log q · 36 · 66 · 131/65 ≤ 2¹⁰¹ k ℓ`.
* `rsP1 = 13200 k³ log q · rsCSk · lcF · 2700000 · 600 ≤ 2¹⁷³ k⁷ ℓ⁴`. With `log k = λ − log 2` and
  `log ℓ = 2 log r ≤ 2 (r − 1)` this gives `⌈log₂ rsP1⌉ ≤ 155 + 10.5 λ + 12 r`.
* `M = max (32 pfW) ⌈log₂ rsP1⌉` with `32 pfW ≤ 384 λ`, so `M ≤ 400 ℓ λ` and `b ≤ 4000 ℓ λ`.
* `locC ≤ 1600 (7/10 + 2 x) + 8 = 1128 + 3200 x ≤ 3200 ℓ`, so `pkA = 3 locC k b ≤ 3 · 3200 · 4000 ℓ² k λ ≤ 4·10⁷ ℓ² k λ`.
* A sharper bound of `pkA` uses that `pfW` decreases in `q`. For `w = clog_q (896 k²)`, `q^(w−1) < 896 k² ≤ 2⁸ (2k)²`, so
  `w x ≤ x + 2 λ + 5.55`. If `M = 32 w`, then `x locC b ≤ (1128 + 3200 x) (288 (x + 2 λ + 5.55) + x)`. If `M = 160` or
  `M = ⌈log₂ rsP1⌉`, then `M ≤ 155 + 10.5 λ + 12 r`. In both cases `locC · b ≤ 4.15·10⁶ r³ λ`: after `x = r² − 1`,
  `r = 1.3 + s`, `λ = 1.386 + m` the difference of the two sides is a polynomial in `s, m ≥ 0` with positive
  coefficients. The worst case is `q = k = 2`. So `pkA ≤ 1.245·10⁷ r³ k λ`.
* `rsC7k = 6 k² (10 + (104/5) k b log q) ≤ 504000 ℓ² λ k³`: the second term gives `6 · 20.8 · 4000 = 499200`, the first
  `60 k² ≤ 4800 ℓ² λ k³`.
* `rsBk = (6 k + 6 + 2 (2⁹⁷ − 1) k) log q + 2 + 296 · 128 k log q ≤ 2⁹⁹ k ℓ`.

## Main results

* `pkA_le`, `five_le_pkA`; the bounds of the other constants are in `Designs/Constants/GapBounds.lean`;
* **`pkA_le_root`**: `pkA ≤ 1.245·10⁷ (1 + log q)^{3/2} k log (2k)`, the bound that sets `randomEdgePolyC`. Positivity
  of `rsC7k`, `rsBk` is in `Designs/Constants/PairDefect.lean`.
-/

noncomputable section

namespace StrongKDesign

variable {q k : ℕ} {Δ : ℝ}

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

/-! ## The sharper bound of the static coefficient -/

/-- `w log q ≤ log q + 2 log (2k) + 5.55` for `w = clog_q (896 k²)`, because `q^(w−1) < 896 k² ≤ 2⁸ (2k)²`. -/
theorem pk_clog_mul_log_le (hq : 2 ≤ q) (hk : 2 ≤ k) :
    (Nat.clog q (896 * k ^ 2) : ℝ) * Real.log q ≤ Real.log q + 2 * Real.log (2 * k) + 111 / 20 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h2k0 : (0 : ℝ) < 2 * k := mul_pos two_pos (by exact_mod_cast (by omega : 0 < k))
  set m := 896 * k ^ 2 with hm
  have hm1 : 1 < m := by
    have : 4 ≤ k ^ 2 := by nlinarith only [hk]
    omega
  set c := Nat.clog q m with hc
  have hc1 : 1 ≤ c := Nat.clog_pos (by omega) hm1
  have hpow : q ^ (c - 1) < m := by
    have := Nat.pow_pred_clog_lt_self (b := q) (by omega) hm1
    simpa [hc, Nat.pred_eq_sub_one] using this
  have hpowR : (q : ℝ) ^ (c - 1) ≤ 2 ^ 8 * (2 * (k : ℝ)) ^ 2 := by
    have h1 : (q : ℝ) ^ (c - 1) ≤ (m : ℝ) := by exact_mod_cast hpow.le
    refine h1.trans ?_
    rw [hm]
    push_cast
    nlinarith only [sq_nonneg (k : ℝ)]
  have hlog := Real.log_le_log (pow_pos hq0 _) hpowR
  rw [Real.log_mul (by norm_num : (2 : ℝ) ^ 8 ≠ 0) (pow_pos h2k0 2).ne', Real.log_pow, Real.log_pow, Real.log_pow,
    Nat.cast_sub hc1] at hlog
  push_cast at hlog
  linarith only [hlog, Real.log_two_lt_d9]

/-- The two bounds of the block scale: `M log q ≤ 32 (log q + 2 log (2k) + 5.55)` if `M = 32 clog_q (896 k²)`, and
`M ≤ 155 + (21/2) log (2k) + 12 √(1 + log q)` otherwise. -/
theorem pk_rsM_cases (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 1 / 5 ≤ Δ) :
    (rsM q k Δ : ℝ) * Real.log q ≤ 32 * (Real.log q + 2 * Real.log (2 * k) + 111 / 20) ∨
      (rsM q k Δ : ℝ) ≤ 155 + 21 / 2 * Real.log (2 * k) + 12 * √(1 + Real.log q) := by
  have hL := one_le_log_two_mul hk
  obtain ⟨hr, -⟩ := pk_root_facts hq
  unfold rsM
  rcases max_choice (32 * pfW q k) ⌈Real.logb 2 (rsP1 q k Δ)⌉₊ with h | h
  · rw [h]
    unfold pfW
    rcases max_choice 5 (Nat.clog q (896 * k ^ 2)) with h' | h'
    · right
      rw [h']
      push_cast
      linarith only [hL, hr]
    · left
      rw [h', Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
      exact mul_le_mul_of_nonneg_left (pk_clog_mul_log_le hq hk) (by norm_num)
  · right
    rw [h]
    have h1 := ma_ceil_le (pk_logb_rsP1_le hq hk hΔ) (by linarith only [hL, hr])
    linarith only [h1]

/-- The arithmetic of `pk_static_real` for the first bound of `pk_rsM_cases`, with `x = r² − 1`. -/
theorem pk_static_arith_left {r L : ℝ} (hr : 13 / 10 ≤ r) (hL : 693 / 500 ≤ L) :
    (1128 + 3200 * (r ^ 2 - 1)) * (288 * (r ^ 2 - 1 + 2 * L + 111 / 20) + (r ^ 2 - 1)) ≤
      (r ^ 2 - 1) * (4150000 * (r ^ 3 * L)) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = 13 / 10 + s := ⟨r - 13 / 10, by ring⟩
  obtain ⟨m, rfl⟩ : ∃ m, L = 693 / 500 + m := ⟨L - 693 / 500, by ring⟩
  have hs : 0 ≤ s := by linarith only [hr]
  have hm : 0 ≤ m := by linarith only [hL]
  rw [← sub_nonneg]
  have e : ((13 / 10 + s) ^ 2 - 1) * (4150000 * ((13 / 10 + s) ^ 3 * (693 / 500 + m))) -
      (1128 + 3200 * ((13 / 10 + s) ^ 2 - 1)) *
        (288 * ((13 / 10 + s) ^ 2 - 1 + 2 * (693 / 500 + m) + 111 / 20) + ((13 / 10 + s) ^ 2 - 1)) =
      4150000 * (s ^ 5 * m) + 5751900 * s ^ 5 + 26975000 * (s ^ 4 * m) + 36462550 * s ^ 4 +
        65985000 * (s ^ 3 * m) + 86646250 * s ^ 3 + 73147300 * (s ^ 2 * m) + 442067069 / 5 * s ^ 2 +
        33431255 * (s * m) + 2887126983 / 100 * s + 8739147 / 2 * m + 58734711 / 1000 := by ring
  rw [e]
  positivity

/-- The arithmetic of `pk_static_real` for the second bound of `pk_rsM_cases`, with `x = r² − 1`. -/
theorem pk_static_arith_right {r L : ℝ} (hr : 13 / 10 ≤ r) (hL : 693 / 500 ≤ L) :
    (1128 + 3200 * (r ^ 2 - 1)) * (9 * (155 + 21 / 2 * L + 12 * r) + 1) ≤ 4150000 * (r ^ 3 * L) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = 13 / 10 + s := ⟨r - 13 / 10, by ring⟩
  obtain ⟨m, rfl⟩ : ∃ m, L = 693 / 500 + m := ⟨L - 693 / 500, by ring⟩
  have hs : 0 ≤ s := by linarith only [hr]
  have hm : 0 ≤ m := by linarith only [hL]
  rw [← sub_nonneg]
  have e : 4150000 * ((13 / 10 + s) ^ 3 * (693 / 500 + m)) -
      (1128 + 3200 * ((13 / 10 + s) ^ 2 - 1)) *
        (9 * (155 + 21 / 2 * (693 / 500 + m) + 12 * (13 / 10 + s)) + 1) =
      4150000 * (s ^ 3 * m) + 5406300 * s ^ 3 + 15882600 * (s ^ 2 * m) + 80991218 / 5 * s ^ 2 +
        20254260 * (s * m) + 373231709 / 25 * s + 8802298 * m + 1768638657 / 250 := by ring
  rw [e]
  positivity

/-- The cost of a block, as an inequality between real numbers: `C`, `M`, `x`, `L` stand for `locC`, `rsM`, `log q`,
`log (2k)`. -/
theorem pk_static_real {C M x r L : ℝ} (hr : 13 / 10 ≤ r) (hx : r ^ 2 = 1 + x) (hL : 693 / 500 ≤ L) (hM : 0 ≤ M)
    (hC : C ≤ 1128 + 3200 * x)
    (h : M * x ≤ 32 * (x + 2 * L + 111 / 20) ∨ M ≤ 155 + 21 / 2 * L + 12 * r) :
    C * (9 * M + 1) ≤ 4150000 * (r ^ 3 * L) := by
  have hr2 : (13 / 10 : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hr 2
  have hx0 : 0 < x := by linarith only [hr2, hx]
  have ex : x = r ^ 2 - 1 := by linarith only [hx]
  have hc0 : 0 ≤ 1128 + 3200 * x := by linarith only [hx0]
  have h1 : C * (9 * M + 1) ≤ (1128 + 3200 * x) * (9 * M + 1) :=
    mul_le_mul_of_nonneg_right hC (by linarith only [hM])
  refine h1.trans ?_
  rcases h with h | h
  · have h2 : x * (9 * M + 1) ≤ 288 * (x + 2 * L + 111 / 20) + x := by linarith only [h]
    refine le_of_mul_le_mul_left ?_ hx0
    calc x * ((1128 + 3200 * x) * (9 * M + 1)) = (1128 + 3200 * x) * (x * (9 * M + 1)) := by ring
      _ ≤ (1128 + 3200 * x) * (288 * (x + 2 * L + 111 / 20) + x) := mul_le_mul_of_nonneg_left h2 hc0
      _ ≤ x * (4150000 * (r ^ 3 * L)) := by
          rw [ex]
          exact pk_static_arith_left hr hL
  · have h2 : 9 * M + 1 ≤ 9 * (155 + 21 / 2 * L + 12 * r) + 1 := by linarith only [h]
    refine (mul_le_mul_of_nonneg_left h2 hc0).trans ?_
    rw [ex]
    exact pk_static_arith_right hr hL

/-- **The static coefficient**: `a ≤ 12450000 (1 + log q)^{3/2} k log (2k)`. -/
theorem pkA_le_root (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 1 / 5 ≤ Δ) :
    pkA q k Δ ≤ 12450000 * (√(1 + Real.log q) ^ 3 * (k * Real.log (2 * k))) := by
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) ≤ 3 * k := by linarith only [hK]
  obtain ⟨hr, hr2⟩ := pk_root_facts hq
  have hL : 693 / 500 ≤ Real.log (2 * k) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by linarith only [hK] : (4 : ℝ) ≤ 2 * k)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat] at h
    linarith only [h, Real.log_two_gt_d9]
  have h := pk_static_real hr hr2 hL (Nat.cast_nonneg (rsM q k Δ)) (pk_locC_le_add hq hΔ) (pk_rsM_cases hq hk hΔ)
  have hb : ((9 * rsM q k Δ + 1 : ℕ) : ℝ) = 9 * (rsM q k Δ : ℝ) + 1 := by norm_num
  unfold pkA
  rw [hb]
  calc 3 * locC q Δ * k * (9 * (rsM q k Δ : ℝ) + 1) = 3 * k * (locC q Δ * (9 * (rsM q k Δ : ℝ) + 1)) := by ring
    _ ≤ 3 * k * (4150000 * (√(1 + Real.log q) ^ 3 * Real.log (2 * k))) := mul_le_mul_of_nonneg_left h hK0
    _ = 12450000 * (√(1 + Real.log q) ^ 3 * (k * Real.log (2 * k))) := by ring

/-! ## The other constants -/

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

end StrongKDesign

end
