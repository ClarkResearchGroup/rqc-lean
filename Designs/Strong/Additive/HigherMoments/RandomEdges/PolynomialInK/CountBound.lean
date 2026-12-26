import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.ConstantBounds
import Results.Constants
import Results.Strong.Additive.HigherMoments.RandomEdges.AnyGraph

/-!
# The gate count in closed form

Twice the number `pkCount` of gates after the seed is at most `6·10⁹ (1 + log q)² (E/c) k log(2k) log(2nk/θ)` when the
parallel error to reach is `β = θ²/(2 (4k + 2)²)`, the accuracy of one half of the circuit in the cascade lift.

## Derivation

Notation: `ℓ = 1 + log q`, `r = √ℓ ≥ 1.3`, `λ = log (2k) ≥ 1`, `P = 2nk/θ ≥ 32`, `X = log P ≥ 3`, `β` the parallel error
to reach, `t = β²/16`, `W = E/c ≥ 1`, `E/rcSigma c ≤ 2 W`, `C₀ = randomEdgePolyC q = 6·10⁹ ℓ²`. The constants `M`, `a`,
`C₇`, `B` are bounded in `ConstantBounds.lean`.

The cutoff `L`, up to a factor that does not matter:

* `4 k + 2 ≤ 5 k` and `k/θ ≤ P/4`, so `1/β ≤ 50 k²/θ² ≤ P³`; `k/β² ≤ P⁷`; `D₀ = max 4 (64 k²/β²) ≤ P⁹`.
* `a ≤ 2²⁶ ℓ² P²`, `C₇ ≤ 2¹⁹ ℓ² P⁴`, `B ≤ 2⁹⁹ ℓ P`, and `32 ≤ P` absorbs numerical factors:
  `Y = 20480 a C₇ B n⁴/β² ≤ 2¹⁶⁰ ℓ⁵ P¹⁷ ≤ ℓ⁵ P⁴⁹`, so `log Y ≤ 51 ℓ X`.
* `L = 2 max ⌈log Y/log q⌉ (5000 (5 M + 1)) ≤ 2.002·10⁷ ℓ λ + 204 ℓ X`, from `1/log q ≤ 2` and `M ≤ 400 ℓ λ`.

Large systems, `L ≤ n`. The entropy decay gives the leading term:

* `M ≥ 32 pfW ≥ 160`, so `n ≥ L ≥ 8.01·10⁶`. As `θ ≤ 1/4`, `P ≥ 8 n k`, and `X ≥ log k + 17.8`.
* `n²/β ≤ 50 n² k²/θ² = 12.5 P²`. With `λ ≤ k`, `a ≤ 4·10⁷ ℓ² k λ`, `C₇ ≤ 504000 ℓ² λ k³`, `B ≤ 2⁹⁹ ℓ k`,
  `2 Z/t = 128 (n²/β)² (2 a k log q + 14 C₇ B) ≤ 2¹³⁷ ℓ³ k⁵ P⁴`.
* So `log (2 Z/t) ≤ 137 log 2 + 6 (r − 1) + 5 log k + 4 X ≤ 7.3 r X`, by `X ≥ log k + 17.8` and `r ≥ 1.3`.
* decay: `16 a (2 W) log (2 Z/t) ≤ 16 · 1.245·10⁷ r³ k λ · 2 W · 7.3 r X ≤ 2.91·10⁹ ℓ² k λ W X`.
* growth: `(25 k/9) (2 W) (log D₀ + 2 L log q) ≤ 2.3·10⁸ ℓ² k λ W + 2400 ℓ² k W X`, and `X ≥ 17` makes this at most
  `1.4·10⁷ ℓ² k λ W X`.
* contraction: `(4/Δ²) W log (k/β²) ≤ 700 W X`.
* The three sums rounded up, times two: at most `5.85·10⁹ ℓ² W k λ X ≤ C₀ W k λ X`.

Small systems, `n < L`: `mlSmallC ≤ 400 k ℓ` and `n + log (1/β) ≤ 2.002·10⁷ ℓ λ + 204 ℓ X + 3 X`. Twice the product with
`W` is at most `5.4·10⁹ ℓ² k λ W X`, by `X ≥ 3`.

Matched form: with `x = log (1/θ) ≥ log 4`, the seed is repeated `R = maReps θ (θ⁴/(160000 k⁶))` times. As
`log 160000 ≤ 18 log 2 = 9 log 4` and `12 ≤ 9 log 4`, `R ≤ 1 + (2 log 160000 + 12 log k + 8 x)/x ≤ 27 + 9 log k`, so
`2 R ≤ 54 + 18 log k ≤ C₀ k λ²`. In `C₀ W k λ (λ + log n + x)` the lower bound `W x ≤ 24 T₂` gives
`C₀ W k λ x ≤ 24 C₀ k λ² T₂`, and `λ + log n ≤ 2 λ log n` because `λ ≥ 1` and `log n ≥ 1` for `n ≥ 3`. The total is at
most `25 C₀ k λ² (T₂ + W log n)`.

## Main results

* **`two_mul_pkCount_le`**: the count after the seed, for two halves;
* `seed_accuracy_le`: `θ⁴/(160000 k⁶) ≤ β²/(64 k²)`;
* `two_mul_maReps_le`, **`matched_count_le`**: the count when the seed consists of repetitions of a 2-design.
-/

noncomputable section

namespace StrongKDesign

variable {n q k : ℕ} {Δ θ : ℝ}

/-! ## Powers and logarithms -/

/-- The logarithm of a number that is at most `l^i P^j` is at most `i l + j log P`. -/
theorem cntb_log_le {x l P : ℝ} {i j : ℕ} (hx : 0 < x) (hl : 1 ≤ l) (hP : 0 < P) (h : x ≤ l ^ i * P ^ j) :
    Real.log x ≤ i * l + j * Real.log P := by
  have hl0 : 0 < l := by linarith
  have h1 := Real.log_le_log hx h
  rw [Real.log_mul (pow_pos hl0 i).ne' (pow_pos hP j).ne', Real.log_pow, Real.log_pow] at h1
  have h2 : Real.log l ≤ l := by linarith [Real.log_le_sub_one_of_pos hl0]
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) i)
  linarith

/-- The logarithm of a number that is at most `P^j` is at most `j log P`. -/
theorem cntb_log_le_pow {x P : ℝ} {j : ℕ} (hx : 0 < x) (h : x ≤ P ^ j) : Real.log x ≤ j * Real.log P := by
  have h1 := Real.log_le_log hx h
  rwa [Real.log_pow] at h1

/-- `log P ≥ 3` for `P ≥ 32`. -/
theorem cntb_three_le_log {P : ℝ} (hP : 32 ≤ P) : 3 ≤ Real.log P := by
  have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 32) hP
  rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow] at h1
  push_cast at h1
  have h2 := Real.log_two_gt_d9
  linarith

/-- `P = 2nk/θ` is at least `32`, `2 k`, `n` and `8 n k`. -/
theorem cntb_base_le (hk : 2 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) :
    (32 : ℝ) ≤ 2 * n * k / θ ∧ 2 * (k : ℝ) ≤ 2 * n * k / θ ∧ (n : ℝ) ≤ 2 * n * k / θ ∧
      8 * ((n : ℝ) * k) ≤ 2 * n * k / θ := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have h1 : (2 : ℝ) * k ≤ n * k := mul_le_mul_of_nonneg_right hn2 hk0
  have h2 : (n : ℝ) * 2 ≤ n * k := mul_le_mul_of_nonneg_left hk2 hn0
  have h3 : (k : ℝ) * θ ≤ k * (1 / 4) := mul_le_mul_of_nonneg_left hθ4 hk0
  have h4 : (n : ℝ) * θ ≤ n * (1 / 4) := mul_le_mul_of_nonneg_left hθ4 hn0
  have h5 : (n : ℝ) * k * θ ≤ n * k * (1 / 4) := mul_le_mul_of_nonneg_left hθ4 (mul_nonneg hn0 hk0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hθ]
    linarith
  · rw [le_div_iff₀ hθ]
    linarith
  · rw [le_div_iff₀ hθ]
    linarith
  · rw [le_div_iff₀ hθ]
    linarith

/-- `n²/β ≤ (25/2) (2nk/θ)²` for the accuracy `β = θ²/(2 (4k + 2)²)`. -/
theorem cntb_sq_mul_inv_beta_le (hk : 2 ≤ k) (n : ℕ) (θ : ℝ) :
    (n : ℝ) ^ 2 * (1 / (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2))) ≤ 25 / 2 * (2 * n * k / θ) ^ 2 := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h5 : (4 * (k : ℝ) + 2) ^ 2 ≤ (5 * (k : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  calc (n : ℝ) ^ 2 * (1 / (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2))) =
        2 * (n : ℝ) ^ 2 * (4 * (k : ℝ) + 2) ^ 2 / θ ^ 2 := by
        rw [one_div_div]
        ring
    _ ≤ 2 * (n : ℝ) ^ 2 * (5 * (k : ℝ)) ^ 2 / θ ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (by positivity)) (sq_nonneg θ)
    _ = 25 / 2 * (2 * n * k / θ) ^ 2 := by ring

/-- The inverse of the accuracy `β = θ²/(2 (4k + 2)²)` is at most `(2nk/θ)³`. -/
theorem cntb_inv_beta_le (hk : 2 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) :
    1 / (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)) ≤ (2 * n * k / θ) ^ 3 := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have hP := (cntb_base_le hk hn hθ hθ4).1
  have h1 : (2 : ℝ) * k ≤ n * k := mul_le_mul_of_nonneg_right hn2 hk0
  have hu : 4 * (k : ℝ) / θ ≤ 2 * n * k / θ := div_le_div_of_nonneg_right (by linarith) hθ.le
  have hu0 : 0 ≤ 4 * (k : ℝ) / θ := div_nonneg (by linarith) hθ.le
  have h5 : (4 * (k : ℝ) + 2) ^ 2 ≤ (5 * (k : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hsq := pow_le_pow_left₀ hu0 hu 2
  set P : ℝ := 2 * n * k / θ
  have hP2 : 0 ≤ P ^ 2 := sq_nonneg P
  have hP3 : 4 * P ^ 2 ≤ P * P ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hP2
  calc 1 / (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)) = 2 * (4 * (k : ℝ) + 2) ^ 2 / θ ^ 2 := by
        rw [one_div_div]
    _ ≤ 2 * (5 * (k : ℝ)) ^ 2 / θ ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (by norm_num)) (sq_nonneg θ)
    _ = 50 / 16 * (4 * (k : ℝ) / θ) ^ 2 := by ring
    _ ≤ 50 / 16 * P ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ ≤ P * P ^ 2 := by linarith
    _ = P ^ 3 := by ring

/-! ## The constants by powers of `P` -/

/-- `a ≤ 2²⁶ ℓ² P²`. -/
theorem cntb_A_pow {a l K m P : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m) (hKP : K ≤ P) (hmP : m ≤ P)
    (ha : a ≤ 4 * 10 ^ 7 * l ^ 2 * (K * m)) : a ≤ 2 ^ 26 * l ^ 2 * P ^ 2 := by
  have hP0 : 0 ≤ P := hK.trans hKP
  have h1 : K * m ≤ P * P := mul_le_mul hKP hmP hm hP0
  have h2 : 4 * 10 ^ 7 * l ^ 2 ≤ 2 ^ 26 * l ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg l)
  calc a ≤ 4 * 10 ^ 7 * l ^ 2 * (K * m) := ha
    _ ≤ 2 ^ 26 * l ^ 2 * (P * P) := mul_le_mul h2 h1 (mul_nonneg hK hm) (by positivity)
    _ = 2 ^ 26 * l ^ 2 * P ^ 2 := by ring

/-- `C₇ ≤ 2¹⁹ ℓ² P⁴`. -/
theorem cntb_C_pow {C l K m P : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m) (hKP : K ≤ P) (hmP : m ≤ P)
    (hC : C ≤ 504000 * l ^ 2 * m * K ^ 3) : C ≤ 2 ^ 19 * l ^ 2 * P ^ 4 := by
  have hP0 : 0 ≤ P := hK.trans hKP
  have h1 : K ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ hK hKP 3
  have h2 : 504000 * l ^ 2 ≤ 2 ^ 19 * l ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg l)
  have h3 : 504000 * l ^ 2 * m ≤ 2 ^ 19 * l ^ 2 * P := mul_le_mul h2 hmP hm (by positivity)
  calc C ≤ 504000 * l ^ 2 * m * K ^ 3 := hC
    _ ≤ 2 ^ 19 * l ^ 2 * P * P ^ 3 := mul_le_mul h3 h1 (pow_nonneg hK 3) (by positivity)
    _ = 2 ^ 19 * l ^ 2 * P ^ 4 := by ring

/-- `2 Z/t ≤ 2¹³⁷ ℓ³ k⁵ P⁴` for `Z = 4 n⁴ (2 a k log q + 14 C₇ B)`, `t = β²/16` and `n²/β ≤ (25/2) P²`; `K`, `m`, `g` stand
for `k`, `log (2k)`, `log q`. -/
theorem cntb_Zt_le {a C B N K g l m P β : ℝ} (ha0 : 0 ≤ a) (hC0 : 0 ≤ C) (hB0 : 0 ≤ B) (hK : 1 ≤ K) (hl : 1 ≤ l)
    (hg0 : 0 ≤ g) (hgl : g ≤ l) (hmK : m ≤ K) (ha : a ≤ 4 * 10 ^ 7 * l ^ 2 * (K * m))
    (hC : C ≤ 504000 * l ^ 2 * m * K ^ 3) (hB : B ≤ 2 ^ 99 * l * K) (hβ : 0 < β)
    (hN : N ^ 2 * (1 / β) ≤ 25 / 2 * P ^ 2) :
    2 * (4 * N ^ 4 * (2 * a * K * g + 14 * C * B)) / (β ^ 2 / 16) ≤ 2 ^ 137 * (l ^ 3 * K ^ 5 * P ^ 4) := by
  have hK0 : 0 ≤ K := by linarith
  have hl0 : 0 ≤ l := by linarith
  have ha' : a ≤ 4 * 10 ^ 7 * l ^ 2 * (K * K) :=
    ha.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmK hK0) (by positivity))
  have hC' : C ≤ 504000 * l ^ 2 * K * K ^ 3 :=
    hC.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmK (by positivity)) (pow_nonneg hK0 3))
  have h1 : 2 * a * K * g ≤ 8 * 10 ^ 7 * (l ^ 3 * K ^ 5) := by
    calc 2 * a * K * g ≤ 2 * (4 * 10 ^ 7 * l ^ 2 * (K * K)) * K * l :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha' (by norm_num)) hK0) hgl hg0
            (by positivity)
      _ = 8 * 10 ^ 7 * (l ^ 3 * K ^ 3) := by ring
      _ ≤ 8 * 10 ^ 7 * (l ^ 3 * K ^ 5) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (by norm_num)) (pow_nonneg hl0 3)) (by norm_num)
  have h2 : 14 * C * B ≤ 7056000 * 2 ^ 99 * (l ^ 3 * K ^ 5) := by
    calc 14 * C * B ≤ 14 * (504000 * l ^ 2 * K * K ^ 3) * (2 ^ 99 * l * K) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hC' (by norm_num)) hB hB0 (by positivity)
      _ = 7056000 * 2 ^ 99 * (l ^ 3 * K ^ 5) := by ring
  have h3 : (8 * 10 ^ 7 + 7056000 * 2 ^ 99) * (l ^ 3 * K ^ 5) ≤ 2 ^ 122 * (l ^ 3 * K ^ 5) :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h4 : 2 * a * K * g + 14 * C * B ≤ 2 ^ 122 * (l ^ 3 * K ^ 5) := by
    refine (add_le_add h1 h2).trans (le_trans (le_of_eq ?_) h3)
    ring
  have hS0 : 0 ≤ 2 * a * K * g + 14 * C * B := by positivity
  have hNP : (N ^ 2 * (1 / β)) ^ 2 ≤ (25 / 2 * P ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hN 2
  calc 2 * (4 * N ^ 4 * (2 * a * K * g + 14 * C * B)) / (β ^ 2 / 16) =
        128 * (N ^ 2 * (1 / β)) ^ 2 * (2 * a * K * g + 14 * C * B) := by
        rw [div_div_eq_mul_div]
        ring
    _ ≤ 128 * (25 / 2 * P ^ 2) ^ 2 * (2 ^ 122 * (l ^ 3 * K ^ 5)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hNP (by norm_num)) h4 hS0 (by positivity)
    _ = 20000 * 2 ^ 122 * (l ^ 3 * K ^ 5 * P ^ 4) := by ring
    _ ≤ 2 ^ 137 * (l ^ 3 * K ^ 5 * P ^ 4) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- `1280 a C₇ B n⁴/t ≤ ℓ⁵ P⁴⁹` for `t = β²/16` and `1/β ≤ P³`. -/
theorem cntb_Y_pow {a C B N l P β : ℝ} (hC0 : 0 ≤ C) (hB0 : 0 ≤ B) (hN0 : 0 ≤ N) (hl : 1 ≤ l)
    (hP : 32 ≤ P) (hβ : 0 < β) (hb : 1 / β ≤ P ^ 3) (ha : a ≤ 2 ^ 26 * l ^ 2 * P ^ 2)
    (hC : C ≤ 2 ^ 19 * l ^ 2 * P ^ 4) (hB : B ≤ 2 ^ 99 * l * P) (hN : N ≤ P) :
    1280 * a * C * B * N ^ 4 / (β ^ 2 / 16) ≤ l ^ 5 * P ^ 49 := by
  have hP0 : 0 < P := by linarith
  have hl0 : 0 < l := by linarith
  have hb0 : 0 ≤ 1 / β := by positivity
  have h32 : (32 : ℝ) ^ 32 ≤ P ^ 32 := pow_le_pow_left₀ (by norm_num) hP 32
  have hb2 : (1 / β) ^ 2 ≤ (P ^ 3) ^ 2 := pow_le_pow_left₀ hb0 hb 2
  have hN4 : N ^ 4 ≤ P ^ 4 := pow_le_pow_left₀ hN0 hN 4
  have h1 : 20480 * a ≤ 20480 * (2 ^ 26 * l ^ 2 * P ^ 2) := mul_le_mul_of_nonneg_left ha (by norm_num)
  have h2 : 20480 * a * C ≤ 20480 * (2 ^ 26 * l ^ 2 * P ^ 2) * (2 ^ 19 * l ^ 2 * P ^ 4) :=
    mul_le_mul h1 hC hC0 (by positivity)
  have h3 : 20480 * a * C * B ≤
      20480 * (2 ^ 26 * l ^ 2 * P ^ 2) * (2 ^ 19 * l ^ 2 * P ^ 4) * (2 ^ 99 * l * P) :=
    mul_le_mul h2 hB hB0 (by positivity)
  have h4 : 20480 * a * C * B * N ^ 4 ≤
      20480 * (2 ^ 26 * l ^ 2 * P ^ 2) * (2 ^ 19 * l ^ 2 * P ^ 4) * (2 ^ 99 * l * P) * P ^ 4 :=
    mul_le_mul h3 hN4 (pow_nonneg hN0 4) (by positivity)
  have h5 : (20480 * 2 ^ 144 : ℝ) ≤ 32 ^ 32 := by norm_num
  calc 1280 * a * C * B * N ^ 4 / (β ^ 2 / 16) = 20480 * a * C * B * N ^ 4 * (1 / β) ^ 2 := by
        rw [div_div_eq_mul_div]
        ring
    _ ≤ 20480 * (2 ^ 26 * l ^ 2 * P ^ 2) * (2 ^ 19 * l ^ 2 * P ^ 4) * (2 ^ 99 * l * P) * P ^ 4 * (P ^ 3) ^ 2 :=
        mul_le_mul h4 hb2 (sq_nonneg _) (by positivity)
    _ = 20480 * 2 ^ 144 * (l ^ 5 * P ^ 17) := by ring
    _ ≤ P ^ 32 * (l ^ 5 * P ^ 17) := mul_le_mul_of_nonneg_right (h5.trans h32) (by positivity)
    _ = l ^ 5 * P ^ 49 := by ring

/-- The bounds of `a`, `C₇` and `B` by powers of `P`, for `P ≥ 2 k`. -/
theorem cntb_consts_pow (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 1 / 5 ≤ Δ) {P : ℝ} (h2k : 2 * (k : ℝ) ≤ P) :
    pkA q k Δ ≤ 2 ^ 26 * (1 + Real.log q) ^ 2 * P ^ 2 ∧
      rsC7k q k (rsM q k Δ) ≤ 2 ^ 19 * (1 + Real.log q) ^ 2 * P ^ 4 ∧
      rsBk q k ≤ 2 ^ 99 * (1 + Real.log q) * P := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have hkP : (k : ℝ) ≤ P := by linarith
  have hg := rs_log_q_nonneg hq
  have hm : 0 ≤ Real.log (2 * k) := zero_le_one.trans (one_le_log_two_mul hk)
  have hmP : Real.log (2 * k) ≤ P := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * k by linarith)
    linarith
  exact ⟨cntb_A_pow hk0 hm hkP hmP (pkA_le hq hk hΔ), cntb_C_pow hk0 hm hkP hmP (pk_rsC7k_le hq hk hΔ),
    (pk_rsBk_le hq hk).trans (mul_le_mul_of_nonneg_left hkP (mul_nonneg (by norm_num) (by linarith)))⟩

/-! ## The logarithms in the counts -/

/-- `log P ≥ log k + 17.8` if `L ≤ n` and `P ≥ 8 n k`, because `L ≥ 10⁴ (5 · 160 + 1)`. -/
theorem cntb_log_ge_of_pkL_le (hk : 2 ≤ k) {t P : ℝ} (hL : pkL n q k Δ t ≤ n) (h8 : 8 * ((n : ℝ) * k) ≤ P) :
    Real.log k + 89 / 5 ≤ Real.log P := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hn : 8010000 ≤ n := by
    have h1 := rsM_ge q k Δ
    have h2 : 5 ≤ pfW q k := by
      unfold pfW
      exact le_max_left _ _
    have h3 := le_max_right ⌈Real.logb q (pkY n q k Δ t)⌉₊ (5000 * (5 * rsM q k Δ + 1))
    unfold pkL at hL
    omega
  have hn' : (8010000 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : (64080000 : ℝ) * k ≤ P := by
    have h := mul_le_mul_of_nonneg_right hn' hk0.le
    linarith only [h, h8]
  have h5 := Real.log_le_log (mul_pos (by norm_num) hk0) h4
  rw [Real.log_mul (by norm_num) hk0.ne'] at h5
  have h6 : (89 : ℝ) / 5 ≤ Real.log 64080000 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 129) (by norm_num : (2 : ℝ) ^ 129 ≤ 64080000 ^ 5)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith only [h, Real.log_two_gt_d9]
  linarith only [h5, h6]

/-- `log (2 Z/t) ≤ 7.3 √(1 + log q) log P` if `log P ≥ log k + 17.8`. -/
theorem cntb_log_Z_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hΔ : 1 / 5 ≤ Δ) {P β : ℝ} (hP0 : 0 < P) (hβ : 0 < β)
    (hN : (n : ℝ) ^ 2 * (1 / β) ≤ 25 / 2 * P ^ 2) (hX : Real.log k + 89 / 5 ≤ Real.log P) :
    Real.log (2 * pkZ n q k Δ / (β ^ 2 / 16)) ≤ 73 / 10 * (√(1 + Real.log q) * Real.log P) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk0 : (0 : ℝ) < k := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hg := rs_log_q_nonneg hq
  have ha0 : 0 < pkA q k Δ := by linarith [five_le_pkA hq hk Δ]
  have hC0 := rsC7k_pos hq hk (rsM q k Δ)
  have hB0 := rsBk_pos hq k
  have hl : 1 ≤ 1 + Real.log q := by linarith
  have hl0 : 0 < 1 + Real.log q := by linarith
  have h2 := Real.log_two_lt_d9
  have hmK : Real.log (2 * k) ≤ k := by
    rw [Real.log_mul two_ne_zero hk0.ne']
    linarith only [h2, Real.log_le_sub_one_of_pos hk0]
  have hZ : 2 * pkZ n q k Δ / (β ^ 2 / 16) ≤ 2 ^ 137 * ((1 + Real.log q) ^ 3 * (k : ℝ) ^ 5 * P ^ 4) := by
    unfold pkZ
    exact cntb_Zt_le ha0.le hC0.le hB0.le hk1 hl hg (by linarith) hmK (pkA_le hq hk hΔ) (pk_rsC7k_le hq hk hΔ)
      (pk_rsBk_le hq hk) hβ hN
  have hZ0 : 0 < pkZ n q k Δ := by
    unfold pkZ
    positivity
  have h := Real.log_le_log (by positivity) hZ
  have hlk : 0 < (1 + Real.log q) ^ 3 * (k : ℝ) ^ 5 := mul_pos (pow_pos hl0 3) (pow_pos hk0 5)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ^ 137 ≠ 0) (mul_pos hlk (pow_pos hP0 4)).ne',
    Real.log_mul hlk.ne' (pow_pos hP0 4).ne', Real.log_mul (pow_pos hl0 3).ne' (pow_pos hk0 5).ne', Real.log_pow,
    Real.log_pow, Real.log_pow, Real.log_pow] at h
  push_cast at h
  have hr := (pk_root_facts hq).1
  have hll := pk_log_root_le hq
  have hlk0 := Real.log_nonneg hk1
  have hrX : 0 ≤ (√(1 + Real.log q) - 13 / 10) * (Real.log P - 89 / 5) :=
    mul_nonneg (by linarith only [hr]) (by linarith only [hX, hlk0])
  linarith only [h, h2, hr, hll, hlk0, hrX, hX]

/-- `log Y ≤ 51 (1 + log q) log P`. -/
theorem cntb_log_Y_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hΔ : 1 / 5 ≤ Δ) {P β : ℝ} (hP : 32 ≤ P)
    (h2k : 2 * (k : ℝ) ≤ P) (hnP : (n : ℝ) ≤ P) (hβ : 0 < β) (hb : 1 / β ≤ P ^ 3) :
    Real.log (pkY n q k Δ (β ^ 2 / 16)) ≤ 51 * ((1 + Real.log q) * Real.log P) := by
  obtain ⟨hA, hC, hB⟩ := cntb_consts_pow hq hk hΔ h2k
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hg := rs_log_q_nonneg hq
  have ha0 : 0 < pkA q k Δ := by linarith [five_le_pkA hq hk Δ]
  have hC0 := rsC7k_pos hq hk (rsM q k Δ)
  have hB0 := rsBk_pos hq k
  have hl : 1 ≤ 1 + Real.log q := by linarith
  have hY : pkY n q k Δ (β ^ 2 / 16) ≤ (1 + Real.log q) ^ 5 * P ^ 49 := by
    unfold pkY
    exact cntb_Y_pow hC0.le hB0.le hn0.le hl hP hβ hb hA hC hB hnP
  have hY0 : 0 < pkY n q k Δ (β ^ 2 / 16) := by
    unfold pkY
    positivity
  have h := cntb_log_le hY0 hl (by linarith) hY
  push_cast at h
  have hX := cntb_three_le_log hP
  have h1 := mul_le_mul_of_nonneg_left hX (show 0 ≤ 1 + Real.log q by linarith)
  have h2 : Real.log P ≤ (1 + Real.log q) * Real.log P := le_mul_of_one_le_left (by linarith) hl
  linarith only [h, h1, h2, hl]

/-- The cutoff: `L ≤ 20020000 (1 + log q) log (2k) + 204 (1 + log q) log P`. -/
theorem cntb_pkL_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hΔ : 1 / 5 ≤ Δ) {P β : ℝ} (hP : 32 ≤ P)
    (h2k : 2 * (k : ℝ) ≤ P) (hnP : (n : ℝ) ≤ P) (hβ : 0 < β) (hb : 1 / β ≤ P ^ 3) :
    (pkL n q k Δ (β ^ 2 / 16) : ℝ) ≤
      20020000 * ((1 + Real.log q) * Real.log (2 * k)) + 204 * ((1 + Real.log q) * Real.log P) := by
  have hg := rs_log_q_nonneg hq
  have hX := cntb_three_le_log hP
  have hu : 1 ≤ (1 + Real.log q) * Real.log P := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hv : 1 ≤ (1 + Real.log q) * Real.log (2 * k) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_log_two_mul hk)
  have hM : (rsM q k Δ : ℝ) ≤ 400 * ((1 + Real.log q) * Real.log (2 * k)) :=
    (pk_rsM_le hq hk hΔ).trans (le_of_eq (mul_assoc _ _ _))
  have hY := cntb_log_Y_le hq hk hn hΔ hP h2k hnP hβ hb
  set u : ℝ := (1 + Real.log q) * Real.log P
  set v : ℝ := (1 + Real.log q) * Real.log (2 * k)
  have hlogb : Real.logb q (pkY n q k Δ (β ^ 2 / 16)) ≤ 2 * (51 * u) := by
    unfold Real.logb
    exact (div_le_div_of_nonneg_right hY hg).trans (ma_div_log_q hq (by linarith))
  have hc := ma_ceil_le hlogb (by linarith)
  have hmax : (max ⌈Real.logb q (pkY n q k Δ (β ^ 2 / 16))⌉₊ (5000 * (5 * rsM q k Δ + 1)) : ℕ) ≤
      ⌈Real.logb q (pkY n q k Δ (β ^ 2 / 16))⌉₊ + 5000 * (5 * rsM q k Δ + 1) :=
    max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hmax' : ((max ⌈Real.logb q (pkY n q k Δ (β ^ 2 / 16))⌉₊ (5000 * (5 * rsM q k Δ + 1)) : ℕ) : ℝ) ≤
      (⌈Real.logb q (pkY n q k Δ (β ^ 2 / 16))⌉₊ : ℝ) + 5000 * (5 * rsM q k Δ + 1) := by exact_mod_cast hmax
  unfold pkL
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hmax', hc, hM, hv]

/-- `log D₀ ≤ 9 log P` for `D₀ = max 4 (β²/(64 k²))⁻¹`. -/
theorem cntb_log_D_le (hk : 2 ≤ k) {P β : ℝ} (hP : 32 ≤ P) (h2k : 2 * (k : ℝ) ≤ P) (hβ : 0 < β)
    (hb : 1 / β ≤ P ^ 3) : Real.log (max 4 (β ^ 2 / (64 * (k : ℝ) ^ 2))⁻¹) ≤ 9 * Real.log P := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hP0 : 0 < P := by linarith
  have hb0 : 0 ≤ 1 / β := by positivity
  have hb2 : (1 / β) ^ 2 ≤ (P ^ 3) ^ 2 := pow_le_pow_left₀ hb0 hb 2
  have hk2 : (2 * (k : ℝ)) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by linarith) h2k 2
  have h1 : (β ^ 2 / (64 * (k : ℝ) ^ 2))⁻¹ ≤ P ^ 9 := by
    calc (β ^ 2 / (64 * (k : ℝ) ^ 2))⁻¹ = 16 * (2 * (k : ℝ)) ^ 2 * (1 / β) ^ 2 := by
          rw [inv_div]
          ring
      _ ≤ 16 * P ^ 2 * (P ^ 3) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk2 (by norm_num)) hb2 (sq_nonneg _) (by positivity)
      _ = 16 * P ^ 8 := by ring
      _ ≤ P * P ^ 8 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = P ^ 9 := by ring
  have h2 : (4 : ℝ) ≤ P ^ 9 :=
    (by norm_num : (4 : ℝ) ≤ 32 ^ 9).trans (pow_le_pow_left₀ (by norm_num) hP 9)
  have h := cntb_log_le_pow (lt_max_of_lt_left (by norm_num)) (max_le h2 h1)
  simpa only [Nat.cast_ofNat] using h

/-- `log (k/β²) ≤ 7 log P`. -/
theorem cntb_log_contr_le (hk : 2 ≤ k) {P β : ℝ} (hP : 32 ≤ P) (h2k : 2 * (k : ℝ) ≤ P) (hβ : 0 < β)
    (hb : 1 / β ≤ P ^ 3) : Real.log (1 / (β ^ 2 / k)) ≤ 7 * Real.log P := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hP0 : 0 < P := by linarith
  have hb0 : 0 ≤ 1 / β := by positivity
  have hb2 : (1 / β) ^ 2 ≤ (P ^ 3) ^ 2 := pow_le_pow_left₀ hb0 hb 2
  have h1 : 1 / (β ^ 2 / k) ≤ P ^ 7 := by
    calc 1 / (β ^ 2 / k) = k * (1 / β) ^ 2 := by
          rw [one_div_div]
          ring
      _ ≤ P * (P ^ 3) ^ 2 := mul_le_mul (by linarith) hb2 (sq_nonneg _) hP0.le
      _ = P ^ 7 := by ring
  have h := cntb_log_le_pow (by positivity) h1
  simpa only [Nat.cast_ofNat] using h

/-! ## The three counts -/

/-- The gates until the Bell weights are below their cap, for a bound `l` of the cutoff `L`. -/
theorem cntb_growth_le (hq : 2 ≤ q) {E c : ℕ} (hc1 : 1 ≤ c) {t D₀ X l : ℝ} (hX : 0 ≤ X)
    (hD : Real.log D₀ ≤ 9 * X) (hL : (pkL n q k Δ t : ℝ) ≤ l) :
    (pkGrowth n q k E c Δ t D₀ : ℝ) ≤ 25 * (k : ℝ) / 9 * (2 * ((E : ℝ) / c)) *
      (9 * X + 2 * l * (1 + Real.log q)) + 1 := by
  have hg := rs_log_q_nonneg hq
  have hl0 : 0 ≤ l := le_trans (Nat.cast_nonneg _) hL
  have hσ := ma_div_rcSigma_le (E := E) hc1
  have hσ0 : 0 ≤ (E : ℝ) / rcSigma c := div_nonneg (Nat.cast_nonneg _) (rcSigma_pos c).le
  have hk0 : 0 ≤ 25 * (k : ℝ) / 9 := by positivity
  have hS : 0 ≤ 9 * X + 2 * l * (1 + Real.log q) :=
    add_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have h1 : Real.log D₀ + 2 * (pkL n q k Δ t : ℝ) * Real.log q ≤ 9 * X + 2 * l * (1 + Real.log q) :=
    add_le_add hD (mul_le_mul (mul_le_mul_of_nonneg_left hL (by norm_num)) (by linarith) hg (by linarith))
  have hW : 0 ≤ 2 * ((E : ℝ) / c) := hσ0.trans hσ
  unfold pkGrowth
  refine ma_ceil_le ?_ (mul_nonneg (mul_nonneg hk0 hW) hS)
  exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg hk0 hσ0)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ hk0) hS)

/-- The gates of the entropy decay. -/
theorem cntb_decay_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 1 / 5 ≤ Δ) {E c : ℕ} (hc1 : 1 ≤ c) {t X : ℝ} (hX : 0 ≤ X)
    (hZ : Real.log (2 * pkZ n q k Δ / t) ≤ 73 / 10 * (√(1 + Real.log q) * X)) :
    (pkDecay n q k E c Δ t : ℝ) ≤ 16 * (12450000 * (√(1 + Real.log q) ^ 3 * (k * Real.log (2 * k)))) *
      (2 * ((E : ℝ) / c)) * (73 / 10 * (√(1 + Real.log q) * X)) + 1 := by
  have hA := pkA_le_root hq hk hΔ
  have ha0 : 0 ≤ pkA q k Δ := by linarith [five_le_pkA hq hk Δ]
  have hσ := ma_div_rcSigma_le (E := E) hc1
  have hσ0 : 0 ≤ (E : ℝ) / rcSigma c := div_nonneg (Nat.cast_nonneg _) (rcSigma_pos c).le
  have hu : 0 ≤ 73 / 10 * (√(1 + Real.log q) * X) :=
    mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) hX)
  have h16a : 0 ≤ 16 * pkA q k Δ := by linarith
  have h16 : 16 * pkA q k Δ ≤ 16 * (12450000 * (√(1 + Real.log q) ^ 3 * (k * Real.log (2 * k)))) :=
    mul_le_mul_of_nonneg_left hA (by norm_num)
  have h1 : 16 * pkA q k Δ * ((E : ℝ) / rcSigma c) ≤
      16 * (12450000 * (√(1 + Real.log q) ^ 3 * (k * Real.log (2 * k)))) * (2 * ((E : ℝ) / c)) :=
    mul_le_mul h16 hσ hσ0 (h16a.trans h16)
  unfold pkDecay
  refine ma_ceil_le ?_ (mul_nonneg ((mul_nonneg h16a hσ0).trans h1) hu)
  exact (mul_le_mul_of_nonneg_left hZ (mul_nonneg h16a hσ0)).trans (mul_le_mul_of_nonneg_right h1 hu)

/-- `Δ² ≥ 1/25` for `Δ ≥ 1/5`. -/
theorem cntb_gap_sq (hΔ : 1 / 5 ≤ Δ) : 1 / 25 ≤ Δ ^ 2 := by
  calc (1 / 25 : ℝ) = (1 / 5) ^ 2 := by norm_num
    _ ≤ Δ ^ 2 := pow_le_pow_left₀ (by norm_num) hΔ 2

/-- The gates of the Hilbert–Schmidt contraction. -/
theorem cntb_contr_le (hΔ : 1 / 5 ≤ Δ) {E c : ℕ} (hc1 : 1 ≤ c) (hcE : c ≤ E) {β X : ℝ} (hX : 0 ≤ X)
    (h : Real.log (1 / (β ^ 2 / k)) ≤ 7 * X) :
    (pkContr k E c Δ β : ℝ) ≤ 100 * ((E : ℝ) / c * (7 * X)) + 1 := by
  have hΔ0 : 0 < Δ := by linarith
  have h1 := ml_gap_steps_le hΔ0 hc1 hcE (by linarith : 0 ≤ 7 * X) h
  have h2 : 4 / Δ ^ 2 ≤ 100 := by
    rw [div_le_iff₀ (pow_pos hΔ0 2)]
    linarith [cntb_gap_sq hΔ]
  have h3 : 0 ≤ (E : ℝ) / c * (7 * X) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith)
  have h4 := mul_le_mul_of_nonneg_right h2 h3
  unfold pkContr
  linarith only [h1, h4]

/-- The constant of the small systems: `mlSmallC ≤ 400 k (1 + log q)`. -/
theorem cntb_mlSmallC_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 1 / 5 ≤ Δ) :
    0 ≤ mlSmallC q k Δ ∧ mlSmallC q k Δ ≤ 400 * (k * (1 + Real.log q)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hg := rs_log_q_nonneg hq
  have hkg : 0 ≤ (k : ℝ) * Real.log q := mul_nonneg (by linarith) hg
  have hΔ0 : 0 < Δ := by linarith
  have hkl : 0 ≤ 400 * ((k : ℝ) * (1 + Real.log q)) :=
    mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))
  unfold mlSmallC
  constructor
  · exact div_nonneg (by linarith) (sq_nonneg Δ)
  · rw [div_le_iff₀ (pow_pos hΔ0 2)]
    have h1 := mul_le_mul_of_nonneg_left (cntb_gap_sq hΔ) hkl
    refine le_trans ?_ h1
    linarith

/-! ## The sum -/

/-- The sum of the three counts, as an inequality between real numbers; `l`, `r`, `m` stand for `1 + log q`, `√l`,
`log (2k)`. -/
theorem cntb_sum_large {K W X l r m : ℝ} (hK : 1 ≤ K) (hW : 1 ≤ W) (hX : 17 ≤ X) (hl : 1 ≤ l) (hr : r ^ 2 = l)
    (hm : 1 ≤ m) :
    2 * ((25 * K / 9 * (2 * W) * (9 * X + 2 * (20020000 * (l * m) + 204 * (l * X)) * l) + 1) +
      (16 * (12450000 * (r ^ 3 * (K * m))) * (2 * W) * (73 / 10 * (r * X)) + 1) + (100 * (W * (7 * X)) + 1)) ≤
      6 * 10 ^ 9 * l ^ 2 * (W * (K * m * X)) := by
  have hl2 : 1 ≤ l ^ 2 := one_le_pow₀ hl
  have hKW : 1 ≤ K * W := one_le_mul_of_one_le_of_one_le hK hW
  have hKWX : 1 ≤ K * W * X := one_le_mul_of_one_le_of_one_le hKW (by linarith)
  have e2 : K * W * X * l ^ 2 ≤ l ^ 2 * (W * (K * m * X)) := by
    calc K * W * X * l ^ 2 ≤ K * W * X * l ^ 2 * m :=
          le_mul_of_one_le_right (mul_nonneg (by linarith) (sq_nonneg l)) hm
      _ = l ^ 2 * (W * (K * m * X)) := by ring
  have e1 : K * W * X ≤ K * W * X * l ^ 2 := le_mul_of_one_le_right (by linarith) hl2
  have e3 : W * X ≤ K * W * X := by
    calc W * X ≤ W * X * K := le_mul_of_one_le_right (mul_nonneg (by linarith) (by linarith)) hK
      _ = K * W * X := by ring
  have e4 : K * W * m * l ^ 2 * 17 ≤ l ^ 2 * (W * (K * m * X)) := by
    have h0 : 0 ≤ K * W * m * l ^ 2 := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg l)
    calc K * W * m * l ^ 2 * 17 ≤ K * W * m * l ^ 2 * X := mul_le_mul_of_nonneg_left hX h0
      _ = l ^ 2 * (W * (K * m * X)) := by ring
  have hr4 : r ^ 4 = l ^ 2 := by
    rw [← hr]
    ring
  have e : 2 * ((25 * K / 9 * (2 * W) * (9 * X + 2 * (20020000 * (l * m) + 204 * (l * X)) * l) + 1) +
      (16 * (12450000 * (r ^ 3 * (K * m))) * (2 * W) * (73 / 10 * (r * X)) + 1) + (100 * (W * (7 * X)) + 1)) =
      100 * (K * W * X) + 4004000000 / 9 * (K * W * m * l ^ 2) + 40800 / 9 * (K * W * X * l ^ 2) +
        5816640000 * (r ^ 4 * (W * (K * m * X))) + 1400 * (W * X) + 6 := by ring
  rw [e, hr4, mul_assoc (6 * (10 : ℝ) ^ 9) (l ^ 2) (W * (K * m * X))]
  linarith only [e1, e2, e3, e4, hKWX]

/-- The count of the small systems, as an inequality between real numbers. -/
theorem cntb_sum_small {K W X l m : ℝ} (hK : 1 ≤ K) (hW : 1 ≤ W) (hX : 3 ≤ X) (hl : 1 ≤ l) (hm : 1 ≤ m) :
    2 * (400 * (K * l) * (W * (20020000 * (l * m) + 204 * (l * X) + 3 * X)) + 1) ≤
      6 * 10 ^ 9 * l ^ 2 * (W * (K * m * X)) := by
  have hKW : 1 ≤ K * W := one_le_mul_of_one_le_of_one_le hK hW
  have hKWX : 1 ≤ K * W * X := one_le_mul_of_one_le_of_one_le hKW (by linarith)
  have e1 : K * W * X ≤ K * W * X * l := le_mul_of_one_le_right (by linarith) hl
  have e2 : K * W * X * l ≤ K * W * X * l ^ 2 := by
    calc K * W * X * l ≤ K * W * X * l * l := le_mul_of_one_le_right (by linarith) hl
      _ = K * W * X * l ^ 2 := by ring
  have e3 : K * W * X * l ^ 2 ≤ l ^ 2 * (W * (K * m * X)) := by
    calc K * W * X * l ^ 2 ≤ K * W * X * l ^ 2 * m := le_mul_of_one_le_right (by linarith) hm
      _ = l ^ 2 * (W * (K * m * X)) := by ring
  have e4 : K * W * m * l ^ 2 * 3 ≤ l ^ 2 * (W * (K * m * X)) := by
    have h0 : 0 ≤ K * W * m * l ^ 2 := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg l)
    calc K * W * m * l ^ 2 * 3 ≤ K * W * m * l ^ 2 * X := mul_le_mul_of_nonneg_left hX h0
      _ = l ^ 2 * (W * (K * m * X)) := by ring
  have e : 2 * (400 * (K * l) * (W * (20020000 * (l * m) + 204 * (l * X) + 3 * X)) + 1) =
      16016000000 * (K * W * m * l ^ 2) + 163200 * (K * W * X * l ^ 2) + 2400 * (K * W * X * l) + 2 := by ring
  rw [e, mul_assoc (6 * (10 : ℝ) ^ 9) (l ^ 2) (W * (K * m * X))]
  linarith only [e1, e2, e3, e4, hKWX]

/-- Twice the count for a general accuracy `β`, if `P ≥ 32` bounds `2 k`, `n`, `8 n k` and the cube root of `1/β`, and
`n²/β ≤ (25/2) P²`. -/
theorem cntb_two_mul_pkCount_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hΔ : 1 / 5 ≤ Δ) {E c : ℕ} (hc1 : 1 ≤ c)
    (hcE : c ≤ E) {P β : ℝ} (hP : 32 ≤ P) (h2k : 2 * (k : ℝ) ≤ P) (hnP : (n : ℝ) ≤ P) (h8 : 8 * ((n : ℝ) * k) ≤ P)
    (hβ : 0 < β) (hb : 1 / β ≤ P ^ 3) (hN : (n : ℝ) ^ 2 * (1 / β) ≤ 25 / 2 * P ^ 2) :
    2 * (pkCount n q k E c Δ β : ℝ) ≤
      randomEdgePolyC q * ((E : ℝ) / c * (k * Real.log (2 * k) * Real.log P)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hW : 1 ≤ (E : ℝ) / c := by
    rw [le_div_iff₀ hc0, one_mul]
    exact_mod_cast hcE
  have hg := rs_log_q_nonneg hq
  have hl : 1 ≤ 1 + Real.log q := by linarith
  have hm := one_le_log_two_mul hk
  have hX := cntb_three_le_log hP
  have hX0 : 0 ≤ Real.log P := by linarith
  have hL := cntb_pkL_le hq hk hn hΔ hP h2k hnP hβ hb
  unfold pkCount randomEdgePolyC
  split_ifs with h
  · rw [Nat.cast_add, Nat.cast_add]
    have hXk := cntb_log_ge_of_pkL_le hk h h8
    have hX17 : 17 ≤ Real.log P := by linarith only [hXk, Real.log_nonneg hk1]
    have hG := cntb_growth_le (E := E) hq hc1 hX0 (cntb_log_D_le hk hP h2k hβ hb) hL
    have hD := cntb_decay_le (E := E) hq hk hΔ hc1 hX0 (cntb_log_Z_le hq hk hn hΔ (by linarith) hβ hN hXk)
    have hC := cntb_contr_le hΔ hc1 hcE hX0 (cntb_log_contr_le hk hP h2k hβ hb)
    exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hG hD) hC) (by norm_num : (0 : ℝ) ≤ 2)).trans
      (cntb_sum_large hk1 hW hX17 hl (pk_root_facts hq).2 hm)
  · obtain ⟨hs0, hs⟩ := cntb_mlSmallC_le hq hk hΔ
    have hnL : (n : ℝ) ≤ pkL n q k Δ (β ^ 2 / 16) := by exact_mod_cast (not_le.1 h).le
    have hlogb : Real.log (1 / β) ≤ 3 * Real.log P := by
      have h1 := cntb_log_le_pow (one_div_pos.2 hβ) hb
      simpa only [Nat.cast_ofNat] using h1
    have hu : 0 ≤ (1 + Real.log q) * Real.log P := mul_nonneg (by linarith) hX0
    have hv : 0 ≤ (1 + Real.log q) * Real.log (2 * k) := mul_nonneg (by linarith) (by linarith)
    have hW0 : 0 ≤ (E : ℝ) / c := by linarith
    have h2 : (E : ℝ) / c * (n + Real.log (1 / β)) ≤
        (E : ℝ) / c * (20020000 * ((1 + Real.log q) * Real.log (2 * k)) + 204 * ((1 + Real.log q) * Real.log P) +
          3 * Real.log P) :=
      mul_le_mul_of_nonneg_left (add_le_add (hnL.trans hL) hlogb) hW0
    have h3 : 0 ≤ (E : ℝ) / c * (20020000 * ((1 + Real.log q) * Real.log (2 * k)) +
        204 * ((1 + Real.log q) * Real.log P) + 3 * Real.log P) :=
      mul_nonneg hW0 (by linarith)
    have h4 : mlSmallC q k Δ * ((E : ℝ) / c * (n + Real.log (1 / β))) ≤ 400 * (k * (1 + Real.log q)) *
        ((E : ℝ) / c * (20020000 * ((1 + Real.log q) * Real.log (2 * k)) + 204 * ((1 + Real.log q) * Real.log P) +
          3 * Real.log P)) :=
      (mul_le_mul_of_nonneg_left h2 hs0).trans (mul_le_mul_of_nonneg_right hs h3)
    have h5 := ma_ceil_le h4 (mul_nonneg (hs0.trans hs) h3)
    exact (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 2)).trans (cntb_sum_small hk1 hW hX hl hm)

/-! ## The count after the seeds -/

/-- **The gates after the seeds of the two halves**, at the accuracy `β = θ²/(2 (4k + 2)²)`. -/
theorem two_mul_pkCount_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hΔ : 1 / 5 ≤ Δ) {E c : ℕ} (hc1 : 1 ≤ c)
    (hcE : c ≤ E) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) :
    2 * (pkCount n q k E c Δ (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)) : ℝ) ≤
      randomEdgePolyC q * ((E : ℝ) / c * rowA k n θ) := by
  obtain ⟨hP, h2k, hnP, h8⟩ := cntb_base_le hk hn hθ hθ4
  have hβ : 0 < θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2) := by positivity
  have h := cntb_two_mul_pkCount_le hq hk hn hΔ hc1 hcE hP h2k hnP h8 hβ (cntb_inv_beta_le hk hn hθ hθ4)
    (cntb_sq_mul_inv_beta_le hk n θ)
  unfold rowA
  exact h

/-- The accuracy of the 2-design in `RandomEdgeSharpDesign` suffices for a seed of the accuracy `β²/(64 k²)`. -/
theorem seed_accuracy_le (hθ : 0 < θ) (hk : 2 ≤ k) :
    θ ^ 4 / (160000 * (k : ℝ) ^ 6) ≤ (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)) ^ 2 / (64 * (k : ℝ) ^ 2) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have e : (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)) ^ 2 / (64 * (k : ℝ) ^ 2) =
      θ ^ 4 / (256 * (4 * (k : ℝ) + 2) ^ 4 * (k : ℝ) ^ 2) := by
    rw [div_pow, div_div, show (θ ^ 2) ^ 2 = θ ^ 4 by ring,
      show (2 * (4 * (k : ℝ) + 2) ^ 2) ^ 2 * (64 * (k : ℝ) ^ 2) =
        256 * (4 * (k : ℝ) + 2) ^ 4 * (k : ℝ) ^ 2 by ring]
  rw [e]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  have h1 : (4 * (k : ℝ) + 2) ^ 4 ≤ (5 * (k : ℝ)) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 256 * (k : ℝ) ^ 2 by positivity)
  calc 256 * (4 * (k : ℝ) + 2) ^ 4 * (k : ℝ) ^ 2 = (4 * (k : ℝ) + 2) ^ 4 * (256 * (k : ℝ) ^ 2) := by ring
    _ ≤ (5 * (k : ℝ)) ^ 4 * (256 * (k : ℝ) ^ 2) := h2
    _ = 160000 * (k : ℝ) ^ 6 := by ring

/-- The number of repetitions of a 2-design of error `θ` that reach the accuracy of the seed. -/
theorem two_mul_maReps_le (hk : 2 ≤ k) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) :
    2 * (maReps θ (θ ^ 4 / (160000 * (k : ℝ) ^ 6)) : ℝ) ≤ 54 + 18 * Real.log k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk0 : (0 : ℝ) < k := by linarith
  have hlk := Real.log_nonneg hk1
  have h2 := Real.log_two_gt_d9
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hx := ma_log_four_le hθ hθ4
  rw [h4] at hx
  have h16 : Real.log 160000 ≤ 18 * Real.log 2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 160000) (by norm_num : (160000 : ℝ) ≤ 2 ^ 18)
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have e : 1 / (θ ^ 4 / (160000 * (k : ℝ) ^ 6)) = 160000 * (k : ℝ) ^ 6 * (1 / θ) ^ 4 := by
    rw [one_div_div]
    ring
  have hθ1 : 0 < 1 / θ := one_div_pos.2 hθ
  have hb : Real.log (1 / (θ ^ 4 / (160000 * (k : ℝ) ^ 6))) ≤
      18 * Real.log 2 + 6 * Real.log k + 4 * Real.log (1 / θ) := by
    rw [e, Real.log_mul (mul_pos (by norm_num : (0 : ℝ) < 160000) (pow_pos hk0 6)).ne' (pow_pos hθ1 4).ne',
      Real.log_mul (by norm_num : (160000 : ℝ) ≠ 0) (pow_pos hk0 6).ne', Real.log_pow, Real.log_pow]
    push_cast
    linarith only [h16]
  have hR := maReps_le hθ hθ4 (by linarith) hb
  set x : ℝ := Real.log (1 / θ)
  have hx0 : 0 < x := by linarith
  have hxk : 0 ≤ (x - 4 / 3) * Real.log k := mul_nonneg (by linarith) hlk
  have h3 : 2 * (18 * Real.log 2 + 6 * Real.log k + 4 * x) / x ≤ 26 + 9 * Real.log k := by
    rw [div_le_iff₀ hx0]
    linarith only [hx, hxk]
  linarith only [hR, h3]

/-- The matched count as an inequality between real numbers: `m`, `N`, `x` stand for `log (2k)`, `log n`, `log (1/θ)`
and `R` for the number of repetitions. -/
theorem cntb_matched_real {C K m N x W T R : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hm : 1 ≤ m) (hN : 1 ≤ N) (hW : 0 ≤ W)
    (hT : 0 ≤ T) (hlow : 1 / 24 * W * x ≤ T) (hR : 2 * R ≤ C * (K * m ^ 2)) :
    2 * (R * T) + C * (W * (K * m * (m + N + x))) ≤ 25 * C * (K * m ^ 2) * (T + W * N) := by
  have hm0 : 0 ≤ m := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hmN : 0 ≤ (m - 1) * (N - 1) := mul_nonneg (by linarith) (by linarith)
  have hm2 : m ≤ m ^ 2 := by
    calc m ≤ m * m := le_mul_of_one_le_right hm0 hm
      _ = m ^ 2 := by ring
  have h1 := mul_le_mul_of_nonneg_right hR hT
  have h3 : C * K * m * (1 / 24 * W * x) ≤ C * K * m * T := mul_le_mul_of_nonneg_left hlow (by positivity)
  have h4 : C * K * T * m ≤ C * K * T * m ^ 2 := mul_le_mul_of_nonneg_left hm2 (by positivity)
  have h5 : m + N ≤ 2 * (m * N) := by linarith only [hmN, hm, hN]
  have h6 : C * K * W * m * (m + N) ≤ C * K * W * m * (2 * (m * N)) :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  have h7 : 0 ≤ C * K * W * m ^ 2 * N := by positivity
  linarith only [h1, h3, h4, h6, h7]

/-- **The matched count**: repetitions of the 2-design and the gates after them, for `n ≥ 3`; `W` stands for `E/c`. -/
theorem matched_count_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 3 ≤ n) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) {W T₂ : ℝ}
    (hW : 0 ≤ W) (hlow : 1 / 24 * W * Real.log (1 / θ) ≤ T₂) :
    2 * ((maReps θ (θ ^ 4 / (160000 * (k : ℝ) ^ 6)) : ℝ) * T₂) + randomEdgePolyC q * (W * rowA k n θ) ≤
      25 * randomEdgePolyC q * (k * Real.log (2 * k) ^ 2) * (T₂ + W * Real.log n) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk0 : (0 : ℝ) < k := by linarith
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hm := one_le_log_two_mul hk
  have hN : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    linarith [Real.exp_one_lt_d9]
  have hx0 : 0 ≤ Real.log (1 / θ) := by linarith [ma_log_four_le hθ hθ4, ma_log_four.1]
  have hT : 0 ≤ T₂ := (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 24) hW) hx0).trans hlow
  have hC : 6 * (10 : ℝ) ^ 9 ≤ randomEdgePolyC q := by
    have h1 : (1 : ℝ) ≤ (1 + Real.log q) ^ 2 := one_le_pow₀ (by linarith [rs_log_q_nonneg hq])
    unfold randomEdgePolyC
    exact le_mul_of_one_le_right (by norm_num) h1
  have hC0 : 0 ≤ randomEdgePolyC q := le_trans (by norm_num) hC
  have hR : 2 * (maReps θ (θ ^ 4 / (160000 * (k : ℝ) ^ 6)) : ℝ) ≤
      randomEdgePolyC q * (k * Real.log (2 * k) ^ 2) := by
    have h1 := two_mul_maReps_le hk hθ hθ4
    have h2 := Real.log_le_sub_one_of_pos hk0
    have h3 : (k : ℝ) ≤ k * Real.log (2 * k) ^ 2 := le_mul_of_one_le_right hk0.le (one_le_pow₀ hm)
    have h4 : 6 * (10 : ℝ) ^ 9 * k ≤ randomEdgePolyC q * (k * Real.log (2 * k) ^ 2) := mul_le_mul hC h3 hk0.le hC0
    linarith only [h1, h2, h4, hk1]
  have e : Real.log (2 * n * k / θ) = Real.log (2 * k) + Real.log n + Real.log (1 / θ) := by
    have h2k : (2 * (k : ℝ)) ≠ 0 := (mul_pos two_pos hk0).ne'
    rw [show (2 * (n : ℝ) * k / θ) = 2 * k * n * (1 / θ) by ring,
      Real.log_mul (mul_ne_zero h2k hn0.ne') (one_div_pos.2 hθ).ne', Real.log_mul h2k hn0.ne']
  unfold rowA
  rw [e]
  exact cntb_matched_real hC0 hk0.le hm hN hW hT hlow hR

end StrongKDesign

end
