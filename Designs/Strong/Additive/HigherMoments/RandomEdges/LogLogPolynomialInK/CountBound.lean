import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.CountBound
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.CountBoundAux

/-!
# The number of gates

The target error `θ` enters through `β = θ²/(2 (4k + 2)²)`, the relative entropy `v = β²/16` and the
prefactor `D₀ = max 4 (64 k²/β²)`. All three have logarithms of order `log (2k/θ)`.

## Derivation

Notation: `ℓ = 1 + log q`, `P = 2k/θ ≥ 16`, `T = log P`.

* `levLc` and `log (2 C₆)` are at most `500 ℓ² T` (`CountBoundAux.lean`), so `cutC ≤ 4000 ℓ² k T`.
* `llK ≤ 250 ℓ² P³ (1 + log n) + 1`. For `n < 4 llK` this gives `log n ≤ 4 log q + 12 T`.

## Main results

* `levLc_le`, `cutC_le`: the constants that depend on `D₀` are of order `log (2k/θ)` and
  `k log (2k/θ)`.
* `two_mul_llTail_le`: twice the number of gates after the seed is at most
  `randomEdgeLogLogC q · k log(2k) ((1 + log(1 + log n)) X/256 + (E/c) log(2k/θ))`.
* `polyC_mul_rowA_le_of_lt`: for `n < 4 llK` the count of `RandomEdgeSharpDesign` has the same
  bound, since there `log n` is of order `log (2k/θ)`.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open StrongDesign SweepColour

/-! ## The error through `P = 2k/θ` -/

section Base

variable {q k : ℕ} {P b θ : ℝ}

private theorem base_facts (hk : 2 ≤ k) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) :
    16 ≤ 2 * k / θ ∧ 8 * (k : ℝ) ≤ 2 * k / θ ∧
      1 / (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)) ≤ (2 * k / θ) ^ 3 := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by linarith only [hk2]
  have h1 : (k : ℝ) * θ ≤ k * (1 / 4) := mul_le_mul_of_nonneg_left hθ4 hk0
  have hP : 16 ≤ 2 * k / θ := by
    rw [le_div_iff₀ hθ]
    linarith only [hk2, hθ4]
  have h2 : (4 * (k : ℝ) + 2) ^ 2 ≤ (5 * (k : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by linarith only [hk0]) (by linarith only [hk2]) 2
  refine ⟨hP, ?_, ?_⟩
  · rw [le_div_iff₀ hθ]
    linarith only [h1]
  · calc 1 / (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)) = 2 * (4 * (k : ℝ) + 2) ^ 2 / θ ^ 2 := by
          rw [one_div_div]
      _ ≤ 2 * (5 * (k : ℝ)) ^ 2 / θ ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (sq_nonneg θ)
      _ = 25 / 2 * (2 * k / θ) ^ 2 := by ring
      _ ≤ 2 * k / θ * (2 * k / θ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hP]) (sq_nonneg _)
      _ = (2 * k / θ) ^ 3 := by ring

private theorem error_pos (k : ℕ) (hθ : 0 < θ) : 0 < θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2) := by
  positivity

private theorem log_inv_v_le (hP : 16 ≤ P) (hb0 : 0 < b) (hb : 1 / b ≤ P ^ 3) :
    Real.log (1 / (b ^ 2 / 16)) ≤ 7 * Real.log P := by
  have hP0 : 0 ≤ P := by linarith only [hP]
  have h1 : 1 / (b ^ 2 / 16) ≤ P ^ 7 := by
    calc 1 / (b ^ 2 / 16) = 16 * (1 / b) ^ 2 := by
          rw [one_div_div]
          ring
      _ ≤ P * P ^ 6 := mul_le_mul hP (llCountBound_inv_sq_le hb0 hb) (sq_nonneg _) hP0
      _ = P ^ 7 := by ring
  have h2 : 0 < 1 / (b ^ 2 / 16) := by positivity
  have h := cntb_log_le_pow h2 h1
  rwa [Nat.cast_ofNat] at h

private theorem log_contr_le (hk : 2 ≤ k) (hP : 16 ≤ P) (h8 : 8 * (k : ℝ) ≤ P) (hb0 : 0 < b)
    (hb : 1 / b ≤ P ^ 3) : Real.log (1 / (b ^ 2 / k)) ≤ 7 * Real.log P := by
  have hP0 : 0 ≤ P := by linarith only [hP]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1 : 1 / (b ^ 2 / k) ≤ P ^ 7 := by
    calc 1 / (b ^ 2 / k) = k * (1 / b) ^ 2 := by
          rw [one_div_div]
          ring
      _ ≤ P * P ^ 6 :=
          mul_le_mul (by linarith only [h8, hk0]) (llCountBound_inv_sq_le hb0 hb) (sq_nonneg _) hP0
      _ = P ^ 7 := by ring
  have h2 : 0 < 1 / (b ^ 2 / k) := by positivity
  have h := cntb_log_le_pow h2 h1
  rwa [Nat.cast_ofNat] at h

/-! ## The constants that enter through logarithms -/

/-- The size cut-off as an inequality between real numbers. -/
private theorem cut_real {K l T L x : ℝ} (hK : 1 ≤ K) (hx : 0 ≤ x) (hl : l = 1 + x) (hT : 1 ≤ T)
    (hLT : L ≤ T) : 2 + 2 * (16 * K / 3) + 2 * (16 * K / 3) +
      (2 + 500 * l ^ 2 * T) * (16 * K / 3) + (9 * (100 * L + 6 * x) + 1 + 2) ≤
        4000 * l ^ 2 * (K * T) := by
  have hl1 : 1 ≤ l := by linarith only [hx, hl]
  have h1 : 1 ≤ K * T := one_le_mul_of_one_le_of_one_le hK hT
  have h2 : l ≤ l ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right (by linarith only [hl1]) hl1
  have h3 : l ^ 2 ≤ l ^ 2 * (K * T) := le_mul_of_one_le_right (sq_nonneg l) h1
  have h4 : K * T ≤ l ^ 2 * (K * T) :=
    le_mul_of_one_le_left (by linarith only [h1]) (one_le_pow₀ hl1)
  have h5 : K ≤ K * T := le_mul_of_one_le_right (by linarith only [hK]) hT
  have h6 : T ≤ K * T := le_mul_of_one_le_left (by linarith only [hT]) hK
  have e : (2 + 500 * l ^ 2 * T) * (16 * K / 3) =
      32 / 3 * K + 8000 / 3 * (l ^ 2 * (K * T)) := by ring
  rw [e, mul_assoc 4000 (l ^ 2) (K * T)]
  linarith only [h1, h2, h3, h4, h5, h6, hl, hLT, hx]

private theorem div_le_of_three_div {w z : ℝ} (hk : 2 ≤ k) (hw : 0 ≤ w)
    (h : 3 / (16 * (k : ℝ)) ≤ z) : w / z ≤ w * (16 * k / 3) := by
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (llCountBound_inv_le_of_three_div hk h) hw

/-- The definition of `cutC` without the auxiliary `cutC0`. -/
private theorem cutC_eq (d : DC) (β b₁ : ℝ) : cutC d β b₁ =
    2 + 2 / Real.log (b₁ / d.b₀) + 2 / Real.log (β / b₁) +
      (2 + |Real.log (2 * stepC6 d β b₁)|) / Real.log (β / b₁) + ((d.a : ℝ) + 2) := rfl

private theorem cutC_facts (hq : 2 ≤ q) (hk : 2 ≤ k) (hP : 16 ≤ P) (h8 : 8 * (k : ℝ) ≤ P)
    (hb0 : 0 < b) (hb : 1 / b ≤ P ^ 3) :
    cutC (llDC q k (llD0 k b)) (llBeta q k) (llB1 q k) ≤
      4000 * (1 + Real.log q) ^ 2 * (k * Real.log P) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hT := (llCountBound_log_base_facts hP).1
  obtain ⟨g1, g2⟩ := three_div_le_log hq hk
  obtain ⟨c0, c2⟩ := llCountBound_log_C6 hq hk hP h8 hb0 hb
  have h1 : 2 / Real.log (llB1 q k / (llDC q k (llD0 k b)).b₀) ≤ 2 * (16 * k / 3) :=
    div_le_of_three_div hk zero_le_two g1
  have h2 : 2 / Real.log (llBeta q k / llB1 q k) ≤ 2 * (16 * k / 3) :=
    div_le_of_three_div hk zero_le_two g2
  have h3 : (2 + |Real.log (2 * stepC6 (llDC q k (llD0 k b)) (llBeta q k) (llB1 q k))|) /
      Real.log (llBeta q k / llB1 q k) ≤
        (2 + 500 * (1 + Real.log q) ^ 2 * Real.log P) * (16 * k / 3) := by
    rw [abs_of_nonneg c0]
    refine (div_le_of_three_div hk (by linarith only [c0]) g2).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [c2]) (by linarith only [hk1])
  have h4 := llCountBound_llM_le_add hq hk
  have h5 := cut_real hk1 (rs_log_q_nonneg hq) rfl (by linarith only [hT] : 1 ≤ Real.log P)
    (llCountBound_log_two_mul_le hk h8)
  rw [cutC_eq, llCountBound_cast_a]
  linarith only [h1, h2, h3, h4, h5]

/-! ## The size cut-off -/

/-- `K ≤ 250 ℓ² P³ (1 + log n) + 1`. -/
private theorem llK_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hP : 16 ≤ P) (h8 : 8 * (k : ℝ) ≤ P)
    (hb0 : 0 < b) (hb : 1 / b ≤ P ^ 3) (n : ℕ) :
    (llK q k (llD0 k b) (b ^ 2 / 16) n : ℝ) ≤
      250 * ((1 + Real.log q) ^ 2 * P ^ 3 * (1 + Real.log n)) + 1 := by
  have hN := ma_log_n_nonneg n
  obtain ⟨hT, hT4⟩ := llCountBound_log_base_facts hP
  have hV := log_inv_v_le hP hb0 hb
  have hcut := cutC_facts hq hk hP h8 hb0 hb
  have ha := add_two_le_cutC (llRoom hq hk (llD0 k b))
    (llDC_valid hq hk (one_le_llD0 k b)).valid
  have hc0 : 0 ≤ cutC (llDC q k (llD0 k b)) (llBeta q k) (llB1 q k) :=
    le_trans (by positivity) ha
  unfold llK
  generalize cutC (llDC q k (llD0 k b)) (llBeta q k) (llB1 q k) = C at hcut hc0 ⊢
  generalize Real.log (1 / (b ^ 2 / 16)) = V at hV ⊢
  generalize Real.log P = T at hT hT4 hV hcut ⊢
  generalize Real.log (n : ℝ) = N at hN ⊢
  generalize 1 + Real.log (q : ℝ) = l at hcut ⊢
  have hT0 : 0 ≤ T := by linarith only [hT]
  have hNT : 0 ≤ N * T := mul_nonneg hN hT0
  have hP0 : 0 ≤ P := by linarith only [hP]
  have h1 : 1 + N + V ≤ (1 + N) * (1 + 7 * T) := by linarith only [hV, hNT]
  have h2 : 0 ≤ (1 + N) * (1 + 7 * T) :=
    mul_nonneg (by linarith only [hN]) (by linarith only [hT0])
  have h3 : k * T ≤ P / 8 * (P / 4) :=
    mul_le_mul (by linarith only [h8]) hT4 hT0 (by linarith only [hP0])
  have h4 : k * T * (1 + 7 * T) ≤ P / 8 * (P / 4) * (2 * P) :=
    mul_le_mul h3 (by linarith only [hT4, hP]) (by linarith only [hT0]) (by positivity)
  have h5 : 0 ≤ 4000 * l ^ 2 * (1 + N) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg l)) (by linarith only [hN])
  have h6 : C * (1 + N + V) ≤ 250 * (l ^ 2 * P ^ 3 * (1 + N)) := by
    calc C * (1 + N + V) ≤ C * ((1 + N) * (1 + 7 * T)) := mul_le_mul_of_nonneg_left h1 hc0
      _ ≤ 4000 * l ^ 2 * (k * T) * ((1 + N) * (1 + 7 * T)) := mul_le_mul_of_nonneg_right hcut h2
      _ = 4000 * l ^ 2 * (1 + N) * (k * T * (1 + 7 * T)) := by ring
      _ ≤ 4000 * l ^ 2 * (1 + N) * (P / 8 * (P / 4) * (2 * P)) := mul_le_mul_of_nonneg_left h4 h5
      _ = 250 * (l ^ 2 * P ^ 3 * (1 + N)) := by ring
  exact ma_ceil_le h6 (mul_nonneg (by norm_num)
    (mul_nonneg (mul_nonneg (sq_nonneg l) (pow_nonneg hP0 3)) (by linarith only [hN])))

/-- `log K ≤ 5 log P + 2 log q + log (1 + log n)`. -/
private theorem log_llK_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hP : 16 ≤ P) (h8 : 8 * (k : ℝ) ≤ P)
    (hb0 : 0 < b) (hb : 1 / b ≤ P ^ 3) (n : ℕ) :
    Real.log (llK q k (llD0 k b) (b ^ 2 / 16) n) ≤
      5 * Real.log P + 2 * Real.log q + Real.log (1 + Real.log n) := by
  have hx := rs_log_q_nonneg hq
  have hN := ma_log_n_nonneg n
  have hT := (llCountBound_log_base_facts hP).1
  have hP0 : 0 < P := by linarith only [hP]
  have hl0 : 0 < 1 + Real.log q := by linarith only [hx]
  have hN0 : 0 < 1 + Real.log n := by linarith only [hN]
  have hLL : 0 ≤ Real.log (1 + Real.log n) := Real.log_nonneg (by linarith only [hN])
  have h1 := llK_le hq hk hP h8 hb0 hb n
  rcases Nat.eq_zero_or_pos (llK q k (llD0 k b) (b ^ 2 / 16) n) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    linarith only [hx, hT, hLL]
  · have h0' : (0 : ℝ) < llK q k (llD0 k b) (b ^ 2 / 16) n := by exact_mod_cast h0
    have h2 : 1 ≤ (1 + Real.log q) ^ 2 * P ^ 3 * (1 + Real.log n) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by linarith only [hx])) (one_le_pow₀ (by linarith only [hP])))
          (by linarith only [hN])
    have h3 : (16 : ℝ) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by norm_num) hP 2
    have h4 : (llK q k (llD0 k b) (b ^ 2 / 16) n : ℝ) ≤
        (1 + Real.log q) ^ 2 * P ^ 5 * (1 + Real.log n) := by
      calc (llK q k (llD0 k b) (b ^ 2 / 16) n : ℝ)
          ≤ 16 ^ 2 * ((1 + Real.log q) ^ 2 * P ^ 3 * (1 + Real.log n)) := by
            generalize (1 + Real.log q) ^ 2 * P ^ 3 * (1 + Real.log n) = Y at h1 h2 ⊢
            linarith only [h1, h2]
        _ ≤ P ^ 2 * ((1 + Real.log q) ^ 2 * P ^ 3 * (1 + Real.log n)) :=
            mul_le_mul_of_nonneg_right h3 (zero_le_one.trans h2)
        _ = (1 + Real.log q) ^ 2 * P ^ 5 * (1 + Real.log n) := by ring
    have h5 := Real.log_le_log h0' h4
    rw [Real.log_mul (mul_pos (pow_pos hl0 2) (pow_pos hP0 5)).ne' hN0.ne',
      Real.log_mul (pow_pos hl0 2).ne' (pow_pos hP0 5).ne', Real.log_pow, Real.log_pow] at h5
    push_cast at h5
    linarith only [h5, Real.log_le_sub_one_of_pos hl0]

end Base

/-! ## The sum -/

/-- The number of gates of the decay in terms of `X (1 + s)` and `W T`, for
`s = log (1 + log n)`. -/
private theorem tail_real {y l T X W B R J Lc V s : ℝ} (hy : 1 ≤ y) (hl : 1 ≤ l) (hT : 1 ≤ T)
    (hW : 1 ≤ W) (hWX : W ≤ X) (hs : 0 ≤ s) (hB : B ≤ 300 * y) (hR0 : 0 ≤ R)
    (hR : R ≤ 4 * 10 ^ 7 * l ^ 2 * y) (hJ0 : 0 ≤ J) (hJ : 1 + J ≤ 6 * (l * T) + s)
    (hLc : Lc ≤ 500 * l ^ 2 * T) (hV : V ≤ 7 * T) :
    0 ≤ 300 * y * (X * (1 + s) + 6 * (l * (W * T))) + 2 * (X * (1 + s) + 6 * (l * (W * T))) +
        4 * 10 ^ 7 * l ^ 2 * y * (1010 * (l ^ 2 * (W * T)) + 5 * (X * (1 + s))) ∧
    B * (X + W * (1 + J)) + 2 * (1 + J) + R * (W * (2 * Lc + 3 + V) + 5 * X * (1 + s)) ≤
      300 * y * (X * (1 + s) + 6 * (l * (W * T))) + 2 * (X * (1 + s) + 6 * (l * (W * T))) +
        4 * 10 ^ 7 * l ^ 2 * y * (1010 * (l ^ 2 * (W * T)) + 5 * (X * (1 + s))) := by
  have hW0 : 0 ≤ W := by linarith only [hW]
  have hX0 : 0 ≤ X := hW0.trans hWX
  have hT0 : 0 ≤ T := by linarith only [hT]
  have hy0 : 0 ≤ y := by linarith only [hy]
  have hl0 : 0 ≤ l := by linarith only [hl]
  have a1 := mul_le_mul_of_nonneg_left hJ hW0
  have a2 := mul_le_mul_of_nonneg_right hWX hs
  have h1 : X + W * (1 + J) ≤ X * (1 + s) + 6 * (l * (W * T)) := by linarith only [a1, a2]
  have h2 : 0 ≤ X + W * (1 + J) := add_nonneg hX0 (mul_nonneg hW0 (by linarith only [hJ0]))
  have h3 : 1 + J ≤ W * (1 + J) := le_mul_of_one_le_left (by linarith only [hJ0]) hW
  have h4 : 1 + J ≤ X * (1 + s) + 6 * (l * (W * T)) := by linarith only [h1, h3, hX0]
  have h5 : T ≤ l ^ 2 * T := le_mul_of_one_le_left hT0 (one_le_pow₀ hl)
  have h6 : 2 * Lc + 3 + V ≤ 1010 * (l ^ 2 * T) := by linarith only [hLc, hV, h5, hT]
  have h7 := mul_le_mul_of_nonneg_left h6 hW0
  have h8 : W * (2 * Lc + 3 + V) + 5 * X * (1 + s) ≤
      1010 * (l ^ 2 * (W * T)) + 5 * (X * (1 + s)) := by linarith only [h7]
  have g1 : 0 ≤ X * (1 + s) := mul_nonneg hX0 (by linarith only [hs])
  have g2 : 0 ≤ W * T := mul_nonneg hW0 hT0
  have g3 : 0 ≤ X * (1 + s) + 6 * (l * (W * T)) :=
    add_nonneg g1 (mul_nonneg (by norm_num) (mul_nonneg hl0 g2))
  have h9 : 0 ≤ 1010 * (l ^ 2 * (W * T)) + 5 * (X * (1 + s)) :=
    add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg l) g2))
      (mul_nonneg (by norm_num) g1)
  have h10 : 0 ≤ 4 * 10 ^ 7 * l ^ 2 * y :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg l)) hy0
  have b1 : B * (X + W * (1 + J)) ≤ 300 * y * (X * (1 + s) + 6 * (l * (W * T))) :=
    (mul_le_mul_of_nonneg_right hB h2).trans
      (mul_le_mul_of_nonneg_left h1 (by linarith only [hy0]))
  have b2 := (mul_le_mul_of_nonneg_left h8 hR0).trans (mul_le_mul_of_nonneg_right hR h9)
  refine ⟨?_, by linarith only [b1, b2, h4]⟩
  exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hy0) g3)
    (mul_nonneg zero_le_two g3)) (mul_nonneg h10 h9)

/-- The final comparison; `G` and `Z` stand for `X (1 + log (1 + log n))` and `(E/c) log (2k/θ)`. -/
private theorem tail_num {y l G Z : ℝ} (hy : 1 ≤ y) (hl : 1 ≤ l) (hG : 0 ≤ G) (hZ : 1 ≤ Z) :
    2 * ((300 * y * (G + 6 * (l * Z)) + 2 * (G + 6 * (l * Z)) +
      4 * 10 ^ 7 * l ^ 2 * y * (1010 * (l ^ 2 * Z) + 5 * G) + 1) + (700 * Z + 1)) ≤
        10 ^ 13 * l ^ 4 * (y * (G / 256 + Z)) := by
  have hy0 : 0 ≤ y := by linarith only [hy]
  have hl0 : 0 ≤ l := by linarith only [hl]
  have hZ0 : 0 ≤ Z := by linarith only [hZ]
  have a1 : y ≤ l ^ 4 * y := le_mul_of_one_le_left hy0 (one_le_pow₀ hl)
  have a2 : l ≤ l ^ 4 := le_self_pow₀ hl (by norm_num)
  have a3 : l * y ≤ l ^ 4 * y := mul_le_mul_of_nonneg_right a2 hy0
  have a4 : l ≤ l * y := le_mul_of_one_le_right hl0 hy
  have a5 : l ^ 2 * y ≤ l ^ 4 * y :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl (by norm_num)) hy0
  have a6 : 1 ≤ l ^ 4 * y := hy.trans a1
  have g1 := mul_le_mul_of_nonneg_right a1 hG
  have g2 := mul_le_mul_of_nonneg_right a5 hG
  have g3 := mul_le_mul_of_nonneg_right a6 hG
  have z1 := mul_le_mul_of_nonneg_right a3 hZ0
  have z2 := mul_le_mul_of_nonneg_right (a4.trans a3) hZ0
  have z3 := mul_le_mul_of_nonneg_right a6 hZ0
  have g0 : 0 ≤ l ^ 4 * y * G := (mul_nonneg zero_le_one hG).trans g3
  have e1 : 2 * ((300 * y * (G + 6 * (l * Z)) + 2 * (G + 6 * (l * Z)) +
      4 * 10 ^ 7 * l ^ 2 * y * (1010 * (l ^ 2 * Z) + 5 * G) + 1) + (700 * Z + 1)) =
      600 * (y * G) + 3600 * (l * y * Z) + 4 * (1 * G) + 24 * (l * Z) +
        80800000000 * (l ^ 4 * y * Z) + 400000000 * (l ^ 2 * y * G) + 1400 * (1 * Z) + 4 := by
    ring
  have e2 : 10 ^ 13 * l ^ 4 * (y * (G / 256 + Z)) =
      39062500000 * (l ^ 4 * y * G) + 10000000000000 * (l ^ 4 * y * Z) := by ring
  rw [e1, e2]
  linarith only [g0, g1, g2, g3, z1, z2, z3, hZ]

section Main

variable {q k : ℕ} {θ : ℝ}

private theorem fifth_le_llGap (hq : 2 ≤ q) : 1 / 5 ≤ llGap q := by
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h3 : 0 ≤ (2 * (q : ℝ) - 1) * (q - 2) :=
    mul_nonneg (by linarith only [h2]) (by linarith only [h2])
  unfold llGap
  rw [le_div_iff₀ (by positivity)]
  linarith only [h3]

private theorem llTail_cast_le {E c n : ℕ} {X b A B : ℝ}
    (h1 : engineCount (llDC q k (llD0 k b)) (llBeta q k) (llB1 q k)
      (llK q k (llD0 k b) (b ^ 2 / 16) n) n ((E : ℝ) / c) X (b ^ 2 / 16) ≤ A) (hA : 0 ≤ A)
    (h2 : (pkContr k E c (llGap q) b : ℝ) ≤ B) : (llTail q k E c n X b : ℝ) ≤ A + 1 + B := by
  unfold llTail llDecay
  rw [Nat.cast_add]
  exact add_le_add (ma_ceil_le h1 hA) h2

/-- The gates after the seed for a general parallel error `b`. -/
private theorem tail_general (hq : 2 ≤ q) (hk : 2 ≤ k) {P b : ℝ} (hP : 16 ≤ P)
    (h8 : 8 * (k : ℝ) ≤ P) (hb0 : 0 < b) (hb : 1 / b ≤ P ^ 3) {E c n : ℕ} (hn : 3 ≤ n)
    (hc1 : 1 ≤ c) (hcE : c ≤ E) {X : ℝ} (hX : (E : ℝ) / c ≤ X) :
    2 * (llTail q k E c n X b : ℝ) ≤
      randomEdgeLogLogC q * (k * Real.log (2 * k) *
        ((1 + Real.log (1 + Real.log n)) * (X / 256) + (E : ℝ) / c * Real.log P)) := by
  have hx := rs_log_q_nonneg hq
  have hl : 1 ≤ 1 + Real.log q := by linarith only [hx]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hy : 1 ≤ k * Real.log (2 * k) := one_le_mul_of_one_le_of_one_le hk1 (one_le_log_two_mul hk)
  have hT : 1 ≤ Real.log P := by linarith only [(llCountBound_log_base_facts hP).1]
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hW : 1 ≤ (E : ℝ) / c := by
    rw [le_div_iff₀ hc0, one_mul]
    exact_mod_cast hcE
  have hN : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hs : 0 ≤ Real.log (1 + Real.log n) := Real.log_nonneg (by linarith only [hN])
  have hJ0 : 0 ≤ Real.log (llK q k (llD0 k b) (b ^ 2 / 16) n) := Real.log_natCast_nonneg _
  have hJ : 1 + Real.log (llK q k (llD0 k b) (b ^ 2 / 16) n) ≤
      6 * ((1 + Real.log q) * Real.log P) + Real.log (1 + Real.log n) := by
    have h1 := log_llK_le hq hk hP h8 hb0 hb n
    have h2 : 0 ≤ Real.log q * (Real.log P - 1) := mul_nonneg hx (by linarith only [hT])
    have h3 : 0 ≤ Real.log q * Real.log P := mul_nonneg hx (by linarith only [hT])
    linarith only [h1, h2, h3, hT]
  obtain ⟨hpos, hdec⟩ := tail_real hy hl hT hW hX hs (burnC_le hq hk (llD0 k b))
    (one_div_nonneg.2 (llCountBound_rate_pos hq hk hP h8 hb0 hb).le)
    (one_div_stepRate_le hq hk (llD0 k b)) hJ0 hJ (llCountBound_levLc hq hk hP h8 hb0 hb)
    (log_inv_v_le hP hb0 hb)
  have hcon := cntb_contr_le (fifth_le_llGap hq) hc1 hcE (by linarith only [hT] : 0 ≤ Real.log P)
    (log_contr_le hk hP h8 hb0 hb)
  have hX0 : 0 ≤ X := by linarith only [hW, hX]
  have hG : 0 ≤ X * (1 + Real.log (1 + Real.log n)) :=
    mul_nonneg hX0 (by linarith only [hs])
  have hZ : 1 ≤ (E : ℝ) / c * Real.log P := one_le_mul_of_one_le_of_one_le hW hT
  have hnum := tail_num hy hl hG hZ
  have hcon' : (pkContr k E c (llGap q) b : ℝ) ≤ 700 * ((E : ℝ) / c * Real.log P) + 1 := by
    linarith only [hcon]
  have h := llTail_cast_le (q := q) (k := k) (E := E) (c := c) (n := n) (X := X) (b := b)
    hdec hpos hcon'
  unfold randomEdgeLogLogC
  exact (mul_le_mul_of_nonneg_left h zero_le_two).trans (hnum.trans_eq (by ring))

/-- `log n ≤ 4 log q + 12 log P` for `n < 4 K`. -/
private theorem log_n_le (hq : 2 ≤ q) (hk : 2 ≤ k) {P b : ℝ} (hP : 16 ≤ P)
    (h8 : 8 * (k : ℝ) ≤ P) (hb0 : 0 < b) (hb : 1 / b ≤ P ^ 3) {n : ℕ} (hn : 2 ≤ n)
    (hK : n < 4 * llK q k (llD0 k b) (b ^ 2 / 16) n) :
    Real.log n ≤ 4 * Real.log q + 12 * Real.log P := by
  have hx := rs_log_q_nonneg hq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN := ma_log_n_nonneg n
  have hP0 : 0 < P := by linarith only [hP]
  have hl0 : 0 < 1 + Real.log q := by linarith only [hx]
  have h1 := llK_le hq hk hP h8 hb0 hb n
  have h2 : (n : ℝ) ≤ 4 * (llK q k (llD0 k b) (b ^ 2 / 16) n : ℝ) := by exact_mod_cast hK.le
  have h3 : 1 + Real.log n ≤ 2 * Real.exp (Real.log n / 2) := by
    linarith only [Real.add_one_le_exp (Real.log n / 2)]
  have hA : 1 ≤ (1 + Real.log q) ^ 2 * P ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hx]))
      (one_le_pow₀ (by linarith only [hP]))
  have hA0 : 0 ≤ (1 + Real.log q) ^ 2 * P ^ 3 := zero_le_one.trans hA
  have h4 : 1 ≤ (1 + Real.log q) ^ 2 * P ^ 3 * (1 + Real.log n) :=
    one_le_mul_of_one_le_of_one_le hA (by linarith only [hN])
  have h5 := mul_le_mul_of_nonneg_left h3 hA0
  have h6 : (4096 : ℝ) ≤ P ^ 3 := by
    calc (4096 : ℝ) = 16 ^ 3 := by norm_num
      _ ≤ P ^ 3 := pow_le_pow_left₀ (by norm_num) hP 3
  have h7 : 0 ≤ (1 + Real.log q) ^ 2 * P ^ 3 * Real.exp (Real.log n / 2) :=
    mul_nonneg hA0 (Real.exp_pos _).le
  have h9 : (n : ℝ) ≤ (1 + Real.log q) ^ 2 * P ^ 6 * Real.exp (Real.log n / 2) := by
    calc (n : ℝ) ≤ 4096 * ((1 + Real.log q) ^ 2 * P ^ 3 * Real.exp (Real.log n / 2)) := by
          generalize Real.exp (Real.log n / 2) = z at h5 h7 ⊢
          generalize (1 + Real.log q) ^ 2 * P ^ 3 = A at h1 h4 h5 h7 ⊢
          generalize Real.log (n : ℝ) = N at h1 h4 h5 ⊢
          linarith only [h1, h2, h4, h5, h7]
      _ ≤ P ^ 3 * ((1 + Real.log q) ^ 2 * P ^ 3 * Real.exp (Real.log n / 2)) :=
          mul_le_mul_of_nonneg_right h6 h7
      _ = (1 + Real.log q) ^ 2 * P ^ 6 * Real.exp (Real.log n / 2) := by ring
  have h10 := Real.log_le_log hn0 h9
  rw [Real.log_mul (mul_pos (pow_pos hl0 2) (pow_pos hP0 6)).ne' (Real.exp_pos _).ne',
    Real.log_mul (pow_pos hl0 2).ne' (pow_pos hP0 6).ne', Real.log_pow, Real.log_pow,
    Real.log_exp] at h10
  push_cast at h10
  linarith only [h10, Real.log_le_sub_one_of_pos hl0]

/-! ## The bounds -/

theorem levLc_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) :
    levLc (llDC q k (llD0 k (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)))) (llBeta q k) (llB1 q k) ≤
      500 * (1 + Real.log q) ^ 2 * Real.log (2 * k / θ) := by
  obtain ⟨hP, h8, hb⟩ := base_facts hk hθ hθ4
  exact llCountBound_levLc hq hk hP h8 (error_pos k hθ) hb

theorem cutC_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) :
    cutC (llDC q k (llD0 k (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)))) (llBeta q k) (llB1 q k) ≤
      4000 * (1 + Real.log q) ^ 2 * (k * Real.log (2 * k / θ)) := by
  obtain ⟨hP, h8, hb⟩ := base_facts hk hθ hθ4
  exact cutC_facts hq hk hP h8 (error_pos k hθ) hb

/-- **The gates after the seed.** `X` bounds `E/c`; in the application it is `256` times a 2-design
count. -/
theorem two_mul_llTail_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) {E c n : ℕ}
    (hn : 3 ≤ n) (hc1 : 1 ≤ c) (hcE : c ≤ E) {X : ℝ} (hX : (E : ℝ) / c ≤ X) :
    2 * (llTail q k E c n X (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)) : ℝ) ≤
      randomEdgeLogLogC q * (k * Real.log (2 * k) *
        ((1 + Real.log (1 + Real.log n)) * (X / 256) + (E : ℝ) / c * Real.log (2 * k / θ))) := by
  obtain ⟨hP, h8, hb⟩ := base_facts hk hθ hθ4
  exact tail_general hq hk hP h8 (error_pos k hθ) hb hn hc1 hcE hX

/-- **Few sites.** -/
theorem polyC_mul_rowA_le_of_lt (hq : 2 ≤ q) (hk : 2 ≤ k) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) {n : ℕ}
    (hn : 2 ≤ n) (hK : n < 4 * llK q k (llD0 k (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)))
      ((θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)) ^ 2 / 16) n) :
    randomEdgePolyC q * rowA k n θ ≤
      randomEdgeLogLogC q * (k * Real.log (2 * k) * Real.log (2 * k / θ)) := by
  obtain ⟨hP, h8, hb⟩ := base_facts hk hθ hθ4
  have h1 := log_n_le hq hk hP h8 (error_pos k hθ) hb hn hK
  have hT := (llCountBound_log_base_facts hP).1
  have hx := half_le_log_q hq
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hP0 : 0 < 2 * (k : ℝ) / θ := by linarith only [hP]
  have hy : 0 ≤ k * Real.log (2 * k) :=
    mul_nonneg (Nat.cast_nonneg k) (zero_le_one.trans (one_le_log_two_mul hk))
  have e : Real.log (2 * n * k / θ) = Real.log n + Real.log (2 * k / θ) := by
    rw [show 2 * (n : ℝ) * k / θ = n * (2 * k / θ) by ring, Real.log_mul hn0 hP0.ne']
  unfold randomEdgePolyC randomEdgeLogLogC rowA
  rw [e]
  generalize Real.log (2 * (k : ℝ) / θ) = T at h1 hT ⊢
  generalize (k : ℝ) * Real.log (2 * k) = y at hy ⊢
  generalize Real.log (n : ℝ) = N at h1 ⊢
  generalize Real.log (q : ℝ) = x at h1 hx ⊢
  have h2 : 0 ≤ (x - 1 / 2) * (T - 277 / 100) :=
    mul_nonneg (by linarith only [hx]) (by linarith only [hT])
  have h3 : N + T ≤ 10 * ((1 + x) * T) := by linarith only [h1, h2, hx, hT]
  have h4 : 0 ≤ 10 ^ 12 * (1 + x) ^ 3 * y :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith only [hx]) 3)) hy
  calc 10 ^ 12 * (1 + x) ^ 3 * (y * (N + T)) = 10 ^ 12 * (1 + x) ^ 3 * y * (N + T) := by ring
    _ ≤ 10 ^ 12 * (1 + x) ^ 3 * y * (10 * ((1 + x) * T)) := mul_le_mul_of_nonneg_left h3 h4
    _ = 10 ^ 13 * (1 + x) ^ 4 * (y * T) := by ring

end Main

end StrongKDesign.ScaleChain

end
