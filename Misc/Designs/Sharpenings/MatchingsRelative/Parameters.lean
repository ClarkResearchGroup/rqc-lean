import Designs.Weak.Relative.SecondMoments.SignChain.Algebra

/-!
# Random perfect matchings, relative error: the number of layers

Write `Q = q²`, `E = log (n/ε)` and `L = log ((Q + 1)/2)`. The `T` layers are divided into `R + 1` layers of burn-in,
which leave at most `2 r₀` sites outside the largest part, and `t + 1` layers, of which `t - 1` contract by about
`2/(Q + 1)` each. The choice is `r₀ = ⌊n/(50 Q E)⌋ + ⌈25 E⌉` and `t - 1 = ⌈E/L + 2000 Q E²/n⌉`; all other layers are
burn-in.

## Main definitions

* `layerErr n q t r₀ R`: the bound on the relative error of the kernel.

## Main results

* `exists_layerErr_le`: if `40000 Q E ≤ n` and `T ≥ E/L + 36 log (8000 Q E) + 2000 Q E²/n`, there are such `t`, `r₀`
  and `R` with `layerErr n q t r₀ R ≤ ε`.
-/

noncomputable section

namespace StrongDesign

open BlockEquilibration Real

variable {n : ℕ} {q : ℝ}

/-- The bound of `abs_matchAvg_schedKernel_sub_le`, as a multiple of the stationary weight. -/
def layerErr (n : ℕ) (q : ℝ) (t r₀ R : ℕ) : ℝ :=
  4 * ((1 + 13 * (2 * (1 / (q ^ 2 + 1) + (16 * r₀ : ℕ) / (n - (16 * r₀ : ℕ)))) ^ (t - 1)) ^ (2 * r₀) - 1 +
      t * (1 / 4) ^ (2 * r₀) + (1 / 2) ^ (n - 2 * r₀)) +
    (1 + 7 * n + exp (7 * n * (1 - pPrime q / 4) ^ R)) * (9 / 10) ^ r₀

theorem one_ninth_le_pPrime (hq : 2 ≤ q) : 1 / 9 ≤ pPrime q := by
  have h1 : 1 / 3 ≤ (q - 1) / (q + 1) := by
    rw [le_div_iff₀ (by linarith only [hq])]
    linarith only [hq]
  have h2 := pow_le_pow_left₀ (by norm_num) h1 2
  unfold pPrime
  linarith only [h2]

/-! ## Exponentials -/

private theorem exp_le_one_add {z : ℝ} (h0 : 0 ≤ z) (h : z ≤ 1 / 2) : exp z ≤ 1 + 2 * z := by
  have h1 := Real.add_one_le_exp (-z)
  have h2 : exp z * (1 - z) ≤ 1 :=
    calc exp z * (1 - z) ≤ exp z * exp (-z) :=
          mul_le_mul_of_nonneg_left (by linarith only [h1]) (Real.exp_pos z).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 : 1 ≤ (1 + 2 * z) * (1 - z) := by nlinarith only [mul_nonneg h0 (sub_nonneg.2 h)]
  exact le_of_mul_le_mul_right (h2.trans h3) (by linarith only [h])

private theorem one_sub_pow_le_exp {a x : ℝ} {j : ℕ} (ha : a ≤ 1) (h : x ≤ a * j) : (1 - a) ^ j ≤ exp (-x) := by
  calc (1 - a) ^ j ≤ exp (-a) ^ j := pow_le_pow_left₀ (sub_nonneg.2 ha) (Real.one_sub_le_exp_neg a) j
    _ = exp (-(a * j)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ exp (-x) := Real.exp_le_exp.2 (neg_le_neg h)

/-! ## The choice of the parameters -/

/-- The hypothesis on `n` forces `log (n/ε) ≥ 14`. -/
private theorem fourteen_le_log (hq : 2 ≤ q) (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h1 : 40000 * q ^ 2 * log (n / ε) ≤ n) : 14 ≤ log (n / ε) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hle : log n ≤ log (n / ε) := Real.log_le_log hn0 (le_div_self hn0.le hε hε1)
  have hQ : 4 ≤ q ^ 2 := by nlinarith only [hq]
  have hN : ∀ c : ℝ, 0 ≤ c → c ≤ log (n / ε) → 160000 * c ≤ n := fun c hc h => by
    have h2 := mul_le_mul hQ h hc (sq_nonneg q)
    linarith only [h2, h1]
  have hexp : ∀ m : ℕ, (2.72 : ℝ) ^ m ≤ n → (m : ℝ) ≤ log (n / ε) := fun m h => by
    refine le_trans ?_ hle
    rw [Real.le_log_iff_exp_le hn0]
    calc exp (m : ℝ) = exp 1 ^ m := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 2.72 ^ m := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) m
      _ ≤ n := h
  have h0 : 0.69 ≤ log (n / ε) := by
    linarith only [Real.log_le_log two_pos hn', hle, Real.log_two_gt_d9]
  have h11 : (11 : ℝ) ≤ log (n / ε) := by
    exact_mod_cast hexp 11 (le_trans (by norm_num) (hN 0.69 (by norm_num) h0))
  exact_mod_cast hexp 14 (le_trans (by norm_num) (hN 11 (by norm_num) h11))

/-- The number `r₀`, with `P = Q E`. -/
private theorem exists_radius {N P E : ℝ} (hE : 14 ≤ E) (hP : 4 * E ≤ P) (hN : 40000 * P ≤ N) :
    ∃ r : ℕ, 25 * E ≤ r ∧ N / (50 * P) ≤ r ∧ r ≤ N / (50 * P) + 26 * E ∧ 1800 * (r : ℝ) ≤ N := by
  have hP0 : 0 < P := by linarith only [hE, hP]
  have hN0 : 0 < N := by linarith only [hP0, hN]
  obtain ⟨a, ha⟩ : ∃ a, N / (50 * P) = a := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [← ha]
    positivity
  have haP : a * (50 * P) = N := by
    rw [← ha]
    exact div_mul_cancel₀ _ (by positivity)
  have ha1 : 2800 * a ≤ N := by
    have h := mul_le_mul_of_nonneg_left (show 56 ≤ P by linarith only [hE, hP]) ha0
    linarith only [h, haP]
  have f1 : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le ha0
  have f2 : a < ⌊a⌋₊ + 1 := Nat.lt_floor_add_one a
  have f3 : (0 : ℝ) ≤ ⌊a⌋₊ := Nat.cast_nonneg _
  have c1 : 25 * E ≤ ⌈25 * E⌉₊ := Nat.le_ceil _
  have c2 : (⌈25 * E⌉₊ : ℝ) < 25 * E + 1 := Nat.ceil_lt_add_one (by linarith only [hE])
  refine ⟨⌊a⌋₊ + ⌈25 * E⌉₊, ?_⟩
  rw [ha, Nat.cast_add]
  exact ⟨by linarith only [f3, c1], by linarith only [f2, c1, hE], by linarith only [f1, c2, hE],
    by linarith only [f1, c2, ha1, hE, hP, hN]⟩

/-- The effect of the size of the set on the rate of one layer. -/
private theorem cross_le {Q E N r : ℝ} (hQ : 4 ≤ Q) (hE : 14 ≤ E) (hN : 40000 * (Q * E) ≤ N) (h0 : 0 ≤ r)
    (h1 : 1800 * r ≤ N) (h2 : r ≤ N / (50 * (Q * E)) + 26 * E) :
    (Q + 1) * (16 * r) ≤ (81 / 200 / E + 526 * (Q * E) / N) * (N - 16 * r) := by
  have hE0 : 0 < E := by linarith only [hE]
  have hQ0 : 0 < Q := by linarith only [hQ]
  have hP0 : 0 < Q * E := mul_pos hQ0 hE0
  have hN0 : 0 < N := by linarith only [hP0, hN]
  obtain ⟨a, ha⟩ : ∃ a, N / (50 * (Q * E)) = a := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, N / E = y := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, 81 / 200 / E + 526 * (Q * E) / N = β := ⟨_, rfl⟩
  have haP : a * (50 * (Q * E)) = N := by
    rw [← ha]
    exact div_mul_cancel₀ _ (by positivity)
  have hyE : y * E = N := by
    rw [← hy]
    exact div_mul_cancel₀ _ hE0.ne'
  have hy0 : 0 ≤ y := by
    rw [← hy]
    positivity
  have hβ0 : 0 ≤ β := by
    rw [← hβ]
    positivity
  have hβN : β * N = 81 / 200 * y + 526 * (Q * E) := by
    rw [← hβ, add_mul, div_mul_cancel₀ _ hN0.ne', ← hy]
    ring
  have hay : 20 * Q * a = 2 / 5 * y := by
    refine mul_right_cancel₀ hE0.ne' ?_
    linarith only [haP, hyE]
  rw [ha] at h2
  rw [hβ]
  have s1 : (Q + 1) * (16 * r) ≤ 20 * Q * r := by
    have h := mul_le_mul_of_nonneg_right hQ h0
    linarith only [h]
  have s2 : 20 * Q * r ≤ 20 * Q * (a + 26 * E) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have s3 : β * (16 * r) ≤ β * (N / 100) := mul_le_mul_of_nonneg_left (by linarith only [h1, hN0]) hβ0
  linarith only [s1, s2, s3, hay, hβN, hy0, hP0]

/-- `s ≥ E/L + X` layers of rate at most `(2/(Q + 1)) (1 + β)`. -/
private theorem rate_pow_le {Q β E L X d : ℝ} {s : ℕ} (hQ : 4 ≤ Q) (hL : log ((Q + 1) / 2) = L) (hL0 : 0 < L)
    (hs : E / L + X ≤ s) (hsβ : s * β ≤ 3 / 4 + L * X) (hd0 : 0 ≤ d) (hd : (Q + 1) * d ≤ β) :
    (2 * (1 / (Q + 1) + d)) ^ s ≤ exp (-E + 3 / 4) := by
  have hQ0 : 0 < Q := by linarith only [hQ]
  have hQ1 : 0 < Q + 1 := by linarith only [hQ]
  have hL' : exp L = (Q + 1) / 2 := by rw [← hL, Real.exp_log (by positivity)]
  have hi : 1 / (Q + 1) * (Q + 1) = 1 := div_mul_cancel₀ _ hQ1.ne'
  have hb : 2 * (1 / (Q + 1) + d) ≤ exp (β - L) := by
    calc 2 * (1 / (Q + 1) + d) = 2 * (1 / (Q + 1)) + 2 * d * 1 := by ring
      _ = 2 * (1 / (Q + 1)) + 2 * d * (1 / (Q + 1) * (Q + 1)) := by rw [hi]
      _ = (1 + (Q + 1) * d) * (2 * (1 / (Q + 1))) := by ring
      _ ≤ exp β * (2 * (1 / (Q + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith only [hd, Real.add_one_le_exp β]) (by positivity)
      _ = exp β * 2 / (Q + 1) := by ring
      _ = exp (β - L) := by rw [Real.exp_sub, hL', div_div_eq_mul_div]
  have hsL : E + X * L ≤ s * L := by
    have h := mul_le_mul_of_nonneg_right hs hL0.le
    rwa [add_mul, div_mul_cancel₀ _ hL0.ne'] at h
  calc (2 * (1 / (Q + 1) + d)) ^ s ≤ exp (β - L) ^ s := pow_le_pow_left₀ (by positivity) hb s
    _ = exp (s * (β - L)) := (Real.exp_nat_mul _ _).symm
    _ ≤ exp (-E + 3 / 4) := Real.exp_le_exp.2 (by linarith only [hsL, hsβ])

/-! ## The four terms of the error -/

/-- The bound on `layerErr` from the bounds on its parts, with `δ = ε/n = exp (-E)`. -/
private theorem layerErr_le_of {ε E δ : ℝ} {s r R : ℕ} (hε1 : ε ≤ 1) (hE : 14 ≤ E) (hN : 160000 * E ≤ n)
    (hδ : exp (-E) = δ) (hδn : δ * n = ε) (hs : (s : ℝ) ≤ 9 / 5 * E) (h1 : 25 * E ≤ r) (h2 : 1800 * (r : ℝ) ≤ n)
    (hw : (2 * (1 / (q ^ 2 + 1) + (16 * r : ℕ) / (n - (16 * r : ℕ)))) ^ s ≤ 3 * δ)
    (hR : 7 * n * (1 - pPrime q / 4) ^ R ≤ r / 20) : layerErr n q (s + 1) r R ≤ ε := by
  have hN0 : (2240000 : ℝ) ≤ n := by linarith only [hE, hN]
  have hδ0 : 0 < δ := by
    rw [← hδ]
    exact Real.exp_pos _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hδε : 2240000 * δ ≤ ε := by
    have h := mul_le_mul_of_nonneg_left hN0 hδ0.le
    linarith only [h, hδn]
  have hrδ : 1800 * (r * δ) ≤ ε := by
    have h := mul_le_mul_of_nonneg_left h2 hδ0.le
    linarith only [h, hδn]
  have hw0 : 0 ≤ (2 * (1 / (q ^ 2 + 1) + (16 * r : ℕ) / (n - (16 * r : ℕ)))) ^ s := by
    have hD : (0 : ℝ) ≤ n - (16 * r : ℕ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith only [h2, hr0]
    exact pow_nonneg (mul_nonneg two_pos.le (add_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) hD))) s
  unfold layerErr
  rw [Nat.add_sub_cancel]
  generalize (2 * (1 / (q ^ 2 + 1) + (16 * r : ℕ) / (n - (16 * r : ℕ)))) ^ s = w at hw hw0 ⊢
  -- the contracting layers
  have t1 : (1 + 13 * w) ^ (2 * r) ≤ 1 + 156 * (r * δ) := by
    calc (1 + 13 * w) ^ (2 * r) ≤ exp (39 * δ) ^ (2 * r) :=
          pow_le_pow_left₀ (by linarith only [hw0]) (by linarith only [hw, Real.add_one_le_exp (39 * δ)]) _
      _ = exp (78 * (r * δ)) := by
          rw [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat]
          congr 1
          ring
      _ ≤ 1 + 2 * (78 * (r * δ)) :=
          exp_le_one_add (mul_nonneg (by norm_num) (mul_nonneg hr0 hδ0.le)) (by linarith only [hrδ, hε1])
      _ = _ := by ring
  -- the large sets in the contracting layers
  have hEδ : E * δ ≤ 1 := by
    rw [← hδ]
    calc E * exp (-E) ≤ exp E * exp (-E) :=
          mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp E]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have t2 : ((s + 1 : ℕ) : ℝ) * (1 / 4) ^ (2 * r) ≤ 2 * δ := by
    have h2E : exp (-(2 * E)) = δ * δ := by
      rw [← hδ, ← Real.exp_add]
      congr 1
      ring
    have h4 : (1 / 4 : ℝ) ^ (2 * r) ≤ δ * δ := by
      have h : 2 * E ≤ 3 / 4 * ((2 * r : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        linarith only [h1, hE]
      have h5 := one_sub_pow_le_exp (by norm_num) h
      rwa [h2E, show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] at h5
    have h6 : ((s + 1 : ℕ) : ℝ) ≤ 2 * E := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [hs, hE]
    calc ((s + 1 : ℕ) : ℝ) * (1 / 4) ^ (2 * r) ≤ 2 * E * (δ * δ) :=
          mul_le_mul h6 h4 (by positivity) (by linarith only [hE])
      _ = 2 * (E * δ) * δ := by ring
      _ ≤ 2 * δ := mul_le_mul_of_nonneg_right (by linarith only [hEδ]) hδ0.le
  -- the giant part
  have t3 : (1 / 2 : ℝ) ^ (n - 2 * r) ≤ δ := by
    have h2r : 2 * r ≤ n := by exact_mod_cast (show (2 : ℝ) * r ≤ n by linarith only [h2, hr0])
    have h : E ≤ 1 / 2 * ((n - 2 * r : ℕ) : ℝ) := by
      rw [Nat.cast_sub h2r, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [hN, h2, hr0, hE]
    have h5 := one_sub_pow_le_exp (by norm_num) h
    rwa [hδ, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h5
  -- the burn-in
  have h16 : exp (-(E / 4)) ≤ 1 / 16 := by
    have h : (16 : ℝ) ≤ exp (E / 4) := by
      calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
        _ ≤ exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 3
        _ = exp 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ exp (E / 4) := Real.exp_le_exp.2 (by linarith only [hE])
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h
  have h9 : exp (r / 20) * (9 / 10) ^ r ≤ δ / 16 := by
    have h : (9 / 10 : ℝ) ^ r ≤ exp (-(1 / 10 * r)) := by
      have h5 := one_sub_pow_le_exp (by norm_num) (le_refl (1 / 10 * (r : ℝ)))
      rwa [show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num] at h5
    calc exp (r / 20) * (9 / 10) ^ r ≤ exp (r / 20) * exp (-(1 / 10 * r)) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = exp (r / 20 + -(1 / 10 * r)) := (Real.exp_add _ _).symm
      _ ≤ exp (-E + -(E / 4)) := Real.exp_le_exp.2 (by linarith only [h1])
      _ = δ * exp (-(E / 4)) := by rw [Real.exp_add, hδ]
      _ ≤ δ * (1 / 16) := mul_le_mul_of_nonneg_left h16 hδ0.le
      _ = δ / 16 := by ring
  have t4 : (1 + 7 * n + exp (7 * n * (1 - pPrime q / 4) ^ R)) * (9 / 10) ^ r ≤ ε / 2 := by
    have h5 := Real.exp_le_exp.2 hR
    have hG : 1 ≤ exp (r / 20) := Real.one_le_exp (by positivity)
    have h7 := mul_le_mul_of_nonneg_left hG (show (0 : ℝ) ≤ 8 * n - 1 by linarith only [hN0])
    calc (1 + 7 * n + exp (7 * n * (1 - pPrime q / 4) ^ R)) * (9 / 10) ^ r
        ≤ 8 * n * exp (r / 20) * (9 / 10) ^ r :=
          mul_le_mul_of_nonneg_right (by linarith only [h5, h7, hN0]) (by positivity)
      _ = 8 * n * (exp (r / 20) * (9 / 10) ^ r) := by ring
      _ ≤ 8 * n * (δ / 16) := mul_le_mul_of_nonneg_left h9 (by positivity)
      _ = δ * n / 2 := by ring
      _ = ε / 2 := by rw [hδn]
  linarith only [t1, t2, t3, t4, hrδ, hδε, hδ0]

/-! ## The theorem -/

/-- **The parameters.** The depth of `RelativeDesignMatchingsSharp` is enough for `layerErr n q t r₀ R ≤ ε`. -/
theorem exists_layerErr_le {T : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hn : 2 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h1 : 40000 * q ^ 2 * log (n / ε) ≤ n)
    (h2 : log (n / ε) / log ((q ^ 2 + 1) / 2) + 36 * log (8000 * q ^ 2 * log (n / ε)) +
      2000 * q ^ 2 * log (n / ε) ^ 2 / n ≤ T) :
    ∃ t r₀ R : ℕ, 1 ≤ t ∧ 21 * r₀ ≤ n ∧ 20 * (q ^ 2 + 1) * (16 * r₀ : ℕ) ≤ n - (16 * r₀ : ℕ) ∧
      T = R + 1 + (t + 1) ∧ layerErr n q t r₀ R ≤ ε := by
  have hE := fourteen_le_log hq hn hε hε1 h1
  have hQ : 4 ≤ q ^ 2 := by nlinarith only [hq]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hδ : exp (-log (n / ε)) = ε / n := by rw [Real.exp_neg, Real.exp_log (div_pos hn0 hε), inv_div]
  obtain ⟨L, hL⟩ : ∃ L, log ((q ^ 2 + 1) / 2) = L := ⟨_, rfl⟩
  rw [hL] at h2
  generalize log (n / ε) = E at h1 h2 hE hδ
  have hE0 : 0 < E := by linarith only [hE]
  have hQ0 : 0 < q ^ 2 := by linarith only [hQ]
  have hP : 4 * E ≤ q ^ 2 * E := mul_le_mul_of_nonneg_right hQ hE0.le
  have hN : 40000 * (q ^ 2 * E) ≤ n := by linarith only [h1]
  -- `L ≥ 3/5`
  have hL35 : 3 / 5 ≤ L := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < (q ^ 2 + 1) / 2 by positivity)
    have h' : ((q ^ 2 + 1) / 2)⁻¹ ≤ 2 / 5 := by
      rw [inv_div, div_le_iff₀ (by positivity)]
      linarith only [hQ]
    linarith only [h, h', hL]
  have hL0 : 0 < L := by linarith only [hL35]
  have hEL : E / L ≤ 5 / 3 * E := by
    rw [div_le_iff₀ hL0]
    have h := mul_le_mul_of_nonneg_left hL35 hE0.le
    linarith only [h]
  -- the numbers `Y = Q E²/n` and `X = 2000 Y`
  obtain ⟨Y, hY⟩ : ∃ Y, q ^ 2 * E ^ 2 / n = Y := ⟨_, rfl⟩
  have hX : 2000 * q ^ 2 * E ^ 2 / n = 2000 * Y := by
    rw [← hY]
    ring
  have hY0 : 0 ≤ Y := by
    rw [← hY]
    positivity
  have hYE : 40000 * Y ≤ E := by
    have h : Y ≤ E / 40000 := by
      rw [← hY, div_le_iff₀ hn0]
      have h := mul_le_mul_of_nonneg_left hN hE0.le
      linarith only [h]
    linarith only [h]
  rw [hX] at h2
  -- the number of contracting layers
  obtain ⟨s, hs⟩ : ∃ s : ℕ, ⌈E / L + 2000 * Y⌉₊ = s := ⟨_, rfl⟩
  have hs1 : E / L + 2000 * Y ≤ s := by
    rw [← hs]
    exact Nat.le_ceil _
  have hs2 : (s : ℝ) < E / L + 2000 * Y + 1 := by
    rw [← hs]
    exact Nat.ceil_lt_add_one (by positivity)
  have hs3 : (s : ℝ) ≤ 9 / 5 * E := by linarith only [hs2, hEL, hYE, hE]
  -- the number of burn-in layers
  have hV : 1 ≤ 7000 * q ^ 2 * E := by linarith only [hP, hE]
  have hV0 : 0 < 7000 * q ^ 2 * E := by linarith only [hV]
  have hW : 1 / 8 + log (7000 * q ^ 2 * E) ≤ log (8000 * q ^ 2 * E) := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 8 / 7 by norm_num)
    have h' : (1 : ℝ) - (8 / 7)⁻¹ = 1 / 8 := by norm_num
    rw [show 8000 * q ^ 2 * E = 8 / 7 * (7000 * q ^ 2 * E) by ring, Real.log_mul (by norm_num) hV0.ne']
    linarith only [h, h']
  have hlogV : 0 ≤ log (7000 * q ^ 2 * E) := Real.log_nonneg hV
  have hsT : s + 3 ≤ T := by
    have h : (s : ℝ) + 3 ≤ T := by linarith only [hs2, h2, hW, hlogV]
    exact_mod_cast h
  obtain ⟨R, hR⟩ := Nat.exists_eq_add_of_le hsT
  have hRlog : 36 * log (7000 * q ^ 2 * E) ≤ R := by
    have h : (T : ℝ) = s + 3 + R := by exact_mod_cast hR
    linarith only [h, hs2, h2, hW]
  -- the number of sites outside the giant part
  obtain ⟨r, r1, r2, r3, r4⟩ := exists_radius hE hP hN
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hm : ((16 * r : ℕ) : ℝ) = 16 * r := by rw [Nat.cast_mul, Nat.cast_ofNat]
  have hD : (0 : ℝ) < n - (16 * r : ℕ) := by
    rw [hm]
    linarith only [r4, hr0, hn0]
  have hcross := cross_le hQ hE hN hr0 r4 r3
  rw [← hm] at hcross
  obtain ⟨β, hβ⟩ : ∃ β, 81 / 200 / E + 526 * (q ^ 2 * E) / n = β := ⟨_, rfl⟩
  have hβ20 : β ≤ 1 / 20 := by
    have a1 : 81 / 200 / E ≤ 3 / 100 := by
      rw [div_le_iff₀ hE0]
      linarith only [hE]
    have a2 : 526 * (q ^ 2 * E) / n ≤ 1 / 50 := by
      rw [div_le_iff₀ hn0]
      linarith only [hN, hn0]
    linarith only [a1, a2, hβ]
  have hsβ : s * β ≤ 3 / 4 + L * (2000 * Y) := by
    have hβ0 : 0 ≤ β := by
      rw [← hβ]
      positivity
    have a1 : s * β ≤ 9 / 5 * E * β := mul_le_mul_of_nonneg_right hs3 hβ0
    have a2 : 9 / 5 * E * β = 729 / 1000 + 4734 / 5 * Y := by
      calc 9 / 5 * E * β = 9 / 5 * (81 / 200 / E * E) + 4734 / 5 * (q ^ 2 * E ^ 2 / n) := by
            rw [← hβ]
            ring
        _ = 729 / 1000 + 4734 / 5 * Y := by
            rw [div_mul_cancel₀ _ hE0.ne', hY]
            ring
    have a3 := mul_le_mul_of_nonneg_right hL35 hY0
    linarith only [a1, a2, a3, hY0]
  rw [hβ] at hcross
  refine ⟨s + 1, r, R, by omega, ?_, ?_, by omega, ?_⟩
  · have h : (21 : ℝ) * r ≤ n := by linarith only [r4, hr0]
    exact_mod_cast h
  · have h := mul_le_mul_of_nonneg_right hβ20 hD.le
    linarith only [h, hcross]
  · refine layerErr_le_of (E := E) (δ := ε / n) hε1 hE (by linarith only [hP, hN]) hδ (div_mul_cancel₀ _ hn0.ne') hs3
      r1 r4 ?_ ?_
    · have hd : (q ^ 2 + 1) * ((16 * r : ℕ) / (n - (16 * r : ℕ))) ≤ β := by
        calc (q ^ 2 + 1) * ((16 * r : ℕ) / (n - (16 * r : ℕ)))
            = (q ^ 2 + 1) * (16 * r : ℕ) / (n - (16 * r : ℕ)) := (mul_div_assoc _ _ _).symm
          _ ≤ β := (div_le_iff₀ hD).2 hcross
      refine (rate_pow_le hQ hL hL0 hs1 hsβ (div_nonneg (Nat.cast_nonneg _) hD.le) hd).trans ?_
      have h3 : exp (3 / 4) ≤ 3 := by
        have h := Real.exp_le_exp.2 (show (3 / 4 : ℝ) ≤ 1 by norm_num)
        linarith only [h, Real.exp_one_lt_d9]
      calc exp (-E + 3 / 4) = ε / n * exp (3 / 4) := by rw [Real.exp_add, hδ]
        _ ≤ ε / n * 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 3 * (ε / n) := mul_comm _ _
    · have hγ := one_ninth_le_pPrime hq
      have hγ1 := pPrime_le_one (show 1 < q by linarith only [hq])
      have hρ : (1 - pPrime q / 4) ^ R ≤ (7000 * q ^ 2 * E)⁻¹ := by
        have h : log (7000 * q ^ 2 * E) ≤ pPrime q / 4 * R := by
          have h' := mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg R : (0 : ℝ) ≤ R)
          linarith only [h', hRlog]
        refine (one_sub_pow_le_exp (by linarith only [hγ1]) h).trans (le_of_eq ?_)
        rw [Real.exp_neg, Real.exp_log hV0]
      calc 7 * n * (1 - pPrime q / 4) ^ R ≤ 7 * n * (7000 * q ^ 2 * E)⁻¹ :=
            mul_le_mul_of_nonneg_left hρ (by positivity)
        _ = n / (50 * (q ^ 2 * E)) / 20 := by ring
        _ ≤ r / 20 := by linarith only [r2]

end StrongDesign

end
