import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.Parameters

/-!
# The constants that enter the number of gates through logarithms

Input of `CountBound.lean`. Notation: `ℓ = 1 + log q`, `P ≥ max 16 (8 k)`, `U = P ℓ`; the parallel
error `b` has `1/b ≤ P³`. In the application `P = 2k/θ`.

Every constant is at most `U^i q^j` with explicit `i` and `j`. A factor `q^a`, where `a = 9 M + 1`
is the size of a block, occurs only once, so the logarithms are at most `95 log U + (a + 3) log q`.
Together with `M ≤ 100 log (2k) + 6 log q` this is at most `500 ℓ² log P`.

## Main results

* `llCountBound_llM_le_add`: the block scale, with separate terms for `k` and `q`.
* `llCountBound_levLc`, `llCountBound_log_C6`: `levLc` and `log (2 C₆)` are at most `500 ℓ² log P`.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open StrongDesign SweepColour

/-! ## Bounds by powers of two numbers -/

section Powers

variable {U Q x y : ℝ} {i j i' j' m n : ℕ}

/-- `0 ≤ x ≤ U^i Q^j`. -/
private def Pw (U Q : ℝ) (i j : ℕ) (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ U ^ i * Q ^ j

private theorem pw_mono (hB : 16 ≤ U ∧ 1 ≤ Q) (h : Pw U Q i j x) (hi : i ≤ m := by omega)
    (hj : j ≤ n := by omega) : Pw U Q m n x := by
  have hU : 1 ≤ U := by linarith only [hB.1]
  have h1 : U ^ i * Q ^ j ≤ U ^ m * Q ^ n :=
    mul_le_mul (pow_le_pow_right₀ hU hi) (pow_le_pow_right₀ hB.2 hj)
      (pow_nonneg (by linarith only [hB.2]) j) (pow_nonneg (by linarith only [hU]) m)
  exact ⟨h.1, h.2.trans h1⟩

private theorem pw_of_le (h0 : 0 ≤ x) (h : x ≤ U ^ i) : Pw U Q i 0 x := by
  refine ⟨h0, ?_⟩
  rw [pow_zero, mul_one]
  exact h

private theorem pw_le (h : Pw U Q i 0 x) : x ≤ U ^ i := by
  have h1 := h.2
  rw [pow_zero, mul_one] at h1
  exact h1

private theorem pw_const (hB : 16 ≤ U ∧ 1 ≤ Q) (h0 : 0 ≤ x) (h : x ≤ 16 ^ i) : Pw U Q i 0 x :=
  pw_of_le h0 (h.trans (pow_le_pow_left₀ (by norm_num) hB.1 i))

private theorem pw_one (hB : 16 ≤ U ∧ 1 ≤ Q) : Pw U Q 0 0 1 :=
  pw_const hB zero_le_one (by norm_num)

private theorem pw_two (hB : 16 ≤ U ∧ 1 ≤ Q) : Pw U Q 1 0 2 :=
  pw_const hB (by norm_num) (by norm_num)

private theorem pw_four (hB : 16 ≤ U ∧ 1 ≤ Q) : Pw U Q 1 0 4 :=
  pw_const hB (by norm_num) (by norm_num)

private theorem pw_add (hB : 16 ≤ U ∧ 1 ≤ Q) (hx : Pw U Q i j x) (hy : Pw U Q i' j' y)
    (hi : i < m := by omega) (hi' : i' < m := by omega) (hj : j ≤ n := by omega)
    (hj' : j' ≤ n := by omega) : Pw U Q m n (x + y) := by
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  have h1 : Pw U Q p n x := pw_mono hB hx (by omega) hj
  have h2 : Pw U Q p n y := pw_mono hB hy (by omega) hj'
  have hz : 0 ≤ U ^ p * Q ^ n := h1.1.trans h1.2
  have h3 := mul_le_mul_of_nonneg_right hB.1 hz
  refine ⟨add_nonneg hx.1 hy.1, ?_⟩
  calc x + y ≤ U ^ p * Q ^ n + U ^ p * Q ^ n := add_le_add h1.2 h2.2
    _ ≤ U * (U ^ p * Q ^ n) := by linarith only [h3, hz]
    _ = U ^ (p + 1) * Q ^ n := by ring

private theorem pw_mul (hB : 16 ≤ U ∧ 1 ≤ Q) (hx : Pw U Q i j x) (hy : Pw U Q i' j' y)
    (hi : i + i' ≤ m := by omega) (hj : j + j' ≤ n := by omega) : Pw U Q m n (x * y) := by
  have h1 : x * y ≤ U ^ (i + i') * Q ^ (j + j') := by
    calc x * y ≤ U ^ i * Q ^ j * (U ^ i' * Q ^ j') :=
          mul_le_mul hx.2 hy.2 hy.1 (hx.1.trans hx.2)
      _ = U ^ (i + i') * Q ^ (j + j') := by ring
  have h2 : Pw U Q (i + i') (j + j') (x * y) := ⟨mul_nonneg hx.1 hy.1, h1⟩
  exact pw_mono hB h2 hi hj

private theorem pw_div (hB : 16 ≤ U ∧ 1 ≤ Q) (hx : Pw U Q i j x) (hy : Pw U Q i' j' (1 / y))
    (hi : i + i' ≤ m := by omega) (hj : j + j' ≤ n := by omega) : Pw U Q m n (x / y) := by
  rw [div_eq_mul_one_div]
  exact pw_mul hB hx hy hi hj

private theorem pw_pow (hB : 16 ≤ U ∧ 1 ≤ Q) (hx : Pw U Q i 0 x) (t : ℕ)
    (hi : i * t ≤ m := by omega) : Pw U Q m 0 (x ^ t) := by
  have h1 := pow_le_pow_left₀ hx.1 (pw_le hx) t
  rw [← pow_mul] at h1
  have h2 : Pw U Q (i * t) 0 (x ^ t) := pw_of_le (pow_nonneg hx.1 t) h1
  exact pw_mono hB h2 hi le_rfl

private theorem pw_max (hx : Pw U Q i j x) (hy : Pw U Q i j y) : Pw U Q i j (max x y) :=
  ⟨hx.1.trans (le_max_left _ _), max_le hx.2 hy.2⟩

private theorem pw_log (hB : 16 ≤ U ∧ 1 ≤ Q) (h0 : 0 < x) (h : Pw U Q i j x) :
    Real.log x ≤ i * Real.log U + j * Real.log Q := by
  have hU : 0 < U := by linarith only [hB.1]
  have hQ : 0 < Q := by linarith only [hB.2]
  have h1 := Real.log_le_log h0 h.2
  rw [Real.log_mul (pow_pos hU i).ne' (pow_pos hQ j).ne', Real.log_pow, Real.log_pow] at h1
  exact h1

end Powers

/-! ## The constants of the recursion by powers -/

/-- The factor of the load of one site, and `2/(1 - λ)`. -/
private theorem lam_facts {x : ℝ} (h : x ≤ 9 / 10) :
    (0 ≤ 2 / (1 - x) ∧ 2 / (1 - x) ≤ 20) ∧
      (0 ≤ 4 / (1 - x) + 4 / (1 - √x) ^ 3 ∧ 4 / (1 - x) + 4 / (1 - √x) ^ 3 ≤ 32040) := by
  have h1 : 0 < 1 - x := by linarith only [h]
  have h2 : √x ≤ 19 / 20 := Real.sqrt_le_iff.2 ⟨by norm_num, h.trans (by norm_num)⟩
  have h3 : (1 / 20 : ℝ) ≤ 1 - √x := by linarith only [h2]
  have h4 : 0 < (1 - √x) ^ 3 := pow_pos (by linarith only [h3]) 3
  have h5 : (1 / 8000 : ℝ) ≤ (1 - √x) ^ 3 := by
    calc (1 / 8000 : ℝ) = (1 / 20) ^ 3 := by norm_num
      _ ≤ (1 - √x) ^ 3 := pow_le_pow_left₀ (by norm_num) h3 3
  have h6 : 4 / (1 - x) ≤ 40 := by
    rw [div_le_iff₀ h1]
    linarith only [h]
  have h7 : 4 / (1 - √x) ^ 3 ≤ 32000 := by
    rw [div_le_iff₀ h4]
    generalize (1 - √x) ^ 3 = z at h5 ⊢
    linarith only [h5]
  refine ⟨⟨div_nonneg (by norm_num) h1.le, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [div_le_iff₀ h1]
    linarith only [h]
  · exact add_nonneg (div_nonneg (by norm_num) h1.le) (div_nonneg (by norm_num) h4.le)
  · linarith only [h6, h7]

private theorem countConst_facts {x : ℝ} (h : x ≤ 9 / 10) :
    0 ≤ SetChain.countConst x ∧ SetChain.countConst x ≤ 3 * 10 ^ 6 := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := lam_facts h
  unfold SetChain.countConst
  have h5 : 0 ≤ 4 * (2 / (1 - x) + 1) := by linarith only [h1]
  have h6 : 4 * (2 / (1 - x) + 1) ≤ 84 := by linarith only [h2]
  refine ⟨add_nonneg h1 (mul_nonneg h5 h3), ?_⟩
  calc 2 / (1 - x) + 4 * (2 / (1 - x) + 1) * (4 / (1 - x) + 4 / (1 - √x) ^ 3) ≤ 20 + 84 * 32040 :=
        add_le_add h2 (mul_le_mul h6 h4 h3 (by norm_num))
    _ ≤ 3 * 10 ^ 6 := by norm_num

/-- Bounds by powers of `U` for the fields of a record and for `1/g`, `1/stepRate`. -/
private structure LlSize (d : DC) (β b₁ U Q : ℝ) : Prop where
  base : 16 ≤ U ∧ 1 ≤ Q
  valid : d.Valid
  room : Room d β b₁
  lam_le : d.lam ≤ 9 / 10
  beta_le : β ≤ Q
  cS_le : d.cS ≤ U ^ 11
  cD_le : d.cD ≤ U ^ 12
  cI_le : d.cI ≤ U ^ 3
  cH_le : d.cH ≤ U ^ 8
  jmax_le : d.jmax ≤ U ^ 3
  C₀_le : d.C₀ ≤ U ^ 9
  a_le : (d.a : ℝ) ≤ U ^ 4
  mult_le : (d.mult : ℝ) ≤ U ^ 8
  ratio_le : (1 - d.b₀ / b₁)⁻¹ ≤ U ^ 2
  ratio_le' : (1 - b₁ / β)⁻¹ ≤ U ^ 2
  gap_le : 1 / gapG d β ≤ U ^ 3
  rate_le : 1 / stepRate d β ≤ U ^ 11

section Sizes

variable {d : DC} {β b₁ U Q : ℝ}

private theorem sz_pos (S : LlSize d β b₁ U Q) :
    1 ≤ β ∧ 1 ≤ b₁ ∧ 0 < 1 - d.b₀ / b₁ ∧ 0 < 1 - b₁ / β := by
  have h1 : 1 < b₁ := S.room.one_lt_b₁ S.valid
  have h2 : b₁ < β := S.room.lt
  have h3 : 0 < b₁ := by linarith only [h1]
  have h4 : 0 < β := by linarith only [h1, h2]
  exact ⟨by linarith only [h1, h2], h1.le, sub_pos.2 ((div_lt_one h3).2 S.room.b₀_lt),
    sub_pos.2 ((div_lt_one h4).2 h2)⟩

private theorem sz_a (S : LlSize d β b₁ U Q) : Pw U Q 4 0 (d.a : ℝ) :=
  pw_of_le (Nat.cast_nonneg _) S.a_le

private theorem sz_mult (S : LlSize d β b₁ U Q) : Pw U Q 8 0 (d.mult : ℝ) :=
  pw_of_le (Nat.cast_nonneg _) S.mult_le

private theorem sz_load (S : LlSize d β b₁ U Q) : Pw U Q 9 0 (famLoad d) := by
  have h : Pw U Q 1 0 (16 : ℝ) := pw_const S.base (by norm_num) (by norm_num)
  exact pw_add S.base (sz_mult S) h

private theorem sz_beta (S : LlSize d β b₁ U Q) : Pw U Q 0 1 β := by
  refine ⟨by linarith only [(sz_pos S).1], ?_⟩
  rw [pow_zero, pow_one, one_mul]
  exact S.beta_le

private theorem sz_beta_pow (S : LlSize d β b₁ U Q) (a : ℕ) : Pw U Q 0 a (β ^ a) := by
  have h : 0 ≤ β := by linarith only [(sz_pos S).1]
  refine ⟨pow_nonneg h a, ?_⟩
  rw [pow_zero U, one_mul]
  exact pow_le_pow_left₀ h S.beta_le a

private theorem sz_b₁_pow (S : LlSize d β b₁ U Q) (a : ℕ) : Pw U Q 0 a (b₁ ^ a) := by
  have h : 0 ≤ b₁ := by linarith only [(sz_pos S).2.1]
  refine ⟨pow_nonneg h a, ?_⟩
  rw [pow_zero U, one_mul]
  exact pow_le_pow_left₀ h (S.room.lt.le.trans S.beta_le) a

private theorem sz_gap (S : LlSize d β b₁ U Q) : Pw U Q 3 0 (1 / gapG d β) :=
  pw_of_le (one_div_nonneg.2 S.room.gapG_pos.le) S.gap_le

private theorem sz_rate_pos (S : LlSize d β b₁ U Q) : 0 < stepRate d β := by
  have h1 := S.room.gapMu_pos S.valid
  obtain ⟨-, -, -, -, -, h2, -, -⟩ := S.valid.nonneg
  exact lt_min (by linarith only [h1]) (one_div_pos.2 (by linarith only [h2]))

private theorem sz_rate (S : LlSize d β b₁ U Q) : Pw U Q 11 0 (1 / stepRate d β) :=
  pw_of_le (one_div_nonneg.2 (sz_rate_pos S).le) S.rate_le

private theorem sz_site (S : LlSize d β b₁ U Q) : Pw U Q 17 0 (wSiteC d) := by
  obtain ⟨-, ⟨h1, h2⟩⟩ := lam_facts S.lam_le
  have h3 : Pw U Q 4 0 (4 / (1 - d.lam) + 4 / (1 - √d.lam) ^ 3) :=
    pw_const S.base h1 (h2.trans (by norm_num))
  have h4 : Pw U Q 13 0 (famLoad d * d.a) := pw_mul S.base (sz_load S) (sz_a S)
  unfold wSiteC
  exact pw_mul S.base h4 h3

private theorem sz_src (S : LlSize d β b₁ U Q) : Pw U Q 42 0 (max 1 (wSrcC d)) := by
  obtain ⟨h1, h2, -, -, -, -, -, -⟩ := S.valid.nonneg
  obtain ⟨h3, h4⟩ := countConst_facts S.lam_le
  have h5 : Pw U Q 6 0 (SetChain.countConst d.lam) := pw_const S.base h3 (h4.trans (by norm_num))
  have h6 : Pw U Q 15 0 (SetChain.countConst d.lam * famLoad d) := pw_mul S.base h5 (sz_load S)
  have h7 : Pw U Q 19 0 (SetChain.countConst d.lam * famLoad d * d.a) :=
    pw_mul S.base h6 (sz_a S)
  have h8 : Pw U Q 11 0 d.cS := pw_of_le h1 S.cS_le
  have h9 : Pw U Q 12 0 d.cD := pw_of_le h2.le S.cD_le
  have h10 : Pw U Q 23 0 (d.cS * d.cD) := pw_mul S.base h8 h9
  have h11 : Pw U Q 42 0 (wSrcC d) := by
    unfold wSrcC
    exact pw_mul S.base h7 h10
  have h12 : Pw U Q 42 0 (1 : ℝ) := pw_mono S.base (pw_one S.base)
  exact pw_max h12 h11

private theorem sz_cH (S : LlSize d β b₁ U Q) : Pw U Q 8 0 d.cH := by
  obtain ⟨-, -, -, h, -, -, -, -⟩ := S.valid.nonneg
  exact pw_of_le h S.cH_le

private theorem sz_C₀ (S : LlSize d β b₁ U Q) : Pw U Q 9 0 d.C₀ := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := S.valid.nonneg
  exact pw_of_le (zero_le_one.trans h) S.C₀_le

private theorem sz_geom (S : LlSize d β b₁ U Q) : Pw U Q 20 0 (geomC d b₁) := by
  obtain ⟨-, -, h, -⟩ := sz_pos S
  have h1 : Pw U Q 2 0 (1 - d.b₀ / b₁)⁻¹ := pw_of_le (inv_nonneg.2 h.le) S.ratio_le
  have h2 : Pw U Q 11 0 (d.C₀ * (1 - d.b₀ / b₁)⁻¹) := pw_mul S.base (sz_C₀ S) h1
  have h3 : Pw U Q 12 0 (d.C₀ * (1 - d.b₀ / b₁)⁻¹ + 1) := pw_add S.base h2 (pw_one S.base)
  unfold geomC
  exact pw_mul S.base (sz_cH S) h3

/-- `(β + 1/β)/(β - b₁) ≤ 2/(1 - b₁/β)`. -/
private theorem gain_ratio_le {β b₁ : ℝ} (hβ : 1 ≤ β) (hb : b₁ < β) :
    0 ≤ (β + 1 / β) / (β - b₁) ∧ (β + 1 / β) / (β - b₁) ≤ 2 * (1 - b₁ / β)⁻¹ := by
  have hβ0 : 0 < β := by linarith only [hβ]
  have h1 : 0 < β - b₁ := sub_pos.2 hb
  have h2 : 0 < 1 - b₁ / β := sub_pos.2 ((div_lt_one hβ0).2 hb)
  have h3 : 0 ≤ 1 / β := one_div_nonneg.2 hβ0.le
  have h4 : 1 / β ≤ 1 := (div_le_one hβ0).2 hβ
  have h5 : β - b₁ = (1 - b₁ / β) * β := by
    have h6 : b₁ / β * β = b₁ := div_mul_cancel₀ b₁ hβ0.ne'
    rw [sub_mul, one_mul, h6]
  have h7 : (1 - b₁ / β)⁻¹ * (β - b₁) = β := by
    rw [h5, inv_mul_cancel_left₀ h2.ne']
  refine ⟨div_nonneg (by linarith only [hβ0, h3]) h1.le, ?_⟩
  rw [div_le_iff₀ h1, mul_assoc, h7]
  linarith only [hβ, h4]

private theorem sz_size (S : LlSize d β b₁ U Q) : Pw U Q 24 1 (sizeC d β b₁) := by
  obtain ⟨hβ, -, -, h⟩ := sz_pos S
  have hβ0 : 0 < β := by linarith only [hβ]
  obtain ⟨r0, r1⟩ := gain_ratio_le hβ S.room.lt
  have h1 : Pw U Q 2 0 (1 - b₁ / β)⁻¹ := pw_of_le (inv_nonneg.2 h.le) S.ratio_le'
  have h2 : Pw U Q 3 0 (2 * (1 - b₁ / β)⁻¹) := pw_mul S.base (pw_two S.base) h1
  have h3 : Pw U Q 3 0 ((β + 1 / β) / (β - b₁)) := ⟨r0, r1.trans h2.2⟩
  have h4 : Pw U Q 4 0 (1 + (β + 1 / β) / (β - b₁)) := pw_add S.base (pw_one S.base) h3
  have h5 : Pw U Q 13 0 (d.C₀ * (1 + (β + 1 / β) / (β - b₁))) := pw_mul S.base (sz_C₀ S) h4
  have h6 : Pw U Q 14 0 (d.C₀ * (1 + (β + 1 / β) / (β - b₁)) + 1) :=
    pw_add S.base h5 (pw_one S.base)
  have h7 : Pw U Q 22 0 (d.cH * (d.C₀ * (1 + (β + 1 / β) / (β - b₁)) + 1)) :=
    pw_mul S.base (sz_cH S) h6
  have h8 : Pw U Q 0 1 (Fb β) := by
    have e1 : 1 / β ≤ 1 := (div_le_one hβ0).2 hβ
    have e2 : 0 ≤ 1 / β := one_div_nonneg.2 hβ0.le
    have e3 : Fb β ≤ β := by
      unfold Fb
      linarith only [e2]
    refine ⟨?_, e3.trans (sz_beta S).2⟩
    unfold Fb
    linarith only [e1, hβ]
  have h9 : Pw U Q 1 1 (2 * Fb β) := pw_mul S.base (pw_two S.base) h8
  have h10 : Pw U Q 23 1 (d.cH * (d.C₀ * (1 + (β + 1 / β) / (β - b₁)) + 1) + 2 * Fb β) :=
    pw_add S.base h7 h9
  unfold sizeC
  exact pw_add S.base h10 (sz_beta S)

private theorem sz_cI (S : LlSize d β b₁ U Q) : Pw U Q 3 0 d.cI := by
  obtain ⟨-, -, h, -, -, -, -, -⟩ := S.valid.nonneg
  exact pw_of_le h S.cI_le

private theorem sz_exit (S : LlSize d β b₁ U Q) : Pw U Q 26 2 (exitC d β b₁) := by
  obtain ⟨h1, -, -, -, -, -, -, -⟩ := S.valid.nonneg
  have hl0 := S.valid.lam_pos
  have hl1 := S.valid.lam_lt
  have h2 : Pw U Q 24 2 (sizeC d β b₁ * β) := pw_mul S.base (sz_size S) (sz_beta S)
  have h3 : Pw U Q 25 2 (sizeC d β b₁ + sizeC d β b₁ * β) := pw_add S.base (sz_size S) h2
  have h4 : Pw U Q 0 0 (d.lam / 2) := by
    refine pw_const S.base (by linarith only [hl0]) ?_
    rw [pow_zero]
    linarith only [hl1]
  have h5 : Pw U Q 25 2 (d.lam / 2 * (sizeC d β b₁ + sizeC d β b₁ * β)) := pw_mul S.base h4 h3
  have h6 : Pw U Q 11 0 d.cS := pw_of_le h1 S.cS_le
  have h7 : Pw U Q 12 0 (4 * d.cS) := pw_mul S.base (pw_four S.base) h6
  have h8 : Pw U Q 15 0 (4 * d.cS * d.cI) := pw_mul S.base h7 (sz_cI S)
  unfold exitC
  exact pw_add S.base h5 h8

private theorem sz_stopSize (S : LlSize d β b₁ U Q) : Pw U Q 9 d.a (stopSizeC d β) := by
  unfold stopSizeC
  exact pw_mul S.base (sz_beta_pow S d.a) (sz_load S)

private theorem sz_exitLoad (S : LlSize d β b₁ U Q) :
    Pw U Q 48 (d.a + 1) (exitLoadC d β b₁) := by
  have h1 : Pw U Q 18 0 (2 * wSiteC d) := pw_mul S.base (pw_two S.base) (sz_site S)
  have h2 : Pw U Q 19 0 (4 * (2 * wSiteC d)) := pw_mul S.base (pw_four S.base) h1
  have h3 : Pw U Q 4 0 (2 / gapG d β) := pw_div S.base (pw_two S.base) (sz_gap S)
  have h4 : Pw U Q 9 d.a (β ^ d.a * famLoad d) :=
    pw_mul S.base (sz_beta_pow S d.a) (sz_load S)
  have h5 : Pw U Q 19 d.a (β ^ d.a * famLoad d + 2 * wSiteC d) := pw_add S.base h4 h1
  have h6 : Pw U Q 23 d.a (2 / gapG d β * (β ^ d.a * famLoad d + 2 * wSiteC d)) :=
    pw_mul S.base h3 h5
  have h7 : Pw U Q 47 (d.a + 1)
      (2 / gapG d β * (β ^ d.a * famLoad d + 2 * wSiteC d) * sizeC d β b₁) :=
    pw_mul S.base h6 (sz_size S)
  unfold exitLoadC
  exact pw_add S.base h2 h7

private theorem sz_stopClass (S : LlSize d β b₁ U Q) :
    Pw U Q 14 d.a (stopClassC d β b₁) := by
  obtain ⟨-, -, -, h⟩ := sz_pos S
  have h1 : Pw U Q 2 0 (1 - b₁ / β)⁻¹ := pw_of_le (inv_nonneg.2 h.le) S.ratio_le'
  have h2 : Pw U Q 4 0 (1 / (1 - b₁ / β) ^ 2) := by
    rw [one_div, ← inv_pow]
    exact pw_pow S.base h1 2
  have h3 : Pw U Q 5 0 (4 / (1 - b₁ / β) ^ 2) := pw_div S.base (pw_four S.base) h2
  have h4 : Pw U Q 5 d.a (4 / (1 - b₁ / β) ^ 2 * β ^ d.a) :=
    pw_mul S.base h3 (sz_beta_pow S d.a)
  unfold stopClassC
  exact pw_mul S.base h4 (sz_load S)

private theorem sz_err (S : LlSize d β b₁ U Q) : Pw U Q 75 (d.a + 3) (errC d β b₁) := by
  have h1 : Pw U Q 74 (d.a + 3) (exitC d β b₁ * exitLoadC d β b₁) :=
    pw_mul S.base (sz_exit S) (sz_exitLoad S)
  have h2 : Pw U Q 15 d.a (stopClassC d β b₁ + stopSizeC d β) :=
    pw_add S.base (sz_stopClass S) (sz_stopSize S)
  have h3 : Pw U Q 35 d.a (geomC d b₁ * (stopClassC d β b₁ + stopSizeC d β)) :=
    pw_mul S.base (sz_geom S) h2
  unfold errC
  exact pw_add S.base h1 h3

private theorem sz_tau (S : LlSize d β b₁ U Q) : Pw U Q 0 0 (stepTau d) := by
  obtain ⟨-, -, -, -, -, h1, -, -⟩ := S.valid.nonneg
  have h2 : (1 : ℝ) ≤ d.mult := by exact_mod_cast S.valid.mult_ge
  have h3 : 1 ≤ max 1 (wSrcC d) := le_max_left _ _
  have h4 : 1 ≤ 2 * max 1 (wSrcC d) * d.mult * d.a' :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith only [h3]) h2) h1
  have h5 : 0 < 2 * max 1 (wSrcC d) * d.mult * d.a' := one_pos.trans_le h4
  unfold stepTau
  refine pw_const S.base (one_div_nonneg.2 h5.le) ?_
  rw [pow_zero]
  exact (div_le_one h5).2 h4

private theorem sz_a_sq (S : LlSize d β b₁ U Q) : Pw U Q 8 0 ((d.a : ℝ) ^ 2) :=
  pw_pow S.base (sz_a S) 2

/-- `1 ≤ C₆ ≤ U⁸⁹ q^(a + 3)`. -/
private theorem sz_C6 (S : LlSize d β b₁ U Q) :
    1 ≤ stepC6 d β b₁ ∧ Pw U Q 89 (d.a + 3) (stepC6 d β b₁) := by
  obtain ⟨-, -, -, -, h, -, -, -⟩ := S.valid.nonneg
  have h1 : Pw U Q 3 0 d.jmax := pw_of_le h S.jmax_le
  have h2 : Pw U Q 9 0 ((d.mult : ℝ) + (d.a : ℝ) ^ 2) := pw_add S.base (sz_mult S) (sz_a_sq S)
  have h3 : Pw U Q 12 0 (d.jmax * (d.mult + (d.a : ℝ) ^ 2)) := pw_mul S.base h1 h2
  have h4 : Pw U Q 54 0 (max 1 (wSrcC d) * (d.jmax * (d.mult + (d.a : ℝ) ^ 2))) :=
    pw_mul S.base (sz_src S) h3
  have h5 : Pw U Q 76 (d.a + 3)
      (errC d β b₁ + max 1 (wSrcC d) * (d.jmax * (d.mult + (d.a : ℝ) ^ 2))) :=
    pw_add S.base (sz_err S) h4
  have h6 : Pw U Q 76 (d.a + 3) (stepTau d *
      (errC d β b₁ + max 1 (wSrcC d) * (d.jmax * (d.mult + (d.a : ℝ) ^ 2)))) :=
    pw_mul S.base (sz_tau S) h5
  have h7 : Pw U Q 87 (d.a + 3) (stepTau d *
      (errC d β b₁ + max 1 (wSrcC d) * (d.jmax * (d.mult + (d.a : ℝ) ^ 2))) / stepRate d β) :=
    pw_div S.base h6 (sz_rate S)
  have h8 : Pw U Q 4 0 (2 * d.cI) := pw_mul S.base (pw_two S.base) (sz_cI S)
  have h9 : Pw U Q 8 0 (2 * d.cI * d.a) := pw_mul S.base h8 (sz_a S)
  have h10 : Pw U Q 1 0 (8 : ℝ) := pw_const S.base (by norm_num) (by norm_num)
  have h11 : Pw U Q 1 0 (16 : ℝ) := pw_const S.base (by norm_num) (by norm_num)
  have h12 : Pw U Q 9 0 (8 * (d.a : ℝ) ^ 2) := pw_mul S.base h10 (sz_a_sq S)
  have h13 : Pw U Q 10 0 (16 + 8 * (d.a : ℝ) ^ 2) := pw_add S.base h11 h12
  have h14 : Pw U Q 18 0 (2 * d.cI * d.a * (16 + 8 * (d.a : ℝ) ^ 2)) := pw_mul S.base h9 h13
  have h15 : Pw U Q 88 (d.a + 3) (stepTau d *
      (errC d β b₁ + max 1 (wSrcC d) * (d.jmax * (d.mult + (d.a : ℝ) ^ 2))) / stepRate d β +
        2 * d.cI * d.a * (16 + 8 * (d.a : ℝ) ^ 2)) := pw_add S.base h7 h14
  unfold stepC6
  exact ⟨le_add_of_nonneg_left h15.1, pw_add S.base h15 (pw_one S.base)⟩

private theorem sz_lev (S : LlSize d β b₁ U Q) : Pw U Q 28 1 (levC d β b₁) := by
  have h1 : Pw U Q 21 0 (2 * geomC d b₁) := pw_mul S.base (pw_two S.base) (sz_geom S)
  have h2 : Pw U Q 28 1 (2 * geomC d b₁ / gapG d β) := pw_div S.base h1 (sz_gap S)
  have h3 : Pw U Q 25 1 (2 * sizeC d β b₁) := pw_mul S.base (pw_two S.base) (sz_size S)
  have h4 : Pw U Q 28 1 (2 * sizeC d β b₁ / gapG d β) := pw_div S.base h3 (sz_gap S)
  unfold levC
  exact pw_max h2 h4

private theorem sz_change (S : LlSize d β b₁ U Q) :
    Pw U Q 82 (d.a + 3) (changeC d β b₁) := by
  have h1 : Pw U Q 1 1 (1 + β) := pw_add S.base (pw_one S.base) (sz_beta S)
  have h2 : Pw U Q 2 1 (2 * (1 + β)) := pw_mul S.base (pw_two S.base) h1
  have h3 : Pw U Q 30 2 (2 * (1 + β) * levC d β b₁) := pw_mul S.base h2 (sz_lev S)
  have h4 : Pw U Q 49 (d.a + 1) (2 * exitLoadC d β b₁) :=
    pw_mul S.base (pw_two S.base) (sz_exitLoad S)
  have h5 : Pw U Q 79 (d.a + 3) (2 * (1 + β) * levC d β b₁ * (2 * exitLoadC d β b₁)) :=
    pw_mul S.base h3 h4
  have h6 : Pw U Q 29 1 (2 * levC d β b₁) := pw_mul S.base (pw_two S.base) (sz_lev S)
  have h7 : Pw U Q 43 (d.a + 1) (2 * levC d β b₁ * stopClassC d β b₁) :=
    pw_mul S.base h6 (sz_stopClass S)
  have h8 : Pw U Q 9 0 (1 + (d.a : ℝ) ^ 2) := pw_add S.base (pw_one S.base) (sz_a_sq S)
  have h9 : Pw U Q 18 0 (famLoad d * (1 + (d.a : ℝ) ^ 2)) := pw_mul S.base (sz_load S) h8
  have h10 : Pw U Q 19 0 (famLoad d * (1 + (d.a : ℝ) ^ 2) * 2) :=
    pw_mul S.base h9 (pw_two S.base)
  have h11 : Pw U Q 1 d.a (4 * β ^ d.a) := pw_mul S.base (pw_four S.base) (sz_beta_pow S d.a)
  have h12 : Pw U Q 29 (d.a + 1) (levC d β b₁ * (4 * β ^ d.a)) := pw_mul S.base (sz_lev S) h11
  have h13 : Pw U Q 48 (d.a + 1)
      (famLoad d * (1 + (d.a : ℝ) ^ 2) * 2 * (levC d β b₁ * (4 * β ^ d.a))) :=
    pw_mul S.base h10 h12
  have h14 : Pw U Q 80 (d.a + 3) (2 * (1 + β) * levC d β b₁ * (2 * exitLoadC d β b₁) +
      2 * levC d β b₁ * stopClassC d β b₁) := pw_add S.base h5 h7
  have h15 : Pw U Q 81 (d.a + 3) (2 * (1 + β) * levC d β b₁ * (2 * exitLoadC d β b₁) +
      2 * levC d β b₁ * stopClassC d β b₁ +
        famLoad d * (1 + (d.a : ℝ) ^ 2) * 2 * (levC d β b₁ * (4 * β ^ d.a))) :=
    pw_add S.base h14 h13
  unfold changeC
  exact pw_add S.base h15 (pw_one S.base)

private theorem sz_crude (S : LlSize d β b₁ U Q) : Pw U Q 34 d.a (crudeC d β b₁) := by
  have h1 : Pw U Q 21 0 (2 * geomC d b₁) := pw_mul S.base (pw_two S.base) (sz_geom S)
  have h2 : Pw U Q 24 0 (2 * geomC d b₁ / gapG d β) := pw_div S.base h1 (sz_gap S)
  have h3 : Pw U Q 24 d.a (2 * geomC d b₁ / gapG d β * b₁ ^ d.a) :=
    pw_mul S.base h2 (sz_b₁_pow S d.a)
  have h4 : Pw U Q 33 d.a (2 * geomC d b₁ / gapG d β * b₁ ^ d.a * famLoad d) :=
    pw_mul S.base h3 (sz_load S)
  unfold crudeC
  exact pw_add S.base h4 (pw_one S.base)

/-- The logarithm of the ratio of two errors. -/
private theorem sz_levLc (S : LlSize d β b₁ U Q) :
    levLc d β b₁ ≤ (95 : ℕ) * Real.log U + ((d.a + 3 : ℕ) : ℝ) * Real.log Q := by
  have h1 : Pw U Q 90 (d.a + 3) (4 * stepC6 d β b₁) :=
    pw_mul S.base (pw_four S.base) (sz_C6 S).2
  have h2 : Pw U Q 82 (d.a + 3) (stepTau d * changeC d β b₁) :=
    pw_mul S.base (sz_tau S) (sz_change S)
  have h3 : Pw U Q 91 (d.a + 3) (4 * stepC6 d β b₁ + stepTau d * changeC d β b₁) :=
    pw_add S.base h1 h2
  have h4 : Pw U Q 92 (d.a + 3) (4 * stepC6 d β b₁ + stepTau d * changeC d β b₁ + 1) :=
    pw_add S.base h3 (pw_one S.base)
  have h5 : Pw U Q 93 (d.a + 3) (2 * (4 * stepC6 d β b₁ + stepTau d * changeC d β b₁ + 1)) :=
    pw_mul S.base (pw_two S.base) h4
  have h6 : Pw U Q 34 d.a (stepTau d * crudeC d β b₁) := pw_mul S.base (sz_tau S) (sz_crude S)
  have h7 : Pw U Q 35 d.a (d.cI + stepTau d * crudeC d β b₁) := pw_add S.base (sz_cI S) h6
  have h8 : Pw U Q 94 (d.a + 3) (2 * (4 * stepC6 d β b₁ + stepTau d * changeC d β b₁ + 1) +
      (d.cI + stepTau d * crudeC d β b₁)) := pw_add S.base h5 h7
  have h9 : Pw U Q 95 (d.a + 3) (2 * (4 * stepC6 d β b₁ + stepTau d * changeC d β b₁ + 1) +
      (d.cI + stepTau d * crudeC d β b₁) + 1) := pw_add S.base h8 (pw_one S.base)
  have h10 : 1 ≤ 2 * (4 * stepC6 d β b₁ + stepTau d * changeC d β b₁ + 1) +
      (d.cI + stepTau d * crudeC d β b₁) + 1 := le_add_of_nonneg_left h8.1
  unfold levLc
  exact pw_log S.base (one_pos.trans_le h10) h9

/-- The logarithm of `2 C₆`. -/
private theorem sz_log_C6 (S : LlSize d β b₁ U Q) : 0 ≤ Real.log (2 * stepC6 d β b₁) ∧
    Real.log (2 * stepC6 d β b₁) ≤
      (95 : ℕ) * Real.log U + ((d.a + 3 : ℕ) : ℝ) * Real.log Q := by
  obtain ⟨h1, h2⟩ := sz_C6 S
  have h3 : Pw U Q 95 (d.a + 3) (2 * stepC6 d β b₁) := pw_mul S.base (pw_two S.base) h2
  have h4 : 1 ≤ 2 * stepC6 d β b₁ := by linarith only [h1]
  exact ⟨Real.log_nonneg h4, pw_log S.base (one_pos.trans_le h4) h3⟩

end Sizes

/-! ## The block scale -/

section Scale

variable {q k : ℕ}

private theorem log_four_le_two_mul (hk : 2 ≤ k) : 13 / 10 ≤ Real.log (2 * k) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact ma_log_four.1.trans (Real.log_le_log (by norm_num) (by linarith only [hk2]))

private theorem clog_le_log (hk : 2 ≤ k) :
    (Nat.clog 2 (2 * k) : ℝ) ≤ 1 + 2 * Real.log (2 * k) := by
  have hc1 : 1 ≤ Nat.clog 2 (2 * k) := Nat.clog_pos (by norm_num) (by omega)
  have h1 : 2 ^ (Nat.clog 2 (2 * k) - 1) < 2 * k :=
    Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have h2 : (2 : ℝ) ^ (Nat.clog 2 (2 * k) - 1) ≤ 2 * k := by exact_mod_cast h1.le
  have h3 := Real.log_le_log (pow_pos two_pos _) h2
  rw [Real.log_pow, Nat.cast_sub hc1, Nat.cast_one] at h3
  have h4 : (1 : ℝ) ≤ Nat.clog 2 (2 * k) := by exact_mod_cast hc1
  have h5 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have h6 := mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 h4)
  linarith only [h3, h6]

private theorem rsC7k_one_le (q : ℕ) (hk : 2 ≤ k) :
    rsC7k q k 1 ≤ 1248 * ((k : ℝ) ^ 3 * (1 + Real.log q)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have e : ((9 * 1 + 1 : ℕ) : ℝ) = 10 := by norm_num
  have h1 : 10 + 104 / 5 * (k : ℝ) * 10 * Real.log q ≤ 208 * (k * (1 + Real.log q)) := by
    linarith only [hk2]
  unfold rsC7k
  rw [e]
  calc 6 * (k : ℝ) ^ 2 * (10 + 104 / 5 * k * 10 * Real.log q)
      ≤ 6 * (k : ℝ) ^ 2 * (208 * (k * (1 + Real.log q))) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) (sq_nonneg _))
    _ = 1248 * ((k : ℝ) ^ 3 * (1 + Real.log q)) := by ring

private theorem scaleArg_facts (hq : 2 ≤ q) (hk : 2 ≤ k) : 0 ≤ llScaleArg q k ∧
    llScaleArg q k ≤ 2 ^ 98 * ((2 * (k : ℝ)) ^ 10 * (1 + Real.log q) ^ 4) := by
  have hl0 : 0 ≤ 1 + Real.log q := by linarith only [rs_log_q_nonneg hq]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have p1 : 0 ≤ 3 * 10 ^ 6 * ((k : ℝ) ^ 4 * (1 + Real.log q)) :=
    mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hk0 4) hl0)
  have p2 : 0 ≤ 2 ^ 28 * ((k : ℝ) ^ 3 * (1 + Real.log q) ^ 2) :=
    mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hk0 3) (sq_nonneg _))
  have p3 : 0 ≤ (k : ℝ) ^ 10 * (1 + Real.log q) ^ 4 :=
    mul_nonneg (pow_nonneg hk0 10) (pow_nonneg hl0 4)
  have p4 : 0 ≤ 4 * 1038 * 49 ^ 2 * 10 * (3 * 10 ^ 6 * (3 * 10 ^ 6 * ((k : ℝ) ^ 4 *
      (1 + Real.log q)) * (2 ^ 28 * ((k : ℝ) ^ 3 * (1 + Real.log q) ^ 2)))) :=
    mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (mul_nonneg p1 p2))
  obtain ⟨c0, c1⟩ := countConst_facts (llLam_le hq hk)
  obtain ⟨s0, d0, -, -, -, -, -, -⟩ := (llDC_valid hq hk le_rfl).valid.nonneg
  have s0' : 0 ≤ llCS q k := s0
  have d0' : 0 ≤ llCD q k := d0.le
  have r0 := (rsC7k_pos hq hk 1).le
  have h1 : llCS q k * llCD q k ≤ 3 * 10 ^ 6 * ((k : ℝ) ^ 4 * (1 + Real.log q)) *
      (2 ^ 28 * ((k : ℝ) ^ 3 * (1 + Real.log q) ^ 2)) :=
    mul_le_mul (llCS_le hq hk) (llCD_le hq hk) d0' p1
  have h2 : SetChain.countConst (stepLam q (llDelta q k)) * (llCS q k * llCD q k) ≤
      3 * 10 ^ 6 * (3 * 10 ^ 6 * ((k : ℝ) ^ 4 * (1 + Real.log q)) *
        (2 ^ 28 * ((k : ℝ) ^ 3 * (1 + Real.log q) ^ 2))) :=
    mul_le_mul c1 h1 (mul_nonneg s0' d0') (by norm_num)
  have h3 : 0 ≤ SetChain.countConst (stepLam q (llDelta q k)) * (llCS q k * llCD q k) :=
    mul_nonneg c0 (mul_nonneg s0' d0')
  have h4 : 0 ≤ (4 * 1038 * 49 ^ 2 * 10 : ℝ) := by norm_num
  unfold llScaleArg
  refine ⟨mul_nonneg (mul_nonneg h4 h3) r0, ?_⟩
  calc 4 * 1038 * 49 ^ 2 * 10 * (SetChain.countConst (stepLam q (llDelta q k)) *
        (llCS q k * llCD q k)) * rsC7k q k 1
      ≤ 4 * 1038 * 49 ^ 2 * 10 * (3 * 10 ^ 6 * (3 * 10 ^ 6 * ((k : ℝ) ^ 4 * (1 + Real.log q)) *
          (2 ^ 28 * ((k : ℝ) ^ 3 * (1 + Real.log q) ^ 2)))) *
            (1248 * ((k : ℝ) ^ 3 * (1 + Real.log q))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 h4) (rsC7k_one_le q hk) r0 p4
    _ = (4 * 1038 * 49 ^ 2 * 10 * (3 * 10 ^ 6) * (3 * 10 ^ 6) * 2 ^ 28 * 1248) *
          ((k : ℝ) ^ 10 * (1 + Real.log q) ^ 4) := by ring
    _ ≤ 2 ^ 108 * ((k : ℝ) ^ 10 * (1 + Real.log q) ^ 4) :=
        mul_le_mul_of_nonneg_right (by norm_num) p3
    _ = 2 ^ 98 * ((2 * (k : ℝ)) ^ 10 * (1 + Real.log q) ^ 4) := by ring

private theorem logb_scaleArg_le (hq : 2 ≤ q) (hk : 2 ≤ k) :
    Real.logb 2 (llScaleArg q k) ≤ 98 + 15 * Real.log (2 * k) + 6 * Real.log q := by
  have hx := rs_log_q_nonneg hq
  have hL := one_le_log_two_mul hk
  have hl0 : 0 < 1 + Real.log q := by linarith only [hx]
  have hk0 : (0 : ℝ) < 2 * k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [this]
  have h2 : 69 / 100 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  obtain ⟨h0, h1⟩ := scaleArg_facts hq hk
  unfold Real.logb
  rcases h0.eq_or_lt with h | h
  · rw [← h, Real.log_zero, zero_div]
    linarith only [hx, hL]
  · have h3 := Real.log_le_log h h1
    rw [Real.log_mul (by norm_num : (2 : ℝ) ^ 98 ≠ 0)
        (mul_pos (pow_pos hk0 10) (pow_pos hl0 4)).ne',
      Real.log_mul (pow_pos hk0 10).ne' (pow_pos hl0 4).ne', Real.log_pow, Real.log_pow,
      Real.log_pow] at h3
    push_cast at h3
    have h4 := Real.log_le_sub_one_of_pos hl0
    have h5 := mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hL)
    have h6 := mul_le_mul_of_nonneg_left h2 hx
    rw [div_le_iff₀ (by linarith only [h2])]
    linarith only [h3, h4, h5, h6, hL, hx]

/-- The block scale with separate terms for `k` and `q`. -/
theorem llCountBound_llM_le_add (hq : 2 ≤ q) (hk : 2 ≤ k) :
    (llM q k : ℝ) ≤ 100 * Real.log (2 * k) + 6 * Real.log q := by
  have hx := rs_log_q_nonneg hq
  have hL := log_four_le_two_mul hk
  have h1 := pfW_le_twelve_log hq hk
  have h2 := clog_le_log hk
  have h3 := ma_ceil_le (logb_scaleArg_le hq hk) (by linarith only [hx, hL])
  unfold llM
  rw [Nat.cast_max, Nat.cast_max]
  refine max_le ?_ (max_le ?_ ?_)
  · linarith only [h1, hx, hL]
  · linarith only [h2, hx, hL]
  · linarith only [h3, hL]

end Scale

/-! ## The sizes for the record `llDC` at the error `b`, for `P ≥ max 16 (8 k)` -/

section Base

variable {q k : ℕ} {P b : ℝ}

theorem llCountBound_inv_sq_le (hb0 : 0 < b) (hb : 1 / b ≤ P ^ 3) : (1 / b) ^ 2 ≤ P ^ 6 := by
  calc (1 / b) ^ 2 ≤ (P ^ 3) ^ 2 := pow_le_pow_left₀ (one_div_nonneg.2 hb0.le) hb 2
    _ = P ^ 6 := by ring

private theorem llD0_le (hP : 16 ≤ P) (h8 : 8 * (k : ℝ) ≤ P) (hb0 : 0 < b)
    (hb : 1 / b ≤ P ^ 3) : llD0 k b ≤ P ^ 9 := by
  have hP0 : 0 ≤ P := by linarith only [hP]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : (2 * (k : ℝ)) ^ 2 ≤ P ^ 2 :=
    pow_le_pow_left₀ (by linarith only [hk0]) (by linarith only [hk0, h8]) 2
  have h2 : (4 : ℝ) ≤ P ^ 9 :=
    (by norm_num : (4 : ℝ) ≤ 16 ^ 9).trans (pow_le_pow_left₀ (by norm_num) hP 9)
  unfold llD0
  refine max_le h2 ?_
  calc (b ^ 2 / (64 * (k : ℝ) ^ 2))⁻¹ = 16 * (2 * (k : ℝ)) ^ 2 * (1 / b) ^ 2 := by
        rw [inv_div]
        ring
    _ ≤ 16 * P ^ 2 * P ^ 6 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) (llCountBound_inv_sq_le hb0 hb)
          (sq_nonneg _) (by positivity)
    _ = 16 * P ^ 8 := by ring
    _ ≤ P * P ^ 8 := mul_le_mul_of_nonneg_right hP (pow_nonneg hP0 8)
    _ = P ^ 9 := by ring

/-- `277/100 ≤ log P ≤ P/4` for `P ≥ 16`. -/
theorem llCountBound_log_base_facts (hP : 16 ≤ P) :
    277 / 100 ≤ Real.log P ∧ Real.log P ≤ P / 4 := by
  have hP0 : 0 < P := by linarith only [hP]
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor
  · have h3 := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hP
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow, Nat.cast_ofNat] at h3
    linarith only [h1, h3]
  · have h3 := Real.log_le_sub_one_of_pos (div_pos hP0 (by norm_num : (0 : ℝ) < 8))
    have h4 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, Nat.cast_ofNat]
    rw [Real.log_div hP0.ne' (by norm_num : (8 : ℝ) ≠ 0), h4] at h3
    linarith only [h2, h3, hP]

theorem llCountBound_log_two_mul_le (hk : 2 ≤ k) (h8 : 8 * (k : ℝ) ≤ P) :
    Real.log (2 * k) ≤ Real.log P := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact Real.log_le_log (by linarith only [hk2]) (by linarith only [hk2, h8])

/-! ## The sizes for the record `llDC` -/

theorem llCountBound_cast_a (q k : ℕ) (D₀ : ℝ) : ((llDC q k D₀).a : ℝ) = 9 * (llM q k : ℝ) + 1 := by
  have h : (llDC q k D₀).a = 9 * llM q k + 1 := rfl
  exact_mod_cast h

private theorem cast_mult (q k : ℕ) (D₀ : ℝ) :
    ((llDC q k D₀).mult : ℝ) = 33 * (llM q k : ℝ) ^ 2 := by
  have h : (llDC q k D₀).mult = 33 * llM q k ^ 2 := rfl
  exact_mod_cast h

theorem llCountBound_inv_le_of_three_div {z : ℝ} (hk : 2 ≤ k) (h : 3 / (16 * (k : ℝ)) ≤ z) :
    z⁻¹ ≤ 16 * k / 3 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1 := inv_anti₀ (div_pos (by norm_num) (mul_pos (by norm_num) hk0)) h
  rwa [inv_div] at h1

private theorem llBeta_le (hq : 2 ≤ q) : llBeta q k ≤ q := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h : llB0 q k ≤ q := by
    unfold llB0
    exact mul_le_of_le_one_right hq0 (colourAlpha_le_one (by omega))
  unfold llBeta
  linarith only [h]

private theorem base_le (hq : 2 ≤ q) (hP : 16 ≤ P) :
    P ≤ P * (1 + Real.log q) ∧ 1 + Real.log q ≤ P * (1 + Real.log q) := by
  have hx := rs_log_q_nonneg hq
  exact ⟨le_mul_of_one_le_right (by linarith only [hP]) (by linarith only [hx]),
    le_mul_of_one_le_left (by linarith only [hx]) (by linarith only [hP])⟩

private theorem pw_base (hq : 2 ≤ q) (hP : 16 ≤ P) :
    16 ≤ P * (1 + Real.log q) ∧ (1 : ℝ) ≤ q :=
  ⟨hP.trans (base_le hq hP).1, by exact_mod_cast (by omega : 1 ≤ q)⟩

/-- `k`, `1 + log q`, `log q` and `log (2k)` are at most `U`. -/
private theorem pw_vars (hq : 2 ≤ q) (hk : 2 ≤ k) (hP : 16 ≤ P) (h8 : 8 * (k : ℝ) ≤ P) :
    Pw (P * (1 + Real.log q)) q 1 0 (k : ℝ) ∧ Pw (P * (1 + Real.log q)) q 1 0 (1 + Real.log q) ∧
      Pw (P * (1 + Real.log q)) q 1 0 (Real.log q) ∧
        Pw (P * (1 + Real.log q)) q 1 0 (Real.log (2 * k)) := by
  have hx := rs_log_q_nonneg hq
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨h1, h2⟩ := base_le hq hP
  have h3 := Real.log_le_sub_one_of_pos (mul_pos two_pos hk0)
  refine ⟨pw_of_le hk0.le ?_, pw_of_le (by linarith only [hx]) ?_, pw_of_le hx ?_,
    pw_of_le (zero_le_one.trans (one_le_log_two_mul hk)) ?_⟩
  · rw [pow_one]
    linarith only [h1, h8, hk0]
  · rw [pow_one]
    exact h2
  · rw [pow_one]
    linarith only [h2]
  · rw [pow_one]
    linarith only [h1, h3, h8, hk0]

private theorem size_M (hq : 2 ≤ q) (hk : 2 ≤ k) (hP : 16 ≤ P) (h8 : 8 * (k : ℝ) ≤ P) :
    (llM q k : ℝ) ≤ 106 * (P * (1 + Real.log q)) := by
  obtain ⟨-, -, h1, h2⟩ := pw_vars hq hk hP h8
  have h3 := pw_le h1
  have h4 := pw_le h2
  rw [pow_one] at h3 h4
  linarith only [llCountBound_llM_le_add hq hk, h3, h4]

private theorem size_a (hq : 2 ≤ q) (hk : 2 ≤ k) (hP : 16 ≤ P) (h8 : 8 * (k : ℝ) ≤ P) (D₀ : ℝ) :
    ((llDC q k D₀).a : ℝ) ≤ (P * (1 + Real.log q)) ^ 4 := by
  have hB := pw_base hq hP
  have hM := size_M hq hk hP h8
  have h1 := pow_le_pow_left₀ (by norm_num) hB.1 3
  rw [llCountBound_cast_a]
  generalize P * (1 + Real.log q) = U at hB hM h1 ⊢
  have h2 := mul_le_mul_of_nonneg_right h1 (by linarith only [hB.1] : 0 ≤ U)
  calc 9 * (llM q k : ℝ) + 1 ≤ 16 ^ 3 * U := by linarith only [hM, hB.1]
    _ ≤ U ^ 3 * U := h2
    _ = U ^ 4 := by ring

private theorem size_mult (hq : 2 ≤ q) (hk : 2 ≤ k) (hP : 16 ≤ P) (h8 : 8 * (k : ℝ) ≤ P)
    (D₀ : ℝ) : ((llDC q k D₀).mult : ℝ) ≤ (P * (1 + Real.log q)) ^ 8 := by
  have hB := pw_base hq hP
  have hU : Pw (P * (1 + Real.log q)) q 1 0 (P * (1 + Real.log q)) :=
    pw_of_le (by linarith only [hB.1]) (pow_one _).ge
  have h1 : Pw (P * (1 + Real.log q)) q 2 0 (106 : ℝ) := pw_const hB (by norm_num) (by norm_num)
  have h2 : Pw (P * (1 + Real.log q)) q 3 0 (106 * (P * (1 + Real.log q))) := pw_mul hB h1 hU
  have h3 : Pw (P * (1 + Real.log q)) q 3 0 (llM q k : ℝ) :=
    ⟨Nat.cast_nonneg _, (size_M hq hk hP h8).trans h2.2⟩
  have h4 : Pw (P * (1 + Real.log q)) q 6 0 ((llM q k : ℝ) ^ 2) := pw_pow hB h3 2
  have h5 : Pw (P * (1 + Real.log q)) q 2 0 (33 : ℝ) := pw_const hB (by norm_num) (by norm_num)
  have h6 : Pw (P * (1 + Real.log q)) q 8 0 (33 * (llM q k : ℝ) ^ 2) := pw_mul hB h5 h4
  rw [cast_mult]
  exact pw_le h6

private theorem size_cS (hq : 2 ≤ q) (hk : 2 ≤ k) (hP : 16 ≤ P) (h8 : 8 * (k : ℝ) ≤ P) :
    llCS q k ≤ (P * (1 + Real.log q)) ^ 11 := by
  have hB := pw_base hq hP
  obtain ⟨hK, hl, -, -⟩ := pw_vars hq hk hP h8
  have h1 : Pw (P * (1 + Real.log q)) q 4 0 ((k : ℝ) ^ 4) := pw_pow hB hK 4
  have h2 : Pw (P * (1 + Real.log q)) q 5 0 ((k : ℝ) ^ 4 * (1 + Real.log q)) := pw_mul hB h1 hl
  have h3 : Pw (P * (1 + Real.log q)) q 6 0 (3 * 10 ^ 6 : ℝ) :=
    pw_const hB (by norm_num) (by norm_num)
  have h4 : Pw (P * (1 + Real.log q)) q 11 0
      (3 * 10 ^ 6 * ((k : ℝ) ^ 4 * (1 + Real.log q))) := pw_mul hB h3 h2
  exact (llCS_le hq hk).trans (pw_le h4)

private theorem size_cH (hq : 2 ≤ q) (hk : 2 ≤ k) (hP : 16 ≤ P) (h8 : 8 * (k : ℝ) ≤ P) :
    llCH q k ≤ (P * (1 + Real.log q)) ^ 8 := by
  have hB := pw_base hq hP
  obtain ⟨hK, hl, -, -⟩ := pw_vars hq hk hP h8
  have h1 : Pw (P * (1 + Real.log q)) q 3 0 ((k : ℝ) ^ 3) := pw_pow hB hK 3
  have h2 : Pw (P * (1 + Real.log q)) q 4 0 ((k : ℝ) ^ 3 * (1 + Real.log q)) := pw_mul hB h1 hl
  have h3 : Pw (P * (1 + Real.log q)) q 4 0 (3 * 10 ^ 4 : ℝ) :=
    pw_const hB (by norm_num) (by norm_num)
  have h4 : Pw (P * (1 + Real.log q)) q 8 0
      (3 * 10 ^ 4 * ((k : ℝ) ^ 3 * (1 + Real.log q))) := pw_mul hB h3 h2
  exact (llCH_le hq hk).trans (pw_le h4)

private theorem size_cD (hq : 2 ≤ q) (hk : 2 ≤ k) (hP : 16 ≤ P) (h8 : 8 * (k : ℝ) ≤ P) :
    llCD q k ≤ (P * (1 + Real.log q)) ^ 12 := by
  have hB := pw_base hq hP
  obtain ⟨hK, hl, -, -⟩ := pw_vars hq hk hP h8
  have h1 : Pw (P * (1 + Real.log q)) q 3 0 ((k : ℝ) ^ 3) := pw_pow hB hK 3
  have h1' : Pw (P * (1 + Real.log q)) q 2 0 ((1 + Real.log q) ^ 2) := pw_pow hB hl 2
  have h2 : Pw (P * (1 + Real.log q)) q 5 0 ((k : ℝ) ^ 3 * (1 + Real.log q) ^ 2) :=
    pw_mul hB h1 h1'
  have h3 : Pw (P * (1 + Real.log q)) q 7 0 (2 ^ 28 : ℝ) :=
    pw_const hB (by norm_num) (by norm_num)
  have h4 : Pw (P * (1 + Real.log q)) q 12 0
      (2 ^ 28 * ((k : ℝ) ^ 3 * (1 + Real.log q) ^ 2)) := pw_mul hB h3 h2
  exact (llCD_le hq hk).trans (pw_le h4)

private theorem size_index (hq : 2 ≤ q) (hk : 2 ≤ k) (hP : 16 ≤ P) (h8 : 8 * (k : ℝ) ≤ P) :
    2 * (k : ℝ) * Real.log q ≤ (P * (1 + Real.log q)) ^ 3 ∧
      4 * (k : ℝ) * Real.log q ≤ (P * (1 + Real.log q)) ^ 3 := by
  have hB := pw_base hq hP
  obtain ⟨hK, -, hx, -⟩ := pw_vars hq hk hP h8
  have h1 : Pw (P * (1 + Real.log q)) q 2 0 (2 * (k : ℝ)) := pw_mul hB (pw_two hB) hK
  have h2 : Pw (P * (1 + Real.log q)) q 3 0 (2 * (k : ℝ) * Real.log q) := pw_mul hB h1 hx
  have h3 : Pw (P * (1 + Real.log q)) q 2 0 (4 * (k : ℝ)) := pw_mul hB (pw_four hB) hK
  have h4 : Pw (P * (1 + Real.log q)) q 3 0 (4 * (k : ℝ) * Real.log q) := pw_mul hB h3 hx
  exact ⟨pw_le h2, pw_le h4⟩

private theorem size_rate (hq : 2 ≤ q) (hk : 2 ≤ k) (hP : 16 ≤ P) (h8 : 8 * (k : ℝ) ≤ P)
    (D₀ : ℝ) : 1 / stepRate (llDC q k D₀) (llBeta q k) ≤ (P * (1 + Real.log q)) ^ 11 := by
  have hB := pw_base hq hP
  obtain ⟨hK, hl, -, hL⟩ := pw_vars hq hk hP h8
  have h1 : Pw (P * (1 + Real.log q)) q 2 0 ((1 + Real.log q) ^ 2) := pw_pow hB hl 2
  have h2 : Pw (P * (1 + Real.log q)) q 7 0 (4 * 10 ^ 7 : ℝ) :=
    pw_const hB (by norm_num) (by norm_num)
  have h3 : Pw (P * (1 + Real.log q)) q 9 0 (4 * 10 ^ 7 * (1 + Real.log q) ^ 2) :=
    pw_mul hB h2 h1
  have h4 : Pw (P * (1 + Real.log q)) q 2 0 ((k : ℝ) * Real.log (2 * k)) := pw_mul hB hK hL
  have h5 : Pw (P * (1 + Real.log q)) q 11 0
      (4 * 10 ^ 7 * (1 + Real.log q) ^ 2 * (k * Real.log (2 * k))) := pw_mul hB h3 h4
  exact (one_div_stepRate_le hq hk D₀).trans (pw_le h5)

/-- Numbers of order `k` are at most `U²` and `U³`. -/
private theorem size_linear (hq : 2 ≤ q) (hP : 16 ≤ P) (h8 : 8 * (k : ℝ) ≤ P) :
    16 * (k : ℝ) / 3 ≤ (P * (1 + Real.log q)) ^ 2 ∧
      200 * (k : ℝ) / 9 ≤ (P * (1 + Real.log q)) ^ 3 := by
  have hB := pw_base hq hP
  have h1 := (base_le hq hP).1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  generalize P * (1 + Real.log q) = U at hB h1 ⊢
  have hU : 0 ≤ U := by linarith only [hB.1]
  have h2 : 16 * U ≤ U ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hB.1 hU
  have h3 : U ^ 2 ≤ U ^ 3 := pow_le_pow_right₀ (by linarith only [hB.1]) (by norm_num)
  exact ⟨by linarith only [h1, h2, h8, hU, hk0], by linarith only [h1, h2, h3, h8, hU, hk0]⟩

private theorem llDC_size (hq : 2 ≤ q) (hk : 2 ≤ k) (hP : 16 ≤ P) (h8 : 8 * (k : ℝ) ≤ P)
    (hb0 : 0 < b) (hb : 1 / b ≤ P ^ 3) :
    LlSize (llDC q k (llD0 k b)) (llBeta q k) (llB1 q k) (P * (1 + Real.log q)) q where
  base := pw_base hq hP
  valid := (llDC_valid hq hk (one_le_llD0 k b)).valid
  room := llRoom hq hk _
  lam_le := llLam_le hq hk
  beta_le := llBeta_le hq
  cS_le := size_cS hq hk hP h8
  cD_le := size_cD hq hk hP h8
  cI_le := (size_index hq hk hP h8).1
  cH_le := size_cH hq hk hP h8
  jmax_le := (size_index hq hk hP h8).2
  C₀_le := (llD0_le hP h8 hb0 hb).trans
    (pow_le_pow_left₀ (by linarith only [hP]) (base_le hq hP).1 9)
  a_le := size_a hq hk hP h8 _
  mult_le := size_mult hq hk hP h8 _
  ratio_le := (llCountBound_inv_le_of_three_div hk (three_div_le_one_sub hq hk).1).trans
    (size_linear hq hP h8).1
  ratio_le' := (llCountBound_inv_le_of_three_div hk (three_div_le_one_sub hq hk).2).trans
    (size_linear hq hP h8).1
  gap_le := (one_div_gapG_le hq hk _).trans (size_linear hq hP h8).2
  rate_le := size_rate hq hk hP h8 _

/-! ## The logarithms -/

/-- `95 log U + (a + 3) log q ≤ 500 ℓ² log P`. -/
private theorem log_size_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hP : 16 ≤ P) (h8 : 8 * (k : ℝ) ≤ P)
    (D₀ : ℝ) : (95 : ℕ) * Real.log (P * (1 + Real.log q)) +
      (((llDC q k D₀).a + 3 : ℕ) : ℝ) * Real.log q ≤ 500 * (1 + Real.log q) ^ 2 * Real.log P := by
  have hx := rs_log_q_nonneg hq
  have hP0 : 0 < P := by linarith only [hP]
  have hl0 : 0 < 1 + Real.log q := by linarith only [hx]
  have h1 := Real.log_le_sub_one_of_pos hl0
  have h2 := (llCountBound_log_base_facts hP).1
  have h3 := llCountBound_log_two_mul_le hk h8
  have h4 := llCountBound_llM_le_add hq hk
  rw [Real.log_mul hP0.ne' hl0.ne', Nat.cast_add (llDC q k D₀).a 3, llCountBound_cast_a,
    Nat.cast_ofNat, Nat.cast_ofNat]
  generalize Real.log (1 + Real.log q) = y at h1 ⊢
  generalize Real.log P = T at h2 h3 ⊢
  generalize Real.log q = x at hx h1 h4 ⊢
  have h5 : 9 * (llM q k : ℝ) + 1 + 3 ≤ 900 * T + 54 * x + 4 := by linarith only [h3, h4]
  have h6 := mul_le_mul_of_nonneg_right h5 hx
  have h7 : 0 ≤ (T - 1) * x := mul_nonneg (by linarith only [h2]) hx
  have h9 : 0 ≤ (T - 1) * x ^ 2 := mul_nonneg (by linarith only [h2]) (sq_nonneg x)
  have h10 : 0 ≤ x ^ 2 := sq_nonneg x
  linarith only [h1, h2, h6, h7, h9, h10, hx]

theorem llCountBound_rate_pos (hq : 2 ≤ q) (hk : 2 ≤ k) (hP : 16 ≤ P) (h8 : 8 * (k : ℝ) ≤ P)
    (hb0 : 0 < b) (hb : 1 / b ≤ P ^ 3) : 0 < stepRate (llDC q k (llD0 k b)) (llBeta q k) :=
  sz_rate_pos (llDC_size hq hk hP h8 hb0 hb)

/-- `levLc ≤ 500 ℓ² log P`. -/
theorem llCountBound_levLc (hq : 2 ≤ q) (hk : 2 ≤ k) (hP : 16 ≤ P) (h8 : 8 * (k : ℝ) ≤ P)
    (hb0 : 0 < b) (hb : 1 / b ≤ P ^ 3) :
    levLc (llDC q k (llD0 k b)) (llBeta q k) (llB1 q k) ≤
      500 * (1 + Real.log q) ^ 2 * Real.log P :=
  (sz_levLc (llDC_size hq hk hP h8 hb0 hb)).trans (log_size_le hq hk hP h8 _)

/-- `0 ≤ log (2 C₆) ≤ 500 ℓ² log P`. -/
theorem llCountBound_log_C6 (hq : 2 ≤ q) (hk : 2 ≤ k) (hP : 16 ≤ P) (h8 : 8 * (k : ℝ) ≤ P)
    (hb0 : 0 < b) (hb : 1 / b ≤ P ^ 3) :
    0 ≤ Real.log (2 * stepC6 (llDC q k (llD0 k b)) (llBeta q k) (llB1 q k)) ∧
      Real.log (2 * stepC6 (llDC q k (llD0 k b)) (llBeta q k) (llB1 q k)) ≤
        500 * (1 + Real.log q) ^ 2 * Real.log P := by
  obtain ⟨h1, h2⟩ := sz_log_C6 (llDC_size hq hk hP h8 hb0 hb)
  exact ⟨h1, h2.trans (log_size_le hq hk hP h8 _)⟩

end Base

end StrongKDesign.ScaleChain

end
