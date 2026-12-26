import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.ScaleRecursion
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.LevelStep
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.Weights

/-!
# Decay of the global entropy, with an explicit number of gates

The recursion over the cut levels `κ = 2^l c`, `l = J, …, 0`, for the potential of `LevelStep.lean`. Level `l` runs for
about `(E/κ) (Lc + log r(l+1) - log r(l)) / stepRate` gates, `r(l)` the number of classes. The sum of these durations
over the levels is `(E/c)` times a constant plus `X` times the logarithm of the number of levels that matter, which is
of order `log (1 + log n)`.

## Main results

* `level_induction`: the induction over the levels for real sequences, with a factor two at each change of level.
* `engine_decay_explicit`: `y N ≤ v` for every `N ≥ engineCount`.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset StrongDesign SetChain

/-- The induction over the levels `l = J, …, 0`, for real sequences. `W l t` is the potential of level `l` at time `t`.
Level `l` runs for `s l` steps, decreases by the factor `1 - a l` per step up to an error `C₆ r l` (`hstep`), and a
passage to the next level costs a factor two and `C₅ r (l + 1)` (`hchange`). -/
theorem level_induction {J TB N : ℕ} (hJ : 1 ≤ J) {W : ℕ → ℕ → ℝ} {a r : ℕ → ℝ} {s : ℕ → ℕ}
    {C₆ C₅ B₀ D v : ℝ} (hC₆ : 0 ≤ C₆) (hC₅ : 0 ≤ C₅) (hB₀ : 0 ≤ B₀) (hD : 0 ≤ D) (hr : ∀ l, 0 ≤ r l)
    (ha : ∀ l ≤ J, a l ≤ 1)
    (hstep : ∀ l, 1 ≤ l → l ≤ J → ∀ t, TB ≤ t → t < N → W l (t + 1) ≤ (1 - a l) * W l t + a l * (C₆ * r l))
    (hstep0 : ∀ t, TB ≤ t → t < N → W 0 (t + 1) ≤ (1 - a 0) * W 0 t + a 0 * B₀)
    (hchange : ∀ l < J, ∀ t, TB ≤ t → t ≤ N → W l t ≤ 2 * W (l + 1) t + C₅ * r (l + 1))
    (hcrude : ∀ t, TB ≤ t → t ≤ N → W J t ≤ D)
    (hsJ : Real.exp (-(a J * s J)) * D ≤ C₆ * r J)
    (hs : ∀ l, 1 ≤ l → l < J → Real.exp (-(a l * s l)) * ((4 * C₆ + C₅) * r (l + 1)) ≤ C₆ * r l)
    (hs0 : Real.exp (-(a 0 * s 0)) * ((4 * C₆ + C₅) * r 1) ≤ v / 2) (hB₀v : B₀ ≤ v / 2)
    (hN : TB + ∑ l ∈ range (J + 1), s l ≤ N) : W 0 N ≤ v := by
  set T : ℕ → ℕ := fun l => TB + ∑ i ∈ Ico l (J + 1), s i with hT
  have hTB : ∀ l, TB ≤ T l := fun l => Nat.le_add_right _ _
  have hTs : ∀ l ≤ J, T l = T (l + 1) + s l := by
    intro l hl
    simp only [hT]
    rw [sum_eq_sum_Ico_succ_bot (by omega)]
    ring
  have key : ∀ i < J, ∀ t, T (J - i) ≤ t → t ≤ N → W (J - i) t ≤ 2 * C₆ * r (J - i) := by
    intro i
    induction i with
    | zero =>
      intro _ t ht htN
      rw [Nat.sub_zero] at ht ⊢
      have h1 := hTs J le_rfl
      have h2 := hTB (J + 1)
      obtain ⟨t₀, rfl⟩ : ∃ t₀, t = t₀ + s J := ⟨t - s J, by omega⟩
      have h := rec_decay (W := W J) (ha J le_rfl) (mul_nonneg hC₆ (hr J)) hD (t₀ := t₀) (s J)
        (fun i hi => hstep J hJ le_rfl _ (by omega) (by omega)) (hcrude t₀ (by omega) (by omega))
      linarith
    | succ i ih =>
      intro hi t ht htN
      obtain ⟨l, hl⟩ : ∃ l, l = J - (i + 1) := ⟨_, rfl⟩
      have hl1 : J - i = l + 1 := by omega
      rw [hl1] at ih
      rw [← hl] at ht ⊢
      have h1 := hTs l (by omega)
      have h2 := hTB (l + 1)
      obtain ⟨t₀, rfl⟩ : ∃ t₀, t = t₀ + s l := ⟨t - s l, by omega⟩
      have h3 := hchange l (by omega) t₀ (by omega) (by omega)
      have h4 := ih (by omega) t₀ (by omega) (by omega)
      have h := rec_decay (W := W l) (M := (4 * C₆ + C₅) * r (l + 1)) (ha l (by omega))
        (mul_nonneg hC₆ (hr l)) (mul_nonneg (by positivity) (hr _)) (t₀ := t₀) (s l)
        (fun i hi => hstep l (by omega) (by omega) _ (by omega) (by omega)) (by linarith)
      have h5 := hs l (by omega) (by omega)
      linarith
  have h1 : T 0 = T 1 + s 0 := hTs 0 (Nat.zero_le _)
  have h2 := hTB 1
  have hT0 : T 0 ≤ N := by simp only [hT]; rwa [← range_eq_Ico]
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, N = t₀ + s 0 := ⟨N - s 0, by omega⟩
  have h3 := hchange 0 (by omega) t₀ (by omega) (by omega)
  have h4 := key (J - 1) (by omega) t₀ (by rw [Nat.sub_sub_self hJ]; omega) (by omega)
  rw [Nat.sub_sub_self hJ] at h4
  have h := rec_decay (W := W 0) (M := (4 * C₆ + C₅) * r 1) (ha 0 (Nat.zero_le _)) hB₀
    (mul_nonneg (by positivity) (hr 1)) (t₀ := t₀) (s 0)
    (fun i hi => hstep0 _ (by omega) (by omega)) (by linarith)
  rw [ht₀]
  linarith

/-! ## Signs of the constants -/

section Signs

variable {d : DC} {β b₁ : ℝ}

private theorem llEngine_famLoad_nonneg (d : DC) : 0 ≤ famLoad d :=
  add_nonneg (Nat.cast_nonneg _) (by norm_num)

private theorem llEngine_geomC_nonneg (hd : d.Valid) (hr : Room d β b₁) : 0 ≤ geomC d b₁ := by
  obtain ⟨_, _, _, hcH, _, _, _, hC₀⟩ := hd.nonneg
  have hb : 0 < b₁ := one_pos.trans (hr.one_lt_b₁ hd)
  have h1 : 0 ≤ (1 - d.b₀ / b₁)⁻¹ :=
    inv_nonneg.2 (sub_nonneg.2 ((div_le_one hb).2 hr.b₀_lt.le))
  have h2 : 0 ≤ d.C₀ * (1 - d.b₀ / b₁)⁻¹ := mul_nonneg (zero_le_one.trans hC₀) h1
  unfold geomC
  exact mul_nonneg hcH (by linarith)

private theorem llEngine_sizeC_nonneg (hd : d.Valid) (hr : Room d β b₁) :
    0 ≤ sizeC d β b₁ := by
  obtain ⟨_, _, _, hcH, _, _, _, hC₀⟩ := hd.nonneg
  have hβ1 : 1 < β := (hr.one_lt_b₁ hd).trans hr.lt
  have hβ : 0 < β := one_pos.trans hβ1
  have h1 : 0 ≤ (β + 1 / β) / (β - b₁) :=
    div_nonneg (add_nonneg hβ.le (one_div_pos.2 hβ).le) (sub_nonneg.2 hr.lt.le)
  have h2 : 0 ≤ d.C₀ * (1 + (β + 1 / β) / (β - b₁)) :=
    mul_nonneg (zero_le_one.trans hC₀) (by linarith)
  have h3 : 0 ≤ d.cH * (d.C₀ * (1 + (β + 1 / β) / (β - b₁)) + 1) :=
    mul_nonneg hcH (by linarith)
  have h4 : 0 ≤ Fb β := Fb_nonneg hβ1.le
  unfold sizeC
  linarith

private theorem llEngine_wSiteC_nonneg (hd : d.Valid) : 0 ≤ wSiteC d := by
  have h1 : 0 < 1 - d.lam := sub_pos.2 hd.lam_lt
  have h2 : 0 < 1 - √d.lam := sqrt_lam_lt hd
  have h3 : 0 ≤ 4 / (1 - d.lam) := div_nonneg (by norm_num) h1.le
  have h4 : 0 ≤ 4 / (1 - √d.lam) ^ 3 := div_nonneg (by norm_num) (pow_nonneg h2.le 3)
  unfold wSiteC
  exact mul_nonneg (mul_nonneg (llEngine_famLoad_nonneg d) (Nat.cast_nonneg _)) (add_nonneg h3 h4)

private theorem llEngine_exitLoadC_nonneg (hd : d.Valid) (hr : Room d β b₁) :
    0 ≤ exitLoadC d β b₁ := by
  have hβ : 0 < β := one_pos.trans ((hr.one_lt_b₁ hd).trans hr.lt)
  have hF := llEngine_famLoad_nonneg d
  have hS := llEngine_sizeC_nonneg hd hr
  have hw := llEngine_wSiteC_nonneg hd
  have hg := hr.gapG_pos
  unfold exitLoadC
  positivity

private theorem llEngine_stopClassC_nonneg (hd : d.Valid) (hr : Room d β b₁) :
    0 ≤ stopClassC d β b₁ := by
  have hβ : 0 < β := one_pos.trans ((hr.one_lt_b₁ hd).trans hr.lt)
  have h1 : 0 ≤ 4 / (1 - b₁ / β) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
  unfold stopClassC
  exact mul_nonneg (mul_nonneg h1 (pow_nonneg hβ.le _)) (llEngine_famLoad_nonneg d)

private theorem llEngine_errC_nonneg (hd : d.Valid) (hr : Room d β b₁) : 0 ≤ errC d β b₁ := by
  obtain ⟨hcS, _, hcI, _, _, _, _, _⟩ := hd.nonneg
  have hβ : 0 < β := one_pos.trans ((hr.one_lt_b₁ hd).trans hr.lt)
  have hlam := hd.lam_pos
  have hS := llEngine_sizeC_nonneg hd hr
  have h1 : 0 ≤ exitC d β b₁ := by
    unfold exitC
    positivity
  have h2 : 0 ≤ stopSizeC d β := mul_nonneg (pow_nonneg hβ.le _) (llEngine_famLoad_nonneg d)
  unfold errC
  exact add_nonneg (mul_nonneg h1 (llEngine_exitLoadC_nonneg hd hr))
    (mul_nonneg (llEngine_geomC_nonneg hd hr)
      (add_nonneg (llEngine_stopClassC_nonneg hd hr) h2))

private theorem llEngine_stepTau_pos (hd : d.Valid) : 0 < stepTau d := by
  obtain ⟨_, _, _, _, _, ha', _, _⟩ := hd.nonneg
  have h1 : (0 : ℝ) < d.mult := by exact_mod_cast hd.mult_ge
  have h2 : 0 < max 1 (wSrcC d) := one_pos.trans_le (le_max_left _ _)
  unfold stepTau
  exact one_div_pos.2 (mul_pos (mul_pos (mul_pos two_pos h2) h1) (one_pos.trans_le ha'))

private theorem llEngine_stepRate_pos (hd : d.Valid) (hr : Room d β b₁) : 0 < stepRate d β := by
  obtain ⟨_, _, _, _, _, ha', _, _⟩ := hd.nonneg
  unfold stepRate
  exact lt_min (half_pos (hr.gapMu_pos hd)) (one_div_pos.2 (by linarith))

private theorem llEngine_stepRate_le_one (hd : d.Valid) : stepRate d β ≤ 1 := by
  obtain ⟨_, _, _, _, _, ha', _, _⟩ := hd.nonneg
  unfold stepRate
  refine (min_le_right _ _).trans ?_
  rw [div_le_one (by linarith)]
  linarith

private theorem llEngine_one_le_stepC6 (hd : d.Valid) (hr : Room d β b₁) :
    1 ≤ stepC6 d β b₁ := by
  obtain ⟨_, _, hcI, _, hj, _, _, _⟩ := hd.nonneg
  have htau := llEngine_stepTau_pos hd
  have hrate := llEngine_stepRate_pos hd hr
  have herr := llEngine_errC_nonneg hd hr
  have hm : 0 ≤ max 1 (wSrcC d) := zero_le_one.trans (le_max_left _ _)
  have h1 : 0 ≤ max 1 (wSrcC d) * (d.jmax * ((d.mult : ℝ) + (d.a : ℝ) ^ 2)) :=
    mul_nonneg hm (mul_nonneg hj (by positivity))
  have h2 : 0 ≤ stepTau d *
      (errC d β b₁ + max 1 (wSrcC d) * (d.jmax * ((d.mult : ℝ) + (d.a : ℝ) ^ 2))) /
        stepRate d β :=
    div_nonneg (mul_nonneg htau.le (add_nonneg herr h1)) hrate.le
  have h3 : 0 ≤ 2 * d.cI * d.a * (16 + 8 * (d.a : ℝ) ^ 2) := by positivity
  unfold stepC6
  exact le_add_of_nonneg_left (add_nonneg h2 h3)

private theorem llEngine_levC_nonneg (hd : d.Valid) (hr : Room d β b₁) : 0 ≤ levC d β b₁ := by
  have h1 := llEngine_geomC_nonneg hd hr
  unfold levC
  exact le_max_of_le_left (div_nonneg (mul_nonneg two_pos.le h1) hr.gapG_pos.le)

private theorem llEngine_changeC_nonneg (hd : d.Valid) (hr : Room d β b₁) :
    0 ≤ changeC d β b₁ := by
  have hβ : 0 < β := one_pos.trans ((hr.one_lt_b₁ hd).trans hr.lt)
  have hF := llEngine_famLoad_nonneg d
  have hl := llEngine_levC_nonneg hd hr
  have he := llEngine_exitLoadC_nonneg hd hr
  have hs := llEngine_stopClassC_nonneg hd hr
  unfold changeC
  positivity

private theorem llEngine_crudeC_nonneg (hd : d.Valid) (hr : Room d β b₁) :
    0 ≤ crudeC d β b₁ := by
  have hb : 0 < b₁ := one_pos.trans (hr.one_lt_b₁ hd)
  have hF := llEngine_famLoad_nonneg d
  have hg := llEngine_geomC_nonneg hd hr
  have hG := hr.gapG_pos
  unfold crudeC
  positivity

/-- The choice of `Lc` in the durations. -/
private theorem llEngine_log_choice {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) :
    0 ≤ Real.log (2 * (B + 1) + C + 1) ∧
      Real.exp (-Real.log (2 * (B + 1) + C + 1)) * B ≤ 1 / 2 ∧
      Real.exp (-Real.log (2 * (B + 1) + C + 1)) * C ≤ 1 := by
  have hS : 0 < 2 * (B + 1) + C + 1 := by linarith
  rw [Real.exp_neg, Real.exp_log hS]
  refine ⟨Real.log_nonneg (by linarith), ?_, ?_⟩
  · rw [inv_mul_le_iff₀ hS]
    linarith
  · rw [inv_mul_le_iff₀ hS]
    linarith

private theorem llEngine_levLc (hd : d.Valid) (hr : Room d β b₁) :
    0 ≤ levLc d β b₁ ∧
      Real.exp (-levLc d β b₁) * (4 * stepC6 d β b₁ + stepTau d * changeC d β b₁) ≤ 1 / 2 ∧
      Real.exp (-levLc d β b₁) * (d.cI + stepTau d * crudeC d β b₁) ≤ 1 := by
  have h1 := llEngine_one_le_stepC6 hd hr
  have h2 := mul_nonneg (llEngine_stepTau_pos hd).le (llEngine_changeC_nonneg hd hr)
  have h3 := mul_nonneg (llEngine_stepTau_pos hd).le (llEngine_crudeC_nonneg hd hr)
  unfold levLc
  exact llEngine_log_choice (by linarith) (add_nonneg hd.nonneg.2.2.1 h3)

/-- The parts of `cutC` are nonnegative. -/
private theorem llEngine_cut_nonneg (hd : d.Valid) (hr : Room d β b₁) :
    0 ≤ cutC0 d β b₁ ∧
      0 ≤ (2 + |Real.log (2 * stepC6 d β b₁)|) / Real.log (β / b₁) := by
  have hb0 : 0 < d.b₀ := one_pos.trans_le hd.b₀_ge
  have hb1 : 0 < b₁ := one_pos.trans (hr.one_lt_b₁ hd)
  have h1 : 0 < Real.log (b₁ / d.b₀) := Real.log_pos ((one_lt_div hb0).2 hr.b₀_lt)
  have h2 : 0 < Real.log (β / b₁) := Real.log_pos ((one_lt_div hb1).2 hr.lt)
  have h3 : 0 ≤ 2 / Real.log (b₁ / d.b₀) := div_nonneg two_pos.le h1.le
  have h4 : 0 ≤ 2 / Real.log (β / b₁) := div_nonneg two_pos.le h2.le
  refine ⟨?_, div_nonneg (add_nonneg two_pos.le (abs_nonneg _)) h2.le⟩
  unfold cutC0
  linarith

end Signs

/-! ## The durations -/

/-- The first level, `l = J`. -/
private theorem llEngine_dur_top {a Lc C₇ : ℝ} {n : ℕ} (ha : 0 < a) (hn : 1 ≤ n) (hC₇ : 0 ≤ C₇)
    (hq : Real.exp (-Lc) * C₇ ≤ 1) :
    Real.exp (-(a * (⌈(Lc + 2 * Real.log n) / a⌉₊ : ℕ))) * (C₇ * (n : ℝ) ^ 2) ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (exp_duration_le ha (by positivity)).trans ?_
  have e2 : Real.exp (-(Lc + 2 * Real.log n)) = Real.exp (-Lc) / (n : ℝ) ^ 2 := by
    rw [neg_add, Real.exp_add, Real.exp_neg (2 * Real.log n),
      show 2 * Real.log n = ((2 : ℕ) : ℝ) * Real.log n by norm_num, Real.exp_nat_mul,
      Real.exp_log hn0]
    rfl
  rw [e2]
  calc _ = Real.exp (-Lc) * C₇ := by field_simp
    _ ≤ 1 := hq

/-- The levels `1 ≤ l < J`. -/
private theorem llEngine_dur_mid {a Lc B C₆ r r' : ℝ} (ha : 0 < a) (hr : 0 < r) (hr' : 0 < r')
    (hB : 0 ≤ B) (hq : Real.exp (-Lc) * B ≤ C₆) :
    Real.exp (-(a * (⌈(Lc + (Real.log r' - Real.log r)) / a⌉₊ : ℕ))) * (B * r') ≤ C₆ * r := by
  refine (exp_duration_le ha (mul_nonneg hB hr'.le)).trans ?_
  have e2 : Real.exp (-(Lc + (Real.log r' - Real.log r))) = Real.exp (-Lc) * (r / r') := by
    rw [neg_add, Real.exp_add, neg_sub, Real.exp_sub, Real.exp_log hr, Real.exp_log hr']
  have h0 := hr'.ne'
  rw [e2]
  calc _ = Real.exp (-Lc) * B * r := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hq hr.le

/-- The last level, `l = 0`. -/
private theorem llEngine_dur_last {a Lc B r v : ℝ} (ha : 0 < a) (hr : 0 < r) (hv : 0 < v)
    (hB : 0 ≤ B) (hq : Real.exp (-Lc) * B ≤ 1 / 2) :
    Real.exp (-(a * (⌈(Lc + (Real.log r + Real.log (1 / v))) / a⌉₊ : ℕ))) * (B * r) ≤
      v / 2 := by
  refine (exp_duration_le ha (mul_nonneg hB hr.le)).trans ?_
  have e2 : Real.exp (-(Lc + (Real.log r + Real.log (1 / v)))) = Real.exp (-Lc) * (v / r) := by
    have h1 : Real.log (1 / v) = -Real.log v := by rw [one_div, Real.log_inv]
    rw [h1, show -(Lc + (Real.log r + -Real.log v)) = -Lc + (Real.log v - Real.log r) by ring,
      Real.exp_add, Real.exp_sub, Real.exp_log hv, Real.exp_log hr]
  have h0 := hr.ne'
  rw [e2]
  calc _ = Real.exp (-Lc) * B * v := by field_simp
    _ ≤ 1 / 2 * v := mul_le_mul_of_nonneg_right hq hv.le
    _ = _ := by ring

/-! ## The recursion with explicit durations -/

/-- `level_induction` with the durations of `sum_durations_le`. -/
private theorem llEngine_real {J TB N n : ℕ} (hJ : 1 ≤ J) (hn : 1 ≤ n) {W : ℕ → ℕ → ℝ}
    {a r : ℕ → ℝ} {e X c₃ C₆ C₅ C₇ Lc B₀ v : ℝ} (hc₃ : 0 < c₃) (he : 0 < e) (hX0 : 0 ≤ X)
    (hC₆ : 1 ≤ C₆) (hC₅ : 0 ≤ C₅) (hC₇ : 0 ≤ C₇) (hB₀ : 0 ≤ B₀) (hLc : 0 ≤ Lc) (hv : 0 < v)
    (hv1 : v ≤ 1) (hq1 : Real.exp (-Lc) * (4 * C₆ + C₅) ≤ 1 / 2)
    (hq2 : Real.exp (-Lc) * C₇ ≤ 1) (hr1 : ∀ l, 1 ≤ r l) (hrm : ∀ l, r l ≤ r (l + 1))
    (hrJ : r J ≤ n) (hX : ∀ l ≤ J, e / 2 ^ l * Real.log (r l) ≤ X)
    (hlJ : Real.log n ≤ 2 ^ J) (ha : ∀ l, a l = c₃ * 2 ^ l / e) (ha1 : ∀ l ≤ J, a l ≤ 1)
    (hstep : ∀ l, 1 ≤ l → l ≤ J → ∀ t, TB ≤ t → t < N →
      W l (t + 1) ≤ (1 - a l) * W l t + a l * (C₆ * r l))
    (hstep0 : ∀ t, TB ≤ t → t < N → W 0 (t + 1) ≤ (1 - a 0) * W 0 t + a 0 * B₀)
    (hchange : ∀ l < J, ∀ t, TB ≤ t → t ≤ N → W l t ≤ 2 * W (l + 1) t + C₅ * r (l + 1))
    (hcrude : ∀ t, TB ≤ t → t ≤ N → W J t ≤ C₇ * (n : ℝ) ^ 2) (hB₀v : B₀ ≤ v / 2)
    (hN : (TB : ℝ) + ((J : ℝ) + 1 + 1 / c₃ * (e * (2 * Lc + 3 + Real.log (1 / v)) +
      X * (5 * (1 + Real.log (1 + Real.log n))))) ≤ N) : W 0 N ≤ v := by
  have hr0 : ∀ l, 0 < r l := fun l => one_pos.trans_le (hr1 l)
  have hapos : ∀ l, 0 < a l := fun l => by
    rw [ha l]
    positivity
  have hB : 0 ≤ 4 * C₆ + C₅ := by linarith
  have hell : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hLv : 0 ≤ Real.log (1 / v) := Real.log_nonneg ((one_le_div hv).2 hv1)
  have hsum := sum_durations_le (J := J) (ρ := fun l => Real.log (r l)) hc₃ he hX0 hell hLc hLv
    (fun l => Real.log_nonneg (hr1 l)) (fun l => Real.log_le_log (hr0 l) (hrm l))
    (Real.log_le_log (hr0 J) hrJ) hX hlJ
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℕ, ∀ l, s l =
      ⌈(Lc + ((if l = J then 2 * Real.log n else Real.log (r (l + 1)) - Real.log (r l)) +
        (if l = 0 then Real.log (r 0) + Real.log (1 / v) else 0))) / a l⌉₊ :=
    ⟨_, fun _ => rfl⟩
  have hsum' : ∑ l ∈ range (J + 1), (s l : ℝ) ≤ (J : ℝ) + 1 + 1 / c₃ *
      (e * (2 * Lc + 3 + Real.log (1 / v)) + X * (5 * (1 + Real.log (1 + Real.log n)))) := by
    simpa only [hs, ha] using hsum
  have hNN : TB + ∑ l ∈ range (J + 1), s l ≤ N := by
    have h1 : ((TB + ∑ l ∈ range (J + 1), s l : ℕ) : ℝ) ≤ N := by
      rw [Nat.cast_add, Nat.cast_sum]
      exact (add_le_add le_rfl hsum').trans hN
    exact_mod_cast h1
  have sJ : s J = ⌈(Lc + 2 * Real.log n) / a J⌉₊ := by
    rw [hs J, ite_eq_left (rfl : J = J), ite_eq_right (show ¬ J = 0 by omega), add_zero]
  have sl : ∀ l, 1 ≤ l → l < J →
      s l = ⌈(Lc + (Real.log (r (l + 1)) - Real.log (r l))) / a l⌉₊ := by
    intro l hl1 hl
    rw [hs l, ite_eq_right (show ¬ l = J by omega), ite_eq_right (show ¬ l = 0 by omega),
      add_zero]
  have s0 : s 0 = ⌈(Lc + (Real.log (r 1) + Real.log (1 / v))) / a 0⌉₊ := by
    have e1 : Real.log (r 1) - Real.log (r 0) + (Real.log (r 0) + Real.log (1 / v)) =
        Real.log (r 1) + Real.log (1 / v) := by ring
    rw [hs 0, ite_eq_right (show ¬ 0 = J by omega), ite_eq_left (rfl : (0 : ℕ) = 0), zero_add, e1]
  refine level_induction (a := a) (r := r) (s := s) (C₆ := C₆) (C₅ := C₅) (B₀ := B₀)
    (D := C₇ * (n : ℝ) ^ 2) hJ (by linarith) hC₅ hB₀ (by positivity) (fun l => (hr0 l).le) ha1
    hstep hstep0 hchange hcrude ?_ ?_ ?_ hB₀v hNN
  · rw [sJ]
    exact (llEngine_dur_top (hapos J) hn hC₇ hq2).trans
      (hC₆.trans (le_mul_of_one_le_right (by linarith) (hr1 J)))
  · intro l hl1 hl
    rw [sl l hl1 hl]
    exact llEngine_dur_mid (hapos l) (hr0 l) (hr0 (l + 1)) hB (hq1.trans (by linarith))
  · rw [s0]
    exact llEngine_dur_last (hapos 0) (hr0 1) hv hB hq1

/-! ## The potentials of the levels -/

/-- The error `phi` at the levels `l ≥ 1`. -/
private theorem llEngine_phi_succ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {c l : ℕ} (hc : 1 ≤ c) (hl : 1 ≤ l) (K : ℕ) (x : ℝ) :
    phi G c (2 ^ l * c) K x = ((classes G (2 ^ l * c)).card : ℝ) := by
  have hne : ¬ 2 ^ l * c = c := by
    intro h0
    have h1 : 2 ≤ 2 ^ l := Nat.le_self_pow (by omega) 2
    have h2 := Nat.mul_le_mul_right c h1
    rw [h0] at h2
    omega
  unfold phi
  exact ite_eq_right hne

/-- The error `phi` at the level `0`. -/
private theorem llEngine_phi_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c K : ℕ) (x : ℝ) : phi G c (2 ^ 0 * c) K x = (n : ℝ) ^ 2 * x ^ K := by
  unfold phi
  exact ite_eq_left (by rw [pow_zero, one_mul])

/-- The decay of `y` from the weights: all levels, one after another. -/
private theorem llEngine_levels {d : DC} {M : ℕ} (hd : TreeValid d M) {β b₁ : ℝ}
    (hr : Room d β b₁) {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (Y : TreeData d M G) {c K J TB N : ℕ} {v X : ℝ} {eps : ℕ → ℝ} {epsK : ℝ}
    {b : ℕ → Fin n → ℝ} (hg : Geo d G c K)
    (hW : WeightHyp Y.toDecayData c K J TB (gapG d β) β b₁ (geomC d b₁) (sizeC d β b₁)
      eps epsK b)
    (hEK : (G.edgeFinset.card : ℝ) * (b₁ / β) ^ K ≤ 1) (hv : 0 < v) (hv1 : v ≤ 1) (hJ : 1 ≤ J)
    (hJE : 2 ^ J * c ≤ G.edgeFinset.card) (hlJ : Real.log n ≤ 2 ^ J)
    (hX : ∀ κ : ℕ, c ≤ κ → κ ≤ G.edgeFinset.card →
      (G.edgeFinset.card : ℝ) / κ * Real.log (classes G κ).card ≤ X)
    (hXc : (G.edgeFinset.card : ℝ) / c ≤ X)
    (hφ : stepC6 d β b₁ * ((n : ℝ) ^ 2 * (b₁ / β) ^ K) ≤ v / 2)
    (hN : (TB : ℝ) + ((J : ℝ) + 1 + 1 / stepRate d β * ((G.edgeFinset.card : ℝ) / c *
      (2 * levLc d β b₁ + 3 + Real.log (1 / v)) +
        X * (5 * (1 + Real.log (1 + Real.log n))))) ≤ N) : Y.y N ≤ v := by
  have hdv := hd.valid
  have hcI := hdv.nonneg.2.2.1
  have htau := llEngine_stepTau_pos hdv
  have hrate := llEngine_stepRate_pos hdv hr
  have hrate1 : stepRate d β ≤ 1 := llEngine_stepRate_le_one hdv
  have hC6 := llEngine_one_le_stepC6 hdv hr
  have hC5 := mul_nonneg htau.le (llEngine_changeC_nonneg hdv hr)
  have hC7 := mul_nonneg htau.le (llEngine_crudeC_nonneg hdv hr)
  obtain ⟨hLc, hq1, hq2⟩ := llEngine_levLc hdv hr
  have hb1 : 0 < b₁ := one_pos.trans (hr.one_lt_b₁ hdv)
  have hbβ : 0 ≤ b₁ / β := div_nonneg hb1.le (hb1.trans hr.lt).le
  have hE := hg.E_pos
  have hc := hg.c1
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have he0 : 0 < (G.edgeFinset.card : ℝ) / c := div_pos hE hc0
  have hn1 : 1 ≤ n := by have := hg.two; omega
  have hκE : ∀ l ≤ J, 2 ^ l * c ≤ G.edgeFinset.card := fun l hl =>
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hl)).trans hJE
  have hκc : ∀ l, c ≤ 2 ^ l * c := fun l => Nat.le_mul_of_pos_left _ (by positivity)
  have hex : ∀ l : ℕ, ∃ W : WBlocks G d.a 8, IsLevelFamily c (2 ^ l * c) K M W := fun l =>
    exists_levelBlocks hg.two hg.conn hg.c1 (hκc l) hg.cut hd.M_ge hd.a_eq hg.aK hg.Kn
  choose Wl hWl using hex
  obtain ⟨r, hrd⟩ : ∃ r : ℕ → ℝ, ∀ l, r l = ((classes G (2 ^ l * c)).card : ℝ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ l, a l =
      stepRate d β * 2 ^ l / ((G.edgeFinset.card : ℝ) / c) := ⟨_, fun _ => rfl⟩
  obtain ⟨W, hWd⟩ : ∃ W : ℕ → ℕ → ℝ, ∀ l t, W l t = Y.y t + stepTau d *
      WDD Y.toDecayData (levFam Y.B Wl l) (2 ^ l * c) K (gapMu d β) t (N - t) :=
    ⟨_, fun _ _ => rfl⟩
  have haeq : ∀ l, a l = stepRate d β * ((2 ^ l * c : ℕ) : ℝ) / G.edgeFinset.card := by
    intro l
    rw [ha l, div_div_eq_mul_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
  have ha1 : ∀ l ≤ J, a l ≤ 1 := by
    intro l hl
    rw [haeq l, div_le_one hE]
    have h1 : ((2 ^ l * c : ℕ) : ℝ) ≤ G.edgeFinset.card := by exact_mod_cast hκE l hl
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hrate1).trans h1
  have hstep : ∀ l ≤ J, ∀ t, TB ≤ t → t < N → W l (t + 1) ≤ (1 - a l) * W l t +
      a l * (stepC6 d β b₁ * phi G c (2 ^ l * c) K (b₁ / β)) := by
    intro l hl t ht htN
    have h := level_step hd hr hW hg hEK (hκc l) (hκE l hl) Wl l (hWl l) ht (N - (t + 1))
    rw [show N - (t + 1) + 1 = N - t by omega] at h
    rw [hWd l (t + 1), hWd l t, haeq l]
    refine h.trans (le_of_eq ?_)
    ring
  have hchange : ∀ l < J, ∀ t, TB ≤ t → t ≤ N →
      W l t ≤ 2 * W (l + 1) t + stepTau d * changeC d β b₁ * r (l + 1) := by
    intro l hl t ht _
    have h2κ : 2 * (2 ^ l * c) = 2 ^ (l + 1) * c := by ring
    have h := level_change hd hr hW hg (hκc l) (by rw [h2κ]; exact hκE (l + 1) hl) Wl l ht
      (N - t)
    rw [h2κ] at h
    have h1 := mul_le_mul_of_nonneg_left h htau.le
    have h2 := Y.y_nonneg t
    rw [hWd l t, hWd (l + 1) t, hrd (l + 1)]
    linarith
  have hcrude : ∀ t, TB ≤ t → t ≤ N →
      W J t ≤ (d.cI + stepTau d * crudeC d β b₁) * (n : ℝ) ^ 2 := by
    intro t _ _
    have h : WDD Y.toDecayData (levFam Y.B Wl J) (2 ^ J * c) K (gapMu d β) t (N - t) ≤
        crudeC d β b₁ * (n : ℝ) ^ 2 := level_crude hd hr hW hg (hκc J) (levFam Y.B Wl J) t (N - t)
    have h1 := Y.y_le t
    have h2 := mul_le_mul_of_nonneg_left h htau.le
    have h3 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    have h4 := mul_le_mul_of_nonneg_left h3 hcI
    rw [hWd J t]
    linarith
  have hfin : W 0 N ≤ v := by
    refine llEngine_real (W := W) (r := r) (a := a) hJ hn1 hrate he0 (he0.le.trans hXc) hC6 hC5
      (add_nonneg hcI hC7) (mul_nonneg (zero_le_one.trans hC6)
        (mul_nonneg (sq_nonneg (n : ℝ)) (pow_nonneg hbβ K)))
      hLc hv hv1 hq1 hq2 ?_ ?_ ?_ ?_ hlJ ha ha1 ?_ ?_ hchange hcrude hφ hN
    · intro l
      rw [hrd l]
      exact_mod_cast hg.classes_pos (2 ^ l * c)
    · intro l
      rw [hrd l, hrd (l + 1)]
      exact_mod_cast classes_card_mono (G := G)
        (Nat.mul_le_mul_right c (Nat.pow_le_pow_right two_pos (Nat.le_succ l)))
    · rw [hrd J]
      exact_mod_cast classes_card_le (G := G) (2 ^ J * c)
    · intro l hl
      have h := hX (2 ^ l * c) (hκc l) (hκE l hl)
      rw [hrd l, div_div]
      rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm ((2 : ℝ) ^ l)] at h
    · intro l hl1 hl t ht htN
      have h := hstep l hl t ht htN
      rwa [llEngine_phi_succ G hc hl1, ← hrd l] at h
    · intro t ht htN
      have h := hstep 0 (Nat.zero_le _) t ht htN
      rwa [llEngine_phi_zero G] at h
  have h1 : 0 ≤ stepTau d *
      WDD Y.toDecayData (levFam Y.B Wl 0) (2 ^ 0 * c) K (gapMu d β) N (N - N) :=
    mul_nonneg htau.le (WDD_nonneg hdv hE _ _ (hr.gapMu_pos hdv).le _ _)
  rw [hWd 0 N] at hfin
  linarith

/-- The number `J` of levels. -/
private theorem llEngine_exists_J {K : ℕ} (hK : 2 ≤ K) :
    ∃ J : ℕ, 1 ≤ J ∧ K ≤ 2 ^ J ∧ 2 ^ J < 2 * K ∧ (J : ℝ) + 1 ≤ 2 * (1 + Real.log K) := by
  obtain ⟨J, hJ1, hJ2⟩ : ∃ J, K ≤ 2 ^ J ∧ 2 ^ J < 2 * K := by
    refine ⟨Nat.clog 2 K, Nat.le_pow_clog one_lt_two K, ?_⟩
    have h := Nat.pow_pred_clog_lt_self one_lt_two (by omega : 1 < K)
    have h0 := Nat.clog_pos one_lt_two (by omega : 2 ≤ K)
    obtain ⟨j, hj⟩ : ∃ j, Nat.clog 2 K = j + 1 := ⟨Nat.clog 2 K - 1, by omega⟩
    rw [hj] at h ⊢
    rw [pow_succ]
    simp only [Nat.pred_succ] at h
    omega
  have hJ : 1 ≤ J := by
    by_contra h
    have h0 : J = 0 := by omega
    subst h0
    rw [pow_zero] at hJ1
    omega
  refine ⟨J, hJ, hJ1, hJ2, ?_⟩
  have hK0 : (0 : ℝ) < K := by
    have : 0 < K := by omega
    exact_mod_cast this
  have h1 : (2 : ℝ) ^ J ≤ 2 * K := by exact_mod_cast hJ2.le
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_mul two_ne_zero hK0.ne'] at h2
  have h3 := half_lt_log_two
  have h4 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have h5 := mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h3.le)
  nlinarith only [h2, h5]

/-- **Decay of the global entropy.** `c` is a lower bound on all cuts, `E` the number of edges, `K ≤ n/4` a size cut-off
of order at least `1 + log n + log (1/v)`, and `X` bounds `E/c` and `(E/κ) log |classes G κ|` for all `c ≤ κ ≤ E`. After
`engineCount` gates the global relative entropy is at most `v`. -/
theorem engine_decay_explicit {d : DC} {M : ℕ} (hd : TreeValid d M) {β b₁ : ℝ} (hr : Room d β b₁) {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (Y : TreeData d M G) {c K : ℕ} {v X : ℝ} (hn : 3 ≤ n)
    (hconn : G.Connected) (hc : 1 ≤ c)
    (hcut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card)
    (hcn : c * n ≤ 2 * G.edgeFinset.card) (hv : 0 < v) (hv1 : v ≤ 1)
    (hK : cutC d β b₁ * (1 + Real.log n + Real.log (1 / v)) ≤ K) (hKn : 4 * K ≤ n)
    (hX : ∀ κ : ℕ, c ≤ κ → κ ≤ G.edgeFinset.card →
      (G.edgeFinset.card : ℝ) / κ * Real.log (classes G κ).card ≤ X)
    (hXc : (G.edgeFinset.card : ℝ) / c ≤ X) {N : ℕ}
    (hN : engineCount d β b₁ K n ((G.edgeFinset.card : ℝ) / c) X v ≤ N) : Y.y N ≤ v := by
  have hdv := hd.valid
  have hn1 : 1 ≤ n := by omega
  have hell : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hLv : 0 ≤ Real.log (1 / v) := Real.log_nonneg ((one_le_div hv).2 hv1)
  -- the parts of the size cut-off
  obtain ⟨hp0, hp1⟩ := llEngine_cut_nonneg hdv hr
  have ha0 : (0 : ℝ) ≤ d.a := Nat.cast_nonneg _
  have hcut_eq : cutC d β b₁ = cutC0 d β b₁ +
      (2 + |Real.log (2 * stepC6 d β b₁)|) / Real.log (β / b₁) + ((d.a : ℝ) + 2) := rfl
  have hCK : ∀ x : ℝ, x ≤ cutC d β b₁ → x * (1 + Real.log n + Real.log (1 / v)) ≤ K :=
    fun x hx => (mul_le_mul_of_nonneg_right hx (by linarith)).trans hK
  have hK0 : cutC0 d β b₁ * (1 + Real.log n) ≤ K :=
    (mul_le_mul_of_nonneg_left (by linarith) hp0).trans
      (hCK _ (by rw [hcut_eq]; linarith))
  have hK1 := hCK ((2 + |Real.log (2 * stepC6 d β b₁)|) / Real.log (β / b₁))
    (by rw [hcut_eq]; linarith)
  have hK2 := hCK ((d.a : ℝ) + 2) (by rw [hcut_eq]; linarith)
  have hKa : (d.a : ℝ) + 2 ≤ K :=
    (le_mul_of_one_le_right (by linarith) (by linarith)).trans hK2
  have hKa' : d.a + 2 ≤ K := by exact_mod_cast hKa
  have hKl : Real.log n ≤ K := by
    nlinarith only [hK2, ha0, hell, hLv, mul_nonneg ha0 hell, mul_nonneg ha0 hLv]
  -- the levels
  obtain ⟨J, hJ, hJ1, hJ2, hJK⟩ := llEngine_exists_J (by omega : 2 ≤ K)
  have hJE : 2 ^ J * c ≤ G.edgeFinset.card := by
    have h1 := Nat.mul_le_mul_right c hJ2.le
    have h2 := Nat.mul_le_mul_right c hKn
    nlinarith only [h1, h2, hcn]
  have hlJ : Real.log n ≤ 2 ^ J := hKl.trans (by exact_mod_cast hJ1)
  have hg : Geo d G c K := ⟨hconn, by omega, by omega, by omega, hc, hcut⟩
  obtain ⟨TB, eps, epsK, b, hTB, hEK, hW⟩ := exists_weightHyp_explicit hdv hr Y.toDecayData hn
    hconn hc hcut hcn hK0 hKn hJ1 hJ2 hX
  have hC6 : 0 < stepC6 d β b₁ := one_pos.trans_le (llEngine_one_le_stepC6 hdv hr)
  refine llEngine_levels hd hr Y hg hW hEK hv hv1 hJ hJE hlJ hX hXc
    (phi_zero_le (hr.one_lt_b₁ hdv).le hr.lt hC6 hn1 hv hv1 hK1) (le_trans ?_ hN)
  have h5 : X * (5 * (1 + Real.log (1 + Real.log n))) =
      5 * X * (1 + Real.log (1 + Real.log n)) := by ring
  rw [h5]
  unfold engineCount
  linarith only [hTB, hJK]

end StrongKDesign.ScaleChain

end
