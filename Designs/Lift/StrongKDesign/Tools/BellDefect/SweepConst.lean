import StrongKDesign.SweepStatement
import StrongKDesign.Tools.BellDefect.SingleConst
import StrongKDesign.Tools.BellDefect.SweepDecay

/-!
# Constants of the sweep theorem

The real-arithmetic inequalities for the constants `gsM`, `gsMuInv`, `gsZ0`, `gsY`, `gsL`, `gsNQ` of
`StrongKDesign/SweepStatement.lean`, in the form in which `qsec_decay_of_family_sweep`
(`StrongKDesign/Tools/BellDefect/SweepDecay.lean`) needs them.

## Main results

* `gs_small1`: the memory term of the closing recursion is small;
* `gs_small2`: the rate `1/gsMuInv` is admissible;
* `gs_first_le`, `gs_second_le`: the two terms of the decay bound in terms of `gsZ0` and `gsY`;
* `gs_term1`, `gs_term2`: each is at most `midTmin k θ / 2`.
-/

noncomputable section

namespace StrongKDesign

variable {n q k g r r' : ℕ} {Δ θ : ℝ}

/-! ## Size and positivity -/

theorem gsM_ge (q k g : ℕ) (Δ : ℝ) : 32 * pfW q k ≤ gsM q k g Δ := le_max_left _ _

theorem sixteen_le_gsM (q k g : ℕ) (Δ : ℝ) : 16 ≤ gsM q k g Δ := by
  have := gsM_ge q k g Δ
  have := five_le_pfW q k
  omega

theorem gsM_pos (q k g : ℕ) (Δ : ℝ) : (0 : ℝ) < gsM q k g Δ := by
  have := sixteen_le_gsM q k g Δ
  exact_mod_cast (by omega : 0 < gsM q k g Δ)

theorem gsP1_pos (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) : 0 < gsP1 q k g Δ := by
  unfold gsP1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlog := rs_log_q_pos hq
  have hC := rsCSk_pos hq k
  have hF := lcF_pos' hq k hΔ
  positivity

theorem gsP1_le_two_pow (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) : gsP1 q k g Δ ≤ 2 ^ gsM q k g Δ :=
  two_pow_ge_of_logb (gsP1_pos hq hk hΔ) (le_max_right _ _)

theorem gsAS_nonneg (hq : 2 ≤ q) (hΔ : 0 < Δ) : 0 ≤ gsAS q k g Δ :=
  mul_nonneg (mul_nonneg (by norm_num) (lcE_pos' hq k hΔ _).le) arbPsweep_nonneg

theorem gsB_nonneg (hq : 2 ≤ q) (hΔ : 0 < Δ) : 0 ≤ gsB q k g Δ := by
  have := gsAS_nonneg (k := k) (g := g) hq hΔ
  unfold gsB
  positivity

theorem gsC0_pos (q k g : ℕ) (Δ : ℝ) : 0 < gsC0 q k g Δ := by
  unfold gsC0
  have := gsM_pos q k g Δ
  have := pfGamma_pos'
  positivity

theorem forty_le_gsMuInv (hq : 2 ≤ q) (hΔ : 0 < Δ) : 40 ≤ gsMuInv q k g Δ := by
  have h1 := gsB_nonneg (k := k) (g := g) hq hΔ
  have h2 := (gsC0_pos q k g Δ).le
  have : 0 ≤ 4 * gsB q k g Δ * gsC0 q k g Δ := by positivity
  unfold gsMuInv
  linarith

theorem gsMuInv_pos (hq : 2 ≤ q) (hΔ : 0 < Δ) : 0 < gsMuInv q k g Δ := by
  linarith [forty_le_gsMuInv (k := k) (g := g) hq hΔ]

theorem gsZ0_pos (hn : 2 ≤ n) (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) : 0 < gsZ0 n q k g Δ := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog := rs_log_q_pos hq
  have hB := gsB_nonneg (k := k) (g := g) hq hΔ
  have hC0 := gsC0_pos q k g Δ
  have h7 := rsC7k_pos hq hk (gsM q k g Δ)
  have hb := rsBk_pos hq k
  unfold gsZ0
  positivity

theorem gsY_pos (hn : 2 ≤ n) (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hθ : 0 < θ) : 0 < gsY n q k g Δ θ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hC0 := gsC0_pos q k g Δ
  have h7 := rsC7k_pos hq hk (gsM q k g Δ)
  have hb := rsBk_pos hq k
  have hmu := gsMuInv_pos (k := k) (g := g) hq hΔ
  have hT := midTmin_pos (k := k) hθ
  unfold gsY
  positivity

/-! ## The rate and the discount -/

theorem gs_mu (hq : 2 ≤ q) (hΔ : 0 < Δ) : 0 < 1 / gsMuInv q k g Δ ∧ 1 / gsMuInv q k g Δ ≤ 1 / 40 :=
  ⟨one_div_pos.2 (gsMuInv_pos hq hΔ), one_div_le_one_div_of_le (by norm_num) (forty_le_gsMuInv hq hΔ)⟩

theorem gs_disc {mu lam : ℝ} (hmu : mu ≤ 1 / 40) (hlam0 : 0 < lam) (hlam : lam ≤ 9 / 10) :
    31 / 400 ≤ 1 - (1 + mu) * lam := by nlinarith

theorem gs_disc_ratio {mu lam : ℝ} (hmu0 : 0 < mu) (hmu : mu ≤ 1 / 40) (hlam0 : 0 < lam) (hlam : lam ≤ 9 / 10) :
    0 ≤ (1 + mu) / (1 - (1 + mu) * lam) ^ 2 ∧ (1 + mu) / (1 - (1 + mu) * lam) ^ 2 ≤ 171 := by
  have h := gs_disc hmu hlam0 hlam
  have h2 : (31 / 400 : ℝ) ^ 2 ≤ (1 - (1 + mu) * lam) ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ## Smallness -/

theorem gs_small1_aux (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hrk : (r + 1) + (r' + 1) ≤ k) {M : ℕ} (hM : 16 ≤ M)
    (hP : gsP1 q k g Δ ≤ 2 ^ M) {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 171) :
    lem7C q r r' (9 * M + 1) * R * (swW q k r r' g Δ 6 (2 * M) * (25 * (M : ℝ) ^ 2)) ≤ 1 / 4 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hQ : (0 : ℝ) < (q : ℝ) ^ (2 * M) := by positivity
  have hlam1 := stepLam_eighth_le hq
  have hF := (lcF_pos' hq k hΔ).le
  have hS0 : 0 ≤ sdCS q k r r' := stepCS_rs_nonneg (k := k) (r := r) (r' := r') hq
  have hS1 : sdCS q k r r' ≤ rsCSk q k := stepCS_le_rsCSk hq hrk
  have hC0 := (rsCSk_pos hq k).le
  have hA := lem7C_le_rsC7k hq hrk M
  have hA0 := lem7C_nonneg (by omega : 1 ≤ q) r r' (9 * M + 1)
  have hW := rsC7k_mul_le hq hk hM
  have hC7 := (rsC7k_pos hq hk M).le
  have hlog := rs_log_q_nonneg hq
  have hK := swK_nonneg (by omega : 1 ≤ q) k
  have hN1 : (1 : ℝ) ≤ ((9 * M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 9 * M + 1)
  have hm4 : (M : ℝ) ^ 4 ≤ 2 ^ M := by exact_mod_cast pow_four_le_two_pow hM
  have h2 : gsP1 q k g Δ * (M : ℝ) ^ 4 ≤ (q : ℝ) ^ (2 * M) := by
    calc gsP1 q k g Δ * (M : ℝ) ^ 4 ≤ 2 ^ M * 2 ^ M := mul_le_mul hP hm4 (by positivity) (by positivity)
      _ ≤ (q : ℝ) ^ (2 * M) := two_pow_mul_two_pow_le hq M
  have hD : (0 : ℝ) < 1 - stepLam q (1 / 8) := by linarith
  have hD10 : 1 / (1 - stepLam q (1 / 8)) ≤ 10 := by rw [div_le_iff₀ hD]; linarith
  have hD0 : 0 ≤ 1 / (1 - stepLam q (1 / 8)) := by positivity
  have hX : lem7C q r r' (9 * M + 1) * (M : ℝ) ^ 2 ≤ 13200 * (k : ℝ) ^ 3 * Real.log q * (M : ℝ) ^ 4 := by
    have h3 : rsC7k q k M * 1 ≤ rsC7k q k M * ((9 * M + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hN1 hC7
    rw [mul_one] at h3
    exact (mul_le_mul_of_nonneg_right (hA.trans h3) (sq_nonneg _)).trans hW
  have hSF : sdCS q k r r' * lcF q k Δ * swK q k ≤ rsCSk q k * lcF q k Δ * swK q k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS1 hF) hK
  have hSF0 : 0 ≤ sdCS q k r r' * lcF q k Δ * swK q k := mul_nonneg (mul_nonneg hS0 hF) hK
  have hRD : R * (1 / (1 - stepLam q (1 / 8))) ≤ 171 * 10 := mul_le_mul hR hD10 hD0 (by norm_num)
  have hH0 : 0 ≤ 13200 * (k : ℝ) ^ 3 * Real.log q * (M : ℝ) ^ 4 := by positivity
  have h4 := mul_le_mul (mul_le_mul hX hSF hSF0 hH0) hRD (mul_nonneg hR0 hD0)
    (mul_nonneg hH0 (mul_nonneg (mul_nonneg hC0 hF) hK))
  have hG : (0 : ℝ) ≤ 150 * (1 + 2 * ((g : ℝ) + 1) ^ 2) := by positivity
  have h5 := mul_le_mul_of_nonneg_right h4 hG
  have key : lem7C q r r' (9 * M + 1) * R * (swW q k r r' g Δ 6 (2 * M) * (25 * (M : ℝ) ^ 2)) =
      lem7C q r r' (9 * M + 1) * (M : ℝ) ^ 2 * (sdCS q k r r' * lcF q k Δ * swK q k) *
        (R * (1 / (1 - stepLam q (1 / 8)))) * (150 * (1 + 2 * ((g : ℝ) + 1) ^ 2)) / (q : ℝ) ^ (2 * M) := by
    unfold swW
    ring
  have e : 13200 * (k : ℝ) ^ 3 * Real.log q * (M : ℝ) ^ 4 * (rsCSk q k * lcF q k Δ * swK q k) * (171 * 10) *
      (150 * (1 + 2 * ((g : ℝ) + 1) ^ 2)) = gsP1 q k g Δ * (M : ℝ) ^ 4 / 4 := by
    unfold gsP1 swK
    ring
  rw [key, div_le_iff₀ hQ]
  linarith

/-- The memory term of the closing recursion is small. -/
theorem gs_small1 (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hrk : (r + 1) + (r' + 1) ≤ k) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R ≤ 171) :
    lem7C q r r' (9 * gsM q k g Δ + 1) * R *
      (swW q k r r' g Δ 6 (2 * gsM q k g Δ) * (25 * ((gsM q k g Δ : ℕ) : ℝ) ^ 2)) ≤ 1 / 4 :=
  gs_small1_aux hq hk hΔ hrk (sixteen_le_gsM q k g Δ) (gsP1_le_two_pow hq hk hΔ) hR0 hR

/-- The coefficient of the entropy production is at most `gsB`. -/
theorem gs_coef_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hrk : (r + 1) + (r' + 1) ≤ k) {R mu : ℝ} (hR0 : 0 ≤ R)
    (hR : R ≤ 171) (hmu : mu ≤ 1 / 40) :
    swA q k g Δ 6 (9 * gsM q k g Δ + 1) * (1 + mu) + lem7C q r r' (9 * gsM q k g Δ + 1) * R *
      (swW q k r r' g Δ 6 (2 * gsM q k g Δ) * (16 * ((g : ℝ) + 1) ^ 2)) ≤ gsB q k g Δ := by
  have h1 := gs_small1 (g := g) hq hk hΔ hrk hR0 hR
  have hAS := gsAS_nonneg (k := k) (g := g) hq hΔ
  have hM : (16 : ℝ) ≤ gsM q k g Δ := by exact_mod_cast sixteen_le_gsM q k g Δ
  have e : swA q k g Δ 6 (9 * gsM q k g Δ + 1) = gsAS q k g Δ := rfl
  rw [e]
  set Z := lem7C q r r' (9 * gsM q k g Δ + 1) * R * swW q k r r' g Δ 6 (2 * gsM q k g Δ) with hZ
  have h2 : Z * (25 * ((gsM q k g Δ : ℕ) : ℝ) ^ 2) ≤ 1 / 4 := by rw [hZ]; linarith
  have hZ1 : Z * 16 ≤ 1 := by
    rcases le_total Z 0 with h | h
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (gsM q k g Δ : ℝ) ^ 2 by nlinarith) h]
  have h3 := mul_le_mul_of_nonneg_right hZ1 (sq_nonneg ((g : ℝ) + 1))
  have h4 := mul_le_mul_of_nonneg_left hmu hAS
  have e2 : lem7C q r r' (9 * gsM q k g Δ + 1) * R *
      (swW q k r r' g Δ 6 (2 * gsM q k g Δ) * (16 * ((g : ℝ) + 1) ^ 2)) = Z * 16 * ((g : ℝ) + 1) ^ 2 := by
    rw [hZ]; ring
  rw [e2]
  unfold gsB
  linarith

/-- The rate `1/gsMuInv` is admissible. -/
theorem gs_small2 (hq : 2 ≤ q) (hΔ : 0 < Δ) {c : ℝ} (hc : c ≤ gsB q k g Δ) :
    c * (pfGamma * (3 * gsM q k g Δ)) * (1 / gsMuInv q k g Δ) ≤ 1 / 4 := by
  have hC0 := (gsC0_pos q k g Δ).le
  have h := mul_le_mul_of_nonneg_right hc hC0
  have e : c * (pfGamma * (3 * gsM q k g Δ)) = c * gsC0 q k g Δ := rfl
  rw [e, mul_one_div, div_le_iff₀ (gsMuInv_pos hq hΔ)]
  unfold gsMuInv
  linarith

/-! ## The two terms of the decay bound -/

theorem gs_first_le {C0 B c x0 c7 c7k qf W b bk D y0 nn kk lq N : ℝ} (hC0 : 0 ≤ C0) (hB : 0 ≤ B) (hc : c ≤ B)
    (hn1 : 1 ≤ nn) (hk0 : 0 ≤ kk) (hl0 : 0 ≤ lq) (hN : 0 ≤ N) (hx0 : 0 ≤ x0) (hx : x0 ≤ 2 * nn * kk * lq)
    (hc70 : 0 ≤ c7) (hc7 : c7 ≤ c7k) (hq0 : 0 ≤ qf) (hq1 : qf ≤ 1) (hW0 : 0 ≤ W) (hW : W ≤ nn ^ 2)
    (hb0 : 0 ≤ b) (hb : b ≤ bk) (hD : 31 / 400 ≤ D) (hy : y0 ≤ nn ^ 2 * (2 * kk * N * lq)) :
    2 * C0 * (c * x0 + c7 * (qf * (W * b / D)) + y0 / 4) ≤
      2 * C0 * nn ^ 4 * (2 * B * kk * lq + 14 * c7k * bk + kk * N * lq) := by
  have hD0 : 0 < D := by linarith
  have hn2 : nn ≤ nn ^ 4 := by simpa using pow_le_pow_right₀ hn1 (show 1 ≤ 4 by norm_num)
  have hn3 : nn ^ 2 ≤ nn ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
  have hn0 : 0 ≤ nn ^ 4 := by positivity
  have h1 : c * x0 ≤ nn ^ 4 * (2 * B * kk * lq) := by
    calc c * x0 ≤ B * x0 := mul_le_mul_of_nonneg_right hc hx0
      _ ≤ B * (2 * nn * kk * lq) := mul_le_mul_of_nonneg_left hx hB
      _ = nn * (2 * B * kk * lq) := by ring
      _ ≤ nn ^ 4 * (2 * B * kk * lq) := mul_le_mul_of_nonneg_right hn2 (by positivity)
  have hbk : 0 ≤ bk := hb0.trans hb
  have hWb : W * b ≤ nn ^ 4 * bk := mul_le_mul (hW.trans hn3) hb hb0 hn0
  have hWD : W * b / D ≤ nn ^ 4 * bk * 14 := by
    rw [div_le_iff₀ hD0]
    have : nn ^ 4 * bk ≤ nn ^ 4 * bk * (14 * D) := le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  have hWD0 : 0 ≤ W * b / D := by positivity
  have h2 : c7 * (qf * (W * b / D)) ≤ nn ^ 4 * (14 * c7k * bk) := by
    have h3 : qf * (W * b / D) ≤ nn ^ 4 * bk * 14 := (mul_le_of_le_one_left hWD0 hq1).trans hWD
    calc _ ≤ c7k * (nn ^ 4 * bk * 14) := mul_le_mul hc7 h3 (mul_nonneg hq0 hWD0) (hc70.trans hc7)
      _ = _ := by ring
  have h4 : y0 / 4 ≤ nn ^ 4 * (kk * N * lq) := by
    have h5 := mul_le_mul_of_nonneg_right hn3 (show 0 ≤ 2 * kk * N * lq by positivity)
    have h6 : 0 ≤ nn ^ 4 * (kk * N * lq) := by positivity
    linarith
  have h7 : c * x0 + c7 * (qf * (W * b / D)) + y0 / 4 ≤
      nn ^ 4 * (2 * B * kk * lq + 14 * c7k * bk + kk * N * lq) := by linarith
  calc _ ≤ 2 * C0 * (nn ^ 4 * (2 * B * kk * lq + 14 * c7k * bk + kk * N * lq)) :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = _ := by ring

theorem gs_second_le {C0 c7 c7k qf W bL bLk muI nn : ℝ} (hC0 : 0 ≤ C0) (hc70 : 0 ≤ c7) (hc7 : c7 ≤ c7k)
    (hq0 : 0 ≤ qf) (hq1 : qf ≤ 1) (hW0 : 0 ≤ W) (hW : W ≤ nn ^ 2) (hn1 : 1 ≤ nn) (hbL0 : 0 ≤ bL) (hbL : bL ≤ bLk)
    (hmuI : 1 ≤ muI) :
    2 * C0 * c7 * (qf * (bL * W)) * (1 + 1 / muI) / (1 / muI) ≤ 20 * C0 * c7k * nn ^ 4 * muI * bLk := by
  have hmu0 : 0 < muI := by linarith
  have e : 2 * C0 * c7 * (qf * (bL * W)) * (1 + 1 / muI) / (1 / muI) =
      2 * C0 * (c7 * (qf * (bL * W))) * (muI + 1) := by field_simp
  have hn3 : nn ^ 2 ≤ nn ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
  have h1 : bL * W ≤ bLk * nn ^ 4 := mul_le_mul hbL (hW.trans hn3) hW0 (hbL0.trans hbL)
  have h2 : qf * (bL * W) ≤ bLk * nn ^ 4 := (mul_le_of_le_one_left (by positivity) hq1).trans h1
  have h3 : c7 * (qf * (bL * W)) ≤ c7k * (bLk * nn ^ 4) := mul_le_mul hc7 h2 (by positivity) (hc70.trans hc7)
  have h0 : 0 ≤ c7k * (bLk * nn ^ 4) := by
    have := hc70.trans hc7
    have := hbL0.trans hbL
    positivity
  rw [e]
  calc _ ≤ 2 * C0 * (c7k * (bLk * nn ^ 4)) * (10 * muI) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

theorem amax_lt_gsL (n q k g : ℕ) (Δ θ : ℝ) : 9 * gsM q k g Δ + 1 < gsL n q k g Δ θ := by
  unfold gsL
  have := le_max_right ⌈Real.logb q (gsY n q k g Δ θ)⌉₊ (5 * gsM q k g Δ + 1)
  omega

theorem gsL_div_le (hn : 2 ≤ n) (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hθ : 0 < θ) :
    ((gsL n q k g Δ θ : ℝ) + 1) / (q : ℝ) ^ gsL n q k g Δ θ ≤ 2 / gsY n q k g Δ θ := by
  have hY := gsY_pos (g := g) hn hq hk hΔ hθ
  have h2 : 2 * ⌈Real.logb q (gsY n q k g Δ θ)⌉₊ ≤ gsL n q k g Δ θ := by
    unfold gsL
    have := le_max_left ⌈Real.logb q (gsY n q k g Δ θ)⌉₊ (5 * gsM q k g Δ + 1)
    omega
  exact (succ_div_pow_le hq h2).trans
    (div_le_div_of_nonneg_left (by norm_num) hY (pow_le_of_logb_le hq hY le_rfl))

theorem gs_term2 (hn : 2 ≤ n) (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hθ : 0 < θ) :
    20 * gsC0 q k g Δ * rsC7k q k (gsM q k g Δ) * (n : ℝ) ^ 4 * gsMuInv q k g Δ *
      (rsBk q k * ((gsL n q k g Δ θ : ℝ) + 1) / (q : ℝ) ^ gsL n q k g Δ θ) ≤ midTmin k θ / 2 := by
  have hn0 : (0 : ℝ) < (n : ℝ) ^ 4 := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hC0 := gsC0_pos q k g Δ
  have h7 := rsC7k_pos hq hk (gsM q k g Δ)
  have hB := rsBk_pos hq k
  have hmu := gsMuInv_pos (k := k) (g := g) hq hΔ
  have hT := midTmin_pos (k := k) hθ
  have h1 : rsBk q k * ((gsL n q k g Δ θ : ℝ) + 1) / (q : ℝ) ^ gsL n q k g Δ θ ≤
      rsBk q k * (2 / gsY n q k g Δ θ) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (gsL_div_le hn hq hk hΔ hθ) hB.le
  have h2 := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ 20 * gsC0 q k g Δ * rsC7k q k (gsM q k g Δ) * (n : ℝ) ^ 4 * gsMuInv q k g Δ by positivity)
  have h3 := term2_arith hC0 h7 hn0 hmu hB hT
  have h4 : gsY n q k g Δ θ = 80 * gsC0 q k g Δ * rsC7k q k (gsM q k g Δ) * (n : ℝ) ^ 4 * gsMuInv q k g Δ *
      rsBk q k / midTmin k θ := rfl
  rw [h4] at h2
  linarith

theorem gs_term1 (hn : 2 ≤ n) (hq : 2 ≤ q) (hk : 2 ≤ k) (hΔ : 0 < Δ) (hθ : 0 < θ) {T : ℕ}
    (hT : gsNQ n q k g Δ θ ≤ T) : gsZ0 n q k g Δ / (1 + 1 / gsMuInv q k g Δ) ^ T ≤ midTmin k θ / 2 := by
  have hmu := gsMuInv_pos (k := k) (g := g) hq hΔ
  obtain ⟨hu0, hu1⟩ := gs_mu (k := k) (g := g) hq hΔ
  have hZ := gsZ0_pos (g := g) hn hq hk hΔ
  have hTm := midTmin_pos (k := k) hθ
  have hX : 0 < 2 * gsZ0 n q k g Δ / midTmin k θ := by positivity
  have hT' : 2 / (1 / gsMuInv q k g Δ) * Real.log (2 * gsZ0 n q k g Δ / midTmin k θ) ≤ T := by
    have e : 2 / (1 / gsMuInv q k g Δ) = 2 * gsMuInv q k g Δ := by field_simp
    rw [e]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hT)
  have hmain := le_one_add_pow hu0 (by linarith) hX hT'
  rw [div_le_iff₀ (by positivity)]
  have := (div_le_iff₀ hTm).mp hmain
  linarith

end StrongKDesign

end
