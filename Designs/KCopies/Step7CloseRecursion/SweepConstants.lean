import Designs.Model.SweepStatement
import Designs.Constants.PairDefect
import Designs.KCopies.Step7CloseRecursion.DefectSum

/-!
# Constants of the sweep theorem

Real-arithmetic inequalities for the block scale `gsM` and its threshold `gsP1` (`Designs/Model/SweepStatement.lean`),
and for the terms of the closing recursion `sweep_close`. They are used for the `Q` sectors along consecutive sweeps
in `Designs/KCopies/Step7CloseRecursion/Decay.lean` and `Designs/KCopies/Step7CloseRecursion/Constants.lean`.

## Main results

* `gsM_ge`, `sixteen_le_gsM`, `gsP1_le_two_pow`: lower bounds on `gsM`;
* `gs_disc`, `gs_disc_ratio`: the discount factor for a rate `mu ≤ 1/40`;
* `gs_small1`: the memory term of the closing recursion is small;
* `gs_first_le`, `gs_second_le`: upper bounds on the two terms of the decay bound, for arbitrary real parameters.

The inequalities for the constants `gsMuInv`, `gsZ0`, `gsY`, `gsL` are in
`Misc/Designs/StrongKDesign/Tools/BellDefect/SweepConst.lean`.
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

/-! ## The rate and the discount -/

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

end StrongKDesign

end
