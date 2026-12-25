import StrongKDesign.Tools.BellDefect.SweepConst
import StrongKDesign.SweepStatement
import StrongKDesign.Tools.BellDefect.SingleConst
import StrongKDesign.Tools.BellDefect.SweepDecay
import Misc.Designs.StrongKDesign.SweepStatement
import Misc.Designs.StrongKDesign.Tools.BellDefect.SweepDecay

/-!
# Constants of the sweep theorem: superseded part

Companion of `Designs/Lift/StrongKDesign/Tools/BellDefect/SweepConst.lean`,
which holds the declarations that the main line uses.

The real-arithmetic inequalities for the constants `gsMuInv`, `gsZ0`, `gsY`, `gsL` of
`Misc/Designs/StrongKDesign/SweepStatement.lean`, in the form in which `qsec_decay_of_family_sweep`
(`Misc/Designs/StrongKDesign/Tools/BellDefect/SweepDecay.lean`) needs them.

## Main declarations

* `gs_coef_le`: the coefficient of the entropy production is at most `gsB`;
* `gs_small2`: the rate `1/gsMuInv` is admissible;
* `amax_lt_gsL`: the cutoff `gsL` is larger than the largest block, `9 gsM + 1`;
* `gs_term1`, `gs_term2`: each of the two terms of the decay bound is at most `midTmin k θ / 2`.
-/

noncomputable section

namespace StrongKDesign

variable {n q k g r r' : ℕ} {Δ θ : ℝ}

/-! ## Size and positivity -/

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

/-! ## Smallness -/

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
