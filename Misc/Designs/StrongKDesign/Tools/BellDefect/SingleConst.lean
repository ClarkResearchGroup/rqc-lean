import Designs.Constants.PairDefect
import Misc.Designs.StrongKDesign.RandomEdge.SingleStatement

/-!
# Constants of the entropy decay for one mixed sector

The bounds on the constants `rsAS`, `rsC0`, `rsMuInv`, `rsZ0`, `rsY`, `rsL` of
`Misc/Designs/StrongKDesign/RandomEdge/SingleStatement.lean`. The bounds on the constants that the main line uses are in
`Designs/Constants/PairDefect.lean`.

## Main results

* positivity: `rsAS_nonneg`, `rsC0_pos`, `rsMuInv_pos`, `rsZ0_pos`, `rsY_pos`, and `forty_le_rsMuInv`;
* `rs_mu`: the bounds on `1 / rsMuInv`;
* `amax_lt_rsL`, `rsL_div_le`: the size of the cutoff `rsL`;
* `term1_rs`, `term2_rs`: the two remainder terms are each at most `midTmin / 2`.
-/

noncomputable section

namespace StrongKDesign

theorem rsAS_nonneg {q : ℕ} (hq : 2 ≤ q) (k : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) : 0 ≤ rsAS q k Δ :=
  mul_nonneg (by norm_num) (lcE_pos' hq k hΔ _).le

theorem rsC0_pos (q k : ℕ) (Δ : ℝ) : 0 < rsC0 q k Δ := by
  unfold rsC0
  have := rsM_pos q k Δ
  have := pfGamma_pos'
  positivity

theorem forty_le_rsMuInv {q : ℕ} (hq : 2 ≤ q) (k : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) : 40 ≤ rsMuInv q k Δ := by
  unfold rsMuInv
  have := rsAS_nonneg hq k hΔ
  have := (rsC0_pos q k Δ).le
  have : 0 ≤ 4 * rsAS q k Δ * rsC0 q k Δ := by positivity
  linarith

theorem rsMuInv_pos {q : ℕ} (hq : 2 ≤ q) (k : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) : 0 < rsMuInv q k Δ := by
  have := forty_le_rsMuInv hq k hΔ
  linarith

theorem rsZ0_pos {n q k : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) (hk : 2 ≤ k) {Δ : ℝ} (hΔ : 0 < Δ) :
    0 < rsZ0 n q k Δ := by
  unfold rsZ0
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog := rs_log_q_pos hq
  have hAS := rsAS_nonneg hq k hΔ
  have hC0 := rsC0_pos q k Δ
  have h7 := rsC7k_pos hq hk (rsM q k Δ)
  have hB := rsBk_pos hq k
  have h1 : 0 ≤ 2 * rsAS q k Δ * k * Real.log q := by positivity
  have h2 : 0 < 14 * rsC7k q k (rsM q k Δ) * rsBk q k := by positivity
  have h3 : 0 < 2 * rsAS q k Δ * k * Real.log q + 14 * rsC7k q k (rsM q k Δ) * rsBk q k := by linarith
  positivity

theorem rsY_pos {n q k : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) (hk : 2 ≤ k) {Δ θ : ℝ} (hΔ : 0 < Δ)
    (hθ : 0 < θ) : 0 < rsY n q k Δ θ := by
  unfold rsY
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hC0 := rsC0_pos q k Δ
  have h7 := rsC7k_pos hq hk (rsM q k Δ)
  have hB := rsBk_pos hq k
  have hmu := rsMuInv_pos hq k hΔ
  have hT := midTmin_pos (k := k) hθ
  positivity

theorem rs_mu {q : ℕ} (hq : 2 ≤ q) (k : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    0 < 1 / rsMuInv q k Δ ∧ 1 / rsMuInv q k Δ ≤ 1 / 40 ∧
      6 * lcE q k Δ (9 * rsM q k Δ + 1) * (pfGamma * (3 * rsM q k Δ)) * (1 / rsMuInv q k Δ) ≤ 1 / 4 := by
  have h40 := forty_le_rsMuInv hq k hΔ
  have hpos := rsMuInv_pos hq k hΔ
  refine ⟨by positivity, ?_, ?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) h40
  · have hAS := rsAS_nonneg hq k hΔ
    have hC0 := (rsC0_pos q k Δ).le
    have e : 6 * lcE q k Δ (9 * rsM q k Δ + 1) * (pfGamma * (3 * rsM q k Δ)) =
        rsAS q k Δ * rsC0 q k Δ := by
      unfold rsAS rsC0; rfl
    rw [e, mul_one_div, div_le_iff₀ hpos]
    unfold rsMuInv
    nlinarith [mul_nonneg hAS hC0]

theorem amax_lt_rsL (n q k : ℕ) (Δ θ : ℝ) : 9 * rsM q k Δ + 1 < rsL n q k Δ θ := by
  unfold rsL
  have := le_max_right ⌈Real.logb q (rsY n q k Δ θ)⌉₊ (5 * rsM q k Δ + 1)
  omega

theorem rsL_div_le {n q k : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) (hk : 2 ≤ k) {Δ θ : ℝ} (hΔ : 0 < Δ)
    (hθ : 0 < θ) :
    ((rsL n q k Δ θ : ℝ) + 1) / (q : ℝ) ^ rsL n q k Δ θ ≤ 2 / rsY n q k Δ θ := by
  have hY := rsY_pos hn hq hk hΔ hθ
  have h2 : 2 * ⌈Real.logb q (rsY n q k Δ θ)⌉₊ ≤ rsL n q k Δ θ := by
    unfold rsL
    have := le_max_left ⌈Real.logb q (rsY n q k Δ θ)⌉₊ (5 * rsM q k Δ + 1)
    omega
  have h1 := succ_div_pow_le hq h2
  have h3 : rsY n q k Δ θ ≤ (q : ℝ) ^ ⌈Real.logb q (rsY n q k Δ θ)⌉₊ :=
    pow_le_of_logb_le hq hY le_rfl
  exact h1.trans (div_le_div_of_nonneg_left (by norm_num) hY h3)

theorem term2_rs {n q k : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) (hk : 2 ≤ k) {Δ θ : ℝ} (hΔ : 0 < Δ)
    (hθ : 0 < θ) :
    20 * rsC0 q k Δ * rsC7k q k (rsM q k Δ) * (n : ℝ) ^ 4 * rsMuInv q k Δ *
      (rsBk q k * ((rsL n q k Δ θ : ℝ) + 1) / (q : ℝ) ^ rsL n q k Δ θ) ≤ midTmin k θ / 2 := by
  have hn0 : (0 : ℝ) < (n : ℝ) ^ 4 := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hC0 := rsC0_pos q k Δ
  have h7 := rsC7k_pos hq hk (rsM q k Δ)
  have hB := rsBk_pos hq k
  have hmu := rsMuInv_pos hq k hΔ
  have hT := midTmin_pos (k := k) hθ
  have hd := rsL_div_le hn hq hk hΔ hθ
  have hK : 0 ≤ 20 * rsC0 q k Δ * rsC7k q k (rsM q k Δ) * (n : ℝ) ^ 4 * rsMuInv q k Δ := by positivity
  have h1 : rsBk q k * ((rsL n q k Δ θ : ℝ) + 1) / (q : ℝ) ^ rsL n q k Δ θ ≤
      rsBk q k * (2 / rsY n q k Δ θ) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hd hB.le
  have h2 := mul_le_mul_of_nonneg_left h1 hK
  have h3 := term2_arith hC0 h7 hn0 hmu hB hT
  have h4 : rsY n q k Δ θ = 80 * rsC0 q k Δ * rsC7k q k (rsM q k Δ) * (n : ℝ) ^ 4 * rsMuInv q k Δ *
      rsBk q k / midTmin k θ := rfl
  rw [h4] at h2
  linarith

theorem term1_rs {n q k E T : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) (hk : 2 ≤ k) {Δ θ : ℝ} (hΔ : 0 < Δ)
    (hθ : 0 < θ) (hE : 1 ≤ E) (hT : rsNQ n q k E Δ θ ≤ T) :
    rsZ0 n q k Δ / (1 + 1 / rsMuInv q k Δ / (E : ℝ)) ^ T ≤ midTmin k θ / 2 := by
  have hmu := rsMuInv_pos hq k hΔ
  have h40 := forty_le_rsMuInv hq k hΔ
  have hZ := rsZ0_pos hn hq hk hΔ
  have hTm := midTmin_pos (k := k) hθ
  have hE1 : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hE0 : (0 : ℝ) < E := by linarith
  set u : ℝ := 1 / rsMuInv q k Δ / (E : ℝ) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := by
    rw [hu, div_le_one hE0]
    have : 1 / rsMuInv q k Δ ≤ 1 := by
      rw [div_le_one hmu]; linarith
    linarith
  have hX : 0 < 2 * rsZ0 n q k Δ / midTmin k θ := by positivity
  have hT' : 2 / u * Real.log (2 * rsZ0 n q k Δ / midTmin k θ) ≤ T := by
    have e : 2 / u = 2 * (E : ℝ) * rsMuInv q k Δ := by
      rw [hu]; field_simp
    rw [e]
    have h1 := Nat.le_ceil (2 * (E : ℝ) * rsMuInv q k Δ * Real.log (2 * rsZ0 n q k Δ / midTmin k θ))
    have h2 : ((rsNQ n q k E Δ θ : ℕ) : ℝ) ≤ T := by exact_mod_cast hT
    unfold rsNQ at h2
    linarith
  have hmain := le_one_add_pow hu0 hu1 hX hT'
  have hpow : 0 < (1 + u) ^ T := by positivity
  rw [div_le_iff₀ hpow]
  have := (div_le_iff₀ hTm).mp hmain
  linarith

end StrongKDesign

end
