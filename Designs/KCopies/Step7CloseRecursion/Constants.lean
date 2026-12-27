import Designs.KCopies.Step2GatesToRegion.ConnectedRegion
import Designs.KCopies.Step7CloseRecursion.SweepConstants
import Designs.KCopies.Step3RegionsToAll.IndependentBisection
import Designs.Constants.PolynomialBounds

/-!
# Constants of the sharp `Q`-sector decay along consecutive sweeps

The block scale is `gsM = O(log k)` as in `Designs/Model/SweepStatement.lean`, so the memory term of the closing
recursion is the one already estimated by `gs_small1`. The coefficient of the entropy production is now
`qsA = locC q γ · k · (9M+1) · 12 g²`, of order `k log(2k)`, the gluing constant is `2`, and the entropy target `t`
is free. `qsL` is the cutoff of the Bell weights and `qsN` the number of sweeps.

## Main results

* `qs_coef_le`, `qs_small2`: the rate `1/qsMuInv` is admissible;
* `qs_term1`, `qs_term2`: each of the two terms of the decay bound is at most `t/2`.

`qsL` and `qsN` are bounded in `ConstantBounds.lean`.
-/

noncomputable section

namespace StrongKDesign

variable {n q k g r r' : ℕ} {γ t : ℝ}

/-! ## The constants -/

/-- The coefficient of the entropy production in the static bound, `locC q γ · k · (9M+1) · 6 · 2g²`. -/
def qsA (q k g : ℕ) (γ : ℝ) : ℝ := locC q γ * k * ((9 * gsM q k g γ + 1 : ℕ) : ℝ) * 6 * (2 * (g : ℝ) ^ 2)

/-- The coefficient of the production in the closing recursion, `2 qsA + (g+1)²`. -/
def qsB (q k g : ℕ) (γ : ℝ) : ℝ := 2 * qsA q k g γ + ((g : ℝ) + 1) ^ 2

/-- The inverse rate per window, `8 qsB + 40`. -/
def qsMuInv (q k g : ℕ) (γ : ℝ) : ℝ := 8 * qsB q k g γ + 40

/-- The part of the initial value that depends only on `k`. -/
def qsF (q k g : ℕ) (γ : ℝ) : ℝ :=
  4 * (2 * qsB q k g γ * k * Real.log q + 14 * rsC7k q k (gsM q k g γ) * rsBk q k +
    k * ((9 * gsM q k g γ + 1 : ℕ) : ℝ) * Real.log q)

/-- Upper bound on the initial value of the decaying quantity. -/
def qsZ0 (n q k g : ℕ) (γ : ℝ) : ℝ := (n : ℝ) ^ 4 * qsF q k g γ

/-- The part of the cutoff quantity that depends only on `k`. -/
def qsG (q k g : ℕ) (γ : ℝ) : ℝ := 160 * rsC7k q k (gsM q k g γ) * qsMuInv q k g γ * rsBk q k

/-- The quantity whose base-`q` logarithm sets the cutoff `qsL`. -/
def qsY (n q k g : ℕ) (γ t : ℝ) : ℝ := qsG q k g γ * (n : ℝ) ^ 4 / t

/-- The cutoff on the sizes of the Bell weights, `2 max ⌈log_q qsY⌉ (5M+1)`. -/
def qsL (n q k g : ℕ) (γ t : ℝ) : ℕ := 2 * max ⌈Real.logb q (qsY n q k g γ t)⌉₊ (5 * gsM q k g γ + 1)

/-- The number of sweeps. -/
def qsN (n q k g : ℕ) (γ t : ℝ) : ℕ :=
  max 1 ⌈2 * qsMuInv q k g γ * Real.log (2 * qsZ0 n q k g γ / t)⌉₊

/-! ## Positivity -/

theorem qsA_nonneg (hq : 1 ≤ q) : 0 ≤ qsA q k g γ := by
  unfold qsA
  have := locC_nonneg hq γ
  positivity

theorem qsB_pos (hq : 1 ≤ q) : 0 < qsB q k g γ := by
  unfold qsB
  have := qsA_nonneg (k := k) (g := g) (γ := γ) hq
  positivity

theorem forty_le_qsMuInv (hq : 1 ≤ q) : 40 ≤ qsMuInv q k g γ := by
  unfold qsMuInv
  linarith [qsB_pos (k := k) (g := g) (γ := γ) hq]

theorem qsMuInv_pos (hq : 1 ≤ q) : 0 < qsMuInv q k g γ := by
  linarith [forty_le_qsMuInv (k := k) (g := g) (γ := γ) hq]

theorem qsF_pos (hq : 2 ≤ q) (hk : 2 ≤ k) : 0 < qsF q k g γ := by
  unfold qsF
  have hlog := rs_log_q_pos hq
  have hB := qsB_pos (k := k) (g := g) (γ := γ) (by omega : 1 ≤ q)
  have h7 := rsC7k_pos hq hk (gsM q k g γ)
  have hb := rsBk_pos hq k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  positivity

theorem qsG_pos (hq : 2 ≤ q) (hk : 2 ≤ k) : 0 < qsG q k g γ := by
  unfold qsG
  have h7 := rsC7k_pos hq hk (gsM q k g γ)
  have hb := rsBk_pos hq k
  have hmu := qsMuInv_pos (k := k) (g := g) (γ := γ) (by omega : 1 ≤ q)
  positivity

theorem amax_lt_qsL (n q k g : ℕ) (γ t : ℝ) : 9 * gsM q k g γ + 1 < qsL n q k g γ t := by
  unfold qsL
  have := le_max_right ⌈Real.logb q (qsY n q k g γ t)⌉₊ (5 * gsM q k g γ + 1)
  omega

/-! ## The rate -/

/-- The coefficient of the entropy production is at most `qsB`. -/
theorem qs_coef_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hγ : 0 < γ) (hrk : (r + 1) + (r' + 1) ≤ k) {R mu : ℝ} (hR0 : 0 ≤ R)
    (hR : R ≤ 171) (hmu : mu ≤ 1 / 40) :
    qsA q k g γ * (1 + mu) + lem7C q r r' (9 * gsM q k g γ + 1) * R *
      (swW q k r r' g γ 6 (2 * gsM q k g γ) * (16 * ((g : ℝ) + 1) ^ 2)) ≤ qsB q k g γ := by
  have h1 := gs_small1 (g := g) hq hk hγ hrk hR0 hR
  have hA := qsA_nonneg (k := k) (g := g) (γ := γ) (by omega : 1 ≤ q)
  have hM : (16 : ℝ) ≤ gsM q k g γ := by exact_mod_cast sixteen_le_gsM q k g γ
  set Z := lem7C q r r' (9 * gsM q k g γ + 1) * R * swW q k r r' g γ 6 (2 * gsM q k g γ) with hZ
  have h2 : Z * (25 * ((gsM q k g γ : ℕ) : ℝ) ^ 2) ≤ 1 / 4 := by rw [hZ]; linarith
  have hZ1 : Z * 16 ≤ 1 := by
    rcases le_total Z 0 with h | h
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (gsM q k g γ : ℝ) ^ 2 by nlinarith) h]
  have h3 := mul_le_mul_of_nonneg_right hZ1 (sq_nonneg ((g : ℝ) + 1))
  have h4 := mul_le_mul_of_nonneg_left hmu hA
  have e2 : lem7C q r r' (9 * gsM q k g γ + 1) * R *
      (swW q k r r' g γ 6 (2 * gsM q k g γ) * (16 * ((g : ℝ) + 1) ^ 2)) = Z * 16 * ((g : ℝ) + 1) ^ 2 := by
    rw [hZ]; ring
  rw [e2]
  unfold qsB
  linarith

/-- The rate `1/qsMuInv` is admissible with the gluing constant `2`. -/
theorem qs_small2 (hq : 1 ≤ q) {c : ℝ} (hc : c ≤ qsB q k g γ) : c * 2 * (1 / qsMuInv q k g γ) ≤ 1 / 4 := by
  rw [mul_one_div, div_le_iff₀ (qsMuInv_pos hq)]
  unfold qsMuInv
  linarith

/-! ## The two terms of the decay bound -/

theorem qs_term1 (hn : 1 ≤ n) (hq : 2 ≤ q) (hk : 2 ≤ k) (ht : 0 < t) {T : ℕ} (hT : qsN n q k g γ t ≤ T) :
    qsZ0 n q k g γ / (1 + 1 / qsMuInv q k g γ) ^ T ≤ t / 2 := by
  have hq1 : 1 ≤ q := by omega
  have hmu := qsMuInv_pos (k := k) (g := g) (γ := γ) hq1
  have h40 := forty_le_qsMuInv (k := k) (g := g) (γ := γ) hq1
  have hu0 : 0 < 1 / qsMuInv q k g γ := one_div_pos.2 hmu
  have hu1 : 1 / qsMuInv q k g γ ≤ 1 := by rw [div_le_one hmu]; linarith
  have hZ : 0 < qsZ0 n q k g γ := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have := qsF_pos (g := g) (γ := γ) hq hk
    unfold qsZ0
    positivity
  have hX : 0 < 2 * qsZ0 n q k g γ / t := by positivity
  have hT' : 2 / (1 / qsMuInv q k g γ) * Real.log (2 * qsZ0 n q k g γ / t) ≤ T := by
    have e : 2 / (1 / qsMuInv q k g γ) = 2 * qsMuInv q k g γ := by field_simp
    rw [e]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hT)
  have hmain := le_one_add_pow hu0 hu1 hX hT'
  rw [div_le_iff₀ (by positivity)]
  have := (div_le_iff₀ ht).mp hmain
  linarith

theorem qs_term2 (hn : 1 ≤ n) (hq : 2 ≤ q) (hk : 2 ≤ k) (ht : 0 < t) :
    20 * 2 * rsC7k q k (gsM q k g γ) * (n : ℝ) ^ 4 * qsMuInv q k g γ *
      (rsBk q k * ((qsL n q k g γ t : ℝ) + 1) / (q : ℝ) ^ qsL n q k g γ t) ≤ t / 2 := by
  have hn0 : (0 : ℝ) < (n : ℝ) ^ 4 := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have h7 := rsC7k_pos hq hk (gsM q k g γ)
  have hB := rsBk_pos hq k
  have hmu := qsMuInv_pos (k := k) (g := g) (γ := γ) (by omega : 1 ≤ q)
  have hY : 0 < qsY n q k g γ t := by
    have := qsG_pos (g := g) (γ := γ) hq hk
    unfold qsY
    positivity
  have h2 : 2 * ⌈Real.logb q (qsY n q k g γ t)⌉₊ ≤ qsL n q k g γ t := by
    unfold qsL
    have := le_max_left ⌈Real.logb q (qsY n q k g γ t)⌉₊ (5 * gsM q k g γ + 1)
    omega
  have hdiv : ((qsL n q k g γ t : ℝ) + 1) / (q : ℝ) ^ qsL n q k g γ t ≤ 2 / qsY n q k g γ t :=
    (succ_div_pow_le hq h2).trans
      (div_le_div_of_nonneg_left (by norm_num) hY (pow_le_of_logb_le hq hY le_rfl))
  have h1 : rsBk q k * ((qsL n q k g γ t : ℝ) + 1) / (q : ℝ) ^ qsL n q k g γ t ≤
      rsBk q k * (2 / qsY n q k g γ t) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hdiv hB.le
  have h3 := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ 20 * 2 * rsC7k q k (gsM q k g γ) * (n : ℝ) ^ 4 * qsMuInv q k g γ by positivity)
  have h4 := term2_arith (c0 := 2) (by norm_num) h7 hn0 hmu hB ht
  have e : qsY n q k g γ t =
      80 * 2 * rsC7k q k (gsM q k g γ) * (n : ℝ) ^ 4 * qsMuInv q k g γ * rsBk q k / t := by
    unfold qsY qsG
    ring
  rw [e] at h3
  exact h3.trans h4.le

end StrongKDesign

end
