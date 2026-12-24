import StrongKDesign.SweepSharp.Local
import StrongKDesign.Tools.BellDefect.SweepConst
import StrongKDesign.Witness.IndepPath

/-!
# Constants of the sharp `Q`-sector decay along consecutive sweeps

The block scale is `gsM = O(log k)` as in `StrongKDesign/SweepStatement.lean`, so the memory term of the closing
recursion is the one already estimated by `gs_small1`. The coefficient of the entropy production is now
`qsA = locC q γ · k · (9M+1) · 12 g²`, of order `k log(2k)`, the gluing constant is `2`, and the entropy target `t`
is free. `qsL` is the cutoff of the Bell weights and `qsN` the number of sweeps.

## Main results

* `qs_coef_le`, `qs_small2`: the rate `1/qsMuInv` is admissible;
* `qs_term1`, `qs_term2`: each of the two terms of the decay bound is at most `t/2`;
* **`qs_bounds`**: `qsL ≤ C log(2nk/t)` and `qsN ≤ C k log(2k) log(2nk/t)`, with `C` depending only on `q, g, γ`.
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

theorem one_le_qsN (n q k g : ℕ) (γ t : ℝ) : 1 ≤ qsN n q k g γ t := le_max_left _ _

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

/-! ## Sizes -/

/-- `f` is nonnegative and polynomially bounded on `k ≥ 2`. -/
def PolyBdd (f : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, ∃ d : ℕ, 0 ≤ c ∧ ∀ k : ℕ, 2 ≤ k → 0 ≤ f k ∧ f k ≤ c * (k : ℝ) ^ d

theorem polyBdd_const {a : ℝ} (ha : 0 ≤ a) : PolyBdd fun _ => a :=
  ⟨a, 0, ha, fun _ _ => ⟨ha, by simp⟩⟩

theorem polyBdd_cast : PolyBdd fun k => (k : ℝ) :=
  ⟨1, 1, zero_le_one, fun k _ => ⟨Nat.cast_nonneg k, by simp⟩⟩

theorem PolyBdd.add {f h : ℕ → ℝ} (hf : PolyBdd f) (hh : PolyBdd h) : PolyBdd fun k => f k + h k := by
  obtain ⟨c, d, hc, H⟩ := hf
  obtain ⟨c', d', hc', H'⟩ := hh
  refine ⟨c + c', max d d', add_nonneg hc hc', fun k hk => ⟨add_nonneg (H k hk).1 (H' k hk).1, ?_⟩⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  rw [add_mul]
  exact add_le_add ((H k hk).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 (le_max_left _ _)) hc))
    ((H' k hk).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 (le_max_right _ _)) hc'))

theorem PolyBdd.mul {f h : ℕ → ℝ} (hf : PolyBdd f) (hh : PolyBdd h) : PolyBdd fun k => f k * h k := by
  obtain ⟨c, d, hc, H⟩ := hf
  obtain ⟨c', d', hc', H'⟩ := hh
  refine ⟨c * c', d + d', mul_nonneg hc hc', fun k hk => ⟨mul_nonneg (H k hk).1 (H' k hk).1, ?_⟩⟩
  have e : c * c' * (k : ℝ) ^ (d + d') = c * (k : ℝ) ^ d * (c' * (k : ℝ) ^ d') := by rw [pow_add]; ring
  rw [e]
  exact mul_le_mul (H k hk).2 (H' k hk).2 (H' k hk).1 (mul_nonneg hc (by positivity))

theorem PolyBdd.of_le {f h : ℕ → ℝ} (hf : PolyBdd f) (h0 : ∀ k, 2 ≤ k → 0 ≤ h k) (hle : ∀ k, 2 ≤ k → h k ≤ f k) :
    PolyBdd h := by
  obtain ⟨c, d, hc, H⟩ := hf
  exact ⟨c, d, hc, fun k hk => ⟨h0 k hk, (hle k hk).trans (H k hk).2⟩⟩

theorem one_le_log_two_mul (hk : 2 ≤ k) : 1 ≤ Real.log (2 * k) := by
  have h4 : (4 : ℝ) ≤ 2 * k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have e : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h2 := Real.log_two_gt_d9
  have := Real.log_le_log (by norm_num) h4
  linarith

/-- The logarithm of a polynomially bounded function is `O(log(2k))`. -/
theorem PolyBdd.log_le {f : ℕ → ℝ} (hf : PolyBdd f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 2 ≤ k → Real.log (f k) ≤ C * Real.log (2 * k) := by
  obtain ⟨c, d, _, H⟩ := hf
  have hc1 : (1 : ℝ) ≤ max c 1 := le_max_right _ _
  have hlc := Real.log_nonneg hc1
  refine ⟨Real.log (max c 1) + d, by positivity, fun k hk => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hl := one_le_log_two_mul hk
  have hlk : Real.log k ≤ Real.log (2 * k) := Real.log_le_log hk0 (by linarith)
  rcases (H k hk).1.lt_or_eq with h | h
  · have h1 : f k ≤ max c 1 * (k : ℝ) ^ d :=
      (H k hk).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have h2 := Real.log_le_log h h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
    have h3 := mul_le_mul_of_nonneg_left hl hlc
    have h4 := mul_le_mul_of_nonneg_left hlk (Nat.cast_nonneg (α := ℝ) d)
    rw [add_mul]
    linarith
  · rw [← h, Real.log_zero]
    have : 0 ≤ Real.log (max c 1) + d := by positivity
    positivity

theorem pfW_le_sq (hq : 2 ≤ q) (k : ℕ) : pfW q k ≤ 5 + 896 * k ^ 2 := by
  have h : Nat.clog q (896 * k ^ 2) ≤ 896 * k ^ 2 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_self (by omega : 1 < q)).le
  unfold pfW
  omega

theorem pfW_le_log (hq : 2 ≤ q) (hk : 2 ≤ k) : (pfW q k : ℝ) ≤ 15 * Real.log (2 * k) := by
  have hl := one_le_log_two_mul hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have h2 := Real.log_two_gt_d9
  have hlk : Real.log k ≤ Real.log (2 * k) := Real.log_le_log hk0 (by linarith)
  have hlk0 := Real.log_nonneg hk1
  have hclog : (Nat.clog q (896 * k ^ 2) : ℝ) ≤ 11 + 4 * Real.log k := by
    rw [← Real.natCeil_logb_natCast]
    have hx1 : (1 : ℝ) ≤ ((896 * k ^ 2 : ℕ) : ℝ) := by
      have : 1 ≤ 896 * k ^ 2 := by
        have : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
        omega
      exact_mod_cast this
    have hx0 : 0 ≤ Real.logb q ((896 * k ^ 2 : ℕ) : ℝ) :=
      Real.logb_nonneg (by exact_mod_cast (by omega : 1 < q)) hx1
    have hb : Real.logb q ((896 * k ^ 2 : ℕ) : ℝ) ≤ 10 + 4 * Real.log k := by
      have hlq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
      have hlx : Real.log ((896 * k ^ 2 : ℕ) : ℝ) ≤ 10 * Real.log 2 + 2 * Real.log k := by
        have h3 : ((896 * k ^ 2 : ℕ) : ℝ) ≤ 2 ^ 10 * (k : ℝ) ^ 2 := by
          push_cast
          nlinarith [sq_nonneg (k : ℝ)]
        have h4 := Real.log_le_log (by linarith) h3
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h4
        push_cast at h4 ⊢
        linarith
      unfold Real.logb
      rw [div_le_iff₀ (by linarith)]
      have h5 := mul_le_mul_of_nonneg_left hlq (show (0 : ℝ) ≤ 10 + 4 * Real.log k by linarith)
      have h6 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 4 * Real.log 2 by linarith) hlk0
      nlinarith only [hlx, h5, h6]
    have := Nat.ceil_lt_add_one hx0
    push_cast at this hb ⊢
    linarith
  unfold pfW
  rw [Nat.cast_max]
  refine max_le (by push_cast; linarith) (hclog.trans (by linarith))

theorem polyBdd_pfW (hq : 2 ≤ q) : PolyBdd fun k => (pfW q k : ℝ) := by
  refine ((polyBdd_const (a := 5) (by norm_num)).add ((polyBdd_const (a := 896) (by norm_num)).mul
    (polyBdd_cast.mul polyBdd_cast))).of_le (fun _ _ => Nat.cast_nonneg _) fun k _ => ?_
  have h : (pfW q k : ℝ) ≤ 5 + 896 * (k : ℝ) ^ 2 := by exact_mod_cast pfW_le_sq hq k
  nlinarith only [h]

theorem polyBdd_gsP1 (hq : 2 ≤ q) (hγ : 0 < γ) : PolyBdd fun k => gsP1 q k g γ := by
  have hlog := rs_log_q_nonneg hq
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hL : PolyBdd fun _ => Real.log q := polyBdd_const hlog
  have hk := polyBdd_cast
  have hB0 : PolyBdd fun k => rsB0 q k := ((polyBdd_const (a := 128) (by norm_num)).mul hk).mul hL
  have hCS : PolyBdd fun k => rsCSk q k :=
    ((polyBdd_const (a := 2 ^ 97) (by positivity)).mul ((polyBdd_const (a := 3) (by norm_num)).add
      (((polyBdd_const (a := 8) (by norm_num)).mul hk).mul hL))).add
      (((hB0.mul (polyBdd_const (a := 36) (by norm_num))).mul (polyBdd_const (a := 66) (by norm_num))).mul
        (polyBdd_const (a := 131 / 65) (by norm_num)))
  have hinv : PolyBdd fun _ => γ⁻¹ := polyBdd_const (inv_nonneg.2 hγ.le)
  have h4 : PolyBdd fun _ => (4 : ℝ) := polyBdd_const (by norm_num)
  have h2l : PolyBdd fun _ => 2 * Real.log 4 := polyBdd_const (by positivity)
  have hK4 : PolyBdd fun k => arbK4 q k γ :=
    ((h2l.add (((polyBdd_const (a := 16) (by norm_num)).mul hk).mul hL)).mul hinv).add h4
  have hb : PolyBdd fun k => ((32 * pfW q k : ℕ) : ℝ) := by
    have h := (polyBdd_const (a := 32) (by norm_num)).mul (polyBdd_pfW hq)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  have hC : PolyBdd fun k => lcC q k γ (32 * pfW q k) :=
    ((h2l.add (((h4.mul hb).mul hk).mul hL)).mul hinv).add h4
  have hF : PolyBdd fun k => lcF q k γ :=
    (polyBdd_const (a := 2 * pfGamma) (by have := pfGamma_pos'; positivity)).mul
      (((polyBdd_const (a := 2) (by norm_num)).mul hK4).mul hC)
  have hK : PolyBdd fun k => 10 + 208 / 5 * (k : ℝ) * Real.log q :=
    (polyBdd_const (a := 10) (by norm_num)).add (((polyBdd_const (a := 208 / 5) (by norm_num)).mul hk).mul hL)
  have hk3 : PolyBdd fun k => (k : ℝ) ^ 3 := by
    have h := (hk.mul hk).mul hk
    simpa only [pow_succ, pow_zero, one_mul] using h
  exact ((((polyBdd_const (a := 13200) (by norm_num)).mul hk3).mul hL).mul ((hCS.mul hF).mul hK)).mul
    (polyBdd_const (a := 1 + 2 * ((g : ℝ) + 1) ^ 2) (by positivity)) |>.mul
    (polyBdd_const (a := 1026000) (by norm_num))

/-- The block scale is `O(log(2k))`. -/
theorem gsM_le_log (hq : 2 ≤ q) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k → (gsM q k g γ : ℝ) ≤ C * Real.log (2 * k) := by
  obtain ⟨C, hC, H⟩ := (polyBdd_gsP1 (g := g) hq hγ).log_le
  refine ⟨480 + 2 * C + 1, by positivity, fun k hk => ?_⟩
  have hl := one_le_log_two_mul hk
  have h2 := Real.log_two_gt_d9
  have hCl : 0 ≤ C * Real.log (2 * k) := mul_nonneg hC (by linarith)
  unfold gsM
  rw [Nat.cast_max]
  refine max_le ?_ ?_
  · have := pfW_le_log hq hk
    push_cast
    nlinarith only [this, hCl, hl]
  · have hb : Real.logb 2 (gsP1 q k g γ) ≤ 2 * (C * Real.log (2 * k)) := by
      unfold Real.logb
      rw [div_le_iff₀ (by linarith)]
      have h3 := H k hk
      have h4 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * Real.log 2 by linarith) hCl
      nlinarith only [h3, h4]
    have h5 : (⌈Real.logb 2 (gsP1 q k g γ)⌉₊ : ℝ) ≤ 2 * (C * Real.log (2 * k)) + 1 := by
      have h6 := Nat.ceil_le_ceil hb
      have h7 := Nat.ceil_lt_add_one (show 0 ≤ 2 * (C * Real.log (2 * k)) by positivity)
      have h8 : (⌈Real.logb 2 (gsP1 q k g γ)⌉₊ : ℝ) ≤ (⌈2 * (C * Real.log (2 * k))⌉₊ : ℝ) := by
        exact_mod_cast h6
      linarith
    nlinarith only [h5, hl]

/-- **The sizes of the cutoff and of the number of sweeps**: `qsL ≤ C log(2nk/t)` and
`qsN ≤ C k log(2k) log(2nk/t)`, with `C` depending only on `q`, `g` and `γ`. -/
theorem qs_bounds (q g : ℕ) (γ : ℝ) (hq : 2 ≤ q) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ) (t : ℝ), 2 ≤ k → 1 ≤ n → 0 < t → t ≤ 1 →
      (qsL n q k g γ t : ℝ) ≤ C * Real.log (2 * n * k / t) ∧
      (qsN n q k g γ t : ℝ) ≤ C * k * Real.log (2 * k) * Real.log (2 * n * k / t) := by
  have hq1 : 1 ≤ q := by omega
  have hlog := rs_log_q_nonneg hq
  obtain ⟨CM, hCM0, hCM⟩ := gsM_le_log (g := g) hq hγ
  -- the block scale is polynomially bounded
  have hk := polyBdd_cast
  have hL : PolyBdd fun _ => Real.log q := polyBdd_const hlog
  have hM : PolyBdd fun k => (gsM q k g γ : ℝ) := by
    refine ((polyBdd_const (a := 2 * CM) (by positivity)).mul hk).of_le (fun _ _ => Nat.cast_nonneg _)
      fun k hk2 => (hCM k hk2).trans ?_
    have h := Real.log_le_self (show (0 : ℝ) ≤ 2 * k by positivity)
    have h' := mul_le_mul_of_nonneg_left h hCM0.le
    linarith
  have hb : PolyBdd fun k => ((9 * gsM q k g γ + 1 : ℕ) : ℝ) := by
    have h := ((polyBdd_const (a := 9) (by norm_num)).mul hM).add (polyBdd_const (a := 1) zero_le_one)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h
  have hA : PolyBdd fun k => qsA q k g γ :=
    ((((polyBdd_const (locC_nonneg hq1 γ)).mul hk).mul hb).mul (polyBdd_const (a := 6) (by norm_num))).mul
      (polyBdd_const (a := 2 * (g : ℝ) ^ 2) (by positivity))
  have hB : PolyBdd fun k => qsB q k g γ :=
    ((polyBdd_const (a := 2) (by norm_num)).mul hA).add
      (polyBdd_const (a := ((g : ℝ) + 1) ^ 2) (by positivity))
  have hmu : PolyBdd fun k => qsMuInv q k g γ :=
    ((polyBdd_const (a := 8) (by norm_num)).mul hB).add (polyBdd_const (a := 40) (by norm_num))
  have h7 : PolyBdd fun k => rsC7k q k (gsM q k g γ) := by
    have h := ((polyBdd_const (a := 6) (by norm_num)).mul (hk.mul hk)).mul
      ((polyBdd_const (a := 10) (by norm_num)).add
        ((((polyBdd_const (a := 104 / 5) (by norm_num)).mul hk).mul hb).mul hL))
    simpa only [rsC7k, sq] using h
  have hbk : PolyBdd fun k => rsBk q k := by
    have hR : (0 : ℝ) ≤ rsR := by unfold rsR; norm_num
    have hB0 : PolyBdd fun k => rsB0 q k := ((polyBdd_const (a := 128) (by norm_num)).mul hk).mul hL
    exact (((((((polyBdd_const (a := 6) (by norm_num)).mul hk).add (polyBdd_const (a := 6) (by norm_num))).add
      (((polyBdd_const (a := 2) (by norm_num)).mul (polyBdd_const hR)).mul hk)).mul hL).add
      (polyBdd_const (a := 2) (by norm_num))).add ((polyBdd_const (a := 296) (by norm_num)).mul hB0))
  have hF : PolyBdd fun k => qsF q k g γ :=
    (polyBdd_const (a := 4) (by norm_num)).mul
      (((((( polyBdd_const (a := 2) (by norm_num)).mul hB).mul hk).mul hL).add
        (((polyBdd_const (a := 14) (by norm_num)).mul h7).mul hbk)).add ((hk.mul hb).mul hL))
  have hG : PolyBdd fun k => qsG q k g γ :=
    (((polyBdd_const (a := 160) (by norm_num)).mul h7).mul hmu).mul hbk
  obtain ⟨CF, hCF0, hCF⟩ := hF.log_le
  obtain ⟨CG, hCG0, hCG⟩ := hG.log_le
  set Cmu : ℝ := 8 * (2 * (locC q γ * (9 * CM + 1) * 6 * (2 * (g : ℝ) ^ 2)) + ((g : ℝ) + 1) ^ 2) + 40 with hCmu
  have hloc := locC_nonneg hq1 γ
  have hCmu0 : 0 ≤ Cmu := by positivity
  set CL : ℝ := 2 * (2 * (CG + 5) + 1 + 5 * CM + 1) with hCLd
  set CN : ℝ := 2 * Cmu * (CF + 6) + 1 with hCNd
  have hCL0 : 0 < CL := by positivity
  have hCN0 : 0 < CN := by positivity
  refine ⟨CL + CN, by positivity, fun k n t hk2 hn ht ht1 => ?_⟩
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hl2k := one_le_log_two_mul hk2
  set Lam : ℝ := Real.log (2 * n * k / t) with hLam
  -- the parts of `Lam`
  have hsplit : Lam = Real.log (2 * k) + Real.log n + -Real.log t := by
    rw [hLam, show 2 * (n : ℝ) * k / t = 2 * k * n / t by ring, Real.log_div (by positivity) ht.ne',
      Real.log_mul (by positivity) hn0.ne']
    ring
  have hln : 0 ≤ Real.log n := Real.log_nonneg hnr
  have hlt : 0 ≤ -Real.log t := neg_nonneg.2 (Real.log_nonpos ht.le ht1)
  have hLam1 : 1 ≤ Lam := by linarith
  have hMle : (gsM q k g γ : ℝ) ≤ CM * Lam :=
    (hCM k hk2).trans (mul_le_mul_of_nonneg_left (by linarith) hCM0.le)
  have hn4 : Real.log ((n : ℝ) ^ 4) = 4 * Real.log n := by rw [Real.log_pow]; norm_num
  have h2 := Real.log_two_gt_d9
  constructor
  · -- the cutoff
    have hGpos := qsG_pos (g := g) (γ := γ) hq hk2
    have hY : 0 < qsY n q k g γ t := by unfold qsY; positivity
    have hlY : Real.log (qsY n q k g γ t) ≤ (CG + 5) * Lam := by
      unfold qsY
      rw [Real.log_div (by positivity) ht.ne', Real.log_mul hGpos.ne' (by positivity), hn4]
      have h3 := (hCG k hk2).trans (mul_le_mul_of_nonneg_left (show Real.log (2 * k) ≤ Lam by linarith) hCG0)
      nlinarith only [h3, hsplit, hln, hlt, hl2k]
    have hX0 : 0 ≤ (CG + 5) * Lam := mul_nonneg (by linarith) (by linarith)
    have hlb : Real.logb q (qsY n q k g γ t) ≤ 2 * ((CG + 5) * Lam) := by
      have hlq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
      unfold Real.logb
      rw [div_le_iff₀ (by linarith)]
      have h4 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * Real.log q by linarith) hX0
      nlinarith only [hlY, h4]
    have hceil : (⌈Real.logb q (qsY n q k g γ t)⌉₊ : ℝ) ≤ 2 * ((CG + 5) * Lam) + 1 := by
      have h6 := Nat.ceil_le_ceil hlb
      have h7' := Nat.ceil_lt_add_one (show 0 ≤ 2 * ((CG + 5) * Lam) by positivity)
      have h8 : (⌈Real.logb q (qsY n q k g γ t)⌉₊ : ℝ) ≤ (⌈2 * ((CG + 5) * Lam)⌉₊ : ℝ) := by
        exact_mod_cast h6
      linarith
    have hmax : max ⌈Real.logb q (qsY n q k g γ t)⌉₊ (5 * gsM q k g γ + 1) ≤
        ⌈Real.logb q (qsY n q k g γ t)⌉₊ + (5 * gsM q k g γ + 1) :=
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have h9 : (qsL n q k g γ t : ℝ) ≤
        2 * ((⌈Real.logb q (qsY n q k g γ t)⌉₊ : ℝ) + (5 * (gsM q k g γ : ℝ) + 1)) := by
      unfold qsL
      exact_mod_cast Nat.mul_le_mul_left 2 hmax
    have h10 : (qsL n q k g γ t : ℝ) ≤ CL * Lam := by
      rw [hCLd]
      nlinarith only [h9, hceil, hMle, hLam1]
    exact h10.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  · -- the number of sweeps
    have hmuP := qsMuInv_pos (k := k) (g := g) (γ := γ) hq1
    have hFpos := qsF_pos (g := g) (γ := γ) hq hk2
    have hmule : qsMuInv q k g γ ≤ Cmu * (k * Real.log (2 * k)) := by
      have hkl : 1 ≤ (k : ℝ) * Real.log (2 * k) := one_le_mul_of_one_le_of_one_le (by linarith) hl2k
      have hbl : ((9 * gsM q k g γ + 1 : ℕ) : ℝ) ≤ (9 * CM + 1) * Real.log (2 * k) := by
        have := hCM k hk2
        push_cast
        nlinarith only [this, hl2k]
      have hAle : qsA q k g γ ≤
          locC q γ * (9 * CM + 1) * 6 * (2 * (g : ℝ) ^ 2) * (k * Real.log (2 * k)) := by
        unfold qsA
        have h := mul_le_mul_of_nonneg_left hbl (show 0 ≤ locC q γ * k by positivity)
        have h' := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 6 * (2 * (g : ℝ) ^ 2) by positivity)
        refine le_trans (le_of_eq (by ring)) (h'.trans (le_of_eq (by ring)))
      have hg1 := mul_le_mul_of_nonneg_left hkl (sq_nonneg ((g : ℝ) + 1))
      unfold qsMuInv qsB
      rw [hCmu]
      nlinarith only [hAle, hg1, hkl]
    have hlZ : Real.log (2 * qsZ0 n q k g γ / t) ≤ (CF + 6) * Lam := by
      unfold qsZ0
      rw [Real.log_div (by positivity) ht.ne', Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by positivity) hFpos.ne', hn4]
      have h3 := (hCF k hk2).trans (mul_le_mul_of_nonneg_left (show Real.log (2 * k) ≤ Lam by linarith) hCF0)
      have h4 := Real.log_two_lt_d9
      nlinarith only [h3, h4, hsplit, hln, hlt, hl2k]
    have hX0 : 0 ≤ (CF + 6) * Lam := mul_nonneg (by linarith) (by linarith)
    have hklL : 1 ≤ (k : ℝ) * Real.log (2 * k) * Lam :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hl2k) hLam1
    have hprod : 2 * qsMuInv q k g γ * Real.log (2 * qsZ0 n q k g γ / t) ≤
        2 * Cmu * (CF + 6) * ((k : ℝ) * Real.log (2 * k) * Lam) := by
      have h1 := mul_le_mul_of_nonneg_left hlZ (show 0 ≤ 2 * qsMuInv q k g γ by positivity)
      have h2' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmule zero_le_two) hX0
      exact h1.trans (h2'.trans (le_of_eq (by ring)))
    have hZ0 : 0 ≤ 2 * Cmu * (CF + 6) * ((k : ℝ) * Real.log (2 * k) * Lam) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    have hN : (qsN n q k g γ t : ℝ) ≤ CN * ((k : ℝ) * Real.log (2 * k) * Lam) := by
      have h6 := Nat.ceil_le_ceil hprod
      have h7' := Nat.ceil_lt_add_one hZ0
      have h8 : (⌈2 * qsMuInv q k g γ * Real.log (2 * qsZ0 n q k g γ / t)⌉₊ : ℝ) ≤
          2 * Cmu * (CF + 6) * ((k : ℝ) * Real.log (2 * k) * Lam) + 1 := by
        refine le_trans ?_ h7'.le
        exact_mod_cast h6
      unfold qsN
      rw [Nat.cast_max, Nat.cast_one, hCNd]
      refine max_le ?_ ?_
      · nlinarith only [hZ0, hklL]
      · nlinarith only [h8, hklL]
    refine hN.trans ?_
    have e : (CL + CN) * k * Real.log (2 * k) * Lam = (CL + CN) * ((k : ℝ) * Real.log (2 * k) * Lam) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

end StrongKDesign

end
