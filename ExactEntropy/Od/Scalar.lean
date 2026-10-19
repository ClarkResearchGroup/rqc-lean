import ExactEntropy.Variance.Pointwise
import ExactEntropy.Route2.Assembly

/-!
# Od/Scalar: pure real-number lemmas of `od_note.tex`

* `log_sq_le_sqrt` (Lemma `lem:scalar` (iii)), `ylog_sq_le` (i, with `k₁ = 4/e²`).
* `w`, `w_half_ge`: `w a b * (a*b) ≥ √(min a b)/8`.
* `nash_half` (Lemma N for `α = 1/2`): `μ_{1/2}(x) ≥ m̃_{1/2}(x)³/4`.
* `ode_step` (Lemma ode with `p = 3`).
* `inv_sqrt_taylor`: `(1+ξ)^{-1/2} ≤ 1 - ξ/2 + β ξ²`.
* constants: `beta2_le`, `cq_le`, `b1_le`, `b3_le`, `m3_poly_le`, `gamma_le`, `c1_ge`, `lam_le`, `ch_ge`,
  `bracket_le`, `kappa0_le`.
-/

open Real Finset

noncomputable section

namespace Od

/-! ## Lemma `lem:scalar` -/

/-- (iii) `log² v ≤ (16/e²) √v` for `v ≥ 1`. -/
theorem log_sq_le_sqrt (v : ℝ) (hv : 1 ≤ v) :
    Real.log v ^ 2 ≤ 16 * exp (-2) * Real.sqrt v := by
  have hs : 1 ≤ Real.sqrt v := by rw [Real.one_le_sqrt]; exact hv
  have h := Variance.Pointwise.log_sq_le (Real.sqrt v) hs
  have hl : Real.log v = 2 * Real.log (Real.sqrt v) := by
    rw [Real.log_sqrt (by linarith)]; ring
  rw [hl]; nlinarith

/-- (i) `y log² y ≤ (4/e²)(1 + y²)` for `y > 0`. -/
theorem ylog_sq_le (y : ℝ) (hy : 0 < y) :
    y * Real.log y ^ 2 ≤ 4 * exp (-2) * (1 + y ^ 2) := by
  have he : 0 < exp (-2) := exp_pos _
  rcases le_total 1 y with h | h
  · have := Variance.Pointwise.log_sq_le y h
    have h2 := mul_le_mul_of_nonneg_left this hy.le
    nlinarith [mul_pos he hy]
  · have h1 : 1 ≤ y⁻¹ := one_le_inv_iff₀.mpr ⟨hy, h⟩
    have := Variance.Pointwise.log_sq_le y⁻¹ h1
    rw [Real.log_inv, neg_sq] at this
    have h2 := mul_le_mul_of_nonneg_left this hy.le
    have e : y * (4 * exp (-2) * y⁻¹) = 4 * exp (-2) := by field_simp
    nlinarith [mul_pos he hy, sq_nonneg y]

/-! ## The weight `w` -/

/-- `w(a,b) = 1 / (4 √a √b (√a + √b))`. -/
def w (a b : ℝ) : ℝ := 1 / (4 * Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b))

theorem w_half_ge (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (min a b) / 8 ≤ w a b * (a * b) := by
  have sa := Real.sqrt_pos.mpr ha
  have sb := Real.sqrt_pos.mpr hb
  have ea : a = Real.sqrt a ^ 2 := (Real.sq_sqrt ha.le).symm
  have eb : b = Real.sqrt b ^ 2 := (Real.sq_sqrt hb.le).symm
  set p := Real.sqrt a
  set q := Real.sqrt b
  have e : w a b * (a * b) = p * q / (4 * (p + q)) := by
    unfold w; rw [ea, eb]; simp only [Real.sqrt_sq sa.le, Real.sqrt_sq sb.le]
    field_simp
  rw [e]
  have hm : Real.sqrt (min a b) = min p q := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left (Real.sqrt_le_sqrt h)]
    · rw [min_eq_right h, min_eq_right (Real.sqrt_le_sqrt h)]
  rw [hm, div_le_div_iff₀ (by norm_num) (by positivity)]
  rcases le_total p q with h | h
  · rw [min_eq_left h]; nlinarith [mul_pos sa sb]
  · rw [min_eq_right h]; nlinarith [mul_pos sa sb]

/-! ## Lemma N for `α = 1/2` -/

/-- `m̃_{1/2}(x) = (1/d) ∑ √xᵢ`. -/
def mhalf {d : ℕ} (x : Fin d → ℝ) : ℝ := (1 / (d : ℝ)) * ∑ i, Real.sqrt (x i)

/-- `μ_{1/2}(x) = (1/d²) ∑ᵢⱼ √(min(xᵢ,xⱼ))`. -/
def muhalf {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  (1 / (d : ℝ) ^ 2) * ∑ i, ∑ j, Real.sqrt (min (x i) (x j))

theorem nash_half {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : ∑ i, x i = d) : mhalf x ^ 3 / 4 ≤ muhalf x := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set a : Fin d → ℝ := fun i => Real.sqrt (x i) with ha
  have ha0 : ∀ i, 0 ≤ a i := fun i => Real.sqrt_nonneg _
  have ha2 : ∀ i, a i ^ 2 = x i := fun i => Real.sq_sqrt (hx i)
  set m := mhalf x with hm
  have hmdef : m = (1 / (d : ℝ)) * ∑ i, a i := rfl
  have hpos : 0 < m := by
    by_contra hcon
    push Not at hcon
    have hsum0 : ∑ i, a i = 0 := by
      have : 0 ≤ ∑ i, a i := sum_nonneg (fun i _ => ha0 i)
      have h2 : (1 / (d : ℝ)) * ∑ i, a i ≤ 0 := hcon
      have : (1 / (d : ℝ)) * ∑ i, a i = 0 := le_antisymm h2 (by positivity)
      simpa [hd0.ne'] using this
    have hz : ∀ i, a i = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg (fun i _ => ha0 i)).mp hsum0 i (mem_univ i)
    have : ∑ i, x i = 0 := sum_eq_zero (fun i _ => by rw [← ha2 i, hz i]; ring)
    linarith
  set R := 1 / m with hR
  have hR0 : 0 < R := by positivity
  have hRm : R * m = 1 := by rw [hR]; field_simp
  -- (A)
  have hA : (∑ i, min (a i) R) ^ 2 ≤ R * ∑ i, ∑ j, min (a i) (a j) := by
    rw [sq, sum_mul_sum, mul_sum]
    apply sum_le_sum; intro i _
    rw [mul_sum]
    apply sum_le_sum; intro j _
    rcases le_total (a i) (a j) with h | h
    · rw [min_eq_left h]
      have h1 : min (a i) R ≤ a i := min_le_left _ _
      have h2 : min (a j) R ≤ R := min_le_right _ _
      have := mul_le_mul h1 h2 (le_min (ha0 j) hR0.le) (ha0 i)
      linarith
    · rw [min_eq_right h]
      have h1 : min (a i) R ≤ R := min_le_right _ _
      have h2 : min (a j) R ≤ a j := min_le_left _ _
      exact mul_le_mul h1 h2 (le_min (ha0 j) hR0.le) hR0.le
  -- (B)
  have hB : ∀ i, a i ≤ min (a i) R + x i / (2 * R) := by
    intro i
    have hx2 : 0 ≤ x i / (2 * R) := by have := hx i; positivity
    rcases le_total (a i) R with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]
      have : a i - R ≤ x i / (2 * R) := by
        rw [← ha2 i, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (a i - R)]
      linarith
  have hsumB : ∑ i, a i ≤ ∑ i, min (a i) R + (d : ℝ) / (2 * R) := by
    calc (∑ i, a i) ≤ ∑ i, (min (a i) R + x i / (2 * R)) := sum_le_sum (fun i _ => hB i)
      _ = ∑ i, min (a i) R + (∑ i, x i) / (2 * R) := by rw [sum_add_distrib, sum_div]
      _ = _ := by rw [hs]
  set s := ∑ i, min (a i) R with hsdef
  have hmd : (d : ℝ) * m = ∑ i, a i := by rw [hmdef]; field_simp
  have hs2 : (d : ℝ) * (m / 2) ≤ s := by
    have : (d : ℝ) / (2 * R) = (d : ℝ) * (m / 2) := by
      rw [hR]; field_simp
    linarith
  have hs2' : 0 ≤ (d : ℝ) * (m / 2) := by positivity
  have hsq := pow_le_pow_left₀ hs2' hs2 2
  -- μ
  have hmu : muhalf x = (1 / (d : ℝ) ^ 2) * ∑ i, ∑ j, min (a i) (a j) := by
    unfold muhalf
    congr 1
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    rcases le_total (x i) (x j) with h | h
    · rw [min_eq_left h, min_eq_left (Real.sqrt_le_sqrt h)]
    · rw [min_eq_right h, min_eq_right (Real.sqrt_le_sqrt h)]
  rw [hmu]
  set T := ∑ i, ∑ j, min (a i) (a j)
  have hT : (d : ℝ) ^ 2 * (m / 2) ^ 2 ≤ R * T := by nlinarith
  have hd2 : 0 < (d : ℝ) ^ 2 := by positivity
  have : m ^ 3 / 4 ≤ T / (d : ℝ) ^ 2 := by
    rw [le_div_iff₀ hd2]
    have h3 : m * (d ^ 2 * (m / 2) ^ 2) ≤ m * (R * T) :=
      mul_le_mul_of_nonneg_left hT hpos.le
    have e : m * (R * T) = T := by
      calc m * (R * T) = (R * m) * T := by ring
        _ = T := by rw [hRm]; ring
    nlinarith
  calc m ^ 3 / 4 ≤ T / (d : ℝ) ^ 2 := this
    _ = 1 / (d : ℝ) ^ 2 * T := by ring

/-! ## Lemma ode (`p = 3`) -/

theorem bern_step (w a H : ℝ) (hw : 0 < w) (hw1 : w ≤ 1) (hH : 0 < H) (ha : 0 < a)
    (h : a ≤ w - H * w ^ 3) : (w ^ 2)⁻¹ + 2 * H ≤ (a ^ 2)⁻¹ := by
  set y := H * w ^ 2 with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := by
    have : w ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hb : a ≤ w * (1 - y) := by rw [hy]; nlinarith
  have h1 : 0 < 1 - y := by linarith
  have h2 : (w * (1 - y)) ^ 2 ≥ a ^ 2 := pow_le_pow_left₀ ha.le hb 2
  have h3 : ((w * (1 - y)) ^ 2)⁻¹ ≤ (a ^ 2)⁻¹ := inv_anti₀ (by positivity) h2
  have h4 : 1 + 2 * y ≤ 1 / (1 - y) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg y, mul_pos hy0 hy0]
  have h5 : (w ^ 2)⁻¹ + 2 * H = (w ^ 2)⁻¹ * (1 + 2 * y) := by
    rw [hy]; field_simp
  have h6 : ((w * (1 - y)) ^ 2)⁻¹ = (w ^ 2)⁻¹ * (1 / (1 - y) ^ 2) := by
    rw [mul_pow]; field_simp
  calc (w ^ 2)⁻¹ + 2 * H = (w ^ 2)⁻¹ * (1 + 2 * y) := h5
    _ ≤ (w ^ 2)⁻¹ * (1 / (1 - y) ^ 2) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = ((w * (1 - y)) ^ 2)⁻¹ := h6.symm
    _ ≤ _ := h3

theorem ode_step (u : ℕ → ℝ) (lam h : ℝ) (hlam : 1 ≤ lam) (hh0 : 0 < h)
    (hpos : ∀ k, 0 < u k) (hle : ∀ k, u k ≤ 1)
    (hstep : ∀ k, u (k + 1) ≤ lam * u k - h * u k ^ 3) (t : ℕ) :
    u t ≤ lam ^ t / Real.sqrt (1 + 2 * h * t / lam) := by
  have hl0 : 0 < lam := by linarith
  set H := h / lam with hH
  have hH0 : 0 < H := by positivity
  set v : ℕ → ℝ := fun k => u k / lam ^ k with hv
  have hlk : ∀ k, 0 < lam ^ k := fun k => by positivity
  have hvpos : ∀ k, 0 < v k := fun k => by simp only [hv]; have := hpos k; have := hlk k; positivity
  have hvle : ∀ k, v k ≤ 1 := by
    intro k; simp only [hv]
    rw [div_le_one (hlk k)]
    have := hle k
    have : 1 ≤ lam ^ k := one_le_pow₀ hlam
    linarith
  have hu : ∀ k, u k = v k * lam ^ k := fun k => by simp only [hv]; field_simp [(hlk k).ne']
  have key : ∀ k : ℕ, 1 + 2 * H * k ≤ (v k ^ 2)⁻¹ := by
    intro k
    induction k with
    | zero =>
      have h0 : v 0 ≤ 1 := hvle 0
      have h1 : v 0 ^ 2 ≤ 1 := by have := hvpos 0; nlinarith
      have : 1 ≤ (v 0 ^ 2)⁻¹ := (one_le_inv₀ (by have := hvpos 0; positivity)).mpr h1
      simpa using this
    | succ k ih =>
      have hstep' : v (k + 1) ≤ v k - H * v k ^ 3 := by
        have e1 : v (k + 1) = u (k + 1) / lam ^ (k + 1) := rfl
        have hs := hstep k
        rw [hu k] at hs
        rw [e1, div_le_iff₀ (hlk (k + 1))]
        have hp : lam ^ k ≤ lam ^ (3 * k) := pow_le_pow_right₀ hlam (by omega)
        have hvv : 0 ≤ h * v k ^ 3 := by have := hvpos k; positivity
        have m1 := mul_le_mul_of_nonneg_left hp hvv
        have e3 : (v k - H * v k ^ 3) * lam ^ (k + 1) = lam * (v k * lam ^ k) - h * v k ^ 3 * lam ^ k := by
          rw [hH, pow_succ]; field_simp; ring
        have e4 : h * (v k * lam ^ k) ^ 3 = h * v k ^ 3 * lam ^ (3 * k) := by
          rw [mul_pow, ← pow_mul]; ring_nf
        rw [e3]; rw [e4] at hs; linarith
      have := bern_step (v k) (v (k + 1)) H (hvpos k) (hvle k) hH0 (hvpos (k + 1)) hstep'
      push_cast
      linarith
  have ht := le_trans (le_of_eq (by rw [hH]; ring : 1 + 2 * h * (t:ℝ) / lam = 1 + 2 * H * t)) (key t)
  have hvt := hvpos t
  have hq : 0 < 1 + 2 * h * t / lam := by positivity
  have e : 1 + 2 * H * t = 1 + 2 * h * t / lam := by rw [hH]; ring
  have : v t ≤ 1 / Real.sqrt (1 + 2 * h * t / lam) := by
    have hs : 0 < Real.sqrt (1 + 2 * h * t / lam) := Real.sqrt_pos.mpr hq
    rw [le_div_iff₀ hs]
    have h1 : (Real.sqrt (1 + 2 * h * t / lam) * v t) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt hq.le]
      have h2 : (1 + 2 * h * t / lam) * v t ^ 2 ≤ 1 := by
        have := mul_le_mul_of_nonneg_right ht (sq_nonneg (v t))
        rwa [inv_mul_cancel₀ (by positivity)] at this
      exact h2
    nlinarith [mul_pos hs hvt]
  calc u t = v t * lam ^ t := hu t
    _ ≤ 1 / Real.sqrt (1 + 2 * h * t / lam) * lam ^ t :=
        mul_le_mul_of_nonneg_right this (hlk t).le
    _ = _ := by ring

/-! ## Taylor bound for `(1+ξ)^{-1/2}` -/

/-- `β_{1/2}(ε) = (3/8)(1-ε)^{-5/2}` -/
def betaH (ε : ℝ) : ℝ := 3 / 8 * ((Real.sqrt (1 - ε))⁻¹) ^ 5

theorem inv_sqrt_taylor (ε ξ : ℝ) (hε1 : ε < 1) (hξ : |ξ| ≤ ε) :
    (Real.sqrt (1 + ξ))⁻¹ ≤ 1 - ξ / 2 + betaH ε * ξ ^ 2 := by
  have hξ1 := (abs_le.mp hξ)
  have h1 : 0 < 1 - ε := by linarith
  have h2 : 0 < 1 + ξ := by linarith [hξ1.1, abs_nonneg ξ]
  have hm : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr h1
  set m := Real.sqrt (1 - ε) with hmdef
  set s := Real.sqrt (1 + ξ) with hsdef
  have hs : 0 < s := Real.sqrt_pos.mpr h2
  have hms : m ≤ s := Real.sqrt_le_sqrt (by linarith [hξ1.1])
  have hm1 : m ≤ 1 := by
    rw [hmdef, Real.sqrt_le_one]; linarith [abs_nonneg ξ]
  have hξs : ξ = s ^ 2 - 1 := by rw [hsdef, Real.sq_sqrt h2.le]; ring
  have hkey : (s + 2) / 2 ≤ betaH ε * (s * (s + 1) ^ 2) := by
    unfold betaH
    rw [← hmdef]
    rcases le_total 1 s with h | h
    · have hb : 1 ≤ (m⁻¹) ^ 5 := one_le_pow₀ ((one_le_inv₀ hm).mpr hm1)
      have : (s + 2) / 2 ≤ 3 / 8 * (s * (s + 1) ^ 2) := by
        nlinarith [sq_nonneg (s - 1), mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h)]
      have h3 : 0 ≤ s * (s + 1) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ 3 / 8 * (s * (s + 1) ^ 2))]
    · have hb : (s⁻¹) ^ 5 ≤ (m⁻¹) ^ 5 :=
        pow_le_pow_left₀ (by positivity) (inv_anti₀ hm hms) 5
      have hpoly : 4 * s ^ 4 * (s + 2) ≤ 3 * (s + 1) ^ 2 := by
        have : 4 * s ^ 5 + 8 * s ^ 4 - 3 * s ^ 2 - 6 * s - 3
            = (s - 1) * (4 * s ^ 4 + 12 * s ^ 3 + 12 * s ^ 2 + 9 * s + 3) := by ring
        have h4 : 0 < 4 * s ^ 4 + 12 * s ^ 3 + 12 * s ^ 2 + 9 * s + 3 := by positivity
        nlinarith [mul_nonneg (sub_nonneg.mpr h) h4.le]
      have e : 3 / 8 * ((s⁻¹) ^ 5 * (s * (s + 1) ^ 2)) = 3 * (s + 1) ^ 2 / (8 * s ^ 4) := by
        field_simp
      have h5 : (s + 2) / 2 ≤ 3 * (s + 1) ^ 2 / (8 * s ^ 4) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have h6 : 3 / 8 * ((s⁻¹) ^ 5 * (s * (s + 1) ^ 2)) ≤ 3 / 8 * ((m⁻¹) ^ 5 * (s * (s + 1) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_right hb (by positivity)
      nlinarith
  rw [hξs]
  have : 1 ≤ s * (1 - (s ^ 2 - 1) / 2 + betaH ε * (s ^ 2 - 1) ^ 2) := by
    have e : s * (1 - (s ^ 2 - 1) / 2 + betaH ε * (s ^ 2 - 1) ^ 2) - 1
        = (s - 1) ^ 2 * (betaH ε * (s * (s + 1) ^ 2) - (s + 2) / 2) := by ring
    have : 0 ≤ (s - 1) ^ 2 * (betaH ε * (s * (s + 1) ^ 2) - (s + 2) / 2) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  rw [inv_le_iff_one_le_mul₀' hs]
  exact this

/-! ## Constants (all at `0 ≤ ε ≤ 1/33`, `d ≥ 16`) -/

/-- `c_q = 3/(1-ε)² + 2ε/(1-ε)³` -/
def cq (ε : ℝ) : ℝ := 3 / (1 - ε) ^ 2 + 2 * ε / (1 - ε) ^ 3

/-- `b₁(ε,d) = 3(1 + 2ε/(1-ε)) + c_q (1 + 1/d)` -/
def b1fn (ε d : ℝ) : ℝ := 3 * (1 + 2 * ε / (1 - ε)) + cq ε * (1 + 1 / d)

/-- `b₃ = c_q / (2(1-ε)²)` -/
def b3fn (ε : ℝ) : ℝ := cq ε / (2 * (1 - ε) ^ 2)

/-- `γ = α²/d + β_α(1 + αε)` at `α = 1/2` -/
def gammaH (ε d : ℝ) : ℝ := 1 / (4 * d) + betaH ε * (1 + ε / 2)

/-- `c₁ = (1+ε)^{-3/2} (1 - 1/d) / 8` (`α = 1/2`) -/
def c1H (ε d : ℝ) : ℝ := ((1 + ε) * Real.sqrt (1 + ε))⁻¹ * (1 - 1 / d) / 8

theorem inv_one_sub_le (ε : ℝ) (hε : ε ≤ 1 / 33) : (1 - ε)⁻¹ ≤ 33 / 32 := by
  have : 0 < 1 - ε := by linarith
  rw [inv_le_comm₀ this (by norm_num)]; linarith

theorem beta2_le (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) : 4 * ε / (1 - ε) ≤ 1 / 8 := by
  have : 0 < 1 - ε := by linarith
  rw [div_le_iff₀ this]; linarith

theorem cq_eq (ε : ℝ) (hε : ε ≤ 1 / 33) :
    cq ε = 3 * ((1 - ε)⁻¹) ^ 2 + 2 * ε * ((1 - ε)⁻¹) ^ 3 := by
  have : 0 < 1 - ε := by linarith
  unfold cq; field_simp

theorem cq_le (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) : cq ε ≤ 3.257 := by
  rw [cq_eq ε hε]
  have hu := inv_one_sub_le ε hε
  have hu0 : 0 ≤ (1 - ε)⁻¹ := inv_nonneg.mpr (by linarith)
  have h2 : ((1 - ε)⁻¹) ^ 2 ≤ (33 / 32) ^ 2 := pow_le_pow_left₀ hu0 hu 2
  have h3 : ((1 - ε)⁻¹) ^ 3 ≤ (33 / 32) ^ 3 := pow_le_pow_left₀ hu0 hu 3
  have := mul_le_mul hε h3 (by positivity) (by norm_num : (0:ℝ) ≤ 1 / 33)
  norm_num at h2 h3 this ⊢
  linarith

theorem cq_ge (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) : 3 ≤ cq ε := by
  unfold cq
  have : 0 < 1 - ε := by linarith
  have h1 : (1 - ε) ^ 2 ≤ 1 := by nlinarith
  have : 3 ≤ 3 / (1 - ε) ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have : 0 ≤ 2 * ε / (1 - ε) ^ 3 := by positivity
  linarith

theorem b1_le (ε d : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) (hd : 16 ≤ d) : b1fn ε d ≤ 6.65 := by
  unfold b1fn
  have h1 : 0 < 1 - ε := by linarith
  have hc := cq_le ε hε0 hε
  have hc3 := cq_ge ε hε0 hε
  have h2 : 2 * ε / (1 - ε) ≤ 1 / 16 := by
    rw [div_le_iff₀ h1]; linarith
  have h3 : 1 / d ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hd
  have h4 : 0 ≤ 1 / d := by positivity
  have := mul_le_mul hc (by linarith : 1 + 1 / d ≤ 1 + 1 / 16) (by linarith) (by norm_num)
  norm_num at this ⊢
  linarith

theorem b3_le (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) : b3fn ε ≤ 1.732 := by
  unfold b3fn
  have h1 : 0 < 1 - ε := by linarith
  have hc := cq_le ε hε0 hε
  have hu := inv_one_sub_le ε hε
  have hu0 : 0 ≤ (1 - ε)⁻¹ := inv_nonneg.mpr h1.le
  have h2 : ((1 - ε)⁻¹) ^ 2 ≤ (33 / 32) ^ 2 := pow_le_pow_left₀ hu0 hu 2
  have e : cq ε / (2 * (1 - ε) ^ 2) = cq ε * ((1 - ε)⁻¹) ^ 2 / 2 := by field_simp
  rw [e]
  have := mul_le_mul hc h2 (by positivity) (by norm_num)
  norm_num at this h2 ⊢
  linarith

/-- the polynomial step of Theorem `mom` (b). -/
theorem m3_poly_le (ε τ : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) (hτ : 0 ≤ τ) :
    1 + cq ε * τ + b3fn ε * τ ^ 2 ≤ b3fn ε * (1 + τ) ^ 2 := by
  have h1 : 0 < 1 - ε := by linarith
  have hc3 := cq_ge ε hε0 hε
  have hsq : (1 - ε) ^ 2 ≤ 1 := by nlinarith
  have hsq0 : 0 < (1 - ε) ^ 2 := by positivity
  have hb : cq ε ≤ 2 * b3fn ε := by
    unfold b3fn
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have : 0 ≤ cq ε := by linarith
    nlinarith
  have hb3 : 1 ≤ b3fn ε := by
    unfold b3fn
    rw [le_div_iff₀ (by positivity)]; nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hb3) (by norm_num : (0:ℝ) ≤ 1),
    mul_nonneg (sub_nonneg.mpr hb) hτ]

theorem betaH_le (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) : betaH ε ≤ 3 / 8 * 1.01551 ^ 5 := by
  unfold betaH
  have h1 : 0 < 1 - ε := by linarith
  have hm : (1 / 1.01551 : ℝ) ≤ Real.sqrt (1 - ε) := by
    apply Real.le_sqrt_of_sq_le
    norm_num; linarith
  have : (Real.sqrt (1 - ε))⁻¹ ≤ 1.01551 := by
    rw [inv_le_comm₀ (Real.sqrt_pos.mpr h1) (by norm_num)]
    simpa using hm
  have := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) this 5
  linarith

theorem gamma_le (ε d : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) (hd : 16 ≤ d) :
    gammaH ε d ≤ 0.4268 := by
  unfold gammaH
  have hb := betaH_le ε hε0 hε
  have hb0 : 0 ≤ betaH ε := by unfold betaH; positivity
  have h3 : 1 / (4 * d) ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have := mul_le_mul hb (by linarith : 1 + ε / 2 ≤ 1 + 1 / 66) (by linarith) (by positivity)
  norm_num at this h3 ⊢
  linarith

theorem c1_ge (ε d : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) (hd : 16 ≤ d) : 0.11205 ≤ c1H ε d := by
  unfold c1H
  have hs : Real.sqrt (1 + ε) ≤ 1.01504 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num; linarith
  have hs0 := Real.sqrt_nonneg (1 + ε)
  have hp : (1 + ε) * Real.sqrt (1 + ε) ≤ (34 / 33) * 1.01504 :=
    mul_le_mul (by linarith) hs hs0 (by norm_num)
  have hp0 : 0 < (1 + ε) * Real.sqrt (1 + ε) := by
    have : 0 < Real.sqrt (1 + ε) := Real.sqrt_pos.mpr (by linarith)
    positivity
  have h1 : (34 / 33 * 1.01504 : ℝ)⁻¹ ≤ ((1 + ε) * Real.sqrt (1 + ε))⁻¹ := inv_anti₀ hp0 hp
  have h3 : 1 / d ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hd
  have h4 : 0 ≤ 1 / d := by positivity
  have := mul_le_mul h1 (by linarith : 15 / 16 ≤ 1 - 1 / d) (by norm_num) (by positivity)
  norm_num at this h1 ⊢
  linarith

theorem lam_le (ε d κ : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) (hd : 16 ≤ d) (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ 1.004 * ε ^ 2) : 1 + gammaH ε d * κ / d ≤ 1.00003 := by
  have hg := gamma_le ε d hε0 hε hd
  have hg0 : 0 ≤ gammaH ε d := by unfold gammaH betaH; positivity
  have hd0 : 0 < d := by linarith
  have he2 : ε ^ 2 ≤ (1 / 33) ^ 2 := pow_le_pow_left₀ hε0 hε 2
  have hk : κ ≤ 1.004 * (1 / 33) ^ 2 := by linarith
  have h1 : gammaH ε d * κ ≤ 0.4268 * (1.004 * (1 / 33) ^ 2) :=
    mul_le_mul hg hk hκ0 (by norm_num)
  have h2 : gammaH ε d * κ / d ≤ 0.4268 * (1.004 * (1 / 33) ^ 2) / 16 := by
    rw [div_le_iff₀ hd0]
    have : (0:ℝ) ≤ 0.4268 * (1.004 * (1 / 33) ^ 2) / 16 := by positivity
    nlinarith
  norm_num at h2 ⊢
  linarith

theorem ch_ge (c1 lam : ℝ) (hc1 : 0.11205 ≤ c1) (hl0 : 0 < lam) (hl : lam ≤ 1.00003) :
    0.05602 ≤ c1 / (2 * lam) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- `K₁ + b₃K₂ + K₃/√c_h ≤ 56.44`, `K₁ = 8/e²`, `K₂ = 80/e²`, `K₃ = 64/e²`. -/
theorem bracket_le (b3 ch : ℝ) (hb3 : b3 ≤ 1.732) (hch : 0.05602 ≤ ch) :
    8 * exp (-2) + b3 * (80 * exp (-2)) + 64 * exp (-2) / Real.sqrt ch ≤ 56.44 := by
  have he : exp (-2) ≤ 0.1353353 := by
    rw [Real.exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    have h1 := Real.exp_one_gt_d9
    have h2 : exp 2 = exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    nlinarith
  have he0 : 0 < exp (-2) := exp_pos _
  have hs : 0.23668 ≤ Real.sqrt ch := Real.le_sqrt_of_sq_le (by nlinarith)
  have h1 : 64 * exp (-2) / Real.sqrt ch ≤ 64 * 0.1353353 / 0.23668 := by
    apply div_le_div₀ (by norm_num) (by linarith) (by norm_num) hs
  have h2 : b3 * (80 * exp (-2)) ≤ 1.732 * (80 * 0.1353353) :=
    mul_le_mul hb3 (by linarith) (by positivity) (by norm_num)
  norm_num at h1 h2 ⊢
  nlinarith

/-- `√8 · Λ'(Γ, M) ≤ 2.04 √Γ` whenever `Γ ≥ 56.44` and `M ≤ (1-ε)⁻² Γ / 56.44`
(`Route2.Lam'`). -/
theorem kappa0_le (d ε Γ M : ℝ) (hd : 16 ≤ d) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33)
    (hΓ : 56.44 ≤ Γ) (hM0 : 0 ≤ M) (hM : M * 56.44 ≤ Route2.bEps ε * Γ) :
    Real.sqrt 8 * Route2.Lam' d ε Γ M ≤ 2.04 * Real.sqrt Γ := by
  unfold Route2.Lam'
  have h1 : 0 < 1 - ε := by linarith
  have hd0 : 0 < d := by linarith
  have hΓ0 : 0 < Γ := by linarith
  have hb : Route2.bEps ε ≤ (33 / 32) ^ 2 := by
    unfold Route2.bEps
    have := inv_one_sub_le ε hε
    rw [one_div, ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr h1.le) this 2
  have hb0 : 0 < Route2.bEps ε := by unfold Route2.bEps; positivity
  have hδ0 := Route2.deltaEps_nonneg hε0 hε
  have hδ : Route2.deltaEps ε ≤ 1 / 16 := by
    unfold Route2.deltaEps
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + ε) / (1 - ε))
    have : (1 + ε) / (1 - ε) - 1 ≤ 1 / 16 := by
      rw [div_sub_one h1.ne', div_le_iff₀ h1]; linarith
    linarith
  have hsd : 1 / Real.sqrt d ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    rw [show (4:ℝ) = Real.sqrt 16 by rw [show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hd
  have hsd0 : 0 ≤ 1 / Real.sqrt d := by positivity
  have hsG : Real.sqrt 56.44 ≤ Real.sqrt Γ := Real.sqrt_le_sqrt hΓ
  have hsG0 : 0 < Real.sqrt Γ := Real.sqrt_pos.mpr hΓ0
  have hs56 : 7.51 ≤ Real.sqrt 56.44 := Real.le_sqrt_of_sq_le (by norm_num)
  -- √(g/d) = √Γ / √d
  have e1 : Real.sqrt (Γ / d) = Real.sqrt Γ * (1 / Real.sqrt d) := by
    rw [Real.sqrt_div hΓ0.le, div_eq_mul_one_div]
  -- √M ≤ 0.1373 √Γ
  have hM2 : Real.sqrt M ≤ 0.1373 * Real.sqrt Γ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hΓ0.le]
    have : Route2.bEps ε * Γ ≤ (33 / 32) ^ 2 * Γ := mul_le_mul_of_nonneg_right hb hΓ0.le
    have h3 : 0.1373 ^ 2 * 56.44 ≥ (33 / 32 : ℝ) ^ 2 := by norm_num
    nlinarith
  have h8 : Real.sqrt 8 ≤ 2.8285 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hone : 1 ≤ 0.1332 * Real.sqrt Γ := by
    have : 7.51 ≤ Real.sqrt Γ := by linarith
    nlinarith
  -- bound the bracket by c · √Γ
  have hbr : 1 + 2 * Real.sqrt (Γ / d) + (Route2.deltaEps ε + 1 / Real.sqrt d) * Real.sqrt M
      ≤ (0.1332 + 0.5 + 0.3125 * 0.1373) * Real.sqrt Γ := by
    rw [e1]
    have h5 : (Route2.deltaEps ε + 1 / Real.sqrt d) * Real.sqrt M
        ≤ (1 / 16 + 1 / 4) * (0.1373 * Real.sqrt Γ) :=
      mul_le_mul (by linarith) hM2 (Real.sqrt_nonneg _) (by norm_num)
    have h6 : 2 * (Real.sqrt Γ * (1 / Real.sqrt d)) ≤ 2 * (Real.sqrt Γ * (1 / 4)) := by
      have := mul_le_mul_of_nonneg_left hsd hsG0.le
      linarith
    nlinarith
  have hbr0 : 0 ≤ 1 + 2 * Real.sqrt (Γ / d) + (Route2.deltaEps ε + 1 / Real.sqrt d) * Real.sqrt M := by
    positivity
  have := mul_le_mul hb hbr hbr0 (by norm_num)
  have h9 := mul_le_mul h8 this (by positivity) (by norm_num)
  nlinarith

end Od

#print axioms Od.nash_half
#print axioms Od.ode_step
#print axioms Od.inv_sqrt_taylor
#print axioms Od.kappa0_le
#print axioms Od.bracket_le
#print axioms Od.b1_le
#print axioms Od.w_half_ge
