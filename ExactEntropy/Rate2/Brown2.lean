import ExactEntropy.Rate2.ExactT2
import ExactEntropy.Rate.CovB
import RqcLean.Analysis.EulerMaclaurin

/-!
# Rate note 2, §4: the Brownian closed forms (`prop:closed`, l. 296–341; appendix A, l. 770–789)

Functions of a real `D` (`= d`) and `x` (`= ξ = τ/d`), with `a = e^x`, `b = e^{x/D}` (so `e^{τ/d²} = b`):
* `VBf D x` — `V_B` (Brownian `Var Z`, Def. 3.5): `(D+1)/(2D) e^{x(D−1)/D} + (D−1)/(2D) e^{−x(D+1)/D} − 1`;
* `EZ3f` (`E_Bζ³`), `K2f = −(E_Bζ³ + V_B)` (the `σ`-coefficient, `= −E_B[Zζ²]`);
* `N0`, `N1`, `E0f = N0/(36D³a³b³(a−1))`, `E1f = N1/(6D³a³b³(a−1))` (appendix A; the Lean text of
  `N0`, `N1` is generated from `checks/brown_forms.py` by `formal_checks/gen_brown_lean.py`, which
  re-parses it and checks exact equality);
* the covariance pieces with real `D`: `KcovR`, `JcovR`, `E0covR`, `E1covR` (`Rate.Kcov d τ =
  KcovR d (τ/d)` etc. by `rfl`: `Kcov_eq` …);
* `dz2B d τ = T₂^B − 2Cov_B − EDEM` (`E_B[D̂ζ²]`), `calTB d τ = T₂^B − 3Cov_B` (`𝒯_B`).

Main statements: `dz2B_closed` (**Prop. 4.1**, the computer-algebra identity: `E_B[D̂ζ²] = K₂σ + E₀ +
e^{−τ}E₁`), `Kcov_div_sq` (`ι²K = −V_B`), `calTB_eq` (`𝒯_B = EDEM − Cov_B + E_B[D̂ζ²]`, proved).
The covariance part `d²Cov_B = Kσ + E₀ᶜ + e^{−τ}E₁ᶜ` is `Rate.covB_closed`.
-/

open Real Finset

noncomputable section

namespace Rate2

/-! ## The closed forms -/

/-- `V_B` as a function of `D = d`, `x = ξ`: `α = τ(d−1)/d² = x(D−1)/D`, `α′ = x(D+1)/D` -/
def VBf (D x : ℝ) : ℝ :=
  (D + 1) / (2 * D) * exp (x * (D - 1) / D) + (D - 1) / (2 * D) * exp (-(x * (D + 1) / D)) - 1

/-- `E_Bζ³ = d⁻³(n₃e^{τΛ₃} + 2n₂₁e^{τΛ₂₁} + n₁₁₁e^{τΛ₁₁₁}) − 3(1+V_B) + 2` -/
def EZ3f (D x : ℝ) : ℝ :=
  (1 / D ^ 3) * (nW3 D * exp (3 * x * (D - 1) / D) + 2 * nW21 D * exp (-(3 * x / D))
      + nW111 D * exp (-(3 * x * (D + 1) / D)))
    - 3 * (1 + VBf D x) + 2

/-- `K₂ = −(E_Bζ³ + V_B)` -/
def K2f (D x : ℝ) : ℝ := -(EZ3f D x + VBf D x)

/-- appendix A: `N₁` (`a = e^x`, `b = e^{x/D}`) -/
def N1 (D x : ℝ) : ℝ :=
  let a := exp x; let b := exp (x / D)
  D ^ 2 * (-a ^ 6 + 6 * a ^ 4 * b ^ 2 - 6 * a ^ 3 * b ^ 3 - 4 * a ^ 3 + 6 * a ^ 2 * b ^ 2 - 1)
    + D * (-2 * a ^ 6 + a ^ 5 - 2 * a ^ 4 + 6 * a ^ 3 * b ^ 2 + 2 * a ^ 3 - 6 * a ^ 2 * b ^ 2 - a ^ 2 - a + 3)
    + (-2 * a ^ 4 + 2 * a ^ 3 + 2 * a - 2)

/-- appendix A: `N₀` -/
def N0 (D x : ℝ) : ℝ :=
  let a := exp x; let b := exp (x / D)
  D ^ 3 * (15 * a ^ 7 * x - 11 * a ^ 7 - 15 * a ^ 6 * x + 17 * a ^ 6 - 54 * a ^ 5 * b ^ 2 * x + 54 * a ^ 5 * b ^ 2 - 3 * a ^ 5 + 18 * a ^ 4 * b ^ 3 * x - 36 * a ^ 4 * b ^ 3 + 54 * a ^ 4 * b ^ 2 * x - 90 * a ^ 4 * b ^ 2 + 12 * a ^ 4 * x - 35 * a ^ 4 - 18 * a ^ 3 * b ^ 3 * x + 36 * a ^ 3 * b ^ 3 + 18 * a ^ 3 * b ^ 2 * x + 90 * a ^ 3 * b ^ 2 - 12 * a ^ 3 * x + 35 * a ^ 3 - 18 * a ^ 2 * b ^ 2 * x - 54 * a ^ 2 * b ^ 2 + 3 * a ^ 2 - 9 * a * x - 17 * a + 9 * x + 11)
    + D ^ 2 * (30 * a ^ 7 * x - 21 * a ^ 7 - 30 * a ^ 6 * x + 39 * a ^ 6 + 18 * a ^ 5 * b ^ 2 - 9 * a ^ 5 - 18 * a ^ 4 * b ^ 3 * x - 54 * a ^ 4 * b ^ 2 - 60 * a ^ 4 * x - 3 * a ^ 4 + 18 * a ^ 3 * b ^ 3 * x + 36 * a ^ 3 * b ^ 3 + 36 * a ^ 3 * b ^ 2 * x - 18 * a ^ 3 * b ^ 2 + 60 * a ^ 3 * x + 21 * a ^ 3 - 36 * a ^ 2 * b ^ 2 * x - 18 * a ^ 2 * b ^ 2 - 9 * a ^ 2 + 12 * a * x + 33 * a - 12 * x - 15)
    + D * (-15 * a ^ 7 * x - 4 * a ^ 7 + 15 * a ^ 6 * x + 16 * a ^ 6 + 54 * a ^ 5 * b ^ 2 * x - 6 * a ^ 5 - 54 * a ^ 4 * b ^ 2 * x - 12 * a ^ 4 * x + 20 * a ^ 4 - 54 * a ^ 3 * b ^ 2 * x - 36 * a ^ 3 * b ^ 2 + 12 * a ^ 3 * x - 20 * a ^ 3 + 54 * a ^ 2 * b ^ 2 * x + 36 * a ^ 2 * b ^ 2 + 6 * a ^ 2 + 27 * a * x + 2 * a - 27 * x - 14)
    + (-30 * a ^ 7 * x + 30 * a ^ 6 * x + 60 * a ^ 4 * x + 12 * a ^ 4 - 60 * a ^ 3 * x - 12 * a ^ 3 - 30 * a * x - 12 * a + 30 * x + 12)

/-- `E₁ = N₁/(6D³a³b³(a−1))` -/
def E1f (D x : ℝ) : ℝ :=
  let a := exp x; let b := exp (x / D)
  N1 D x / (6 * D ^ 3 * a ^ 3 * b ^ 3 * (a - 1))

/-- `E₀ = N₀/(36D³a³b³(a−1))` -/
def E0f (D x : ℝ) : ℝ :=
  let a := exp x; let b := exp (x / D)
  N0 D x / (36 * D ^ 3 * a ^ 3 * b ^ 3 * (a - 1))

/-- `J = Dβ/(bA₁)` with real `D` (`Rate.Jcov`) -/
def JcovR (D x : ℝ) : ℝ :=
  let a := exp x; let b := exp (x / D)
  D * (b - 1) / (b * (a - 1))

/-- `K = (D/(2ab))[−DA₁² + 2Daβ − A₁(a+1)]` with real `D` (`Rate.Kcov`) -/
def KcovR (D x : ℝ) : ℝ :=
  let a := exp x; let b := exp (x / D)
  D / (2 * a * b) * (-D * (a - 1) ^ 2 + 2 * D * a * (b - 1) - (a - 1) * (a + 1))

/-- `E₀ᶜ` with real `D` (`Rate.E0cov`) -/
def E0covR (D x : ℝ) : ℝ :=
  let a := exp x; let b := exp (x / D)
  let A1 := a - 1; let β := b - 1
  (D ^ 2 * A1 * (x * (3 * a + 1) - 3 * A1) - 2 * D ^ 2 * x * a * β + 4 * D ^ 2 * a * β
      + 2 * D * x * (A1 + a * β) - D * A1 ^ 2 - 3 * x * A1 * (a + 1) + 2) / (4 * a * b)
    - JcovR D x

/-- `E₁ᶜ` with real `D` (`Rate.E1cov`) -/
def E1covR (D x : ℝ) : ℝ :=
  let a := exp x; let b := exp (x / D)
  JcovR D x - D * (a - 1) / (2 * a * b) - 1 / (2 * a * b)

theorem Kcov_eq (d : ℕ) (τ : ℝ) : Rate.Kcov d τ = KcovR d (τ / d) := rfl

theorem E0cov_eq (d : ℕ) (τ : ℝ) : Rate.E0cov d τ = E0covR d (τ / d) := rfl

theorem E1cov_eq (d : ℕ) (τ : ℝ) : Rate.E1cov d τ = E1covR d (τ / d) := by
  unfold Rate.E1cov E1covR JcovR Rate.Jcov; rfl

/-! ## The Brownian quantities -/

/-- `E_B[D̂ζ²] = T₂^B − 2Cov_B − T₀^B` with `T₀^B = EDEM` (Def. 3.5) -/
def dz2B (d : ℕ) (τ : ℝ) : ℝ := T2B d τ - 2 * Rate.covB d τ - EulerMaclaurin.EDEM τ d

/-- `𝒯_B = T₂^B − 3Cov_B` -/
def calTB (d : ℕ) (τ : ℝ) : ℝ := T2B d τ - 3 * Rate.covB d τ

/-- `𝒯_B = EDEM − Cov_B + E_B[D̂ζ²]` -/
theorem calTB_eq (d : ℕ) (τ : ℝ) :
    calTB d τ = EulerMaclaurin.EDEM τ d - Rate.covB d τ + dz2B d τ := by
  unfold calTB dz2B; ring

/-! ## Prop. 4.1 -/

/-- partial fractions of the bulk weights (l. 312–314) -/
theorem pf_w2 (D m : ℝ) (h1 : m + 1 ≠ 0) (h2 : m - 2 ≠ 0) :
    m * (D - m + 1) / ((m + 1) * (m - 2)) = (1 / 3) * ((D + 2) / (m + 1) + 2 * (D - 1) / (m - 2) - 3) := by
  field_simp
  ring

theorem pf_w11 (D m : ℝ) (h1 : m ≠ 0) (h2 : m - 3 ≠ 0) :
    (m - 2) * (D - m + 1) / (m * (m - 3)) = (1 / 3) * (2 * (D + 1) / m + (D - 2) / (m - 3) - 3) := by
  field_simp
  ring

/-- `ι²K = −V_B` (the `σ`-coefficient of `Cov_B`; `prop41_exact.py` (a)) -/
theorem Kcov_div_sq (d : ℕ) (hd : 1 ≤ d) (τ : ℝ) :
    Rate.Kcov d τ / (d : ℝ) ^ 2 = -VBf d (τ / d) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  unfold Rate.Kcov VBf
  simp only
  have e1 : τ / d * (d - 1) / d = τ / d - τ / d / d := by field_simp
  have e2 : τ / d * (d + 1) / d = τ / d + τ / d / d := by field_simp
  rw [e1, e2, Real.exp_sub, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
  field_simp
  ring

/-! ### Summation rules for Prop. 4.1 (`checks/brown_T2_reduce.py`: `S(a, m₀)`, `G(m₀)`) -/

private lemma b2_Φ_succ (r : ℝ) (N : ℕ) :
    Rqc.EulerMaclaurin.Φ r (N + 1) = Rqc.EulerMaclaurin.Φ r N + r ^ (N + 1) / ((N : ℝ) + 1) := by
  unfold Rqc.EulerMaclaurin.Φ; rw [sum_Icc_succ_top (by omega)]; push_cast; ring

private lemma b2_H_succ (N : ℕ) :
    Rqc.EulerMaclaurin.H (N + 1) = Rqc.EulerMaclaurin.H N + 1 / ((N : ℝ) + 1) := by
  unfold Rqc.EulerMaclaurin.H; rw [sum_Icc_succ_top (by omega)]; push_cast; ring

private lemma b2_sumA (r : ℝ) (k : ℕ) :
    r ^ 2 * ∑ m ∈ Icc 3 (k + 2), r ^ (m - 1) / ((m : ℝ) + 1)
      = Rqc.EulerMaclaurin.Φ r (k + 3) - r - r ^ 2 / 2 - r ^ 3 / 3 := by
  induction k with
  | zero =>
    simp only [Rqc.EulerMaclaurin.Φ]
    rw [show Icc 3 (0 + 2) = ∅ by rfl, sum_empty]
    simp [sum_Icc_succ_top]; ring
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, sum_Icc_succ_top (by omega), mul_add, ih,
      show n + 1 + 3 = (n + 3) + 1 by ring, b2_Φ_succ r (n + 3)]
    rw [show n + 2 + 1 - 1 = n + 2 by omega]
    push_cast
    ring

private lemma b2_sumB (r : ℝ) (k : ℕ) :
    ∑ m ∈ Icc 3 (k + 2), r ^ (m - 1) / ((m : ℝ) - 2) = r * Rqc.EulerMaclaurin.Φ r k := by
  induction k with
  | zero => simp [Rqc.EulerMaclaurin.Φ]
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, sum_Icc_succ_top (by omega), ih, b2_Φ_succ]
    rw [show n + 2 + 1 - 1 = n + 1 + 1 by omega]
    push_cast
    ring

private lemma b2_geomA (r : ℝ) (k : ℕ) :
    (1 - r) * ∑ m ∈ Icc 3 (k + 2), r ^ (m - 1) = r ^ 2 - r ^ (k + 2) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, sum_Icc_succ_top (by omega), mul_add, ih]
    rw [show n + 2 + 1 - 1 = n + 2 by omega]
    ring

private lemma b2_sumA' (r : ℝ) (k : ℕ) :
    r * ∑ m ∈ Icc 4 (k + 3), r ^ (m - 1) / (m : ℝ)
      = Rqc.EulerMaclaurin.Φ r (k + 3) - r - r ^ 2 / 2 - r ^ 3 / 3 := by
  induction k with
  | zero =>
    simp only [Rqc.EulerMaclaurin.Φ]
    rw [show Icc 4 (0 + 3) = ∅ by rfl, sum_empty]
    simp [sum_Icc_succ_top]; ring
  | succ n ih =>
    rw [show n + 1 + 3 = (n + 3) + 1 by ring, sum_Icc_succ_top (by omega), mul_add, ih, show n + 1 + 3 = (n + 3) + 1 by ring, b2_Φ_succ r (n + 3)]
    rw [show n + 3 + 1 - 1 = n + 3 by omega]
    push_cast
    ring

private lemma b2_sumB' (r : ℝ) (k : ℕ) :
    ∑ m ∈ Icc 4 (k + 3), r ^ (m - 1) / ((m : ℝ) - 3) = r ^ 2 * Rqc.EulerMaclaurin.Φ r k := by
  induction k with
  | zero => simp [Rqc.EulerMaclaurin.Φ]
  | succ n ih =>
    rw [show n + 1 + 3 = (n + 3) + 1 by ring, sum_Icc_succ_top (by omega), ih, b2_Φ_succ]
    rw [show n + 3 + 1 - 1 = n + 1 + 2 by omega]
    push_cast
    ring

private lemma b2_geomB (r : ℝ) (k : ℕ) :
    (1 - r) * ∑ m ∈ Icc 4 (k + 3), r ^ (m - 1) = r ^ 3 - r ^ (k + 3) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + 3 = (n + 3) + 1 by ring, sum_Icc_succ_top (by omega), mul_add, ih]
    rw [show n + 3 + 1 - 1 = n + 3 by omega]
    ring

private lemma b2_Φ_down (r : ℝ) (N : ℕ) :
    Rqc.EulerMaclaurin.Φ r N = Rqc.EulerMaclaurin.Φ r (N + 1) - r ^ (N + 1) / ((N : ℝ) + 1) := by
  rw [b2_Φ_succ]; ring

/-- **Proposition 4.1** (closed form; the note's computer-algebra step): for `d ≥ 4`, `τ > 0`,
`E_B[D̂ζ²] = K₂σ + E₀ + e^{−τ}E₁` with `σ = Rate.sigmaCov d τ = (1/d)Σ_{i≤d} g_τ(i/d)`.
Proof (after `checks/brown_T2_reduce.py`, l. 309–322): `d = k + 4`; `Cov_B` by `Rate.covB_closed`;
the two bulk sums are split termwise by the partial fractions of `pf_w2`, `pf_w11` into
`S(j, m₀) = Σ_{m=m₀}^d r^{m−1}/(m+j)` and `G(m₀) = Σ_{m=m₀}^d r^{m−1}` (`b2_sumA` … `b2_geomB`, by
induction), expressed through `Φ_d(r)` (`r = a⁻¹`, `r^d = e^{−τ}`); `EDEM` as in `Rate.covB_closed`;
`H_{d±j} = H_d ± rational`, `Φ_d(r) = H_d + σ`; then `field_simp; ring` with the independent atoms
`a = e^{τ/d}`, `b = e^{τ/d²}`, `e^{−τ}`, `ξ`, `d`, `H_d`, `σ`. Checked exactly (`checks/prop41_exact.py` (b),
`d = 4..16`) and numerically (`formal_checks/check_T2B.py`, Lean-form). -/
theorem dz2B_closed (d : ℕ) (hd : 4 ≤ d) (τ : ℝ) (hτ : 0 < τ) :
    dz2B d τ = K2f d (τ / d) * Rate.sigmaCov d τ + E0f d (τ / d) + exp (-τ) * E1f d (τ / d) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 4 := ⟨d - 4, by omega⟩
  have hD0 : (0 : ℝ) < ((k + 4 : ℕ) : ℝ) := by positivity
  have hcov := Rate.covB_closed (k + 4) (by omega) τ hτ
  have hcov' : Rate.covB (k + 4) τ = (Rate.Kcov (k + 4) τ * Rate.sigmaCov (k + 4) τ
      + Rate.E0cov (k + 4) τ + exp (-τ) * Rate.E1cov (k + 4) τ) / ((k + 4 : ℕ) : ℝ) ^ 2 := by
    rw [← hcov]; field_simp
  unfold dz2B T2B
  rw [hcov']
  simp only [Rate.Kcov, Rate.E0cov, Rate.E1cov, Rate.Jcov, K2f, EZ3f, VBf, E0f, E1f, N0, N1]
  set D : ℝ := ((k + 4 : ℕ) : ℝ) with hD
  have hDk : D = (k : ℝ) + 4 := by rw [hD]; push_cast; ring
  set x := τ / D with hx
  have hx0 : 0 < x := div_pos hτ hD0
  have hτx : τ = x * D := by rw [hx]; field_simp
  set a := exp x with ha
  set b := exp (x / D) with hb
  set R := exp (-τ) with hR
  set r := exp (-τ / D) with hr
  have hra : r = a⁻¹ := by rw [hr, ha, ← exp_neg, hx, neg_div]
  have ha0 : 0 < a := exp_pos _
  have hb0 : 0 < b := exp_pos _
  have ha1 : 1 < a := one_lt_exp_iff.mpr hx0
  have har : r * a = 1 := by rw [hra]; field_simp
  have hrR : r ^ (k + 4) = R := by
    rw [hr, hR, ← exp_nat_mul]; congr 1; rw [← hD]; field_simp
  have hr3 : r ^ (k + 3) = R * a := by
    rw [← hrR, show r ^ (k + 4) = r ^ (k + 3) * r from pow_succ r (k + 3), mul_assoc, har, mul_one]
  have hr2 : r ^ (k + 2) = R * a ^ 2 := by
    rw [sq, ← mul_assoc, ← hr3, show r ^ (k + 3) = r ^ (k + 2) * r from pow_succ r (k + 2),
      mul_assoc, har, mul_one]
  have hr5 : r ^ (k + 4 + 1) = R * r := by rw [pow_succ, hrR]
  -- the exponentials
  have e3 : exp (τ * Lam3 D) = a ^ 3 / b ^ 3 := by
    rw [ha, hb, ← exp_nat_mul, ← exp_nat_mul, ← exp_sub]; congr 1; unfold Lam3; rw [hτx]
    push_cast; field_simp
  have e21 : exp (τ * Lam21 D) = 1 / b ^ 3 := by
    rw [hb, one_div, ← exp_nat_mul, ← exp_neg]; congr 1; unfold Lam21; rw [hτx]
    push_cast; field_simp
  have eE : exp (τ * LamE D) = 1 / (a * b ^ 3) := by
    rw [ha, hb, one_div, ← exp_nat_mul, ← exp_add, ← exp_neg]; congr 1; unfold LamE; rw [hτx]
    push_cast; field_simp
  have e111 : exp (τ * Lam111 D) = 1 / (a ^ 3 * b ^ 3) := by
    rw [ha, hb, one_div, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_neg]; congr 1
    unfold Lam111; rw [hτx]; push_cast; field_simp
  have f3 : exp (3 * x * (D - 1) / D) = a ^ 3 / b ^ 3 := by
    rw [ha, hb, ← exp_nat_mul, ← exp_nat_mul, ← exp_sub]; congr 1; push_cast; field_simp
  have f21 : exp (-(3 * x / D)) = 1 / b ^ 3 := by
    rw [hb, one_div, ← exp_nat_mul, ← exp_neg]; congr 1; push_cast; field_simp
  have f111 : exp (-(3 * x * (D + 1) / D)) = 1 / (a ^ 3 * b ^ 3) := by
    rw [ha, hb, one_div, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_neg]; congr 1
    push_cast; field_simp
  have f1 : exp (x * (D - 1) / D) = a / b := by
    rw [ha, hb, ← exp_sub]; congr 1; field_simp
  have f1' : exp (-(x * (D + 1) / D)) = 1 / (a * b) := by
    rw [ha, hb, one_div, ← exp_add, ← exp_neg]; congr 1; field_simp
  have hΘ2 : Theta2B (k + 4) τ = a / b ^ 3 := by
    unfold Theta2B; rw [← hD, ha, hb, ← exp_nat_mul, ← exp_sub]; congr 1; rw [hτx]
    push_cast; field_simp
  have hΘ11 : Theta11B (k + 4) τ = 1 / (a * b ^ 3) := by
    unfold Theta11B; rw [← hD, ha, hb, one_div, ← exp_nat_mul, ← exp_add, ← exp_neg]; congr 1
    rw [hτx]; push_cast; field_simp
  have hz : ∀ m : ℕ, 1 ≤ m → Rate.zB (k + 4) τ m = r ^ (m - 1) := fun m hm => by
    unfold Rate.zB; rw [← hD, hr, ← exp_nat_mul]; congr 1
    push_cast [Nat.cast_sub hm]; ring
  rw [e3, e21, eE, e111, f3, f21, f111, f1, f1']
  -- the bulk sums
  set SA := ∑ m ∈ Icc 3 (k + 4), r ^ (m - 1) / ((m : ℝ) + 1) with hSA
  set SB := ∑ m ∈ Icc 3 (k + 4), r ^ (m - 1) / ((m : ℝ) - 2) with hSB
  set SC := ∑ m ∈ Icc 3 (k + 4), r ^ (m - 1) with hSC
  set SA' := ∑ m ∈ Icc 4 (k + 4), r ^ (m - 1) / (m : ℝ) with hSA'
  set SB' := ∑ m ∈ Icc 4 (k + 4), r ^ (m - 1) / ((m : ℝ) - 3) with hSB'
  set SC' := ∑ m ∈ Icc 4 (k + 4), r ^ (m - 1) with hSC'
  have hsum2 : ∑ m ∈ Icc 3 (k + 4), w2 (k + 4) m * (Rate.zB (k + 4) τ m * Theta2B (k + 4) τ)
      = -nW2 D * (1 / 3) * ((D + 2) * SA + 2 * (D - 1) * SB - 3 * SC) * (a / b ^ 3) := by
    rw [hSA, hSB, hSC]
    simp only [mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro m hm
    have hm3 : 3 ≤ m := (mem_Icc.mp hm).1
    rw [hz m (by omega), hΘ2]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2 : (m : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
      linarith
    unfold w2
    rw [← hD]
    field_simp
    ring
  have hsum11 : ∑ m ∈ Icc 4 (k + 4), w11 (k + 4) m * (Rate.zB (k + 4) τ m * Theta11B (k + 4) τ)
      = -nW11 D * (1 / 3) * (2 * (D + 1) * SA' + (D - 2) * SB' - 3 * SC') * (1 / (a * b ^ 3)) := by
    rw [hSA', hSB', hSC']
    simp only [mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro m hm
    have hm4 : 4 ≤ m := (mem_Icc.mp hm).1
    rw [hz m (by omega), hΘ11]
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hm3 : (m : ℝ) - 3 ≠ 0 := by
      have : (4 : ℝ) ≤ m := by exact_mod_cast hm4
      linarith
    unfold w11
    rw [← hD]
    field_simp
    ring
  rw [hsum2, hsum11]
  -- the values of the six sums (`S(a, m₀)`, `G(m₀)`)
  have hr1 : r ≠ 1 := by rw [hra]; intro h; rw [inv_eq_one] at h; linarith
  have hr1' : (1 : ℝ) - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
  have hΦ3 : Rqc.EulerMaclaurin.Φ r (k + 3) = Rqc.EulerMaclaurin.Φ r (k + 4) - R / D := by
    rw [b2_Φ_down r (k + 3), show k + 3 + 1 = k + 4 from rfl, hrR, hD]; push_cast; ring
  have hΦ2 : Rqc.EulerMaclaurin.Φ r (k + 2) = Rqc.EulerMaclaurin.Φ r (k + 4) - R / D - R * a / (D - 1) := by
    rw [b2_Φ_down r (k + 2), show k + 2 + 1 = k + 3 from rfl, hΦ3, hr3, hD]; push_cast; ring
  have hΦ1 : Rqc.EulerMaclaurin.Φ r (k + 1)
      = Rqc.EulerMaclaurin.Φ r (k + 4) - R / D - R * a / (D - 1) - R * a ^ 2 / (D - 2) := by
    rw [b2_Φ_down r (k + 1), show k + 1 + 1 = k + 2 from rfl, hΦ2, hr2, hD]; push_cast; ring
  have hSAv : SA = a ^ 2 * (Rqc.EulerMaclaurin.Φ r (k + 4) + R * r / (D + 1) - r - r ^ 2 / 2 - r ^ 3 / 3) := by
    have h := b2_sumA r (k + 2)
    rw [show k + 2 + 2 = k + 4 from rfl, show k + 2 + 3 = k + 4 + 1 from rfl, b2_Φ_succ r (k + 4),
      hr5, ← hSA, ← hD] at h
    rw [← h, ← mul_assoc, ← mul_pow, mul_comm a r, har, one_pow, one_mul]
  have hSBv : SB = r * (Rqc.EulerMaclaurin.Φ r (k + 4) - R / D - R * a / (D - 1)) := by
    have h := b2_sumB r (k + 2)
    rw [show k + 2 + 2 = k + 4 from rfl, ← hSB, hΦ2] at h
    exact h
  have hSCv : SC = (r ^ 2 - R) / (1 - r) := by
    have h := b2_geomA r (k + 2)
    rw [show k + 2 + 2 = k + 4 from rfl, ← hSC, hrR] at h
    rw [← h]; field_simp
  have hSA'v : SA' = a * (Rqc.EulerMaclaurin.Φ r (k + 4) - r - r ^ 2 / 2 - r ^ 3 / 3) := by
    have h := b2_sumA' r (k + 1)
    rw [show k + 1 + 3 = k + 4 from rfl, ← hSA'] at h
    rw [← h, ← mul_assoc, mul_comm a r, har, one_mul]
  have hSB'v : SB' = r ^ 2 * (Rqc.EulerMaclaurin.Φ r (k + 4) - R / D - R * a / (D - 1) - R * a ^ 2 / (D - 2)) := by
    have h := b2_sumB' r (k + 1)
    rw [show k + 1 + 3 = k + 4 from rfl, ← hSB', hΦ1] at h
    exact h
  have hSC'v : SC' = (r ^ 3 - R) / (1 - r) := by
    have h := b2_geomB r (k + 1)
    rw [show k + 1 + 3 = k + 4 from rfl, ← hSC', hrR] at h
    rw [← h]; field_simp
  -- harmonic numbers
  have hH2 : Rqc.EulerMaclaurin.H (k + 4 + 2) = Rqc.EulerMaclaurin.H (k + 4) + 1 / (D + 1) + 1 / (D + 2) := by
    rw [show k + 4 + 2 = k + 4 + 1 + 1 from rfl, b2_H_succ, b2_H_succ, hD]; push_cast; ring
  have hH1 : Rqc.EulerMaclaurin.H (k + 4 + 1) = Rqc.EulerMaclaurin.H (k + 4) + 1 / (D + 1) := by
    rw [b2_H_succ, hD]
  have hH1m : Rqc.EulerMaclaurin.H (k + 4 - 1) = Rqc.EulerMaclaurin.H (k + 4) - 1 / D := by
    rw [show k + 4 - 1 = k + 3 by omega, show Rqc.EulerMaclaurin.H (k + 4) = Rqc.EulerMaclaurin.H (k + 3 + 1)
      from rfl, b2_H_succ (k + 3), hD]; push_cast; ring
  have hH2m : Rqc.EulerMaclaurin.H (k + 4 - 2) = Rqc.EulerMaclaurin.H (k + 4) - 1 / D - 1 / (D - 1) := by
    rw [show k + 4 - 2 = k + 2 by omega, show Rqc.EulerMaclaurin.H (k + 4) = Rqc.EulerMaclaurin.H (k + 2 + 1 + 1)
      from rfl, b2_H_succ (k + 2 + 1), b2_H_succ (k + 2), hD]; push_cast; ring
  -- EDEM (as in `Rate.covB_closed`)
  have hΓ : Rqc.EulerMaclaurin.Γ r (k + 4 - 1) = (r - R) / (1 - r) := by
    have h1 := Rqc.EulerMaclaurin.Γ_add_one r (k + 4 - 1)
    rw [show k + 4 - 1 + 1 = k + 4 by omega, geom_sum_eq hr1, hrR] at h1
    have : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
    field_simp
    field_simp at h1
    linarith
  have hED : EulerMaclaurin.EDEM τ (k + 4) = Rqc.EulerMaclaurin.H (k + 4) - 1 + τ * (D - 1) / (2 * D ^ 2)
      - (1 / D) * (D * (Rqc.EulerMaclaurin.Φ r (k + 4) - R / D) - Rqc.EulerMaclaurin.Γ r (k + 4 - 1)) := by
    have hexp : ∀ j : ℕ, exp (-τ * j / D) = r ^ j := fun j => by
      rw [hr, ← exp_nat_mul]; congr 1; ring
    unfold EulerMaclaurin.EDEM
    rw [sum_congr rfl (fun j _ => by rw [hexp j]), Rqc.EulerMaclaurin.sum_weights,
      Rqc.EulerMaclaurin.Φ_pred _ _ (by omega), hrR]
  have hΦ : Rqc.EulerMaclaurin.Φ r (k + 4) = Rqc.EulerMaclaurin.H (k + 4) + Rate.sigmaCov (k + 4) τ :=
    Rqc.EulerMaclaurin.Φ_eq τ (k + 4) (by omega)
  rw [hSAv, hSBv, hSCv, hSA'v, hSB'v, hSC'v, hH2, hH1, hH1m, hH2m, hED, hΓ, hΦ, hra]
  generalize Rqc.EulerMaclaurin.H (k + 4) = h
  generalize Rate.sigmaCov (k + 4) τ = s
  clear_value SA SB SC SA' SB' SC' r R a b x D
  subst hτx
  have hDk' : (4 : ℝ) ≤ D := by rw [hDk]; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
  have hD1 : D - 1 ≠ 0 := by linarith
  have hD2 : D - 2 ≠ 0 := by linarith
  have hD1' : D + 1 ≠ 0 := by linarith
  have hD2' : D + 2 ≠ 0 := by linarith
  have ha1' : a - 1 ≠ 0 := by linarith
  have ha2 : 1 - a⁻¹ ≠ 0 := by
    rw [sub_ne_zero]; intro h; rw [eq_comm, inv_eq_one] at h; linarith
  simp only [nW2, nW11, nW3, nW21, nW111, ellA, ellB, ellC, ellD]
  field_simp
  ring


end Rate2
