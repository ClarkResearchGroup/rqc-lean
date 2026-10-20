import ExactEntropy.Rate.ExactCov
import RqcLean.Analysis.EulerMaclaurin

/-!
# Rate note §4: the Brownian covariance — closed form (`prop:covBclosed`) and `σ` bound

With `x = τ/d`, `a = eˣ`, `A₁ = a − 1`, `b = e^{x/d}`, `β = b − 1`, `J = dβ/(bA₁)` and
`σ = (1/d) Σ_{i=1}^d g_τ(i/d)`, `g_τ(u) = (e^{−τu} − 1)/u` (`Rqc.EulerMaclaurin.g`):

* `covB_closed`: `d² Cov_B = K σ + E₀ + e^{−τ} E₁` (`τ > 0`, `d ≥ 2`; deviation: the note has no
  explicit `τ > 0`, but `J` divides by `A₁ = e^{τ/d} − 1`);
* `abs_sigmaCov_le` (`d ≥ 16`, `0 < τ ≤ d/8`): `|σ| ≤ 1.134 + log(1+τ)`, used by `Rate2.BrownExp`.

Proofs.
* `covB_closed`: partial fractions `j(d−j)/((j−1)(j+1)) = ½[(d+1)/(j+1) + (d−1)/(j−1) − 2]` split the
  `m ≥ 3` sum into three sums (`covB_sumA/B/C`, by induction), expressed through `Φ_d`, `Γ_{d−1}`;
  `EDEM` is reduced as in `EulerMaclaurin.EDEM_exact`; then `Φ_d = H_d + σ` (`Rqc.EulerMaclaurin.Φ_eq`),
  `r = a⁻¹`, `r^d = e^{−τ}`, `e^α = a/b`, `e^{−α′} = a⁻¹/b`, `θ_B = b⁻¹`, and `field_simp; ring`
  (the identity holds with `a, b, x, d, e^{−τ}, H_d, σ` independent; cf. `checks/covB_reduce.py`).
* `abs_sigmaCov_le`: `σ = −Σᵢ tᵢ`, `0 ≤ tᵢ ≤ min(τ/d, 1/i)`; for `τ > 1` split at `k = ⌊d/τ⌋₊ ≥ 8`,
  `Σ_{i>k} 1/i ≤ log(d/k)` (`covB_harm_tail`) and `d/k ≤ (9/8)τ` (the note has `8/7`).
-/

open Real Finset

noncomputable section

namespace Rate

/-- `σ = (1/d) Σ_{i=1}^d g_τ(i/d)` -/
def sigmaCov (d : ℕ) (τ : ℝ) : ℝ := (1 / (d : ℝ)) * ∑ i ∈ Icc 1 d, Rqc.EulerMaclaurin.g τ (i / d)

/-- `J = dβ/(bA₁)` -/
def Jcov (d : ℕ) (τ : ℝ) : ℝ :=
  let x := τ / d; let a := exp x; let b := exp (x / d)
  (d : ℝ) * (b - 1) / (b * (a - 1))

/-- `K = (d/(2ab)) [−dA₁² + 2daβ − A₁(a+1)]` -/
def Kcov (d : ℕ) (τ : ℝ) : ℝ :=
  let D : ℝ := d; let x := τ / D; let a := exp x; let b := exp (x / D)
  D / (2 * a * b) * (-D * (a - 1) ^ 2 + 2 * D * a * (b - 1) - (a - 1) * (a + 1))

/-- `E₀ = (1/(4ab)){d²A₁(x(3a+1) − 3A₁) − 2d²xaβ + 4d²aβ + 2dx(A₁ + aβ) − dA₁² − 3xA₁(a+1) + 2} − J` -/
def E0cov (d : ℕ) (τ : ℝ) : ℝ :=
  let D : ℝ := d; let x := τ / D; let a := exp x; let b := exp (x / D)
  let A1 := a - 1; let β := b - 1
  (D ^ 2 * A1 * (x * (3 * a + 1) - 3 * A1) - 2 * D ^ 2 * x * a * β + 4 * D ^ 2 * a * β
      + 2 * D * x * (A1 + a * β) - D * A1 ^ 2 - 3 * x * A1 * (a + 1) + 2) / (4 * a * b)
    - Jcov d τ

/-- `E₁ = −dA₁/(2ab) + J − 1/(2ab)` -/
def E1cov (d : ℕ) (τ : ℝ) : ℝ :=
  let D : ℝ := d; let x := τ / D; let a := exp x; let b := exp (x / D)
  Jcov d τ - D * (a - 1) / (2 * a * b) - 1 / (2 * a * b)

private lemma covB_sumA (r : ℝ) (k : ℕ) :
    r * ∑ m ∈ Icc 3 (k + 2), r ^ (m - 1) / (m : ℝ) = Rqc.EulerMaclaurin.Φ r (k + 2) - r - r ^ 2 / 2 := by
  induction k with
  | zero => simp [Rqc.EulerMaclaurin.Φ, Finset.sum_Icc_succ_top]
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, sum_Icc_succ_top (by omega), mul_add, ih]
    unfold Rqc.EulerMaclaurin.Φ
    rw [sum_Icc_succ_top (show 1 ≤ n + 2 + 1 by omega)]
    rw [show n + 2 + 1 - 1 = n + 2 by omega, pow_succ]
    ring

private lemma covB_sumB (r : ℝ) (k : ℕ) :
    ∑ m ∈ Icc 3 (k + 2), r ^ (m - 1) / ((m : ℝ) - 2) = r * Rqc.EulerMaclaurin.Φ r k := by
  induction k with
  | zero => simp [Rqc.EulerMaclaurin.Φ]
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, sum_Icc_succ_top (by omega), ih]
    unfold Rqc.EulerMaclaurin.Φ
    rw [sum_Icc_succ_top (show 1 ≤ n + 1 by omega)]
    rw [show n + 2 + 1 - 1 = n + 1 + 1 by omega, pow_succ]
    push_cast
    ring

private lemma covB_sumC (r : ℝ) (k : ℕ) :
    ∑ m ∈ Icc 3 (k + 2), r ^ (m - 1) = Rqc.EulerMaclaurin.Γ r (k + 1) - r := by
  induction k with
  | zero => simp [Rqc.EulerMaclaurin.Γ]
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, sum_Icc_succ_top (by omega), ih]
    unfold Rqc.EulerMaclaurin.Γ
    rw [sum_Icc_succ_top (show 1 ≤ n + 1 + 1 by omega)]
    rw [show n + 2 + 1 - 1 = n + 1 + 1 by omega]
    ring


/-- **Proposition covBclosed**: `d² Cov_B = K σ + E₀ + e^{−τ} E₁` -/
theorem covB_closed (d : ℕ) (hd : 2 ≤ d) (τ : ℝ) (hτ : 0 < τ) :
    (d : ℝ) ^ 2 * covB d τ = Kcov d τ * sigmaCov d τ + E0cov d τ + exp (-τ) * E1cov d τ := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  simp only [covB, Kcov, E0cov, E1cov, Jcov]
  have hD0 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  set D : ℝ := ((k + 2 : ℕ) : ℝ) with hD
  have hDk : D = (k : ℝ) + 2 := by rw [hD]; push_cast; ring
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
  have ha1 : 1 < a := by rw [ha]; exact one_lt_exp_iff.mpr hx0 |>.trans_le' le_rfl
  have hrR : r ^ (k + 2) = R := by
    rw [hr, hR, ← exp_nat_mul]; congr 1; rw [← hD]; field_simp
  -- the exponentials of covB
  have hα : exp (τ * (D - 1) / D ^ 2) = a / b := by
    rw [ha, hb, ← exp_sub]; congr 1; rw [hx]; field_simp
  have hα' : exp (-(τ * (D + 1) / D ^ 2)) = a⁻¹ / b := by
    rw [ha, hb, ← exp_neg, ← exp_sub]; congr 1; rw [hx]; field_simp; ring
  have hθ : exp (-τ / D ^ 2) = b⁻¹ := by
    rw [hb, ← exp_neg]; congr 1; rw [hx]; field_simp
  -- the sum over m ≥ 3
  set SA := ∑ m ∈ Icc 3 (k + 2), r ^ (m - 1) / (m : ℝ) with hSA
  set SB := ∑ m ∈ Icc 3 (k + 2), r ^ (m - 1) / ((m : ℝ) - 2) with hSB
  set SC := ∑ m ∈ Icc 3 (k + 2), r ^ (m - 1) with hSC
  have hsum : ∑ m ∈ Icc 3 (k + 2), w1 (k + 2) m * exp (-τ * ((m : ℝ) - 1) / D) * b⁻¹
      = (-(D / 2) * b⁻¹ * (D + 1)) * SA + (-(D / 2) * b⁻¹ * (D - 1)) * SB + (D * b⁻¹) * SC := by
    rw [hSA, hSB, hSC, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro m hm
    have hm3 : 3 ≤ m := (mem_Icc.mp hm).1
    have hexp : exp (-τ * ((m : ℝ) - 1) / D) = r ^ (m - 1) := by
      rw [hr, ← exp_nat_mul]; congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring
    rw [hexp]
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hm2 : (m : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
      linarith
    unfold w1
    rw [← hD]
    field_simp
    ring
  rw [hα, hα', hθ, hsum]
  -- the three sums
  have hr0 : r ≠ 0 := by rw [hra]; positivity
  have hSAv : SA = a * (Rqc.EulerMaclaurin.Φ r (k + 2) - r - r ^ 2 / 2) := by
    have h := covB_sumA r k
    rw [← hSA] at h
    have har : a * r = 1 := by rw [hra]; field_simp
    rw [← h, ← mul_assoc, har, one_mul]
  have hΦk : Rqc.EulerMaclaurin.Φ r k
      = Rqc.EulerMaclaurin.Φ r (k + 2) - r ^ (k + 1) / (D - 1) - r ^ (k + 2) / D := by
    unfold Rqc.EulerMaclaurin.Φ
    rw [sum_Icc_succ_top (by omega : 1 ≤ k + 2), sum_Icc_succ_top (by omega : 1 ≤ k + 1), hDk]
    push_cast; ring
  have hSBv : SB = r * Rqc.EulerMaclaurin.Φ r k := covB_sumB r k
  have hr1 : r ≠ 1 := by
    rw [hra]; intro h; rw [inv_eq_one] at h; linarith
  have hΓ : Rqc.EulerMaclaurin.Γ r (k + 1) = (r - R) / (1 - r) := by
    have h1 := Rqc.EulerMaclaurin.Γ_add_one r (k + 1)
    rw [geom_sum_eq hr1, hrR] at h1
    have : (1 : ℝ) - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
    have : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
    field_simp
    field_simp at h1
    linarith
  have hSCv : SC = Rqc.EulerMaclaurin.Γ r (k + 1) - r := covB_sumC r k
  -- EDEM
  have hED : EulerMaclaurin.EDEM τ (k + 2) = Rqc.EulerMaclaurin.H (k + 2) - 1 + τ * (D - 1) / (2 * D ^ 2)
      - (1 / D) * (D * (Rqc.EulerMaclaurin.Φ r (k + 2) - R / D) - Rqc.EulerMaclaurin.Γ r (k + 1)) := by
    have hexp : ∀ j : ℕ, exp (-τ * j / D) = r ^ j := fun j => by
      rw [hr, ← exp_nat_mul]; congr 1; ring
    unfold EulerMaclaurin.EDEM
    rw [sum_congr rfl (fun j _ => by rw [hexp j]), Rqc.EulerMaclaurin.sum_weights,
      Rqc.EulerMaclaurin.Φ_pred _ _ (by omega), hrR]
    rfl
  have hΦ : Rqc.EulerMaclaurin.Φ r (k + 2) = Rqc.EulerMaclaurin.H (k + 2) + sigmaCov (k + 2) τ :=
    Rqc.EulerMaclaurin.Φ_eq τ (k + 2) (by omega)
  have hH1 : Rqc.EulerMaclaurin.H (k + 2 + 1) = Rqc.EulerMaclaurin.H (k + 2) + 1 / (D + 1) := by
    unfold Rqc.EulerMaclaurin.H; rw [sum_Icc_succ_top (by omega)]; push_cast; rw [hD]; push_cast; ring
  have hH2 : Rqc.EulerMaclaurin.H (k + 2 - 1) = Rqc.EulerMaclaurin.H (k + 2) - 1 / D := by
    unfold Rqc.EulerMaclaurin.H; rw [show k + 2 - 1 = k + 1 by omega, sum_Icc_succ_top (by omega : 1 ≤ k + 2)]
    rw [hD]; push_cast; ring
  have hrk1 : r ^ (k + 1) = R * a := by
    rw [← hrR, pow_succ r (k + 1), mul_assoc, hra, inv_mul_cancel₀ ha0.ne', mul_one]
  rw [hED, hH1, hH2, hSAv, hSBv, hSCv, hΦk, hΓ, hΦ, hrk1, hrR, hra]
  generalize Rqc.EulerMaclaurin.H (k + 2) = h
  generalize sigmaCov (k + 2) τ = s
  clear_value SA SB SC x a b R r D
  subst hτx
  have hD1 : D - 1 ≠ 0 := by rw [hDk]; intro h; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
  have hD1' : D + 1 ≠ 0 := by linarith
  have ha1' : a - 1 ≠ 0 := by linarith
  have ha2 : 1 - a⁻¹ ≠ 0 := by
    rw [sub_ne_zero]; intro h; rw [eq_comm, inv_eq_one] at h; linarith
  field_simp
  ring

/-- harmonic tail: `Σ_{i=k+1}^{k+n} 1/i ≤ log(k+n) − log k` -/
private lemma covB_harm_tail (k n : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ Ioc k (k + n), (1 : ℝ) / i ≤ log ((k + n : ℕ) : ℝ) - log k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, sum_Ioc_succ_top (by omega)]
    have hk0 : (0 : ℝ) < ((k + n : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      push_cast; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have hk1 : (0 : ℝ) < ((k + n + 1 : ℕ) : ℝ) := by push_cast at hk0 ⊢; linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk0 hk1)
    rw [Real.log_div hk0.ne' hk1.ne'] at hlog
    have : ((k + n : ℕ) : ℝ) / ((k + n + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + n + 1 : ℕ) : ℝ)) := by
      field_simp; push_cast; ring
    linarith

/-- **Proposition covBbound**, `σ`: `|σ| ≤ 1.134 + log(1+τ)` (`|g_τ(u)| ≤ min(τ, 1/u)`, split at
`k = ⌊d/τ⌋ ≥ 8`) -/
theorem abs_sigmaCov_le (d : ℕ) (hd : 16 ≤ d) (τ : ℝ) (hτ : 0 < τ) (hτd : τ ≤ d / 8) :
    |sigmaCov d τ| ≤ 1.134 + log (1 + τ) := by
  have hD : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set D : ℝ := (d : ℝ) with hDdef
  have hD0 : 0 < D := by linarith
  -- `σ = −Σ tᵢ`, `tᵢ = (1 − e^{−τ i/d})/i ∈ [0, min(τ/d, 1/i)]`
  set t : ℕ → ℝ := fun i => (1 - exp (-(τ * i / D))) / i with ht
  have hσ : sigmaCov d τ = -∑ i ∈ Icc 1 d, t i := by
    unfold sigmaCov
    rw [← hDdef, mul_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have hi0 : (i : ℝ) ≠ 0 := by have := (mem_Icc.mp hi).1; positivity
    rw [Rqc.EulerMaclaurin.g_of_ne (div_ne_zero hi0 hD0.ne'), ht]
    field_simp
    ring_nf
  have ht0 : ∀ i, 0 ≤ t i := fun i => by
    rw [ht]; apply div_nonneg _ (Nat.cast_nonneg _)
    rw [sub_nonneg, exp_le_one_iff, neg_nonpos]; positivity
  have htτ : ∀ i ∈ Icc 1 d, t i ≤ τ / D := fun i hi => by
    have hi0 : (0 : ℝ) < i := by have := (mem_Icc.mp hi).1; positivity
    rw [ht, div_le_iff₀ hi0]
    have := add_one_le_exp (-(τ * i / D))
    have : τ / D * i = τ * i / D := by ring
    linarith
  have htinv : ∀ i ∈ Icc 1 d, t i ≤ 1 / i := fun i hi => by
    have hi0 : (0 : ℝ) < i := by have := (mem_Icc.mp hi).1; positivity
    rw [ht]; apply div_le_div_of_nonneg_right _ hi0.le
    linarith [exp_pos (-(τ * i / D))]
  have hsum0 : 0 ≤ ∑ i ∈ Icc 1 d, t i := sum_nonneg (fun i _ => ht0 i)
  rw [hσ, abs_neg, abs_of_nonneg hsum0]
  have hlog0 : 0 ≤ log (1 + τ) := Real.log_nonneg (by linarith)
  rcases le_or_gt τ 1 with hτ1 | hτ1
  · -- `τ ≤ 1`: `Σ tᵢ ≤ d · τ/d = τ`
    calc ∑ i ∈ Icc 1 d, t i ≤ ∑ i ∈ Icc 1 d, τ / D := sum_le_sum htτ
      _ = τ := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp [D]; field_simp
      _ ≤ 1.134 + log (1 + τ) := by linarith
  · -- `τ > 1`: split at `k = ⌊d/τ⌋ ≥ 8`
    set k := ⌊D / τ⌋₊ with hk
    have hk8 : 8 ≤ k := by
      apply Nat.le_floor; rw [le_div_iff₀ hτ]; push_cast; linarith
    have hkD : (k : ℝ) ≤ D / τ := Nat.floor_le (by positivity)
    have hkD' : D / τ < k + 1 := Nat.lt_floor_add_one _
    have hDτ : D / τ ≤ D := div_le_self hD0.le hτ1.le
    have hkd' : (k : ℝ) ≤ (d : ℝ) := hkD.trans hDτ
    have hkd : k ≤ d := by exact_mod_cast hkd'
    have hk8r : (8 : ℝ) ≤ k := by exact_mod_cast hk8
    have hk0 : (0 : ℝ) < k := by linarith
    have hsplit : ∑ i ∈ Icc 1 d, t i = ∑ i ∈ Ioc 0 k, t i + ∑ i ∈ Ioc k d, t i := by
      rw [show Icc 1 d = Ioc 0 d from Finset.Icc_add_one_left_eq_Ioc 0 d,
        sum_Ioc_consecutive _ (Nat.zero_le k) hkd]
    rw [hsplit]
    have h1 : ∑ i ∈ Ioc 0 k, t i ≤ 1 := by
      calc ∑ i ∈ Ioc 0 k, t i ≤ ∑ i ∈ Ioc 0 k, τ / D := by
            apply sum_le_sum; intro i hi
            apply htτ; rw [mem_Icc]; rw [mem_Ioc] at hi; omega
        _ = k * (τ / D) := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]; simp
        _ ≤ 1 := by
            rw [le_div_iff₀ hτ] at hkD
            rw [mul_div_assoc', div_le_one hD0]; linarith
    have h2 : ∑ i ∈ Ioc k d, t i ≤ log D - log k := by
      calc ∑ i ∈ Ioc k d, t i ≤ ∑ i ∈ Ioc k d, (1 : ℝ) / i := by
            apply sum_le_sum; intro i hi
            apply htinv; rw [mem_Icc]; rw [mem_Ioc] at hi; omega
        _ ≤ log D - log k := by
            obtain ⟨n, hn⟩ : ∃ n, d = k + n := ⟨d - k, by omega⟩
            have := covB_harm_tail k n (by omega)
            rw [hDdef, hn]; exact this
    have h3 : log D - log k ≤ 1 / 8 + log (1 + τ) := by
      rw [← Real.log_div hD0.ne' hk0.ne']
      have hDk : D / k ≤ 9 / 8 * (1 + τ) := by
        rw [div_le_iff₀ hk0]
        rw [div_lt_iff₀ hτ] at hkD'
        nlinarith
      calc log (D / k) ≤ log (9 / 8 * (1 + τ)) := Real.log_le_log (by positivity) hDk
        _ = log (9 / 8) + log (1 + τ) := Real.log_mul (by norm_num) (by linarith)
        _ ≤ 1 / 8 + log (1 + τ) := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
            linarith
    linarith

end Rate
