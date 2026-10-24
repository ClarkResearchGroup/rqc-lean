import EntropyRates.FirstOrderTerm.Sums
import EntropyRates.FirstOrderTerm.Drift

/-!
# Rate note 3, Proposition 6.1: the generic bulk comparison (l. 250–294)

Abstract over a finite family `ι` of ratio lemmas (`ν ∈ {(2),(11),(1)}` in the application): values
`T_ν(m) = θ_ν^t = Θ_ν e^{ε_ν(m)}` with `|ε_ν(m)| ≤ x_mν_ν + (τ/d²)(A_ν q + B_ν)`, coefficients `c_ν(m)`, `c₀(m)`,
`B_m = Σ_ν c_ν(m)T_ν(m) + c₀(m)`, `B_m^B = Σ_ν c_ν(m)Θ_ν + c₀(m)`, `|B_m^B| ≤ b(m)`, and the drift hypotheses
(Lemma 3.1 for the numbers `ζt m = ζ_m^t`). Then
`Σ_{m=3}^d W_m|ζ_m^tB_m − z_mB_m^B| ≤ q(Q₁ + Q₂) + E₁ + E₂ + E₄` with the note's `Q₁, Q₂, E₁, E₂, E₄`.
The maxima `K_A, K_ν, K_B, K_Θ` over `m` are passed as upper bounds.

Proof (l. 283–293): `ζ^tB − zB^B = z(q_sxσ + δ)B^B + z(B − B^B) + (ζ^t − z)(B − B^B)`; `|B − B^B| ≤ Σ|c|Θ|ε|e^{|ε|}`;
`z_me^{|ε_ν|} ≤ 1.001e^{−x_m(1−ν_*)}`; then `Wm_facts`, `sig_bounds` (`σ_m ≤ 1.016(m−1)/d`), (S1), (S2),
`sum_Wm_le_log`. Hypotheses: `η̄ = q + c`, `ξ = τ/d ≤ 1/8`, `0 < 1 − η̄ − ν_*`, `e^{(τ/d²)(A_*q + B_*)} ≤ 1.001`,
and `[Nonempty ι]` (for empty `ι` the maxima `ν_*, A_*, B_*` are unconstrained and `E₄` can be negative, so the
statement would be false; the note's family is nonempty). Pointwise bound: `bulk_point` (pure real variables).
-/

open Real Finset

noncomputable section

namespace FirstOrderTerm

/-! ## Helpers -/

/-- reordering a sum along `m ↦ m − 1` (copy of the private `FirstOrderTerm.rate3_shift_sum` of `Sums.lean`) -/
private theorem bulk_shift_sum {p q b : ℕ} (hpq : p = q + 1) (hb : 1 ≤ b) (f : ℕ → ℝ) :
    ∑ m ∈ Icc p b, f (m - 1) = ∑ j ∈ Icc q (b - 1), f j := by
  subst hpq
  apply Finset.sum_bij' (fun m (_ : m ∈ Icc (q + 1) b) => m - 1)
    (fun j (_ : j ∈ Icc q (b - 1)) => j + 1)
  · intro m hm; simp only [mem_Icc] at hm ⊢; omega
  · intro j hj; simp only [mem_Icc] at hj ⊢; omega
  · intro m hm; simp only [mem_Icc] at hm; omega
  · intro j hj; simp only [mem_Icc] at hj; omega
  · intro m _; rfl

/-- `Σ_{m=3}^d F(m−1) ≤ Σ_{j=1}^{d−1} F(j)` for `F ≥ 0` on `ℕ` -/
private theorem bulk_shift_le {d : ℕ} (hd : 3 ≤ d) (F : ℝ → ℝ) (hF : ∀ j : ℕ, 0 ≤ F j) :
    ∑ m ∈ Icc 3 d, F ((m : ℝ) - 1) ≤ ∑ j ∈ Icc 1 (d - 1), F (j : ℝ) := by
  have h1 : ∑ m ∈ Icc 3 d, F ((m : ℝ) - 1) = ∑ j ∈ Icc 2 (d - 1), F (j : ℝ) := by
    rw [← bulk_shift_sum (p := 3) (q := 2) (f := fun j : ℕ => F (j : ℝ)) rfl (by omega)]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [mem_Icc] at hm
    show F ((m : ℝ) - 1) = F (((m - 1 : ℕ)) : ℝ)
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [h1]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj; simp only [mem_Icc] at hj ⊢; omega
  · intro j _ _; exact hF j

/-- (S1) over `m ∈ Icc 3 d` -/
private theorem bulk_S1 {d : ℕ} (hd : 3 ≤ d) {ξ l : ℝ} (hξ : 0 < ξ) (hl : 0 < l) :
    ξ * ∑ m ∈ Icc 3 d, exp (-(l * ξ * ((m : ℝ) - 1))) ≤ 1 / l := by
  have h := bulk_shift_le hd (fun y => exp (-(l * ξ * y))) (fun j => (exp_pos _).le)
  exact (mul_le_mul_of_nonneg_left h hξ.le).trans (sum_S1 hξ hl (d - 1))

/-- (S2) over `m ∈ Icc 3 d` -/
private theorem bulk_S2 {d : ℕ} (hd : 3 ≤ d) {ξ l : ℝ} (hξ : 0 < ξ) (hl : 0 < l) :
    ξ ^ 2 * ∑ m ∈ Icc 3 d, ((m : ℝ) - 1) * exp (-(l * ξ * ((m : ℝ) - 1))) ≤ 1 / l ^ 2 := by
  have h := bulk_shift_le hd (fun y => y * exp (-(l * ξ * y)))
    (fun j => mul_nonneg (Nat.cast_nonneg j) (exp_pos _).le)
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (sum_S2 hξ hl (d - 1))

/-- the pointwise bound of Prop. 6.1 (one `m`), in plain real variables:
`ξ = τ/d`, `t2 = τ/d²`, `j = m − 1`, `x = x_m = ξj`, `z = z_m = e^{−x}`. -/
private theorem bulk_point {ι : Type*} [Fintype ι]
    {W ξ t2 D j x z ζ B BB b qsv q σ cc ηb νs As Bs Kν KA KB KΘ : ℝ}
    (c Θ nu A Bc ε : ι → ℝ)
    (hD : 0 < D) (hξ0 : 0 < ξ) (ht2 : t2 = ξ / D) (hj0 : 0 ≤ j) (hx : x = ξ * j)
    (hz : z = exp (-x)) (hW0 : 0 ≤ W) (hWx : W * x ≤ ξ) (hWm : W * j ≤ 1)
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1.016 * j / D)
    (hdr1 : |ζ - z * (1 + qsv * x * σ)| ≤ z * (x * cc + x ^ 2 * ηb ^ 2 * exp (x * ηb) / 2))
    (hdr2 : |ζ - z| ≤ z * x * ηb * exp (x * ηb))
    (hbm : |BB| ≤ b) (hdiff : B - BB = ∑ i, c i * Θ i * (exp (ε i) - 1))
    (hΘ : ∀ i, 0 ≤ Θ i) (hεb : ∀ i, |ε i| ≤ x * nu i + t2 * (A i * q + Bc i))
    (hnu : ∀ i, 0 ≤ nu i ∧ nu i ≤ νs) (hA : ∀ i, 0 ≤ A i ∧ A i ≤ As)
    (hBc : ∀ i, 0 ≤ Bc i ∧ Bc i ≤ Bs)
    (hq0 : 0 ≤ q) (hqs : |qsv| ≤ q) (hc0 : 0 ≤ cc) (hη0 : 0 ≤ ηb) (hνs0 : 0 ≤ νs)
    (hl1 : 0 < 1 - νs) (hsmall : exp (t2 * (As * q + Bs)) ≤ 1.001)
    (hKν0 : 0 ≤ Kν) (hKΘ0 : 0 ≤ KΘ) (hr0 : 0 ≤ t2 * (As * q + Bs))
    (hsum_ν : ∑ i, |c i| * Θ i * nu i ≤ Kν) (hsum_A : ∑ i, |c i| * Θ i * A i ≤ KA)
    (hsum_B : ∑ i, |c i| * Θ i * Bc i ≤ KB) (hsum_Θ : ∑ i, |c i| * Θ i ≤ KΘ) :
    W * |ζ * B - z * BB|
      ≤ q * (1.016 * t2 * (j * z * b))
        + ξ * exp (-((1 - ηb) * x)) * (cc + x * ηb ^ 2 / 2) * b
        + 1.001 * Kν * (ξ * exp (-((1 - νs) * ξ * j)))
        + 1.001 * t2 * (q * KA + KB) * W
        + 1.001 * ηb * KΘ * (νs * (ξ ^ 2 * (j * exp (-((1 - ηb - νs) * ξ * j))))
            + t2 * (As * q + Bs) * (ξ * exp (-((1 - ηb - νs) * ξ * j)))) := by
  subst hz hx
  have ht20 : 0 ≤ t2 := by rw [ht2]; positivity
  obtain ⟨r, hr⟩ : ∃ r, r = t2 * (As * q + Bs) := ⟨_, rfl⟩
  rw [← hr] at hsmall hr0 ⊢
  have hsnn : ∀ i, 0 ≤ |c i| * Θ i := fun i => mul_nonneg (abs_nonneg _) (hΘ i)
  have hx0 : 0 ≤ ξ * j := mul_nonneg hξ0.le hj0
  obtain ⟨E, hE⟩ : ∃ E, E = exp (-((1 - νs) * ξ * j)) := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E2, E2 = exp (-((1 - ηb - νs) * ξ * j)) := ⟨_, rfl⟩
  rw [← hE, ← hE2]
  have hE0 : 0 < E := by rw [hE]; exact exp_pos _
  have hE20 : 0 < E2 := by rw [hE2]; exact exp_pos _
  have hE1 : E ≤ 1 := by
    rw [hE, exp_le_one_iff]
    have : 0 ≤ (1 - νs) * ξ * j := mul_nonneg (mul_nonneg hl1.le hξ0.le) hj0
    linarith only [this]
  have hz0 : 0 < exp (-(ξ * j)) := exp_pos _
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) hbm
  have hWxσ : W * (ξ * j) * σ ≤ 1.016 * t2 * j := by
    have h1 : W * (ξ * j) * σ ≤ W * (ξ * j) * (1.016 * j / D) :=
      mul_le_mul_of_nonneg_left hσ (mul_nonneg hW0 hx0)
    have h2 : W * (ξ * j) * (1.016 * j / D) = 1.016 * t2 * j * (W * j) := by
      rw [ht2]; field_simp
    have h3 : 1.016 * t2 * j * (W * j) ≤ 1.016 * t2 * j * 1 :=
      mul_le_mul_of_nonneg_left hWm (by positivity)
    linarith only [h1, h2, h3]
  have hρ : ∀ i, t2 * (A i * q + Bc i) ≤ r := fun i => hr ▸
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (hA i).2 hq0) (hBc i).2) ht20
  have hρ0 : ∀ i, 0 ≤ t2 * (A i * q + Bc i) := fun i =>
    mul_nonneg ht20 (add_nonneg (mul_nonneg (hA i).1 hq0) (hBc i).1)
  have hν : ∀ i, ξ * j * nu i ≤ ξ * j * νs := fun i => mul_le_mul_of_nonneg_left (hnu i).2 hx0
  -- `z e^{|ε|} ≤ 1.001 E`
  have hzε : ∀ i, exp (-(ξ * j)) * (|ε i| * exp |ε i|)
      ≤ 1.001 * E * (ξ * j * nu i + t2 * (A i * q + Bc i)) := by
    intro i
    have he := hεb i
    have hexp : exp (-(ξ * j)) * exp |ε i| ≤ 1.001 * E := by
      have hle : |ε i| ≤ ξ * j * νs + r := by linarith only [he, hν i, hρ i]
      calc exp (-(ξ * j)) * exp |ε i| ≤ exp (-(ξ * j)) * exp (ξ * j * νs + r) := by
            gcongr
        _ = E * exp r := by rw [hE, ← exp_add, ← exp_add]; congr 1; ring
        _ ≤ E * 1.001 := by gcongr
        _ = 1.001 * E := by ring
    calc exp (-(ξ * j)) * (|ε i| * exp |ε i|)
        = |ε i| * (exp (-(ξ * j)) * exp |ε i|) := by ring
      _ ≤ (ξ * j * nu i + t2 * (A i * q + Bc i)) * (1.001 * E) :=
          mul_le_mul he hexp (by positivity)
            (add_nonneg (mul_nonneg hx0 (hnu i).1) (hρ0 i))
      _ = _ := by ring
  have hD : |B - BB| ≤ ∑ i, |c i| * Θ i * (|ε i| * exp |ε i|) := by
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (hΘ i)]
    exact mul_le_mul_of_nonneg_left (Covariance.cc_exp_sub_one _) (hsnn i)
  have hzD0 : exp (-(ξ * j)) * |B - BB|
      ≤ ∑ i, |c i| * Θ i * (1.001 * E * (ξ * j * nu i + t2 * (A i * q + Bc i))) := by
    calc exp (-(ξ * j)) * |B - BB|
        ≤ exp (-(ξ * j)) * ∑ i, |c i| * Θ i * (|ε i| * exp |ε i|) :=
          mul_le_mul_of_nonneg_left hD hz0.le
      _ = ∑ i, |c i| * Θ i * (exp (-(ξ * j)) * (|ε i| * exp |ε i|)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hzε i) (hsnn i)
  have hzD1 : exp (-(ξ * j)) * |B - BB|
      ≤ 1.001 * E * (ξ * j) * Kν + 1.001 * t2 * (q * KA + KB) := by
    refine hzD0.trans ?_
    have step : ∀ i, |c i| * Θ i * (1.001 * E * (ξ * j * nu i + t2 * (A i * q + Bc i)))
        ≤ 1.001 * E * (ξ * j) * (|c i| * Θ i * nu i)
          + 1.001 * t2 * q * (|c i| * Θ i * A i)
          + 1.001 * t2 * (|c i| * Θ i * Bc i) := by
      intro i
      have h0 : 0 ≤ |c i| * Θ i * (t2 * (A i * q + Bc i)) := mul_nonneg (hsnn i) (hρ0 i)
      have h1 := mul_le_mul_of_nonneg_right hE1 h0
      have e1 : |c i| * Θ i * (1.001 * E * (ξ * j * nu i + t2 * (A i * q + Bc i)))
          = 1.001 * E * (ξ * j) * (|c i| * Θ i * nu i)
            + 1.001 * (E * (|c i| * Θ i * (t2 * (A i * q + Bc i)))) := by ring
      have e2 : 1.001 * t2 * q * (|c i| * Θ i * A i) + 1.001 * t2 * (|c i| * Θ i * Bc i)
          = 1.001 * (1 * (|c i| * Θ i * (t2 * (A i * q + Bc i)))) := by ring
      rw [e1, add_assoc, e2]
      linarith only [h1]
    refine (Finset.sum_le_sum fun i _ => step i).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hsum_ν (by positivity : (0 : ℝ) ≤ 1.001 * E * (ξ * j))
    have h2 := mul_le_mul_of_nonneg_left hsum_A (by positivity : (0 : ℝ) ≤ 1.001 * t2 * q)
    have h3 := mul_le_mul_of_nonneg_left hsum_B (by positivity : (0 : ℝ) ≤ 1.001 * t2)
    have e : 1.001 * t2 * (q * KA + KB) = 1.001 * t2 * q * KA + 1.001 * t2 * KB := by ring
    rw [e]; linarith only [h1, h2, h3]
  have hzD2 : exp (-(ξ * j)) * |B - BB| ≤ 1.001 * E * (ξ * j * νs + r) * KΘ := by
    refine hzD0.trans ?_
    have step : ∀ i, |c i| * Θ i * (1.001 * E * (ξ * j * nu i + t2 * (A i * q + Bc i)))
        ≤ 1.001 * E * (ξ * j * νs + r) * (|c i| * Θ i) := by
      intro i
      have h1 : ξ * j * nu i + t2 * (A i * q + Bc i) ≤ ξ * j * νs + r := by linarith only [hν i, hρ i]
      have := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (mul_nonneg (by norm_num) hE0.le) (hsnn i) : (0 : ℝ) ≤ 1.001 * E * (|c i| * Θ i))
      linarith only [this, show |c i| * Θ i * (1.001 * E * (ξ * j * nu i + t2 * (A i * q + Bc i)))
        = 1.001 * E * (|c i| * Θ i) * (ξ * j * nu i + t2 * (A i * q + Bc i)) by ring,
        show 1.001 * E * (ξ * j * νs + r) * (|c i| * Θ i)
        = 1.001 * E * (|c i| * Θ i) * (ξ * j * νs + r) by ring]
    refine (Finset.sum_le_sum fun i _ => step i).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum_Θ (by positivity)
  -- decomposition
  have hdec : |ζ * B - exp (-(ξ * j)) * BB|
      ≤ |ζ - exp (-(ξ * j)) * (1 + qsv * (ξ * j) * σ)| * |BB|
        + exp (-(ξ * j)) * |qsv| * (ξ * j) * σ * |BB|
        + exp (-(ξ * j)) * |B - BB| + |ζ - exp (-(ξ * j))| * |B - BB| := by
    have e : ζ * B - exp (-(ξ * j)) * BB
        = (ζ - exp (-(ξ * j)) * (1 + qsv * (ξ * j) * σ)) * BB
          + exp (-(ξ * j)) * qsv * (ξ * j) * σ * BB
          + exp (-(ξ * j)) * (B - BB) + (ζ - exp (-(ξ * j))) * (B - BB) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (le_of_eq (abs_mul _ _)) (le_of_eq ?_))) (le_of_eq ?_)))
      (le_of_eq (abs_mul _ _)))
    · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hz0, abs_of_nonneg hx0,
        abs_of_nonneg hσ0]
    · rw [abs_mul, abs_of_pos hz0]
  -- the four terms
  have hexpη : exp (-(ξ * j)) * exp (ξ * j * ηb) = exp (-((1 - ηb) * (ξ * j))) := by
    rw [← exp_add]; congr 1; ring
  have hzle : exp (-(ξ * j)) ≤ exp (-((1 - ηb) * (ξ * j))) := by
    apply exp_le_exp.mpr; linarith only [mul_nonneg hη0 hx0]
  have T1 : W * (|ζ - exp (-(ξ * j)) * (1 + qsv * (ξ * j) * σ)| * |BB|)
      ≤ ξ * exp (-((1 - ηb) * (ξ * j))) * (cc + ξ * j * ηb ^ 2 / 2) * b := by
    have h1 : |ζ - exp (-(ξ * j)) * (1 + qsv * (ξ * j) * σ)| * |BB|
        ≤ exp (-(ξ * j)) * (ξ * j * cc + (ξ * j) ^ 2 * ηb ^ 2 * exp (ξ * j * ηb) / 2) * b :=
      mul_le_mul hdr1 hbm (abs_nonneg _) (by positivity)
    have h2 : exp (-(ξ * j)) * (ξ * j * cc + (ξ * j) ^ 2 * ηb ^ 2 * exp (ξ * j * ηb) / 2)
        = (ξ * j) * (exp (-(ξ * j)) * cc
          + (exp (-(ξ * j)) * exp (ξ * j * ηb)) * (ξ * j * ηb ^ 2 / 2)) := by
      ring
    rw [h2, hexpη] at h1
    have h3 : exp (-(ξ * j)) * cc + exp (-((1 - ηb) * (ξ * j))) * (ξ * j * ηb ^ 2 / 2)
        ≤ exp (-((1 - ηb) * (ξ * j))) * (cc + ξ * j * ηb ^ 2 / 2) := by
      have := mul_le_mul_of_nonneg_right hzle hc0
      linarith only [this, show exp (-((1 - ηb) * (ξ * j))) * (cc + ξ * j * ηb ^ 2 / 2)
        = exp (-((1 - ηb) * (ξ * j))) * cc
          + exp (-((1 - ηb) * (ξ * j))) * (ξ * j * ηb ^ 2 / 2) by ring]
    have h4 : 0 ≤ exp (-(ξ * j)) * cc + exp (-((1 - ηb) * (ξ * j))) * (ξ * j * ηb ^ 2 / 2) := by
      positivity
    calc W * (|ζ - exp (-(ξ * j)) * (1 + qsv * (ξ * j) * σ)| * |BB|)
        ≤ W * ((ξ * j) * (exp (-(ξ * j)) * cc
            + exp (-((1 - ηb) * (ξ * j))) * (ξ * j * ηb ^ 2 / 2)) * b) :=
          mul_le_mul_of_nonneg_left h1 hW0
      _ = (W * (ξ * j)) * ((exp (-(ξ * j)) * cc
            + exp (-((1 - ηb) * (ξ * j))) * (ξ * j * ηb ^ 2 / 2)) * b) := by ring
      _ ≤ ξ * ((exp (-((1 - ηb) * (ξ * j))) * (cc + ξ * j * ηb ^ 2 / 2)) * b) := by
          apply mul_le_mul hWx _ (by positivity) hξ0.le
          exact mul_le_mul_of_nonneg_right h3 hb0
      _ = _ := by ring
  have T2 : W * (exp (-(ξ * j)) * |qsv| * (ξ * j) * σ * |BB|)
      ≤ q * (1.016 * t2 * (j * exp (-(ξ * j)) * b)) := by
    calc W * (exp (-(ξ * j)) * |qsv| * (ξ * j) * σ * |BB|)
        = (W * (ξ * j) * σ) * (exp (-(ξ * j)) * (|qsv| * |BB|)) := by ring
      _ ≤ (1.016 * t2 * j) * (exp (-(ξ * j)) * (q * b)) := by
          apply mul_le_mul hWxσ _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul hqs hbm (abs_nonneg _) hq0) hz0.le
      _ = _ := by ring
  have T3 : W * (exp (-(ξ * j)) * |B - BB|)
      ≤ 1.001 * Kν * (ξ * E) + 1.001 * t2 * (q * KA + KB) * W := by
    have h := mul_le_mul_of_nonneg_left hzD1 hW0
    have h2 := mul_le_mul_of_nonneg_right hWx (by positivity : (0 : ℝ) ≤ 1.001 * E * Kν)
    have e1 : W * (1.001 * E * (ξ * j) * Kν + 1.001 * t2 * (q * KA + KB))
        = W * (ξ * j) * (1.001 * E * Kν) + 1.001 * t2 * (q * KA + KB) * W := by ring
    have e2 : ξ * (1.001 * E * Kν) = 1.001 * Kν * (ξ * E) := by ring
    linarith only [h, h2, e1, e2]
  have T4 : W * (|ζ - exp (-(ξ * j))| * |B - BB|)
      ≤ 1.001 * ηb * KΘ * (νs * (ξ ^ 2 * (j * E2)) + r * (ξ * E2)) := by
    have hA1 : |ζ - exp (-(ξ * j))| * |B - BB|
        ≤ (ξ * j * ηb * exp (ξ * j * ηb)) * (exp (-(ξ * j)) * |B - BB|) := by
      have := mul_le_mul_of_nonneg_right hdr2 (abs_nonneg (B - BB))
      linarith only [this, show exp (-(ξ * j)) * (ξ * j) * ηb * exp (ξ * j * ηb) * |B - BB|
        = (ξ * j * ηb * exp (ξ * j * ηb)) * (exp (-(ξ * j)) * |B - BB|) by ring]
    have hA2 := mul_le_mul_of_nonneg_left hzD2
      (by positivity : (0 : ℝ) ≤ ξ * j * ηb * exp (ξ * j * ηb))
    have hEE : exp (ξ * j * ηb) * E = E2 := by rw [hE, hE2, ← exp_add]; congr 1; ring
    have e : ξ * j * ηb * exp (ξ * j * ηb) * (1.001 * E * (ξ * j * νs + r) * KΘ)
        = (ξ * j) * (1.001 * ηb * KΘ * E2 * (ξ * j * νs + r)) := by rw [← hEE]; ring
    rw [e] at hA2
    have hB : W * ((ξ * j) * (1.001 * ηb * KΘ * E2 * (ξ * j * νs + r)))
        ≤ ξ * (1.001 * ηb * KΘ * E2 * (ξ * j * νs + r)) := by
      have hX : 0 ≤ 1.001 * ηb * KΘ * E2 * (ξ * j * νs + r) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hη0) hKΘ0) hE20.le)
          (add_nonneg (mul_nonneg hx0 hνs0) hr0)
      have := mul_le_mul_of_nonneg_right hWx hX
      linarith only [this, show W * ((ξ * j) * (1.001 * ηb * KΘ * E2 * (ξ * j * νs + r)))
        = W * (ξ * j) * (1.001 * ηb * KΘ * E2 * (ξ * j * νs + r)) by ring]
    have h5 := mul_le_mul_of_nonneg_left (hA1.trans hA2) hW0
    have e2 : ξ * (1.001 * ηb * KΘ * E2 * (ξ * j * νs + r))
        = 1.001 * ηb * KΘ * (νs * (ξ ^ 2 * (j * E2)) + r * (ξ * E2)) := by ring
    linarith only [h5, hB, e2]
  have h := mul_le_mul_of_nonneg_left hdec hW0
  rw [mul_add, mul_add, mul_add] at h
  linarith only [h, T1, T2, T3, T4]

set_option linter.unusedVariables false in
/-- **Proposition 6.1** (bulk comparison) -/
theorem bulk_comparison {d : ℕ} (hd : 16 ≤ d) {τ q cc ηb qsv : ℝ} (hτ : 0 < τ)
    (hτd : τ ≤ d / 8) (hq0 : 0 ≤ q) (hqs : |qsv| ≤ q) (hc0 : 0 ≤ cc) (hηb : ηb = q + cc)
    (hηb1 : ηb ≤ 0.0323)
    (ζt : ℕ → ℝ)
    (hdrift : ∀ m ∈ Icc 3 d,
      |ζt m - Covariance.zB d τ m * (1 + qsv * xm d τ m * sig d m)|
          ≤ Covariance.zB d τ m * (xm d τ m * cc + xm d τ m ^ 2 * ηb ^ 2 * exp (xm d τ m * ηb) / 2)
        ∧ |ζt m - Covariance.zB d τ m| ≤ Covariance.zB d τ m * xm d τ m * ηb * exp (xm d τ m * ηb))
    {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → ℕ → ℝ) (c0 : ℕ → ℝ) (T : ι → ℕ → ℝ) (Θ nu A Bc : ι → ℝ)
    (εν : ι → ℕ → ℝ) (hΘ : ∀ i, 0 ≤ Θ i)
    (hT : ∀ i, ∀ m ∈ Icc 3 d, T i m = Θ i * exp (εν i m))
    (hεν : ∀ i, ∀ m ∈ Icc 3 d, |εν i m| ≤ xm d τ m * nu i + τ / (d : ℝ) ^ 2 * (A i * q + Bc i))
    {νs As Bs : ℝ} (hnu : ∀ i, 0 ≤ nu i ∧ nu i ≤ νs) (hA : ∀ i, 0 ≤ A i ∧ A i ≤ As)
    (hBc : ∀ i, 0 ≤ Bc i ∧ Bc i ≤ Bs) (hsmall : exp (τ / (d : ℝ) ^ 2 * (As * q + Bs)) ≤ 1.001)
    (hlam2 : 0 < 1 - ηb - νs)
    (b : ℕ → ℝ) (hb : ∀ m ∈ Icc 3 d, |∑ i, c i m * Θ i + c0 m| ≤ b m)
    {KA Kν KB KΘ : ℝ}
    (hKA : ∀ m ∈ Icc 3 d, ∑ i, |c i m| * Θ i * A i ≤ KA)
    (hKν : ∀ m ∈ Icc 3 d, ∑ i, |c i m| * Θ i * nu i ≤ Kν)
    (hKB : ∀ m ∈ Icc 3 d, ∑ i, |c i m| * Θ i * Bc i ≤ KB)
    (hKΘ : ∀ m ∈ Icc 3 d, ∑ i, |c i m| * Θ i ≤ KΘ) :
    ∑ m ∈ Icc 3 d, Covariance.Wm d m
        * |ζt m * (∑ i, c i m * T i m + c0 m) - Covariance.zB d τ m * (∑ i, c i m * Θ i + c0 m)|
      ≤ q * (1.016 * (τ / (d : ℝ) ^ 2) * ∑ m ∈ Icc 3 d, ((m : ℝ) - 1) * Covariance.zB d τ m * b m
          + 1.001 * KA * (τ / (d : ℝ) ^ 2) * Real.log d)
        + ∑ m ∈ Icc 3 d, τ / d * exp (-((1 - ηb) * xm d τ m)) * (cc + xm d τ m * ηb ^ 2 / 2) * b m
        + 1.001 * (Kν / (1 - νs) + τ / (d : ℝ) ^ 2 * Real.log d * KB)
        + 1.001 * ηb * KΘ * (νs / (1 - ηb - νs) ^ 2 + τ / (d : ℝ) ^ 2 * (As * q + Bs) / (1 - ηb - νs)) := by
  classical
  have hd3 : 3 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by linarith
  have hξ0 : 0 < τ / (d : ℝ) := div_pos hτ hd0
  have hξ8 : τ / (d : ℝ) ≤ 1 / 8 := by rw [div_le_iff₀ hd0]; linarith
  have hη0 : 0 ≤ ηb := by rw [hηb]; linarith
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hνs0 : 0 ≤ νs := le_trans (hnu i0).1 (hnu i0).2
  have hAs0 : 0 ≤ As := le_trans (hA i0).1 (hA i0).2
  have hBs0 : 0 ≤ Bs := le_trans (hBc i0).1 (hBc i0).2
  have hr0 : 0 ≤ τ / (d : ℝ) ^ 2 * (As * q + Bs) := by positivity
  have hl1 : 0 < 1 - νs := by linarith
  have hl2 : 0 < 1 - ηb - νs := hlam2
  have hm3 : 3 ∈ Icc 3 d := by simp only [mem_Icc]; omega
  have hsnn : ∀ i m, 0 ≤ |c i m| * Θ i := fun i m => mul_nonneg (abs_nonneg _) (hΘ i)
  have hKν0 : 0 ≤ Kν := le_trans (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hsnn i 3) (hnu i).1) (hKν 3 hm3)
  have hKA0 : 0 ≤ KA := le_trans (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hsnn i 3) (hA i).1) (hKA 3 hm3)
  have hKB0 : 0 ≤ KB := le_trans (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hsnn i 3) (hBc i).1) (hKB 3 hm3)
  have hKΘ0 : 0 ≤ KΘ := le_trans (Finset.sum_nonneg fun i _ => hsnn i 3) (hKΘ 3 hm3)
  -- the pointwise bound
  have key : ∀ m ∈ Icc 3 d, Covariance.Wm d m
        * |ζt m * (∑ i, c i m * T i m + c0 m) - Covariance.zB d τ m * (∑ i, c i m * Θ i + c0 m)|
      ≤ q * (1.016 * (τ / (d : ℝ) ^ 2) * (((m : ℝ) - 1) * Covariance.zB d τ m * b m))
        + τ / d * exp (-((1 - ηb) * xm d τ m)) * (cc + xm d τ m * ηb ^ 2 / 2) * b m
        + 1.001 * Kν * (τ / d * exp (-((1 - νs) * (τ / d) * ((m : ℝ) - 1))))
        + 1.001 * (τ / (d : ℝ) ^ 2) * (q * KA + KB) * Covariance.Wm d m
        + 1.001 * ηb * KΘ * (νs * ((τ / d) ^ 2 * (((m : ℝ) - 1)
              * exp (-((1 - ηb - νs) * (τ / d) * ((m : ℝ) - 1)))))
            + τ / (d : ℝ) ^ 2 * (As * q + Bs) * (τ / d * exp (-((1 - ηb - νs) * (τ / d) * ((m : ℝ) - 1))))) := by
    intro m hm
    have hm' := Finset.mem_Icc.mp hm
    have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm'.1
    obtain ⟨hW0, -, hWx, hWm⟩ := Wm_facts d m (by omega) hm'.2 τ hτ.le
    obtain ⟨hσ0, -, hσ⟩ := sig_bounds d m hd (by omega) hm'.2
    obtain ⟨hdr1, hdr2⟩ := hdrift m hm
    have hx : xm d τ m = τ / d * ((m : ℝ) - 1) := by unfold xm; ring
    have hz : Covariance.zB d τ m = exp (-xm d τ m) := by unfold Covariance.zB xm; congr 1; ring
    have hdiff : (∑ i, c i m * T i m + c0 m) - (∑ i, c i m * Θ i + c0 m)
        = ∑ i, c i m * Θ i * (exp (εν i m) - 1) := by
      rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; rw [hT i m hm]; ring
    have hWm' : Covariance.Wm d m * ((m : ℝ) - 1) ≤ 1 := hWm
    have hσ' : sig d m ≤ 1.016 * ((m : ℝ) - 1) / d := hσ
    exact bulk_point (fun i => c i m) Θ nu A Bc (fun i => εν i m) hd0 hξ0 (by field_simp)
      (by linarith) hx hz hW0 hWx hWm' hσ0 hσ' hdr1 hdr2 (hb m hm) hdiff hΘ
      (fun i => hεν i m hm) hnu hA hBc hq0 hqs hc0 hη0 hνs0 hl1 hsmall hKν0 hKΘ0 hr0
      (hKν m hm) (hKA m hm) (hKB m hm) (hKΘ m hm)
  -- summing
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib] at hsum
  have s1 : ∑ m ∈ Icc 3 d, q * (1.016 * (τ / (d : ℝ) ^ 2) * (((m : ℝ) - 1) * Covariance.zB d τ m * b m))
      = q * (1.016 * (τ / (d : ℝ) ^ 2) * ∑ m ∈ Icc 3 d, ((m : ℝ) - 1) * Covariance.zB d τ m * b m) := by
    simp only [Finset.mul_sum]
  have s3 : ∑ m ∈ Icc 3 d, 1.001 * Kν * (τ / d * exp (-((1 - νs) * (τ / d) * ((m : ℝ) - 1))))
      ≤ 1.001 * (Kν / (1 - νs)) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (bulk_S1 hd3 hξ0 hl1)
      (by positivity : (0 : ℝ) ≤ 1.001 * Kν)
    rw [div_eq_mul_one_div Kν]; linarith
  have s4 : ∑ m ∈ Icc 3 d, 1.001 * (τ / (d : ℝ) ^ 2) * (q * KA + KB) * Covariance.Wm d m
      ≤ 1.001 * (τ / (d : ℝ) ^ 2) * (q * KA + KB) * Real.log d := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_Wm_le_log d hd3) (by positivity)
  have s5 : ∑ m ∈ Icc 3 d, 1.001 * ηb * KΘ * (νs * ((τ / d) ^ 2 * (((m : ℝ) - 1)
              * exp (-((1 - ηb - νs) * (τ / d) * ((m : ℝ) - 1)))))
            + τ / (d : ℝ) ^ 2 * (As * q + Bs) * (τ / d * exp (-((1 - ηb - νs) * (τ / d) * ((m : ℝ) - 1)))))
      ≤ 1.001 * ηb * KΘ * (νs / (1 - ηb - νs) ^ 2
          + τ / (d : ℝ) ^ 2 * (As * q + Bs) / (1 - ηb - νs)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := bulk_S2 hd3 hξ0 hl2
    have h2 := bulk_S1 hd3 hξ0 hl2
    have h1' := mul_le_mul_of_nonneg_left h1 hνs0
    have h2' := mul_le_mul_of_nonneg_left h2 hr0
    rw [div_eq_mul_one_div νs, div_eq_mul_one_div (τ / (d : ℝ) ^ 2 * (As * q + Bs))]
    exact mul_le_mul_of_nonneg_left (add_le_add h1' h2') (by positivity)
  rw [s1] at hsum
  nlinarith [s3, s4, s5, hsum]

end FirstOrderTerm
