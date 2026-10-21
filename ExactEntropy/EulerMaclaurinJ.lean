import ExactEntropy.EulerMaclaurin
import RqcLean.Analysis.EulerMaclaurin

/-!
# The Euler–Maclaurin constant `K̃` (rate note 4, Lemma 4.1, l. 301–314)

`g⁗(u) = −∫₀^τ s⁴e^{−su} ds = −24 R(τu)/u⁵ ≤ 0` (`Rqc.EulerMaclaurin.g4`, `Rqc.EulerMaclaurin.R_nonneg`), so
`∫₀¹ |g⁗| = −(g‴(1) − g‴(0)) = J(τ)`; the three terms of the proof of `EulerMaclaurin.EDbound` then add up to
`K̃(τ)/d⁴`. New lemmas alongside `EulerMaclaurin.EDbound` / `Rate2.EDEM_bound` (which are unchanged).

* `Jt` (`J(τ) = ∫₀^τ s³(1 − e^{−s}) ds`, l. 89), `Ktilde` (`K̃`, l. 88);
* `Jt_nonneg`, `Jt_le`, `Ktilde_le`, `EDbound_tilde`.

The file imports nothing from the rate notes (it used to be `Rate4/EulerMaclaurinJ.lean`); the mean-value theorem
`Od.mean_all_tau` uses it.
-/

open Real

noncomputable section

namespace EulerMaclaurin

/-- `J(τ) = τ⁴/4 − 6 + e^{−τ}(6 + 6τ + 3τ² + τ³)` (`= ∫₀^τ s³(1 − e^{−s}) ds = ∫₀¹ |g⁗|`) -/
def Jt (τ : ℝ) : ℝ := τ ^ 4 / 4 - 6 + exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)

/-- `K̃(τ) = (2J(τ) + (4/3)(1 − e^{−τ})τ³)/720` -/
def Ktilde (τ : ℝ) : ℝ := (2 * Jt τ + 4 / 3 * (1 - exp (-τ)) * τ ^ 3) / 720

/-- `g⁗ ≤ 0` on `[0, ∞)` -/
theorem iteratedDeriv_four_g_nonpos (τ : ℝ) (hτ : 0 < τ) {u : ℝ} (hu : 0 ≤ u) :
    iteratedDeriv 4 (Rqc.EulerMaclaurin.g τ) u ≤ 0 := by
  rcases eq_or_lt_of_le hu with h0 | h0
  · rw [← h0, Rqc.EulerMaclaurin.iteratedDeriv_g_zero]
    have hτ5 : (0 : ℝ) ≤ τ ^ 5 := by positivity
    have heq : (-τ) ^ (4 + 1) = -(τ ^ 5) := by ring
    rw [heq]
    apply div_nonpos_iff.mpr
    right
    constructor
    · linarith
    · positivity
  · rw [Rqc.EulerMaclaurin.iteratedDeriv_four_g τ h0.ne']
    have hR : Rqc.EulerMaclaurin.g4 τ u = -24 * Rqc.EulerMaclaurin.R (τ * u) / u ^ 5 := by
      unfold Rqc.EulerMaclaurin.g4 Rqc.EulerMaclaurin.R; ring
    rw [hR]
    have hRnn : 0 ≤ Rqc.EulerMaclaurin.R (τ * u) := Rqc.EulerMaclaurin.R_nonneg (by positivity)
    apply div_nonpos_iff.mpr
    right
    constructor
    · nlinarith
    · positivity

/-- `∫₀¹ |g⁗| = J(τ)` -/
theorem integral_abs_g4_eq (τ : ℝ) (hτ : 0 < τ) :
    ∫ x in (0 : ℝ)..1, |iteratedDeriv 4 (Rqc.EulerMaclaurin.g τ) x| = Jt τ := by
  have hnp : Set.EqOn (fun x => |iteratedDeriv 4 (Rqc.EulerMaclaurin.g τ) x|)
      (fun x => -iteratedDeriv 4 (Rqc.EulerMaclaurin.g τ) x) (Set.uIcc (0 : ℝ) 1) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    exact abs_of_nonpos (iteratedDeriv_four_g_nonpos τ hτ hx.1)
  rw [intervalIntegral.integral_congr hnp, intervalIntegral.integral_neg]
  have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (iteratedDeriv 3 (Rqc.EulerMaclaurin.g τ))
      (iteratedDeriv 4 (Rqc.EulerMaclaurin.g τ) x) x :=
    fun x _ => Rqc.EulerMaclaurin.hasDerivAt_iteratedDeriv_g τ 3 x
  have hcont : IntervalIntegrable (iteratedDeriv 4 (Rqc.EulerMaclaurin.g τ)) MeasureTheory.volume 0 1 :=
    (Rqc.EulerMaclaurin.continuous_iteratedDeriv_g τ 4).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
  have v30 : iteratedDeriv 3 (Rqc.EulerMaclaurin.g τ) 0 = τ ^ 4 / 4 := by
    rw [Rqc.EulerMaclaurin.iteratedDeriv_g_zero]; push_cast; ring
  have v31 : iteratedDeriv 3 (Rqc.EulerMaclaurin.g τ) 1
      = -6 * (exp (-τ) * (1 + τ + τ ^ 2 / 2 + τ ^ 3 / 6) - 1) := by
    rw [Rqc.EulerMaclaurin.iteratedDeriv_three_g τ one_ne_zero, Rqc.EulerMaclaurin.g3]; simp
  rw [v30, v31]
  unfold Jt
  ring

/-- `J'(τ) = τ³(1 − e^{−τ})`, as a function of `τ` (all real `τ`, needed for `nonneg_of_deriv_nonneg`). -/
private lemma hasDerivAt_Jt (τ : ℝ) :
    HasDerivAt Jt (τ ^ 3 * (1 - exp (-τ))) τ := by
  unfold Jt
  have hP : HasDerivAt (fun x : ℝ => 6 + 6 * x + 3 * x ^ 2 + x ^ 3)
      (6 + 3 * (2 * τ) + 3 * τ ^ 2) τ := by
    have := ((((hasDerivAt_id τ).const_mul 6).const_add 6).add
      ((hasDerivAt_pow 2 τ).const_mul 3)).add (hasDerivAt_pow 3 τ)
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hE : HasDerivAt (fun x : ℝ => exp (-x) * (6 + 6 * x + 3 * x ^ 2 + x ^ 3))
      (-exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3) + exp (-τ) * (6 + 3 * (2 * τ) + 3 * τ ^ 2)) τ :=
    (Rqc.EulerMaclaurin.hasDerivAt_expneg τ).mul hP
  have hpow : HasDerivAt (fun x : ℝ => x ^ 4 / 4) (τ ^ 3) τ := by
    have := (hasDerivAt_pow 4 τ).div_const 4
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have h := (hpow.sub_const 6).add hE
  refine h.congr_deriv ?_
  ring

theorem Jt_nonneg (τ : ℝ) (hτ : 0 ≤ τ) : 0 ≤ Jt τ := by
  apply Rqc.EulerMaclaurin.nonneg_of_deriv_nonneg (f' := fun x => x ^ 3 * (1 - exp (-x))) hasDerivAt_Jt
  · unfold Jt; norm_num
  · intro x hx
    have h1 : (0:ℝ) ≤ x ^ 3 := by positivity
    have h2 : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    nlinarith
  · exact hτ

theorem Jt_le (τ : ℝ) (hτ : 0 ≤ τ) : Jt τ ≤ τ ^ 4 / 4 := by
  have h := Rqc.EulerMaclaurin.nonneg_of_deriv_nonneg
      (f := fun x => x ^ 4 / 4 - Jt x) (f' := fun x => x ^ 3 * exp (-x))
      (fun x => by
        have h1 := (hasDerivAt_pow 4 x).div_const 4
        have h1' : HasDerivAt (fun y : ℝ => y ^ 4 / 4) (x ^ 3) x := by
          refine h1.congr_deriv ?_
          simp only [Nat.cast_ofNat]
          ring
        have h2 := h1'.sub (hasDerivAt_Jt x)
        refine h2.congr_deriv ?_
        ring)
      (by unfold Jt; norm_num)
      (fun x hx => by positivity)
      hτ
  linarith

/-- `J(τ) ≤ τ⁵/5` (used only for `Ktilde_le_K`; `(τ⁵/5 − J)' = τ³(τ − 1 + e^{−τ}) ≥ 0` by
`Real.add_one_le_exp` at `−τ`). -/
private lemma Jt_le_five (τ : ℝ) (hτ : 0 ≤ τ) : Jt τ ≤ τ ^ 5 / 5 := by
  have h := Rqc.EulerMaclaurin.nonneg_of_deriv_nonneg
      (f := fun x => x ^ 5 / 5 - Jt x) (f' := fun x => x ^ 3 * (x - 1 + exp (-x)))
      (fun x => by
        have h1 := (hasDerivAt_pow 5 x).div_const 5
        have h1' : HasDerivAt (fun y : ℝ => y ^ 5 / 5) (x ^ 4) x := by
          refine h1.congr_deriv ?_
          simp only [Nat.cast_ofNat]
          ring
        have h2 := h1'.sub (hasDerivAt_Jt x)
        refine h2.congr_deriv ?_
        ring)
      (by unfold Jt; norm_num)
      (fun x hx => by
        have hexp : -x + 1 ≤ exp (-x) := Real.add_one_le_exp (-x)
        have h3 : (0:ℝ) ≤ x - 1 + exp (-x) := by linarith
        have h4 : (0:ℝ) ≤ x ^ 3 := by positivity
        positivity)
      hτ
  linarith

theorem Ktilde_nonneg (τ : ℝ) (hτ : 0 ≤ τ) : 0 ≤ Ktilde τ := by
  unfold Ktilde
  have h1 := Jt_nonneg τ hτ
  have h2 : (0:ℝ) ≤ 1 - exp (-τ) := by
    have := exp_le_one_iff.mpr (by linarith : -τ ≤ 0); linarith
  have h3 : (0:ℝ) ≤ τ ^ 3 := by positivity
  positivity

/-- `K̃ ≤ τ⁴/1440 + τ³/540` (l. 95–96) -/
theorem Ktilde_le (τ : ℝ) (hτ : 0 ≤ τ) : Ktilde τ ≤ τ ^ 4 / 1440 + τ ^ 3 / 540 := by
  unfold Ktilde
  have h1 := Jt_le τ hτ
  have h2 : (0:ℝ) ≤ 1 - exp (-τ) := by
    have := exp_le_one_iff.mpr (by linarith : -τ ≤ 0); linarith
  have h2' : (1:ℝ) - exp (-τ) ≤ 1 := by
    have : (0:ℝ) ≤ exp (-τ) := exp_nonneg _
    linarith
  have h3 : (0:ℝ) ≤ τ ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h2' h3]

/-- `K̃ ≤ K` (`J ≤ τ⁵/5` from `1 − e^{−s} ≤ s`; l. 312–313; comparison only, not used downstream) -/
theorem Ktilde_le_K (τ : ℝ) (hτ : 0 ≤ τ) : Ktilde τ ≤ EulerMaclaurin.K τ := by
  have habs : |6 - τ ^ 4 / 4 - exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)| = Jt τ := by
    have heq : (6 - τ ^ 4 / 4 - exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)) = -(Jt τ) := by
      unfold Jt; ring
    rw [heq, abs_neg, abs_of_nonneg (Jt_nonneg τ hτ)]
  have h5 := Jt_le_five τ hτ
  unfold Ktilde EulerMaclaurin.K
  rw [habs]
  linarith

/-- **Lemma 4.1** (`v2` Thm. 38 with `K̃`): `|EDEM − D − δD/d²| ≤ K̃(τ)/d⁴` -/
theorem EDbound_tilde (τ : ℝ) (hτ : 0 < τ) (d : ℕ) (hd : 1 ≤ d) :
    |EulerMaclaurin.EDEM τ d - EulerMaclaurin.D τ - EulerMaclaurin.δD τ / d ^ 2|
      ≤ Ktilde τ / d ^ 4 := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
  have hτ0 : τ ≠ 0 := hτ.ne'
  -- Stage 1: the exact finite formula
  have h1 := EulerMaclaurin.EDEM_exact τ d hτ hd
  -- Stage 4 applied to `g` (Stage 2 supplies the smoothness)
  have hg0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (Rqc.EulerMaclaurin.g τ)
      (iteratedDeriv 1 (Rqc.EulerMaclaurin.g τ) x) x :=
    fun x _ => by
      have := Rqc.EulerMaclaurin.hasDerivAt_iteratedDeriv_g τ 0 x
      rwa [iteratedDeriv_zero] at this
  have hEM := Rqc.EulerMaclaurin.euler_maclaurin_eq (f := Rqc.EulerMaclaurin.g τ)
    (f1 := iteratedDeriv 1 (Rqc.EulerMaclaurin.g τ)) (f2 := iteratedDeriv 2 (Rqc.EulerMaclaurin.g τ))
    (f3 := iteratedDeriv 3 (Rqc.EulerMaclaurin.g τ)) (f4 := iteratedDeriv 4 (Rqc.EulerMaclaurin.g τ)) hg0
    (fun x _ => Rqc.EulerMaclaurin.hasDerivAt_iteratedDeriv_g τ 1 x)
    (fun x _ => Rqc.EulerMaclaurin.hasDerivAt_iteratedDeriv_g τ 2 x)
    (fun x _ => Rqc.EulerMaclaurin.hasDerivAt_iteratedDeriv_g τ 3 x)
    (Rqc.EulerMaclaurin.continuous_iteratedDeriv_g τ 4).continuousOn hd
  have hR := Rqc.EulerMaclaurin.euler_maclaurin_bound (f4 := iteratedDeriv 4 (Rqc.EulerMaclaurin.g τ))
    (Rqc.EulerMaclaurin.continuous_iteratedDeriv_g τ 4).continuousOn hd
  have hR' : |Rqc.EulerMaclaurin.EMrem (iteratedDeriv 4 (Rqc.EulerMaclaurin.g τ)) d| ≤ 1 / 720 / d ^ 4 * Jt τ := by
    rw [integral_abs_g4_eq τ hτ] at hR
    exact hR
  -- Stage 3: the Bernoulli tail of `φ`
  obtain ⟨ρ, hρ⟩ : ∃ ρ, Rqc.EulerMaclaurin.φ (τ / d) = 1 + τ / d / 2 + (τ / d) ^ 2 / 12 + ρ :=
    ⟨Rqc.EulerMaclaurin.φ (τ / d) - 1 - τ / d / 2 - (τ / d) ^ 2 / 12, by ring⟩
  have hρb : |ρ| ≤ 4 / 3 * (τ / d) ^ 4 / 720 := by
    have := Rqc.EulerMaclaurin.phi_tail (τ / d) (by positivity)
    rwa [hρ, show 1 + τ / d / 2 + (τ / d) ^ 2 / 12 + ρ - 1 - τ / d / 2 - (τ / d) ^ 2 / 12 = ρ
      by ring] at this
  -- boundary values of `g, g', g'''`
  have v0 : Rqc.EulerMaclaurin.g τ 0 = -τ := Rqc.EulerMaclaurin.g_zero τ
  have v1 : Rqc.EulerMaclaurin.g τ 1 = exp (-τ) - 1 := Rqc.EulerMaclaurin.g_one τ
  have v10 : iteratedDeriv 1 (Rqc.EulerMaclaurin.g τ) 0 = τ ^ 2 / 2 := by
    rw [Rqc.EulerMaclaurin.iteratedDeriv_g_zero]; push_cast; ring
  have v11 : iteratedDeriv 1 (Rqc.EulerMaclaurin.g τ) 1 = 1 - exp (-τ) * (1 + τ) := by
    rw [Rqc.EulerMaclaurin.iteratedDeriv_one_g τ one_ne_zero, Rqc.EulerMaclaurin.g1]; simp
  have v30 : iteratedDeriv 3 (Rqc.EulerMaclaurin.g τ) 0 = τ ^ 4 / 4 := by
    rw [Rqc.EulerMaclaurin.iteratedDeriv_g_zero]; push_cast; ring
  have v31 : iteratedDeriv 3 (Rqc.EulerMaclaurin.g τ) 1
      = -6 * (exp (-τ) * (1 + τ + τ ^ 2 / 2 + τ ^ 3 / 6) - 1) := by
    rw [Rqc.EulerMaclaurin.iteratedDeriv_three_g τ one_ne_zero, Rqc.EulerMaclaurin.g3]; simp
  -- collecting the orders `d⁰, d⁻¹, d⁻²` (they give `D`, `0`, `δD`)
  have hdec : EulerMaclaurin.EDEM τ d - EulerMaclaurin.D τ - EulerMaclaurin.δD τ / d ^ 2
      = (6 - τ ^ 4 / 4 - exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)) / (720 * d ^ 4)
        - Rqc.EulerMaclaurin.EMrem (iteratedDeriv 4 (Rqc.EulerMaclaurin.g τ)) d
        + (1 - exp (-τ)) / τ * ρ := by
    rw [h1, hEM, hρ, v0, v1, v10, v11, v30, v31]
    unfold EulerMaclaurin.D EulerMaclaurin.δD
    field_simp
    ring
  rw [hdec]
  have hE : exp (-τ) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hc : 0 ≤ (1 - exp (-τ)) / τ := by apply div_nonneg <;> linarith
  have t1 : ∀ X Y Z : ℝ, |X - Y + Z| ≤ |X| + |Y| + |Z| := fun X Y Z => by
    have := abs_add_three X (-Y) Z
    rwa [abs_neg, ← sub_eq_add_neg] at this
  have t2 := mul_le_mul_of_nonneg_left hρb hc
  have habs6 : |6 - τ ^ 4 / 4 - exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)| = Jt τ := by
    have heq : (6 - τ ^ 4 / 4 - exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)) = -(Jt τ) := by
      unfold Jt; ring
    rw [heq, abs_neg, abs_of_nonneg (Jt_nonneg τ hτ.le)]
  have hK : Jt τ / (720 * d ^ 4) + 1 / 720 / d ^ 4 * Jt τ
      + (1 - exp (-τ)) / τ * (4 / 3 * (τ / d) ^ 4 / 720) = Ktilde τ / d ^ 4 := by
    unfold Ktilde; field_simp; ring
  calc |(6 - τ ^ 4 / 4 - exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)) / (720 * d ^ 4)
        - Rqc.EulerMaclaurin.EMrem (iteratedDeriv 4 (Rqc.EulerMaclaurin.g τ)) d + (1 - exp (-τ)) / τ * ρ|
      ≤ |(6 - τ ^ 4 / 4 - exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)) / (720 * d ^ 4)|
        + |Rqc.EulerMaclaurin.EMrem (iteratedDeriv 4 (Rqc.EulerMaclaurin.g τ)) d| + |(1 - exp (-τ)) / τ * ρ| :=
        t1 _ _ _
    _ = |6 - τ ^ 4 / 4 - exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)| / (720 * d ^ 4)
        + |Rqc.EulerMaclaurin.EMrem (iteratedDeriv 4 (Rqc.EulerMaclaurin.g τ)) d| + (1 - exp (-τ)) / τ * |ρ| := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 720 * d ^ 4), abs_mul,
          abs_of_nonneg hc]
    _ ≤ Ktilde τ / d ^ 4 := by
        rw [habs6]; linarith

end EulerMaclaurin
