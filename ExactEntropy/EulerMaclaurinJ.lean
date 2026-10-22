import ExactEntropy.EulerMaclaurin
import ExactEntropy.Tools.EulerMaclaurinKernel

/-!
# The Euler–Maclaurin constant `K̃` (rate note 4, Lemma 4.1, l. 301–314)

`g⁗(u) = −∫₀^τ s⁴e^{−su} ds = −24 R(τu)/u⁵ ≤ 0` (`EulerMaclaurin.g4`, `EulerMaclaurin.R_nonneg`), so
`∫₀¹ |g⁗| = −(g‴(1) − g‴(0)) = J(τ)`; `EulerMaclaurin.EDbound_of_integral_bound` (the proof of `EulerMaclaurin.EDbound`
for any bound `M` of `∫₀¹ |g⁗|`) with `M = J(τ)` then gives `K̃(τ)/d⁴`.

* `Jt` (`J(τ) = ∫₀^τ s³(1 − e^{−s}) ds`, l. 89), `Ktilde` (`K̃`, l. 88);
* `iteratedDeriv_four_g_nonpos`: `g⁗(u) ≤ 0` on `[0, ∞)`; `integral_abs_g4_eq`: `∫₀¹ |g⁗| = J(τ)`;
* `Jt_nonneg`, `Jt_le`, `Ktilde_nonneg`, `Ktilde_le`, `abs_six_sub_eq_Jt` (`|6 − τ⁴/4 − e^{−τ}(6+6τ+3τ²+τ³)| = J(τ)`),
  `Ktilde_le_K`, `EDbound_tilde`.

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
    iteratedDeriv 4 (EulerMaclaurin.g τ) u ≤ 0 := by
  rcases eq_or_lt_of_le hu with h0 | h0
  · rw [← h0, EulerMaclaurin.iteratedDeriv_g_zero]
    have hτ5 : (0 : ℝ) ≤ τ ^ 5 := by positivity
    have heq : (-τ) ^ (4 + 1) = -(τ ^ 5) := by ring
    rw [heq]
    apply div_nonpos_iff.mpr
    right
    constructor
    · linarith
    · positivity
  · rw [EulerMaclaurin.iteratedDeriv_four_g τ h0.ne']
    have hR : EulerMaclaurin.g4 τ u = -24 * EulerMaclaurin.R (τ * u) / u ^ 5 := by
      unfold EulerMaclaurin.g4 EulerMaclaurin.R; ring_nf
    rw [hR]
    have hRnn : 0 ≤ EulerMaclaurin.R (τ * u) := EulerMaclaurin.R_nonneg (by positivity)
    apply div_nonpos_iff.mpr
    right
    constructor
    · nlinarith
    · positivity

/-- `∫₀¹ |g⁗| = J(τ)` -/
theorem integral_abs_g4_eq (τ : ℝ) (hτ : 0 < τ) :
    ∫ x in (0 : ℝ)..1, |iteratedDeriv 4 (EulerMaclaurin.g τ) x| = Jt τ := by
  have hnp : Set.EqOn (fun x => |iteratedDeriv 4 (EulerMaclaurin.g τ) x|)
      (fun x => -iteratedDeriv 4 (EulerMaclaurin.g τ) x) (Set.uIcc (0 : ℝ) 1) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    exact abs_of_nonpos (iteratedDeriv_four_g_nonpos τ hτ hx.1)
  rw [intervalIntegral.integral_congr hnp, intervalIntegral.integral_neg]
  have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (iteratedDeriv 3 (EulerMaclaurin.g τ))
      (iteratedDeriv 4 (EulerMaclaurin.g τ) x) x :=
    fun x _ => EulerMaclaurin.hasDerivAt_iteratedDeriv_g τ 3 x
  have hcont : IntervalIntegrable (iteratedDeriv 4 (EulerMaclaurin.g τ)) MeasureTheory.volume 0 1 :=
    (EulerMaclaurin.continuous_iteratedDeriv_g τ 4).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
  have v30 : iteratedDeriv 3 (EulerMaclaurin.g τ) 0 = τ ^ 4 / 4 := by
    rw [EulerMaclaurin.iteratedDeriv_g_zero]; push_cast; ring
  have v31 : iteratedDeriv 3 (EulerMaclaurin.g τ) 1
      = -6 * (exp (-τ) * (1 + τ + τ ^ 2 / 2 + τ ^ 3 / 6) - 1) := by
    rw [EulerMaclaurin.iteratedDeriv_three_g τ one_ne_zero, EulerMaclaurin.g3]; simp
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
    (EulerMaclaurin.hasDerivAt_expneg τ).mul hP
  have hpow : HasDerivAt (fun x : ℝ => x ^ 4 / 4) (τ ^ 3) τ := by
    have := (hasDerivAt_pow 4 τ).div_const 4
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have h := (hpow.sub_const 6).add hE
  refine h.congr_deriv ?_
  ring

theorem Jt_nonneg (τ : ℝ) (hτ : 0 ≤ τ) : 0 ≤ Jt τ := by
  apply Rqc.nonneg_of_deriv_nonneg (f' := fun x => x ^ 3 * (1 - exp (-x))) hasDerivAt_Jt
  · unfold Jt; norm_num
  · intro x hx
    have h1 : (0:ℝ) ≤ x ^ 3 := by positivity
    have h2 : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    nlinarith
  · exact hτ

theorem Jt_le (τ : ℝ) (hτ : 0 ≤ τ) : Jt τ ≤ τ ^ 4 / 4 := by
  have h := Rqc.nonneg_of_deriv_nonneg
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
  have h := Rqc.nonneg_of_deriv_nonneg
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

/-- the absolute value in `K` is `J`: `|6 − τ⁴/4 − e^{−τ}(6 + 6τ + 3τ² + τ³)| = J(τ)` -/
theorem abs_six_sub_eq_Jt (τ : ℝ) (hτ : 0 ≤ τ) :
    |6 - τ ^ 4 / 4 - exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)| = Jt τ := by
  have heq : (6 - τ ^ 4 / 4 - exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)) = -(Jt τ) := by
    unfold Jt; ring
  rw [heq, abs_neg, abs_of_nonneg (Jt_nonneg τ hτ)]

/-- `K̃ ≤ K` (`J ≤ τ⁵/5` from `1 − e^{−s} ≤ s`; l. 312–313; comparison only, not used downstream) -/
theorem Ktilde_le_K (τ : ℝ) (hτ : 0 ≤ τ) : Ktilde τ ≤ EulerMaclaurin.K τ := by
  have h5 := Jt_le_five τ hτ
  unfold Ktilde EulerMaclaurin.K
  rw [abs_six_sub_eq_Jt τ hτ]
  linarith

/-- **Lemma 4.1** (`v2` Thm. 38 with `K̃`): `|EDEM − D − δD/d²| ≤ K̃(τ)/d⁴`
(`EulerMaclaurin.EDbound_of_integral_bound` with `M = ∫₀¹ |g⁗| = J(τ)`) -/
theorem EDbound_tilde (τ : ℝ) (hτ : 0 < τ) (d : ℕ) (hd : 1 ≤ d) :
    |EulerMaclaurin.EDEM τ d - EulerMaclaurin.D τ - EulerMaclaurin.δD τ / d ^ 2|
      ≤ Ktilde τ / d ^ 4 := by
  have h := EulerMaclaurin.EDbound_of_integral_bound τ hτ d hd (integral_abs_g4_eq τ hτ).le
  rw [abs_six_sub_eq_Jt τ hτ.le] at h
  refine h.trans_eq ?_
  unfold Ktilde
  field_simp
  ring

end EulerMaclaurin
