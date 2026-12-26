import ExactEntropy.EulerMaclaurin
import ExactEntropy.Tools.EulerMaclaurinKernel
import RqcLean.Analysis.Monotone

/-!
# The error of `D(τ) + δD(τ)/d²` as an approximation of `EDEM(τ,d)`

`EDEM − D − δD/d² = EDgap + phiRem` (`EulerMaclaurin.EDEM_sub_eq`), where `EDgap(0) = 0` and the derivative of `EDgap` in `τ`
is `phiRem`. With `J(τ) = ∫₀^τ s³(1 − e^{−s}) ds` the bound `|phiRem| ≤ (4/3)J′(τ)/(720 d⁴)` gives `|EDgap| ≤ (4/3)J(τ)/(720 d⁴)`.

* `Jt` (`J`), `Ktilde` (`K̃(τ) = (2J(τ) + (4/3)(1 − e^{−τ})τ³)/720`), `Jt_nonneg`, `Jt_le`, `Ktilde_nonneg`, `Ktilde_le`;
* **`EDbound_tilde`**: `|EDEM − D − δD/d²| ≤ K̃(τ)/d⁴` for `τ > 0`, `d ≥ 1`;
* **`EDbound`**: the same with `K(τ)`, by `Ktilde_le_K`; `abs_six_sub_eq_Jt` (`|6 − τ⁴/4 − e^{−τ}(6+6τ+3τ²+τ³)| = J(τ)`).
-/

open Real

noncomputable section

namespace EulerMaclaurin

/-- `J(τ) = τ⁴/4 − 6 + e^{−τ}(6 + 6τ + 3τ² + τ³)` (`= ∫₀^τ s³(1 − e^{−s}) ds`) -/
def Jt (τ : ℝ) : ℝ := τ ^ 4 / 4 - 6 + exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)

/-- `K̃(τ) = (2J(τ) + (4/3)(1 − e^{−τ})τ³)/720` -/
def Ktilde (τ : ℝ) : ℝ := (2 * Jt τ + 4 / 3 * (1 - exp (-τ)) * τ ^ 3) / 720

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
        positivity)
      hτ
  linarith

theorem Ktilde_nonneg (τ : ℝ) (hτ : 0 ≤ τ) : 0 ≤ Ktilde τ := by
  unfold Ktilde
  have h1 := Jt_nonneg τ hτ
  have h2 : (0:ℝ) ≤ 1 - exp (-τ) := by
    have := exp_le_one_iff.mpr (by linarith : -τ ≤ 0); linarith
  positivity

/-- `K̃ ≤ τ⁴/1440 + τ³/540` (l. 95–96) -/
theorem Ktilde_le (τ : ℝ) (hτ : 0 ≤ τ) : Ktilde τ ≤ τ ^ 4 / 1440 + τ ^ 3 / 540 := by
  unfold Ktilde
  have h1 := Jt_le τ hτ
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

/-- `K̃ ≤ K` (`J ≤ τ⁵/5` from `1 − e^{−s} ≤ s`; l. 312–313) -/
theorem Ktilde_le_K (τ : ℝ) (hτ : 0 ≤ τ) : Ktilde τ ≤ EulerMaclaurin.K τ := by
  have h5 := Jt_le_five τ hτ
  unfold Ktilde EulerMaclaurin.K
  rw [abs_six_sub_eq_Jt τ hτ]
  linarith

/-- `|EDgap(τ)| ≤ (4/3)J(τ)/(720 d⁴)`: both sides vanish at `0`, and `|EDgap'| = |phiRem|` is at most the derivative
of the right side. -/
private lemma abs_EDgap_le (τ : ℝ) (hτ : 0 ≤ τ) (d : ℕ) (hd : 1 ≤ d) :
    |EDgap τ d| ≤ 4 / 3 * Jt τ / (720 * d ^ 4) := by
  have hJ : ∀ x : ℝ, HasDerivAt (fun y : ℝ => 4 / 3 * Jt y / (720 * (d : ℝ) ^ 4))
      (4 / 3 * (x ^ 3 * (1 - exp (-x))) / (720 * (d : ℝ) ^ 4)) x := fun x =>
    ((hasDerivAt_Jt x).const_mul (4 / 3)).div_const (720 * (d : ℝ) ^ 4)
  have hb : ∀ x : ℝ, 0 < x →
      |EDgap' x d| ≤ 4 / 3 * (x ^ 3 * (1 - exp (-x))) / (720 * (d : ℝ) ^ 4) := fun x hx => by
    rw [EDgap'_eq x d hx hd]
    exact abs_phiRem_le x d hx hd
  have hJ0 : Jt 0 = 0 := by unfold Jt; norm_num
  have h1 : 0 ≤ 4 / 3 * Jt τ / (720 * (d : ℝ) ^ 4) - EDgap τ d :=
    Rqc.nonneg_Ici_of_hasDerivAt_nonneg (a := 0)
      (f := fun y : ℝ => 4 / 3 * Jt y / (720 * (d : ℝ) ^ 4) - EDgap y d)
      (f' := fun x : ℝ => 4 / 3 * (x ^ 3 * (1 - exp (-x))) / (720 * (d : ℝ) ^ 4) - EDgap' x d)
      (fun x _ => (hJ x).sub (hasDerivAt_EDgap d x))
      (fun x hx => sub_nonneg.2 (abs_le.1 (hb x hx)).2) (by simp [hJ0, EDgap_zero]) hτ
  have h2 : 0 ≤ 4 / 3 * Jt τ / (720 * (d : ℝ) ^ 4) + EDgap τ d :=
    Rqc.nonneg_Ici_of_hasDerivAt_nonneg (a := 0)
      (f := fun y : ℝ => 4 / 3 * Jt y / (720 * (d : ℝ) ^ 4) + EDgap y d)
      (f' := fun x : ℝ => 4 / 3 * (x ^ 3 * (1 - exp (-x))) / (720 * (d : ℝ) ^ 4) + EDgap' x d)
      (fun x _ => (hJ x).add (hasDerivAt_EDgap d x))
      (fun x hx => by
        have h := (abs_le.1 (hb x hx)).1
        show 0 ≤ 4 / 3 * (x ^ 3 * (1 - exp (-x))) / (720 * (d : ℝ) ^ 4) + EDgap' x d
        linarith)
      (by simp [hJ0, EDgap_zero]) hτ
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Lemma 4.1** (`v2` Thm. 38 with `K̃`): `|EDEM − D − δD/d²| ≤ K̃(τ)/d⁴` -/
theorem EDbound_tilde (τ : ℝ) (hτ : 0 < τ) (d : ℕ) (hd : 1 ≤ d) :
    |EulerMaclaurin.EDEM τ d - EulerMaclaurin.D τ - EulerMaclaurin.δD τ / d ^ 2|
      ≤ Ktilde τ / d ^ 4 := by
  rw [EDEM_sub_eq τ d hτ hd]
  have h1 := abs_add_le (EDgap τ d) (phiRem τ d)
  have h2 := abs_EDgap_le τ hτ.le d hd
  have h3 := abs_phiRem_le τ d hτ hd
  have h4 : 0 ≤ 2 / 3 * Jt τ / (720 * (d : ℝ) ^ 4) :=
    div_nonneg (mul_nonneg (by norm_num) (Jt_nonneg τ hτ.le)) (by positivity)
  have e : Ktilde τ / (d : ℝ) ^ 4 = 4 / 3 * Jt τ / (720 * (d : ℝ) ^ 4)
      + 4 / 3 * (τ ^ 3 * (1 - exp (-τ))) / (720 * (d : ℝ) ^ 4) + 2 / 3 * Jt τ / (720 * (d : ℝ) ^ 4) := by
    unfold Ktilde
    ring
  rw [e]
  linarith

/-- **Theorem EDbound.**  For `τ > 0` and `d ≥ 1`, `|EDEM(τ,d) − D(τ) − δD(τ)/d²| ≤ K(τ)/d⁴`.
(The paper assumes `d ≥ max(2, τ/π)`; the condition `d ≥ τ/π` is not needed because the bound
`phi_tail` holds for all `x > 0`.) -/
theorem EDbound (τ : ℝ) (hτ : 0 < τ) (d : ℕ) (hd : 1 ≤ d) :
    |EDEM τ d - D τ - δD τ / d ^ 2| ≤ K τ / d ^ 4 :=
  (EDbound_tilde τ hτ d hd).trans
    (div_le_div_of_nonneg_right (Ktilde_le_K τ hτ.le) (by positivity))

end EulerMaclaurin
