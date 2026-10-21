import ExactEntropy.Route2.StepVar
import RqcLean.Matrix.SpecSum
import RqcLean.Matrix.Frobenius
import RqcLean.Matrix.Klein
import RqcLean.Matrix.Loewner
import RqcLean.Spectral.HarishChandra.Assembly
import RqcLean.Spectral.PowerSums

/-!
# Assembly of the θ-free variance bound (route2 plan, row `Assembly`)

* `mink_gen`: Minkowski in `L²(μ)` for a finite family (a copy of `IncrTwirl.mink` for a general
  measure).
* `pvar_le_steps`: telescope (`var_telescope_W`) + `cvar_step_le` + Minkowski on each term + tower
  (`tower_W`):  `Var S_t ≤ t (√(P E Gm(X_{t-1})) + √(8ε²/d P (1-ε)⁻⁴ E LamSq(X_{t-1})))²`.
* `sqrt_E_LamSq_le`: Minkowski in `L²(Ω)` for `Λ₀`:
  `√E LamSq ≤ 1 + 2√(E Gm) + (δ + 1/√d) √(E[d qf])`.
* moment inputs at `z = 2/3` and time `t'` (`dint_Gm_le_23`, `int_dqf_le`), with `Gcal`, `M2cal`
  monotone in `τ`.
* `route2_scalar'`: the scalar corollary for the `Λ'` produced here (constant `3`).
* `var_S_route2`: `Var S_t ≤ finalBound d Ḡ_d τ ε`.

**Deviation from `route2_alt.tex`.**  The pointwise bound available in `Increment.D_hs_le` has
`(1-ε)⁻²` in front of every term (the note has `c_ε/(1-ε)` and `(1-ε)⁻¹` on two of them), so the
`Λ*` of the note is replaced by `Lam' = (1-ε)⁻² (1 + 2√(g/d) + (δ + 1/√d)√m)`; the constant `3` of
`Scalar.finalBound` still holds (`kappa_le'`: `√8 Lam' ≤ 2.965 √𝒢`).
-/

open Rqc
open MeasureTheory Matrix Real
open scoped ComplexOrder

noncomputable section

namespace Route2

open Variance

/-! ## Scalar part -/

/-- `Λ'(g, m) = (1-ε)⁻² (1 + 2√(g/d) + (δ + 1/√d) √m)` -/
def Lam' (d ε g m : ℝ) : ℝ :=
  bEps ε * (1 + 2 * Real.sqrt (g / d) + (deltaEps ε + 1 / Real.sqrt d) * Real.sqrt m)

/-- `τ/d² (√g + √8 ε Λ'(g, m))²` -/
def interBound' (d τ ε g m : ℝ) : ℝ :=
  τ / d ^ 2 * (Real.sqrt g + Real.sqrt 8 * ε * Lam' d ε g m) ^ 2

theorem Lam'_nonneg (d ε g m : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) : 0 ≤ Lam' d ε g m := by
  unfold Lam'
  have h1 : 0 < 1 - ε := by linarith
  have : 0 ≤ deltaEps ε + 1 / Real.sqrt d := by
    have := deltaEps_nonneg hε0 hε; positivity
  have : 0 ≤ bEps ε := by unfold bEps; positivity
  positivity

theorem Lam'_mono (d ε g m G M : ℝ) (hd : 0 < d) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33)
    (hg : g ≤ G) (hm : m ≤ M) : Lam' d ε g m ≤ Lam' d ε G M := by
  unfold Lam'
  have h1 : 0 < 1 - ε := by linarith
  have hb : 0 ≤ bEps ε := by unfold bEps; positivity
  have hδ := deltaEps_nonneg hε0 hε
  have hc : 0 ≤ deltaEps ε + 1 / Real.sqrt d := by positivity
  have s1 : Real.sqrt (g / d) ≤ Real.sqrt (G / d) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hg hd.le)
  have s2 : Real.sqrt m ≤ Real.sqrt M := Real.sqrt_le_sqrt hm
  have := mul_le_mul_of_nonneg_left s2 hc
  apply mul_le_mul_of_nonneg_left _ hb
  linarith

theorem kappa_le' (d Gb τ ε : ℝ) (hd : 16 ≤ d) (hτ : 0 ≤ τ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33)
    (hGb : 2 ≤ Gb) :
    Real.sqrt 8 * Lam' d ε (Gcal d Gb τ) (M2cal d τ) ≤ 3 * Real.sqrt (Gcal d Gb τ) := by
  set G := Gcal d Gb τ with hGdef
  set M := M2cal d τ
  have hd0 : 0 < d := by linarith
  have hG14 : 14.33 ≤ G := Gcal_ge d Gb τ hd0 hτ (by linarith)
  have hMG : M ≤ G / 2 := M2cal_le d Gb τ hd0 hτ hGb
  set s := Real.sqrt G with hs
  have hs0 : 3.78 ≤ s := by
    rw [hs]; apply Real.le_sqrt_of_sq_le; norm_num; linarith
  have hss : s ^ 2 = G := Real.sq_sqrt (by linarith)
  have hsd : Real.sqrt (G / d) ≤ s / 4 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    rw [div_pow, hss, div_le_div_iff₀ hd0 (by norm_num)]
    nlinarith
  have hsM : Real.sqrt M ≤ 0.7072 * s := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, hss]; nlinarith
  have hd4 : 4 ≤ Real.sqrt d := by
    apply Real.le_sqrt_of_sq_le; nlinarith
  have hinv : 1 / Real.sqrt d ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hd4
  have h1 := inv_one_sub_le hε0 hε
  have h1' : 0 < 1 / (1 - ε) := by
    have : 0 < 1 - ε := by linarith
    positivity
  have hδ := deltaEps_le hε0 hε
  have hδ0 := deltaEps_nonneg hε0 hε
  have hsq : 1 / (1 - ε) ^ 2 ≤ (33 / 32) ^ 2 := by
    rw [← _root_.one_div_pow]; exact pow_le_pow_left₀ h1'.le h1 2
  have hb : bEps ε ≤ (33 / 32) ^ 2 := hsq
  have hb0 : 0 ≤ bEps ε := by unfold bEps; positivity
  have hpos : 0 ≤ deltaEps ε + 1 / Real.sqrt d := by positivity
  have T3 : (deltaEps ε + 1 / Real.sqrt d) * Real.sqrt M ≤ (1 / 16 + 1 / 4) * (0.7072 * s) :=
    mul_le_mul (by linarith) hsM (Real.sqrt_nonneg _) (by norm_num)
  have hin : 1 + 2 * Real.sqrt (G / d) + (deltaEps ε + 1 / Real.sqrt d) * Real.sqrt M
      ≤ 0.9856 * s := by nlinarith
  have hin0 : 0 ≤ 1 + 2 * Real.sqrt (G / d) + (deltaEps ε + 1 / Real.sqrt d) * Real.sqrt M := by
    positivity
  have hLam : Lam' d ε G M ≤ 1.0482 * s := by
    unfold Lam'
    calc bEps ε * (1 + 2 * Real.sqrt (G / d) + (deltaEps ε + 1 / Real.sqrt d) * Real.sqrt M)
        ≤ (33 / 32) ^ 2 * (0.9856 * s) := mul_le_mul hb hin hin0 (by norm_num)
      _ ≤ 1.0482 * s := by nlinarith
  have h8 : Real.sqrt 8 ≤ 2.8285 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLam0 : 0 ≤ Lam' d ε G M := Lam'_nonneg d ε G M hε0 hε
  calc Real.sqrt 8 * Lam' d ε G M ≤ 2.8285 * (1.0482 * s) :=
        mul_le_mul h8 hLam hLam0 (by norm_num)
    _ ≤ 3 * s := by nlinarith

/-- **`route2_scalar'`**: if `g ≤ 𝒢(τ)` and `m ≤ M₂(τ)`, then `interBound' ≤ finalBound`. -/
theorem route2_scalar' (d Gb τ ε g m : ℝ) (hd : 16 ≤ d) (hτ : 0 ≤ τ)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) (hGb : 2 ≤ Gb)
    (hg : g ≤ Gcal d Gb τ) (hm : m ≤ M2cal d τ) :
    interBound' d τ ε g m ≤ finalBound d Gb τ ε := by
  have hd0 : 0 < d := by linarith
  set G := Gcal d Gb τ with hGdef
  have hG14 : 14.33 ≤ G := Gcal_ge d Gb τ hd0 hτ (by linarith)
  have hs2 : Real.sqrt G ^ 2 = G := Real.sq_sqrt (by linarith)
  have hk := kappa_le' d Gb τ ε hd hτ hε0 hε hGb
  have hLm := Lam'_mono d ε g m G (M2cal d τ) hd0 hε0 hε hg hm
  have hsg : Real.sqrt g ≤ Real.sqrt G := Real.sqrt_le_sqrt hg
  have hX : Real.sqrt g + Real.sqrt 8 * ε * Lam' d ε g m ≤ Real.sqrt G * (1 + 3 * ε) := by
    have : Real.sqrt 8 * ε * Lam' d ε g m ≤ ε * (3 * Real.sqrt G) := by
      have h8 : 0 ≤ Real.sqrt 8 := Real.sqrt_nonneg _
      calc Real.sqrt 8 * ε * Lam' d ε g m = ε * (Real.sqrt 8 * Lam' d ε g m) := by ring
        _ ≤ ε * (Real.sqrt 8 * Lam' d ε G (M2cal d τ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLm h8) hε0
        _ ≤ ε * (3 * Real.sqrt G) := mul_le_mul_of_nonneg_left hk hε0
    nlinarith
  have hX0 : 0 ≤ Real.sqrt g + Real.sqrt 8 * ε * Lam' d ε g m := by
    have := Lam'_nonneg d ε g m hε0 hε
    positivity
  have hX2 : (Real.sqrt g + Real.sqrt 8 * ε * Lam' d ε g m) ^ 2 ≤ G * (1 + 3 * ε) ^ 2 := by
    calc _ ≤ (Real.sqrt G * (1 + 3 * ε)) ^ 2 := pow_le_pow_left₀ hX0 hX 2
      _ = G * (1 + 3 * ε) ^ 2 := by rw [mul_pow, hs2]
  -- τ G bound (as in `route2_scalar`)
  have he13 : exp (τ / d) ≤ exp (3 * τ / d) :=
    exp_le_exp.mpr (by rw [div_le_div_iff_of_pos_right hd0]; linarith)
  have he3 : 1 ≤ exp (3 * τ / d) := one_le_exp (by positivity)
  have he1 : 0 < exp (τ / d) := exp_pos _
  have hL : 0 ≤ Real.log (1 + τ) ^ 2 := sq_nonneg _
  have hτG : τ * G ≤ τ * (1 + τ) * exp (3 * τ / d) *
      (14.34 + 4.5 * Real.log (1 + τ) ^ 2 + 4.5 * Gb * τ / d) := by
    have hGb0 : 0 ≤ Gb := by linarith
    have k1 : (1 + τ) * (1.065 + 13.267125 * exp (3 * τ / d))
        ≤ 14.34 * ((1 + τ) * exp (3 * τ / d)) := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + τ) (sub_nonneg.mpr he3),
        mul_nonneg (by linarith : (0:ℝ) ≤ 1 + τ) (by linarith : (0:ℝ) ≤ exp (3 * τ / d))]
    have k2 : (1 + τ) * (4.5 * exp (τ / d) * Real.log (1 + τ) ^ 2)
        ≤ 4.5 * Real.log (1 + τ) ^ 2 * ((1 + τ) * exp (3 * τ / d)) := by
      have := mul_le_mul_of_nonneg_right he13
        (by positivity : 0 ≤ 4.5 * Real.log (1 + τ) ^ 2 * (1 + τ))
      nlinarith
    have k3 : τ * (4.5 * Gb * τ ^ 2 * exp (τ / d) / d)
        ≤ τ * (1 + τ) * exp (3 * τ / d) * (4.5 * Gb * τ / d) := by
      have e : τ * (4.5 * Gb * τ ^ 2 * exp (τ / d) / d)
          = (4.5 * Gb / d) * τ ^ 2 * (τ * exp (τ / d)) := by ring
      have e' : τ * (1 + τ) * exp (3 * τ / d) * (4.5 * Gb * τ / d)
          = (4.5 * Gb / d) * τ ^ 2 * (( 1 + τ) * exp (3 * τ / d)) := by ring
      rw [e, e']
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (show τ ≤ 1 + τ by linarith) he13 he1.le (by linarith)
    have eG : τ * G = τ * ((1 + τ) * (1.065 + 13.267125 * exp (3 * τ / d))
        + (1 + τ) * (4.5 * exp (τ / d) * Real.log (1 + τ) ^ 2))
        + τ * (4.5 * Gb * τ ^ 2 * exp (τ / d) / d) := by
      rw [hGdef]; unfold Gcal; ring
    rw [eG]
    have := mul_le_mul_of_nonneg_left (add_le_add k1 k2) hτ
    nlinarith
  unfold interBound' finalBound
  have hd2 : 0 < d ^ 2 := by positivity
  calc τ / d ^ 2 * (Real.sqrt g + Real.sqrt 8 * ε * Lam' d ε g m) ^ 2
      ≤ τ / d ^ 2 * (G * (1 + 3 * ε) ^ 2) :=
        mul_le_mul_of_nonneg_left hX2 (by positivity)
    _ = (τ * G) / d ^ 2 * (1 + 3 * ε) ^ 2 := by ring
    _ ≤ _ := by
        rw [show τ * (1 + τ) / d ^ 2 * exp (3 * τ / d) *
            (14.34 + 4.5 * Real.log (1 + τ) ^ 2 + 4.5 * Gb * τ / d) * (1 + 3 * ε) ^ 2
          = (τ * (1 + τ) * exp (3 * τ / d) *
            (14.34 + 4.5 * Real.log (1 + τ) ^ 2 + 4.5 * Gb * τ / d)) / d ^ 2 * (1 + 3 * ε) ^ 2
          by ring]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hτG hd2.le) (by positivity)

theorem Gcal_mono (d Gb τ₁ τ₂ : ℝ) (hd : 0 < d) (hGb : 0 ≤ Gb) (h0 : 0 ≤ τ₁) (h : τ₁ ≤ τ₂) :
    Gcal d Gb τ₁ ≤ Gcal d Gb τ₂ := by
  unfold Gcal
  have hl1 : 0 ≤ Real.log (1 + τ₁) := Real.log_nonneg (by linarith)
  have hl : Real.log (1 + τ₁) ≤ Real.log (1 + τ₂) := Real.log_le_log (by linarith) (by linarith)
  have : 0 ≤ 1 + τ₂ := by linarith
  gcongr

theorem M2cal_mono (d τ₁ τ₂ : ℝ) (hd : 0 < d) (h0 : 0 ≤ τ₁) (h : τ₁ ≤ τ₂) :
    M2cal d τ₁ ≤ M2cal d τ₂ := by
  unfold M2cal
  gcongr

/-- pointwise split for `m̃₂ = m̂₂/Z²` at `z = 2/3` -/
theorem mt2_split (Z m D : ℝ) (hZ : 0 < Z) (hm : 0 ≤ m) (hD : m / Z ^ 2 ≤ D) :
    m / Z ^ 2 ≤ 2.25 * m + 9 * D * (Z - 1) ^ 2 := by
  have hD0 : 0 ≤ D := le_trans (by positivity) hD
  by_cases hz : 2 / 3 ≤ Z
  · have h1 : m / Z ^ 2 ≤ m / (2 / 3) ^ 2 :=
      div_le_div_of_nonneg_left hm (by positivity) (pow_le_pow_left₀ (by norm_num) hz 2)
    have : m / (2 / 3 : ℝ) ^ 2 = 2.25 * m := by norm_num; ring
    have h9 : 0 ≤ 9 * D * (Z - 1) ^ 2 := by positivity
    linarith
  · push Not at hz
    have hsq : (1 : ℝ) ≤ 9 * (Z - 1) ^ 2 := by nlinarith
    have : D ≤ 9 * D * (Z - 1) ^ 2 := by nlinarith
    nlinarith

/-! ## Minkowski in `L²(μ)` -/

theorem mink_gen {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {ι : Type*} (s : Finset ι)
    (y : ι → Ω → ℝ) (τ : ι → ℝ)
    (hτ : ∀ i ∈ s, 0 ≤ τ i)
    (hint : ∀ i ∈ s, Integrable (fun U => y i U ^ 2) μ)
    (hE : ∀ i ∈ s, ∫ U, y i U ^ 2 ∂μ ≤ τ i ^ 2)
    (F : Ω → ℝ) (hF0 : ∀ U, 0 ≤ F U) (hF : ∀ U, F U ≤ (∑ i ∈ s, y i U) ^ 2) :
    ∫ U, F U ∂μ ≤ (∑ i ∈ s, τ i) ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have : ∀ U, F U ≤ 0 := fun U => by simpa using hF U
    simpa using integral_nonpos (μ := μ) (f := F) this
  set S := ∑ i ∈ s, τ i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg hτ
  set n : ℝ := (s.card : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have key : ∀ η : ℝ, 0 < η → ∫ U, F U ∂μ ≤ (S + n * η) * S := by
    intro η hη
    have hw : ∀ i ∈ s, 0 < τ i + η := fun i hi => by linarith [hτ i hi]
    set W := ∑ i ∈ s, (τ i + η) with hW
    have hW0 : 0 < W := Finset.sum_pos hw hs
    have hWe : W = S + n * η := by
      simp [hW, hS, hn, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hpt : ∀ U, F U ≤ W * ∑ i ∈ s, y i U ^ 2 / (τ i + η) := by
      intro U
      have h := Finset.sq_sum_div_le_sum_sq_div s (fun i => y i U) hw
      rw [div_le_iff₀ hW0] at h
      calc F U ≤ _ := hF U
        _ ≤ _ := by rw [mul_comm]; exact h
    have hI : Integrable (fun U => W * ∑ i ∈ s, y i U ^ 2 / (τ i + η)) μ := by
      refine Integrable.const_mul (integrable_finsetSum _ fun i hi => ?_) _
      exact (hint i hi).div_const _
    calc ∫ U, F U ∂μ ≤ ∫ U, W * ∑ i ∈ s, y i U ^ 2 / (τ i + η) ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall hF0) hI
            (Filter.Eventually.of_forall hpt)
      _ = W * ∑ i ∈ s, (∫ U, y i U ^ 2 ∂μ) / (τ i + η) := by
          rw [integral_const_mul, integral_finsetSum _ fun i hi => (hint i hi).div_const _]
          simp_rw [integral_div]
      _ ≤ W * S := by
          refine mul_le_mul_of_nonneg_left ?_ hW0.le
          refine Finset.sum_le_sum fun i hi => ?_
          rw [div_le_iff₀ (hw i hi)]
          have := hE i hi
          nlinarith [hτ i hi]
      _ = (S + n * η) * S := by rw [hWe]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpos : 0 < n * S + 1 := by positivity
  have := key (ε / (n * S + 1)) (by positivity)
  refine this.trans ?_
  have e : (S + n * (ε / (n * S + 1))) * S = S ^ 2 + ε * ((n * S) / (n * S + 1)) := by
    field_simp
  rw [e]
  have : (n * S) / (n * S + 1) ≤ 1 := by rw [div_le_one hpos]; linarith
  nlinarith

/-! ## Moment inputs at `z = 2/3` -/

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- `dGm_split` at `z = 2/3` with the exact constant `2.148·(3/2)³` -/
theorem dGm_split_23 {X : Mat} (hX : X.PosDef) (hd : 2 ≤ d) (a : ℝ) (ha : 0 < a) :
    (d : ℝ) * Rqc.vnGradSq X ≤ (1065 / 1000 : ℝ) * a
        + (2148 / 1000 : ℝ) * ((Rqc.specSum (fun x => x ^ 3) X / d) / (2 / 3) ^ 3) / a
        + 2 * ((Rqc.specSum (fun x => x ^ 2) X / d) / (2 / 3) ^ 2) * Real.log a ^ 2
        + d * Pointwise.Gbar d / (1 - 2 / 3) ^ 2 * (Rqc.specSum id X / d - 1) ^ 2 := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  set l := Rqc.normEig hX.1
  have hpos : ∀ i, 0 < l i := Rqc.normEig_pos hX
  have hsum : ∑ i, l i = 1 := Rqc.normEig_sum hX hd0
  have hp := hX.eigenvalues_pos
  set Z := Rqc.specSum id X / d with hZ
  set m2 := Rqc.specSum (fun x => x ^ 2) X / d with hm2
  set m3 := Rqc.specSum (fun x => x ^ 3) X / d with hm3
  have hZ0 : 0 < Z := by
    rw [hZ, Rqc.specSum_of_isHermitian hX.1]
    exact div_pos (Finset.sum_pos (fun j _ => hp j) ⟨⟨0, hd0⟩, Finset.mem_univ _⟩) hdR
  have hm20 : 0 ≤ m2 := by
    rw [hm2, Rqc.specSum_of_isHermitian hX.1]
    exact div_nonneg (Finset.sum_nonneg fun j _ => by have := hp j; positivity) hdR.le
  have hm30 : 0 ≤ m3 := by
    rw [hm3, Rqc.specSum_of_isHermitian hX.1]
    exact div_nonneg (Finset.sum_nonneg fun j _ => by have := hp j; positivity) hdR.le
  have hGb := Variance.Gbar_nonneg hd
  rw [Rqc.Gm_of_isHermitian hX.1]
  refine split_real (2 / 3) d Z m2 m3 a _ _ (by norm_num) (by norm_num) hZ0 hm20 hm30 ha hGb
    hdR.le ?_ ?_
  · intro _
    have hpw := Variance.Pointwise.dG_pointwise hpos hsum a ha
    rw [Variance.mt_normEig hX hd0, Variance.mt_normEig hX hd0] at hpw
    rw [← hZ, ← hm2, ← hm3] at hpw
    exact hpw
  · exact mul_le_mul_of_nonneg_left (Variance.Pointwise.G_le_Gbar hpos hsum hd) hdR.le

/-- **`E[d G(ρ_t)] ≤ 𝒢(τ)`** at `z = 2/3`, `τ = κ t`. -/
theorem dint_Gm_le_23 (B : Mat) (hd : 16 ≤ d) (hB : IsUnit B.det)
    (htr : (Setting.stepMat B).trace.re = d) (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33)
    (t : ℕ) :
    (d : ℝ) * ∫ V, Rqc.vnGradSq (Walk.X B t V) ∂Walk.P t
      ≤ Gcal d (Pointwise.Gbar d) (Rqc.PowerSums.κ d (Setting.stepC B) * t) := by
  set τ := Rqc.PowerSums.κ d (Setting.stepC B) * t with hτdef
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hτ : 0 ≤ τ := by
    have hκ : 0 ≤ Rqc.PowerSums.κ d (Setting.stepC B) := by
      unfold Rqc.PowerSums.κ
      have : 0 ≤ (d : ℝ) ^ 2 - 1 := by nlinarith
      exact div_nonneg (mul_nonneg (by positivity) (Rqc.PowerSums.p2_nonneg _)) this
    exact mul_nonneg hκ (Nat.cast_nonneg t)
  set a := 1 + τ with ha
  have ha0 : 0 < a := by linarith
  set Gb := Pointwise.Gbar d
  have hGb := Gbar_nonneg (d := d) (by omega)
  have hGi := Walk.integrable_of_continuous_path (continuous_Gm_X B hB t)
  have hm3i := integrable_m3 B hB t
  have hm2i := Walk.integrable_of_continuous_path (Walk.continuous_m2 B hB t)
  have hZc : Continuous fun V => (Walk.Z B t V - 1) ^ 2 :=
    ((Walk.continuous_Z B hB t).sub continuous_const).pow 2
  have hZi := Walk.integrable_of_continuous_path hZc
  set k3 : ℝ := (2148 / 1000 : ℝ) / (2 / 3) ^ 3 / a
  set k2 : ℝ := 2 / (2 / 3) ^ 2 * Real.log a ^ 2
  set k4 : ℝ := d * Gb / (1 - 2 / 3) ^ 2
  have hpt : ∀ V, (d : ℝ) * Rqc.vnGradSq (Walk.X B t V) ≤ (1065 / 1000 : ℝ) * a
      + k3 * m3 B t V + k2 * Walk.m2 B t V + k4 * (Walk.Z B t V - 1) ^ 2 := fun V => by
    have h := dGm_split_23 (Walk.X_posDef B hB t V) (by omega) a ha0
    rw [m3, Walk.m2, Walk.Z]
    calc _ ≤ _ := h
      _ = _ := by ring
  have i1 : Integrable (fun _ : Fin t → Rqc.UG d => (1065 / 1000 : ℝ) * a) (Walk.P t) :=
    integrable_const _
  have i2 : Integrable (fun V => k3 * m3 B t V) (Walk.P t) := hm3i.const_mul _
  have i3 : Integrable (fun V => k2 * Walk.m2 B t V) (Walk.P t) := hm2i.const_mul _
  have i4 : Integrable (fun V => k4 * (Walk.Z B t V - 1) ^ 2) (Walk.P t) := hZi.const_mul _
  have i12 : Integrable (fun V => (1065 / 1000 : ℝ) * a + k3 * m3 B t V) (Walk.P t) := i1.add i2
  have i123 : Integrable (fun V => (1065 / 1000 : ℝ) * a + k3 * m3 B t V
      + k2 * Walk.m2 B t V) (Walk.P t) := i12.add i3
  have hR : Integrable (fun V => (1065 / 1000 : ℝ) * a + k3 * m3 B t V
      + k2 * Walk.m2 B t V + k4 * (Walk.Z B t V - 1) ^ 2) (Walk.P t) := i123.add i4
  have hmono := integral_mono (hGi.const_mul (d : ℝ)) hR hpt
  rw [integral_const_mul, integral_add i123 i4, integral_add i12 i3, integral_add i1 i2,
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  simp only [probReal_univ, one_smul] at hmono
  have H := Rqc.HC.harishChandra d
  have hE2 := Em2_le B H (by omega) hB htr (by linarith) t
  have hE3 := Em3_le B H hd hB htr hε t
  have hZ := Rate2.intZsq_le B (by omega) hB htr (by linarith) t
  have hV := Vb_le_simple d τ (by linarith) hτ
  rw [← hτdef] at hE2 hE3 hZ
  set E3 := ∫ V, m3 B t V ∂Walk.P t
  set E2 := ∫ V, Walk.m2 B t V ∂Walk.P t
  set EZ := ∫ V, (Walk.Z B t V - 1) ^ 2 ∂Walk.P t
  have e1 : 0 < exp (τ / d) := exp_pos _
  have e3 : 0 < exp (3 * τ / d) := exp_pos _
  have hL : 0 ≤ Real.log a ^ 2 := sq_nonneg _
  have t3 : k3 * E3 ≤ 13.266585 * ((1 + τ) * exp (3 * τ / d)) := by
    have hk3 : k3 = (2148 / 1000 : ℝ) * (27 / 8) / a := by
      simp only [k3]; norm_num
    rw [hk3]
    have hk0 : 0 ≤ (2148 / 1000 : ℝ) * (27 / 8) / a := by positivity
    calc (2148 / 1000 : ℝ) * (27 / 8) / a * E3
        ≤ (2148 / 1000 : ℝ) * (27 / 8) / a * (183 / 100 * (1 + τ) ^ 2 * exp (3 * τ / d)) :=
          mul_le_mul_of_nonneg_left hE3 hk0
      _ = 13.266585 * ((1 + τ) * exp (3 * τ / d)) := by
          rw [ha]; field_simp; norm_num
  have t2 : k2 * E2 ≤ 4.5 * Real.log a ^ 2 * ((1 + τ) * exp (τ / d)) := by
    have hk2 : k2 = 4.5 * Real.log a ^ 2 := by simp only [k2]; norm_num
    rw [hk2]
    exact mul_le_mul_of_nonneg_left (by rw [mul_comm] at hE2 ⊢; linarith) (by positivity)
  have t4 : k4 * EZ ≤ 4.5 * Gb * τ ^ 2 * exp (τ / d) / d := by
    have hk4 : k4 = 9 * d * Gb := by simp only [k4]; norm_num; ring
    rw [hk4]
    calc 9 * d * Gb * EZ ≤ 9 * d * Gb * (τ ^ 2 / (2 * d ^ 2) * exp (τ / d)) :=
          mul_le_mul_of_nonneg_left (hZ.trans hV) (by positivity)
      _ = 4.5 * Gb * τ ^ 2 * exp (τ / d) / d := by field_simp; ring
  have hG : Gcal d Gb τ = (1065 / 1000 : ℝ) * a + 13.267125 * ((1 + τ) * exp (3 * τ / d))
      + 4.5 * Real.log a ^ 2 * ((1 + τ) * exp (τ / d)) + 4.5 * Gb * τ ^ 2 * exp (τ / d) / d := by
    unfold Gcal; rw [ha]; ring
  have hx : 0 ≤ (1 + τ) * exp (3 * τ / d) := by positivity
  rw [hG]
  nlinarith

theorem WinReg_qf : WinReg (qf (d := d)) := by
  intro a b ha
  refine ⟨continuousOn_qf ha, 1, fun X hX => ?_⟩
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp [qf, Matrix.trace]
  have hP := specIn_posDef ha hX
  rw [abs_of_nonneg (qf_nonneg hP.1)]
  exact qf_le_one hP hd

/-- `d·qf X = m̂₂ / Z²` -/
theorem dqf_eq {X : Mat} (hX : X.IsHermitian) :
    (d : ℝ) * qf X = (Rqc.specSum (fun x => x ^ 2) X / d) / (Rqc.specSum id X / d) ^ 2 := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp [qf, Matrix.trace]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Rqc.specSum_pow hX 2, Rqc.specSum_id hX, pow_two X]
  unfold qf
  by_cases h0 : X.trace.re = 0
  · rw [h0]; simp
  field_simp

/-- **`E m̃₂(ρ_t) ≤ M₂(τ)`** at `z = 2/3`, `τ = κ t`. -/
theorem int_dqf_le (B : Mat) (hd : 16 ≤ d) (hB : IsUnit B.det)
    (htr : (Setting.stepMat B).trace.re = d) (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33)
    (t : ℕ) :
    ∫ V, (d : ℝ) * qf (Walk.X B t V) ∂Walk.P t ≤ M2cal d (Rqc.PowerSums.κ d (Setting.stepC B) * t) := by
  set τ := Rqc.PowerSums.κ d (Setting.stepC B) * t with hτdef
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hτ : 0 ≤ τ := by
    have hκ : 0 ≤ Rqc.PowerSums.κ d (Setting.stepC B) := by
      unfold Rqc.PowerSums.κ
      have : 0 ≤ (d : ℝ) ^ 2 - 1 := by nlinarith
      exact div_nonneg (mul_nonneg (by positivity) (Rqc.PowerSums.p2_nonneg _)) this
    exact mul_nonneg hκ (Nat.cast_nonneg t)
  have hqc : Continuous fun V => (d : ℝ) * qf (Walk.X B t V) :=
    continuous_const.mul ((WinReg_qf (d := d)).continuous_X hB t)
  have hm2i := Walk.integrable_of_continuous_path (Walk.continuous_m2 B hB t)
  have hZc : Continuous fun V => (Walk.Z B t V - 1) ^ 2 :=
    ((Walk.continuous_Z B hB t).sub continuous_const).pow 2
  have hZi := Walk.integrable_of_continuous_path hZc
  have hpt : ∀ V, (d : ℝ) * qf (Walk.X B t V)
      ≤ 2.25 * Walk.m2 B t V + (9 * d) * (Walk.Z B t V - 1) ^ 2 := fun V => by
    have hP := Walk.X_posDef B hB t V
    rw [dqf_eq hP.1, Walk.m2, Walk.Z]
    have hZ0 : 0 < Rqc.specSum id (Walk.X B t V) / d := by
      rw [Rqc.specSum_of_isHermitian hP.1]
      exact div_pos (Finset.sum_pos (fun j _ => hP.eigenvalues_pos j)
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) hd0
    have hm0 : 0 ≤ Rqc.specSum (fun x => x ^ 2) (Walk.X B t V) / d := by
      rw [Rqc.specSum_of_isHermitian hP.1]
      exact div_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) hd0.le
    have hD : (Rqc.specSum (fun x => x ^ 2) (Walk.X B t V) / d)
        / (Rqc.specSum id (Walk.X B t V) / d) ^ 2 ≤ d := by
      rw [← dqf_eq hP.1]
      have := qf_le_one hP (by omega)
      nlinarith
    have := mt2_split _ _ _ hZ0 hm0 hD
    linarith
  have i2 : Integrable (fun V => 2.25 * Walk.m2 B t V) (Walk.P t) := hm2i.const_mul _
  have i4 : Integrable (fun V => (9 * d) * (Walk.Z B t V - 1) ^ 2) (Walk.P t) := hZi.const_mul _
  have i24 : Integrable (fun V => 2.25 * Walk.m2 B t V + (9 * d) * (Walk.Z B t V - 1) ^ 2)
    (Walk.P t) := i2.add i4
  have hmono := integral_mono (Walk.integrable_of_continuous_path hqc) i24 hpt
  rw [integral_add i2 i4, integral_const_mul (2.25 : ℝ), integral_const_mul (9 * (d : ℝ))] at hmono
  have H := Rqc.HC.harishChandra d
  have hE2 := Em2_le B H (by omega) hB htr (by linarith) t
  have hZ := Rate2.intZsq_le B (by omega) hB htr (by linarith) t
  have hV := Vb_le_simple d τ (by linarith) hτ
  rw [← hτdef] at hE2 hZ
  have e1 : 0 < exp (τ / d) := exp_pos _
  have t4 : (9 * d) * ∫ V, (Walk.Z B t V - 1) ^ 2 ∂Walk.P t ≤ 4.5 * τ ^ 2 / d * exp (τ / d) := by
    calc (9 * d) * ∫ V, (Walk.Z B t V - 1) ^ 2 ∂Walk.P t
        ≤ (9 * d) * (τ ^ 2 / (2 * d ^ 2) * exp (τ / d)) :=
          mul_le_mul_of_nonneg_left (hZ.trans hV) (by positivity)
      _ = 4.5 * τ ^ 2 / d * exp (τ / d) := by field_simp; ring
  have hM : M2cal d τ = 2.25 * ((1 + τ) * exp (τ / d)) + 4.5 * τ ^ 2 / d * exp (τ / d) := by
    unfold M2cal; ring
  rw [hM]
  nlinarith

/-! ## Minkowski for `Λ₀` in `L²(Ω)` -/

theorem int_LamSq_le (B : Mat) (hB : IsUnit B.det) (hd : 0 < d) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) (t : ℕ) :
    ∫ V, LamSq ε (Walk.X B t V) ∂Walk.P t
      ≤ (1 + 2 * Real.sqrt (∫ V, Rqc.vnGradSq (Walk.X B t V) ∂Walk.P t)
          + Real.sqrt (∫ V, qf (Walk.X B t V) ∂Walk.P t)
          + Real.log ((1 + ε) / (1 - ε)) * Real.sqrt (∫ V, (d : ℝ) * qf (Walk.X B t V) ∂Walk.P t))
          ^ 2 := by
  set δ := Real.log ((1 + ε) / (1 - ε)) with hδdef
  have hδ : 0 ≤ δ := (r_facts hε0 hε1).2.2
  set g : (Fin t → Rqc.UG d) → ℝ := fun V => Rqc.vnGradSq (Walk.X B t V)
  set q : (Fin t → Rqc.UG d) → ℝ := fun V => qf (Walk.X B t V)
  have hgc : Continuous g := (WinReg_Gm (d := d)).continuous_X hB t
  have hqc : Continuous q := (WinReg_qf (d := d)).continuous_X hB t
  have hg0 : ∀ V, 0 ≤ g V := fun V => Gm_nonneg _
  have hq0 : ∀ V, 0 ≤ q V := fun V => qf_nonneg (Walk.X_posDef B hB t V).1
  have hq1 : ∀ V, q V ≤ 1 := fun V => qf_le_one (Walk.X_posDef B hB t V) hd
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have Ig := Walk.integrable_of_continuous_path hgc
  have Iq := Walk.integrable_of_continuous_path hqc
  have Ig0 : 0 ≤ ∫ V, g V ∂Walk.P t := integral_nonneg hg0
  have Iq0 : 0 ≤ ∫ V, q V ∂Walk.P t := integral_nonneg hq0
  have Idq0 : 0 ≤ ∫ V, (d : ℝ) * q V ∂Walk.P t := integral_nonneg fun V => by
    have := hq0 V; positivity
  let y : Fin 4 → (Fin t → Rqc.UG d) → ℝ := fun i V =>
    ![1, 2 * (Real.sqrt (g V) * Real.sqrt (q V)), Real.sqrt (q V),
      δ * Real.sqrt ((d : ℝ) * q V)] i
  let τ : Fin 4 → ℝ := ![1, 2 * Real.sqrt (∫ V, g V ∂Walk.P t),
    Real.sqrt (∫ V, q V ∂Walk.P t), δ * Real.sqrt (∫ V, (d : ℝ) * q V ∂Walk.P t)]
  have key := mink_gen (Walk.P t) (Finset.univ : Finset (Fin 4)) y τ
    (fun i _ => by fin_cases i <;> simp [τ] <;> positivity)
    (fun i _ => by
      fin_cases i
      · simp [y]
      · exact Walk.integrable_of_continuous_path
          ((continuous_const.mul ((hgc.sqrt).mul (hqc.sqrt))).pow 2)
      · exact Walk.integrable_of_continuous_path ((hqc.sqrt).pow 2)
      · exact Walk.integrable_of_continuous_path
          ((continuous_const.mul ((continuous_const.mul hqc).sqrt)).pow 2))
    (fun i _ => by
      fin_cases i
      · simp [y, τ]
      · show ∫ V, (2 * (Real.sqrt (g V) * Real.sqrt (q V))) ^ 2 ∂Walk.P t
          ≤ (2 * Real.sqrt (∫ V, g V ∂Walk.P t)) ^ 2
        have e : ∀ V, (2 * (Real.sqrt (g V) * Real.sqrt (q V))) ^ 2 = 4 * (g V * q V) := fun V => by
          rw [mul_pow, mul_pow, Real.sq_sqrt (hg0 V), Real.sq_sqrt (hq0 V)]; ring
        simp_rw [e]
        rw [mul_pow, Real.sq_sqrt Ig0, integral_const_mul]
        have : ∫ V, g V * q V ∂Walk.P t ≤ ∫ V, g V ∂Walk.P t :=
          integral_mono (Walk.integrable_of_continuous_path (hgc.mul hqc)) Ig fun V => by
            have := mul_le_mul_of_nonneg_left (hq1 V) (hg0 V); simpa using this
        linarith
      · show ∫ V, Real.sqrt (q V) ^ 2 ∂Walk.P t ≤ Real.sqrt (∫ V, q V ∂Walk.P t) ^ 2
        simp_rw [Real.sq_sqrt (hq0 _)]
        rw [Real.sq_sqrt Iq0]
      · show ∫ V, (δ * Real.sqrt ((d : ℝ) * q V)) ^ 2 ∂Walk.P t
          ≤ (δ * Real.sqrt (∫ V, (d : ℝ) * q V ∂Walk.P t)) ^ 2
        have e : ∀ V, (δ * Real.sqrt ((d : ℝ) * q V)) ^ 2 = δ ^ 2 * ((d : ℝ) * q V) := fun V => by
          rw [mul_pow, Real.sq_sqrt (by have := hq0 V; positivity)]
        simp_rw [e]
        rw [integral_const_mul, mul_pow, Real.sq_sqrt Idq0])
    (fun V => LamSq ε (Walk.X B t V)) (fun V => sq_nonneg _)
    (fun V => by
      simp only [Fin.sum_univ_four, y, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
      unfold LamSq Lam0
      apply le_of_eq
      congr 1
      ring)
  simpa [Fin.sum_univ_four, τ] using key

/-! ## Summing the steps -/

theorem Pk_nonneg {f : Mat → ℝ} (hf : WinReg f) (hf0 : ∀ X : Mat, X.PosDef → 0 ≤ f X)
    {B : Mat} (hB : IsUnit B.det) (k : ℕ) {Y : Mat} (hY : Y.PosDef) : 0 ≤ Pk B f k Y := by
  rw [Pk_eq_integral hf hB k hY]
  exact integral_nonneg fun V => hf0 _ (push_posDef hB k V hY)

theorem mink_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (a b : Ω → ℝ)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x) (ha : Integrable a μ) (hb : Integrable b μ) :
    ∫ x, (Real.sqrt (a x) + Real.sqrt (b x)) ^ 2 ∂μ
      ≤ (Real.sqrt (∫ x, a x ∂μ) + Real.sqrt (∫ x, b x ∂μ)) ^ 2 := by
  have Ia : 0 ≤ ∫ x, a x ∂μ := integral_nonneg ha0
  have Ib : 0 ≤ ∫ x, b x ∂μ := integral_nonneg hb0
  have key := mink_gen μ (Finset.univ : Finset (Fin 2))
    (fun i x => ![Real.sqrt (a x), Real.sqrt (b x)] i)
    ![Real.sqrt (∫ x, a x ∂μ), Real.sqrt (∫ x, b x ∂μ)]
    (fun i _ => by fin_cases i <;> simp <;> positivity)
    (fun i _ => by
      fin_cases i
      · show Integrable (fun x => Real.sqrt (a x) ^ 2) μ
        simp_rw [Real.sq_sqrt (ha0 _)]; exact ha
      · show Integrable (fun x => Real.sqrt (b x) ^ 2) μ
        simp_rw [Real.sq_sqrt (hb0 _)]; exact hb)
    (fun i _ => by
      fin_cases i
      · show ∫ x, Real.sqrt (a x) ^ 2 ∂μ ≤ Real.sqrt (∫ x, a x ∂μ) ^ 2
        simp_rw [Real.sq_sqrt (ha0 _)]; rw [Real.sq_sqrt Ia]
      · show ∫ x, Real.sqrt (b x) ^ 2 ∂μ ≤ Real.sqrt (∫ x, b x ∂μ) ^ 2
        simp_rw [Real.sq_sqrt (hb0 _)]; rw [Real.sq_sqrt Ib])
    (fun x => (Real.sqrt (a x) + Real.sqrt (b x)) ^ 2) (fun x => sq_nonneg _)
    (fun x => by simp [Fin.sum_univ_two])
  simpa [Fin.sum_univ_two] using key

section steps

variable {B C : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ}
variable (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hC : Cᴴ = C)
    (hup : (ε • (1 : Matrix (Fin d) (Fin d) ℂ) - C).PosSemidef)
    (hlo : (ε • (1 : Matrix (Fin d) (Fin d) ℂ) + C).PosSemidef)
include hε0 hε1 hC hup hlo

/-- **Sum over the steps**: `Var S_t ≤ t (√(P E Gm(X_{t-1})) + √(K E LamSq(X_{t-1})))²`,
`P = p₂/(d²−1)`, `K = 8ε²/d · P (1-ε)⁻⁴`. -/
theorem pvar_le_steps (hd : 2 ≤ d) (hBB : B * Bᴴ = 1 + C) (hC0 : C.trace = 0) (t : ℕ) :
    pvar t (Rqc.vnEntropy ∘ Walk.X B t)
      ≤ t * (Real.sqrt ((C * C).trace.re / ((d : ℝ) ^ 2 - 1)
              * ∫ V, Rqc.vnGradSq (Walk.X B (t - 1) V) ∂Walk.P (t - 1))
          + Real.sqrt (8 * ε ^ 2 / d * ((C * C).trace.re / ((d : ℝ) ^ 2 - 1)) * (1 - ε)⁻¹ ^ 4
              * ∫ V, LamSq ε (Walk.X B (t - 1) V) ∂Walk.P (t - 1))) ^ 2 := by
  have hB := isUnit_det_of_BB hε1 hBB hlo
  rw [var_telescope_W WinReg_Sm hB t]
  set P := (C * C).trace.re / ((d : ℝ) ^ 2 - 1) with hPdef
  set K := 8 * ε ^ 2 / d * P * (1 - ε)⁻¹ ^ 4 with hKdef
  have hP0 : 0 ≤ P := by
    have h := Rqc.trace_conjTranspose_mul_self_eq C
    rw [hC] at h
    have hd1 : (0 : ℝ) ≤ (d : ℝ) ^ 2 - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    rw [hPdef, h, Complex.ofReal_re]; exact div_nonneg (Rqc.frobSq_nonneg _) hd1
  have hK0 : 0 ≤ K := by
    have : 0 < 1 - ε := by linarith
    rw [hKdef]; positivity
  have hterm : ∀ j ∈ Finset.range t,
      ∫ V, cvar B (Pk B Rqc.vnEntropy (t - 1 - j)) (Walk.X B j V) ∂Walk.P j
        ≤ (Real.sqrt (P * ∫ V, Rqc.vnGradSq (Walk.X B (t - 1) V) ∂Walk.P (t - 1))
          + Real.sqrt (K * ∫ V, LamSq ε (Walk.X B (t - 1) V) ∂Walk.P (t - 1))) ^ 2 := by
    intro j hj
    have hj' : j < t := Finset.mem_range.mp hj
    set s := t - 1 - j with hs
    have hjs : j + s = t - 1 := by omega
    have hcont1 : Continuous fun V => cvar B (Pk B Rqc.vnEntropy s) (Walk.X B j V) := by
      have hw : WinReg (cvar B (Pk B Rqc.vnEntropy s)) :=
        ((WinReg_Sm.Pkstep hB _).sq.P1step hB).sub ((WinReg_Sm.Pkstep hB _).P1step hB).sq
      exact hw.continuous_X hB j
    have hAc : Continuous fun V => P * Pk B Rqc.vnGradSq s (Walk.X B j V) :=
      continuous_const.mul (((WinReg_Gm (d := d)).Pkstep hB s).continuous_X hB j)
    have hLc : Continuous fun V => K * Pk B (LamSq ε) s (Walk.X B j V) :=
      continuous_const.mul (((WinReg_LamSq (d := d) ε).Pkstep hB s).continuous_X hB j)
    have hA0 : ∀ V, 0 ≤ P * Pk B Rqc.vnGradSq s (Walk.X B j V) := fun V =>
      mul_nonneg hP0 (Pk_nonneg WinReg_Gm (fun X _ => Gm_nonneg X) hB s (Walk.X_posDef B hB j V))
    have hL0 : ∀ V, 0 ≤ K * Pk B (LamSq ε) s (Walk.X B j V) := fun V =>
      mul_nonneg hK0 (Pk_nonneg (WinReg_LamSq ε) (fun X _ => sq_nonneg _) hB s
        (Walk.X_posDef B hB j V))
    have hsq : Continuous fun V => (Real.sqrt (P * Pk B Rqc.vnGradSq s (Walk.X B j V))
        + Real.sqrt (K * Pk B (LamSq ε) s (Walk.X B j V))) ^ 2 :=
      ((hAc.sqrt).add (hLc.sqrt)).pow 2
    calc ∫ V, cvar B (Pk B Rqc.vnEntropy s) (Walk.X B j V) ∂Walk.P j
        ≤ ∫ V, (Real.sqrt (P * Pk B Rqc.vnGradSq s (Walk.X B j V))
            + Real.sqrt (K * Pk B (LamSq ε) s (Walk.X B j V))) ^ 2 ∂Walk.P j :=
          integral_mono (Walk.integrable_of_continuous_path hcont1)
            (Walk.integrable_of_continuous_path hsq) fun V =>
            cvar_step_le hε0 hε1 hC hup hlo hd hBB hC0 (Walk.X_posDef B hB j V) s
      _ ≤ (Real.sqrt (∫ V, P * Pk B Rqc.vnGradSq s (Walk.X B j V) ∂Walk.P j)
            + Real.sqrt (∫ V, K * Pk B (LamSq ε) s (Walk.X B j V) ∂Walk.P j)) ^ 2 :=
          mink_two _ _ _ hA0 hL0 (Walk.integrable_of_continuous_path hAc)
            (Walk.integrable_of_continuous_path hLc)
      _ = _ := by
          rw [integral_const_mul, integral_const_mul, ← tower_W WinReg_Gm hB,
            ← tower_W (WinReg_LamSq ε) hB, hjs]
  calc ∑ j ∈ Finset.range t, ∫ V, cvar B (Pk B Rqc.vnEntropy (t - 1 - j)) (Walk.X B j V) ∂Walk.P j
      ≤ ∑ _j ∈ Finset.range t, (Real.sqrt (P * ∫ V, Rqc.vnGradSq (Walk.X B (t - 1) V) ∂Walk.P (t - 1))
          + Real.sqrt (K * ∫ V, LamSq ε (Walk.X B (t - 1) V) ∂Walk.P (t - 1))) ^ 2 :=
        Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end steps

/-! ## Glue: `p₂` and `tr C` for `C = B Bᴴ − 1` -/

theorem p2_eq_trace (B : Mat) :
    ((B * Bᴴ - 1) * (B * Bᴴ - 1)).trace.re = Rqc.PowerSums.p (Setting.stepC B) 2 := by
  have hA := Setting.stepMat_isHermitian B
  have e : (B * Bᴴ - 1) * (B * Bᴴ - 1) = B * Bᴴ * (B * Bᴴ) - (2 : ℂ) • (B * Bᴴ) + 1 := by
    rw [two_smul]; noncomm_ring
  have e1 : (B * Bᴴ * (B * Bᴴ)).trace = (Bᴴ * B * (Bᴴ * B)).trace := by
    rw [show B * Bᴴ * (B * Bᴴ) = B * (Bᴴ * B * Bᴴ) by simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e2 : (B * Bᴴ).trace = (Bᴴ * B).trace := trace_mul_comm _ _
  rw [e, trace_add, trace_sub, trace_smul, e1, e2, trace_one, Fintype.card_fin]
  unfold Rqc.PowerSums.p Setting.stepC Setting.stepEig
  have h1 := trace_sq_eq_specSum hA
  have h2 := trace_eq_specSum hA
  simp only [Setting.stepMat] at h1 h2
  simp only [Complex.add_re, Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im]
  rw [h1, h2]
  have : ∀ i, ((Setting.stepMat_isHermitian B).eigenvalues i - 1) ^ 2
      = (Setting.stepMat_isHermitian B).eigenvalues i ^ 2
        - 2 * (Setting.stepMat_isHermitian B).eigenvalues i + 1 := fun i => by ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

theorem trace_C_zero (B : Mat) (htr : (Bᴴ * B).trace.re = d) : (B * Bᴴ - 1).trace = 0 := by
  have h := Rqc.trace_conjTranspose_mul_self_eq B
  rw [trace_sub, trace_mul_comm, h, trace_one, Fintype.card_fin]
  rw [h, Complex.ofReal_re] at htr
  rw [htr]; push_cast; ring

/-! ## The real-variable combination -/

theorem combine_real (d t P IG IL Iq ε : ℝ) (hd : 0 < d) (ht : 0 ≤ t) (hP : 0 ≤ P)
    (hIG : 0 ≤ IG) (hIq : 0 ≤ Iq) (hIL0 : 0 ≤ IL) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33)
    (hIL : IL ≤ (1 + 2 * Real.sqrt IG + Real.sqrt Iq
      + deltaEps ε * Real.sqrt (d * Iq)) ^ 2) :
    t * (Real.sqrt (P * IG) + Real.sqrt (8 * ε ^ 2 / d * P * (1 - ε)⁻¹ ^ 4 * IL)) ^ 2
      ≤ interBound' d (d * t * P) ε (d * IG) (d * Iq) := by
  have h1 : 0 < 1 - ε := by linarith
  have hδ := deltaEps_nonneg hε0 hε
  set L0 := 1 + 2 * Real.sqrt IG + Real.sqrt Iq + deltaEps ε * Real.sqrt (d * Iq) with hL0
  have hL00 : 0 ≤ L0 := by positivity
  have hsIL : Real.sqrt IL ≤ L0 := by
    rw [Real.sqrt_le_left hL00]; exact hIL
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hb : 0 ≤ bEps ε := by unfold bEps; positivity
  -- `Lam' = bEps · L0`
  have hLam : Lam' d ε (d * IG) (d * Iq) = bEps ε * L0 := by
    unfold Lam'
    rw [hL0, show d * IG / d = IG by field_simp, Real.sqrt_mul hd.le Iq]
    congr 1
    field_simp
    ring
  -- the two square roots
  have ha : Real.sqrt (P * IG) = Real.sqrt P / Real.sqrt d * (Real.sqrt d * Real.sqrt IG) := by
    rw [Real.sqrt_mul hP]; field_simp
  have hbq : Real.sqrt (8 * ε ^ 2 / d * P * (1 - ε)⁻¹ ^ 4 * IL)
      = Real.sqrt P / Real.sqrt d * (Real.sqrt 8 * ε * bEps ε * Real.sqrt IL) := by
    have hnn : 0 ≤ Real.sqrt P / Real.sqrt d * (Real.sqrt 8 * ε * bEps ε * Real.sqrt IL) := by
      positivity
    rw [← Real.sqrt_sq hnn]
    congr 1
    rw [mul_pow, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hP, Real.sq_sqrt hd.le,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8), Real.sq_sqrt hIL0]
    unfold bEps
    field_simp
  rw [ha, hbq, ← mul_add, mul_pow, div_pow, Real.sq_sqrt hP, Real.sq_sqrt hd.le]
  unfold interBound'
  rw [hLam, Real.sqrt_mul hd.le IG]
  have hX0 : 0 ≤ Real.sqrt d * Real.sqrt IG + Real.sqrt 8 * ε * bEps ε * Real.sqrt IL := by
    positivity
  have hX : Real.sqrt d * Real.sqrt IG + Real.sqrt 8 * ε * bEps ε * Real.sqrt IL
      ≤ Real.sqrt d * Real.sqrt IG + Real.sqrt 8 * ε * (bEps ε * L0) := by
    have : Real.sqrt 8 * ε * bEps ε * Real.sqrt IL ≤ Real.sqrt 8 * ε * bEps ε * L0 :=
      mul_le_mul_of_nonneg_left hsIL (by positivity)
    linarith
  have hX2 := pow_le_pow_left₀ hX0 hX 2
  have e : d * t * P / d ^ 2 = t * (P / d) := by field_simp
  rw [e, mul_assoc t]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (div_nonneg hP hd.le)) ht
  convert hX2 using 3

/-! ## The main theorem -/

/-- **θ-free variance bound** (`route2_alt.tex`, Theorem `final`, constant `3`): for
`tr BᴴB = d`, `d ≥ 16`, `ε ≤ 1/33` and every `t`, with `τ = κ t`,
`Var S_t ≤ τ(1+τ)/d² e^{3τ/d} [14.34 + 4.5 log²(1+τ) + 4.5 Ḡ_d τ/d] (1+3ε)²`. -/
theorem var_S_route2 (hd : 16 ≤ d) (B : Mat)
    (htr : (Bᴴ * B).trace.re = d) (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (t : ℕ) :
    pvar t (Rqc.vnEntropy ∘ Walk.X B t) ≤
      finalBound d (Pointwise.Gbar d) (Rqc.PowerSums.κ d (Setting.stepC B) * t)
        (Rqc.PowerSums.ε (Setting.stepC B)) := by
  set ε := Rqc.PowerSums.ε (Setting.stepC B) with hεdef
  have hd0 : 0 < d := by omega
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hε0 : 0 ≤ ε := norm_nonneg _
  have hε1 : ε < 1 := by linarith
  have heig : ∀ i, |(isHermitian_conjTranspose_mul_self B).eigenvalues i - 1| ≤ ε := fun i => by
    have h := norm_le_pi_norm (Setting.stepC B) i
    rwa [Real.norm_eq_abs] at h
  have heig' : ∀ i, 1 - ε ≤ (isHermitian_conjTranspose_mul_self B).eigenvalues i ∧
      (isHermitian_conjTranspose_mul_self B).eigenvalues i ≤ 1 + ε := fun i => by
    have := abs_le.mp (heig i); constructor <;> linarith
  have hlo1 : 0 < 1 - ε := by linarith
  have hB : IsUnit B.det := by
    have hApd : (Bᴴ * B).PosDef := by
      have e : Bᴴ * B = (1 - ε) • (1 : Mat) + (Bᴴ * B - (1 - ε) • (1 : Mat)) := by abel
      rw [e]
      exact (PosDef.one.smul hlo1).add_posSemidef
        (psd_sub_of_eig_ge (isHermitian_conjTranspose_mul_self B) fun i => (heig' i).1)
    have hdet := hApd.det_pos
    rw [det_mul, det_conjTranspose] at hdet
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h0, mul_zero] at hdet
    exact lt_irrefl _ hdet
  set C : Mat := B * Bᴴ - 1 with hCdef
  have hBB : B * Bᴴ = 1 + C := by rw [hCdef]; abel
  have hC : Cᴴ = C := by
    rw [hCdef, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  have hH' := isHermitian_mul_conjTranspose_self B
  have heigBB : ∀ i, 1 - ε ≤ hH'.eigenvalues i ∧ hH'.eigenvalues i ≤ 1 + ε := fun i => by
    rw [eig_mul_conj_eq B]; exact heig' i
  have hup : (ε • (1 : Mat) - C).PosSemidef := by
    have e : ε • (1 : Mat) - C = (1 + ε) • (1 : Mat) - B * Bᴴ := by
      rw [hCdef, add_smul, one_smul]; abel
    rw [e]; exact psd_sub_of_eig_le hH' fun i => (heigBB i).2
  have hlw : (ε • (1 : Mat) + C).PosSemidef := by
    have e : ε • (1 : Mat) + C = B * Bᴴ - (1 - ε) • (1 : Mat) := by
      rw [hCdef, sub_smul, one_smul]; abel
    rw [e]; exact psd_sub_of_eig_ge hH' fun i => (heigBB i).1
  have hC0 : C.trace = 0 := trace_C_zero B htr
  have hp2 : (C * C).trace.re = Rqc.PowerSums.p (Setting.stepC B) 2 := p2_eq_trace B
  have htrS : (Setting.stepMat B).trace.re = d := htr
  -- the steps
  have hS := pvar_le_steps hε0 hε1 hC hup hlw (by omega) hBB hC0 t
  set P := (C * C).trace.re / ((d : ℝ) ^ 2 - 1) with hPdef
  set IG := ∫ V, Rqc.vnGradSq (Walk.X B (t - 1) V) ∂Walk.P (t - 1) with hIG
  set IL := ∫ V, LamSq ε (Walk.X B (t - 1) V) ∂Walk.P (t - 1) with hIL
  set Iq := ∫ V, qf (Walk.X B (t - 1) V) ∂Walk.P (t - 1) with hIq
  have hP0 : 0 ≤ P := by
    have h := Rqc.trace_conjTranspose_mul_self_eq C
    rw [hC] at h
    have hd1 : (0 : ℝ) ≤ (d : ℝ) ^ 2 - 1 := by nlinarith
    rw [hPdef, h, Complex.ofReal_re]; exact div_nonneg (Rqc.frobSq_nonneg _) hd1
  have hIG0 : 0 ≤ IG := integral_nonneg fun V => Gm_nonneg _
  have hIq0 : 0 ≤ Iq := integral_nonneg fun V => qf_nonneg (Walk.X_posDef B hB _ V).1
  have hIL0 : 0 ≤ IL := integral_nonneg fun V => sq_nonneg _
  have hLam := int_LamSq_le B hB hd0 hε0 hε1 (t - 1)
  rw [integral_const_mul] at hLam
  have hdel : Real.log ((1 + ε) / (1 - ε)) = deltaEps ε := rfl
  rw [hdel] at hLam
  have hcomb := combine_real d t P IG IL Iq ε hdpos (Nat.cast_nonneg t) hP0 hIG0 hIq0 hIL0 hε0 hε
    hLam
  -- `τ = d t P = κ t`
  have hτ : (d : ℝ) * t * P = Rqc.PowerSums.κ d (Setting.stepC B) * t := by
    rw [hPdef, hp2]; unfold Rqc.PowerSums.κ; ring
  rw [hτ] at hcomb
  set τ := Rqc.PowerSums.κ d (Setting.stepC B) * t with hτdef
  have hκ : 0 ≤ Rqc.PowerSums.κ d (Setting.stepC B) := by
    unfold Rqc.PowerSums.κ
    have : 0 ≤ (d : ℝ) ^ 2 - 1 := by nlinarith
    exact div_nonneg (mul_nonneg (by positivity) (Rqc.PowerSums.p2_nonneg _)) this
  have hτ0 : 0 ≤ τ := mul_nonneg hκ (Nat.cast_nonneg t)
  have hτ' : Rqc.PowerSums.κ d (Setting.stepC B) * ((t - 1 : ℕ) : ℝ) ≤ τ :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le t 1)) hκ
  have hτ'0 : 0 ≤ Rqc.PowerSums.κ d (Setting.stepC B) * ((t - 1 : ℕ) : ℝ) :=
    mul_nonneg hκ (Nat.cast_nonneg _)
  have hGb2 := Gbar_ge_two hd
  have hg : d * IG ≤ Gcal d (Pointwise.Gbar d) τ :=
    (dint_Gm_le_23 B hd hB htrS hε (t - 1)).trans
      (Gcal_mono d _ _ _ hdpos (by linarith) hτ'0 hτ')
  have hm : d * Iq ≤ M2cal d τ := by
    have h := int_dqf_le B hd hB htrS hε (t - 1)
    rw [integral_const_mul] at h
    exact h.trans (M2cal_mono d _ _ hdpos hτ'0 hτ')
  calc pvar t (Rqc.vnEntropy ∘ Walk.X B t) ≤ _ := hS
    _ ≤ interBound' d τ ε (d * IG) (d * Iq) := hcomb
    _ ≤ finalBound d (Pointwise.Gbar d) τ ε :=
        route2_scalar' d _ τ ε _ _ hdR hτ0 hε0 hε hGb2 hg hm

end Route2

#print axioms Route2.var_S_route2
