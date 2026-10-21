import RqcLean.Haar.Basic
import RqcLean.Haar.Poincare.Coupling
import RqcLean.Haar.Poincare.Mollifier
import RqcLean.Haar.Poincare.Path
import RqcLean.Haar.Poincare.ShortLog
import RqcLean.Matrix.Frobenius
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Path gradients of the mollifications

For continuous `g, Γ` with `g` phase invariant and `Γ` an upper gradient of `g` (the clause of
`Rqc.PoincareU`), the mollification `gSm g n` has a path gradient `ΦSm g n`
(`PathGrad (gSm g n) (ΦSm g n)`) with `tr (ΦSm g n U)² ≤ (ΓSm Γ n U)²`.

* `gSm g n U = ∫ κn n (V U⁻¹) g V dV` (right invariance); along `U e^{iθK}` only the kernel moves,
  and it is differentiated under the integral (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`).
* `ΨSm g n U = ∫ cSm g n U V • (−i Uᴴ V) dV` (entrywise), `ΦSm = (Ψ + Ψᴴ)/2`.
* The gradient bound comes from `ug_path` at the points `W U`, integrated against `κn n W`.

Consequence: `Rqc.Poincare.var_le_of_upperGrad`: `Var g ≤ (2/d) ∫ Γ²` for `2 ≤ d`.

Part 5 of the Poincaré inequality on `U(d)`; all declarations are in the namespace `Rqc.Poincare`.
-/

open MeasureTheory Matrix Set Filter Topology

noncomputable section

namespace Rqc.Poincare

variable {d : ℕ}

local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## Algebraic preliminaries -/

theorem coe_inv_UG (U : UG d) : ((U⁻¹ : UG d) : 𝕄) = star (U : 𝕄) := by
  rw [← Unitary.star_eq_inv, Unitary.coe_star]

theorem star_exp_path {K : 𝕄} (hK : K.IsHermitian) (θ : ℝ) :
    star (NormedSpace.exp ((θ : ℂ) • (Complex.I • K))) =
      NormedSpace.exp (((-θ : ℝ) : ℂ) • (Complex.I • K)) := by
  have hs : star ((θ : ℂ) • (Complex.I • K)) = ((-θ : ℝ) : ℂ) • (Complex.I • K) := by
    have : star K = K := hK
    simp [star_smul, this, smul_neg]
  rw [← hs, star_eq_conjTranspose, star_eq_conjTranspose]
  exact (Matrix.exp_conjTranspose _).symm

/-- `V (U e^{iθK})⁻¹ = (V e^{−iθK}) Uᴴ` -/
theorem mul_inv_pathUG (V U : UG d) {K : 𝕄} (hK : K.IsHermitian) (θ : ℝ) :
    ((V * (pathUG U hK θ)⁻¹ : UG d) : 𝕄) = pathU (V : 𝕄) K (-θ) * star (U : 𝕄) := by
  rw [Submonoid.coe_mul, coe_inv_UG, coe_pathUG]
  unfold pathU
  rw [star_mul, star_exp_path hK, Matrix.mul_assoc]

theorem mul_pathUG (W U : UG d) {K : 𝕄} (hK : K.IsHermitian) (s : ℝ) :
    W * pathUG U hK s = pathUG (W * U) hK s := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, coe_pathUG, coe_pathUG, Submonoid.coe_mul]
  unfold pathU
  rw [Matrix.mul_assoc]

/-- `gSm g n U = ∫ κn n (V U⁻¹) g V dV` -/
theorem gSm_eq (g : UG d → ℝ) (n : ℕ) (U : UG d) :
    gSm g n U = ∫ V, κn n (V * U⁻¹) * g V ∂haarU := by
  unfold gSm
  have := integral_mul_right_eq_self (μ := haarU) (fun V : UG d => κn n (V * U⁻¹) * g V) U
  rw [← this]
  simp only [mul_inv_cancel_right]

/-! ## The kernel along a path -/

/-- `Re tr (V e^{−iθK} Uᴴ)` -/
def trP (U V : UG d) (K : 𝕄) (θ : ℝ) : ℝ := (pathU (V : 𝕄) K (-θ) * star (U : 𝕄)).trace.re

/-- its `θ`-derivative -/
def trP' (U V : UG d) (K : 𝕄) (θ : ℝ) : ℝ :=
  ((-(pathU (V : 𝕄) K (-θ) * (Complex.I • K))) * star (U : 𝕄)).trace.re

theorem continuous_trP (U : UG d) (K : 𝕄) :
    Continuous fun p : ℝ × UG d => trP U p.2 K p.1 := by
  unfold trP
  have h : Continuous fun p : ℝ × UG d => pathU ((p.2 : UG d) : 𝕄) K (-p.1) :=
    (continuous_pathU K).comp (continuous_fst.neg.prodMk (continuous_coe.comp continuous_snd))
  exact Complex.continuous_re.comp ((h.mul continuous_const).matrix_trace)

theorem continuous_trP' (U : UG d) (K : 𝕄) :
    Continuous fun p : ℝ × UG d => trP' U p.2 K p.1 := by
  unfold trP'
  have h : Continuous fun p : ℝ × UG d => pathU ((p.2 : UG d) : 𝕄) K (-p.1) :=
    (continuous_pathU K).comp (continuous_fst.neg.prodMk (continuous_coe.comp continuous_snd))
  exact Complex.continuous_re.comp
    ((((h.mul continuous_const).neg).mul continuous_const).matrix_trace)

section deriv

open scoped Matrix.Norms.Operator

/-- `X ↦ Re tr X` as a continuous `ℝ`-linear map -/
def reTrCLM : 𝕄 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (Complex.reLm.comp ((Matrix.traceLinearMap (Fin d) ℂ ℂ).restrictScalars ℝ))

theorem reTrCLM_apply (X : 𝕄) : reTrCLM X = X.trace.re := rfl

theorem hasDerivAt_trP (U V : UG d) (K : 𝕄) (θ : ℝ) :
    HasDerivAt (trP U V K) (trP' U V K θ) θ := by
  have h1 : HasDerivAt (fun t : ℝ => pathU (V : 𝕄) K (-t))
      ((-1 : ℝ) • (pathU (V : 𝕄) K (-θ) * (Complex.I • K))) θ :=
    (hasDerivAt_pathU (V : 𝕄) K (-θ)).scomp θ (hasDerivAt_neg θ)
  have h2 := (h1.mul_const (star (U : 𝕄)))
  have h3 := reTrCLM.hasFDerivAt.comp_hasDerivAt θ h2
  unfold trP trP'
  convert h3 using 1
  · rfl
  · change _ = (((-1 : ℝ) • (pathU (V : 𝕄) K (-θ) * (Complex.I • K))) * star (U : 𝕄)).trace.re
    rw [neg_one_smul]

end deriv

/-- the integrand `κn n (V (U e^{iθK})⁻¹) g V`, written through `trP` -/
def kF (g : UG d → ℝ) (n : ℕ) (U : UG d) (K : 𝕄) (θ : ℝ) (V : UG d) : ℝ :=
  ((1 + trP U V K θ / d) / 2) ^ n / Zn d n * g V

/-- its `θ`-derivative -/
def kF' (g : UG d → ℝ) (n : ℕ) (U : UG d) (K : 𝕄) (θ : ℝ) (V : UG d) : ℝ :=
  (n * ((1 + trP U V K θ / d) / 2) ^ (n - 1) * (trP' U V K θ / d / 2)) / Zn d n * g V

theorem kF_eq (g : UG d → ℝ) (n : ℕ) (U V : UG d) {K : 𝕄} (hK : K.IsHermitian) (θ : ℝ) :
    κn n (V * (pathUG U hK θ)⁻¹) * g V = kF g n U K θ V := by
  unfold kF κn phi trP
  rw [mul_inv_pathUG]

theorem hasDerivAt_kF (g : UG d → ℝ) (n : ℕ) (U V : UG d) (K : 𝕄) (θ : ℝ) :
    HasDerivAt (fun t => kF g n U K t V) (kF' g n U K θ V) θ := by
  have h := ((((hasDerivAt_trP U V K θ).div_const (d : ℝ)).const_add 1).div_const 2).pow n
  exact (h.div_const (Zn d n)).mul_const (g V)

theorem continuous_kF {g : UG d → ℝ} (hg : Continuous g) (n : ℕ) (U : UG d) (K : 𝕄) :
    Continuous fun p : ℝ × UG d => kF g n U K p.1 p.2 := by
  unfold kF
  have h1 := continuous_trP U K
  exact (((((h1.div_const (d : ℝ)).const_add 1).div_const 2).pow n).div_const _).mul
    (hg.comp continuous_snd)

theorem continuous_kF' {g : UG d → ℝ} (hg : Continuous g) (n : ℕ) (U : UG d) (K : 𝕄) :
    Continuous fun p : ℝ × UG d => kF' g n U K p.1 p.2 := by
  unfold kF'
  have h1 := continuous_trP U K
  have h2 := continuous_trP' U K
  exact (((continuous_const.mul ((((h1.div_const (d : ℝ)).const_add 1).div_const 2).pow _)).mul
    ((h2.div_const (d : ℝ)).div_const 2)).div_const _).mul (hg.comp continuous_snd)

/-- differentiation under the integral along `θ ↦ U e^{iθK}` -/
theorem hasDerivAt_gSm_path {g : UG d → ℝ} (hg : Continuous g) (n : ℕ) (U : UG d) {K : 𝕄}
    (hK : K.IsHermitian) :
    HasDerivAt (fun θ => gSm g n (pathUG U hK θ)) (∫ V, kF' g n U K 0 V ∂haarU) 0 := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod
    (isCompact_univ (X := UG d))).exists_bound_of_continuousOn
    (continuous_kF' hg n U K).continuousOn
  have hsec : ∀ θ : ℝ, Continuous fun V : UG d => (θ, V) := fun θ =>
    continuous_const.prodMk continuous_id
  have hs : Metric.closedBall (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.closedBall_mem_nhds 0 one_pos
  have hc : ∀ θ : ℝ, Continuous fun V => kF g n U K θ V := fun θ => by
    have h := (continuous_kF hg n U K).comp (hsec θ)
    exact h
  have hc' : Continuous fun V => kF' g n U K 0 V := by
    have h := (continuous_kF' hg n U K).comp (hsec 0)
    exact h
  have hmeas : ∀ᶠ θ in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun V => kF g n U K θ V) (haarU (d := d)) :=
    Eventually.of_forall fun θ => (hc θ).aestronglyMeasurable
  have hint : Integrable (fun V => kF g n U K 0 V) (haarU (d := d)) := integrable_haarU_of_continuous _ (hc 0)
  have hmeas' : AEStronglyMeasurable (fun V => kF' g n U K 0 V) (haarU (d := d)) :=
    hc'.aestronglyMeasurable
  have hbd : ∀ᵐ V ∂(haarU (d := d)), ∀ θ ∈ Metric.closedBall (0 : ℝ) 1,
      ‖kF' g n U K θ V‖ ≤ C :=
    ae_of_all _ fun V θ hθ => hC (θ, V) ⟨hθ, mem_univ _⟩
  have hdiff : ∀ᵐ V ∂(haarU (d := d)), ∀ θ ∈ Metric.closedBall (0 : ℝ) 1,
      HasDerivAt (fun t => kF g n U K t V) (kF' g n U K θ V) θ :=
    ae_of_all _ fun V θ _ => hasDerivAt_kF g n U V K θ
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas hint hmeas' hbd
    (integrable_const C) hdiff
  refine key.2.congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_)
  show gSm g n (pathUG U hK θ) = ∫ V, kF g n U K θ V ∂haarU
  rw [gSm_eq]
  exact integral_congr_ae (ae_of_all _ fun V => kF_eq g n U V hK θ)

/-! ## The gradient matrix -/

/-- the scalar weight `n φ(V U⁻¹)^{n−1} g V / (2 d Zn)` -/
def cSm (g : UG d → ℝ) (n : ℕ) (U V : UG d) : ℝ :=
  n * phi (V * U⁻¹) ^ (n - 1) / (2 * d * Zn d n) * g V

/-- the matrix `−i Uᴴ V` -/
def mF (U V : UG d) : 𝕄 := -Complex.I • (star (U : 𝕄) * (V : 𝕄))

/-- `Ψ U = ∫ cSm U V • mF U V dV` (entrywise) -/
def ΨSm (g : UG d → ℝ) (n : ℕ) (U : UG d) : 𝕄 :=
  Matrix.of fun i j => ∫ V, (cSm g n U V : ℂ) * mF U V i j ∂haarU

/-- the gradient: Hermitian part of `Ψ` -/
def ΦSm (g : UG d → ℝ) (n : ℕ) (U : UG d) : 𝕄 :=
  (1 / 2 : ℂ) • (ΨSm g n U + (ΨSm g n U)ᴴ)

theorem continuous_cSm {g : UG d → ℝ} (hg : Continuous g) (n : ℕ) :
    Continuous fun p : UG d × UG d => cSm g n p.1 p.2 := by
  unfold cSm
  have : Continuous fun p : UG d × UG d => phi (p.2 * p.1⁻¹) :=
    continuous_phi.comp (continuous_snd.mul continuous_fst.inv)
  exact ((continuous_const.mul (this.pow _)).div_const _).mul (hg.comp continuous_snd)

theorem continuous_mF_entry (i j : Fin d) :
    Continuous fun p : UG d × UG d => mF p.1 p.2 i j := by
  unfold mF
  have : Continuous fun p : UG d × UG d => -Complex.I • (star ((p.1 : UG d) : 𝕄) * ((p.2 : UG d) : 𝕄)) :=
    ((((continuous_coe.comp continuous_fst).star).mul
      (continuous_coe.comp continuous_snd))).const_smul (-Complex.I)
  exact this.matrix_elem i j

theorem integrable_cSm_entry {g : UG d → ℝ} (hg : Continuous g) (n : ℕ) (U : UG d) (i j : Fin d) :
    Integrable (fun V => (cSm g n U V : ℂ) * mF U V i j) haarU := by
  have hsec : Continuous fun V : UG d => (U, V) := continuous_const.prodMk continuous_id
  have h1 : Continuous fun V : UG d => cSm g n U V := by
    have h := (continuous_cSm hg n).comp hsec
    exact h
  have h2 : Continuous fun V : UG d => mF U V i j := by
    have h := (continuous_mF_entry i j).comp hsec
    exact h
  have hc : Continuous fun V : UG d => (cSm g n U V : ℂ) * mF U V i j :=
    (Complex.continuous_ofReal.comp h1).mul h2
  exact integrable_haarU_of_continuous _ hc

theorem ΨSm_apply (g : UG d → ℝ) (n : ℕ) (U : UG d) (i j : Fin d) :
    ΨSm g n U i j = ∫ V, (cSm g n U V : ℂ) * mF U V i j ∂haarU := rfl

theorem continuous_ΨSm {g : UG d → ℝ} (hg : Continuous g) (n : ℕ) : Continuous (ΨSm g n) := by
  refine continuous_matrix fun i j => ?_
  simp only [ΨSm_apply]
  have h := continuous_parametric_integral_of_continuous (μ := haarU (d := d))
    (f := fun (U V : UG d) => (cSm g n U V : ℂ) * mF U V i j) ?_ isCompact_univ
  · simp only [Measure.restrict_univ] at h; exact h
  · exact (Complex.continuous_ofReal.comp (continuous_cSm hg n)).mul (continuous_mF_entry i j)

theorem continuous_ΦSm {g : UG d → ℝ} (hg : Continuous g) (n : ℕ) : Continuous (ΦSm g n) := by
  unfold ΦSm
  have h := continuous_ΨSm hg n
  exact (h.add h.matrix_conjTranspose).const_smul (1 / 2 : ℂ)

theorem ΦSm_herm (g : UG d → ℝ) (n : ℕ) (U : UG d) : (ΦSm g n U).IsHermitian := by
  unfold ΦSm IsHermitian
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  congr 1
  simp

theorem re_trace_ΨSm_mul {g : UG d → ℝ} (hg : Continuous g) (n : ℕ) (U : UG d) (K : 𝕄) :
    (ΨSm g n U * K).trace.re = ∫ V, cSm g n U V * (mF U V * K).trace.re ∂haarU := by
  have e1 : (ΨSm g n U * K).trace = ∫ V, (cSm g n U V : ℂ) * (mF U V * K).trace ∂haarU := by
    have : ∀ V, (cSm g n U V : ℂ) * (mF U V * K).trace =
        ∑ i, ∑ j, (cSm g n U V : ℂ) * mF U V i j * K j i := by
      intro V
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    rw [integral_congr_ae (ae_of_all _ this), integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (integrable_cSm_entry hg n U i j).mul_const _]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (integrable_cSm_entry hg n U i j).mul_const _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const]
    rfl
  have hint : Integrable (fun V => (cSm g n U V : ℂ) * (mF U V * K).trace) haarU := by
    have : (fun V => (cSm g n U V : ℂ) * (mF U V * K).trace) =
        fun V => ∑ i, ∑ j, (cSm g n U V : ℂ) * mF U V i j * K j i := by
      funext V
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    rw [this]
    exact integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (integrable_cSm_entry hg n U i j).mul_const _
  rw [e1]
  have := integral_re (𝕜 := ℂ) hint
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at this
  exact this.symm

theorem re_trace_ΦSm_mul (g : UG d → ℝ) (n : ℕ) (U : UG d) {K : 𝕄} (hK : K.IsHermitian) :
    (ΦSm g n U * K).trace.re = (ΨSm g n U * K).trace.re := by
  set Ψ := ΨSm g n U
  have h1 : (Ψᴴ * K).trace = star ((Ψ * K).trace) := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hK.eq, Matrix.trace_mul_comm]
  unfold ΦSm
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, h1]
  simp
  ring

theorem kF'_zero (g : UG d → ℝ) (n : ℕ) (U V : UG d) (K : 𝕄) :
    kF' g n U K 0 V = cSm g n U V * (mF U V * K).trace.re := by
  have h0 : pathU (V : 𝕄) K (-0) = V := by rw [neg_zero, pathU_zero]
  have e1 : trP U V K 0 / d = 2 * phi (V * U⁻¹) - 1 := by
    unfold trP phi
    rw [h0, Submonoid.coe_mul, coe_inv_UG]
    ring
  have e2 : trP' U V K 0 = (mF U V * K).trace.re := by
    unfold trP' mF
    rw [h0, Matrix.trace_mul_comm, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_smul,
      ← Matrix.mul_assoc, neg_smul, Matrix.neg_mul, Matrix.smul_mul]
  unfold kF' cSm
  rw [e1, e2]
  ring

/-- the directional derivative of `gSm g n` along `U e^{iθK}` at `0` is `Re tr (ΦSm U · K)` -/
theorem hasDerivAt_gSm {g : UG d → ℝ} (hg : Continuous g) (n : ℕ) (U : UG d) {K : 𝕄}
    (hK : K.IsHermitian) :
    HasDerivAt (fun θ => gSm g n (pathUG U hK θ)) ((ΦSm g n U * K).trace.re) 0 := by
  have h := hasDerivAt_gSm_path hg n U hK
  rwa [integral_congr_ae (ae_of_all _ fun V => kF'_zero g n U V K),
    ← re_trace_ΨSm_mul hg n U K, ← re_trace_ΦSm_mul g n U hK] at h

/-! ## Trace zero from phase invariance -/

theorem pathU_one (U : 𝕄) (θ : ℝ) :
    pathU U (1 : 𝕄) θ = Complex.exp (θ * Complex.I) • U := by
  have e1 : (θ : ℂ) • (Complex.I • (1 : 𝕄)) = diagonal (fun _ => (θ : ℂ) * Complex.I) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h, one_apply_ne h]
  have e2 : NormedSpace.exp (diagonal (fun _ : Fin d => (θ : ℂ) * Complex.I)) =
      diagonal (fun _ => Complex.exp (θ * Complex.I)) := by
    rw [Matrix.exp_diagonal, Pi.exp_def]
    congr 1
    funext i
    rw [Complex.exp_eq_exp_ℂ]
  have e3 : diagonal (fun _ : Fin d => Complex.exp (θ * Complex.I)) =
      Complex.exp (θ * Complex.I) • (1 : 𝕄) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h, one_apply_ne h]
  unfold pathU
  rw [e1, e2, e3, Matrix.mul_smul, Matrix.mul_one]

theorem ΦSm_trace {g : UG d → ℝ} (hg : Continuous g)
    (hph : ∀ (u v : UG d) (z : ℂ), (v : 𝕄) = z • (u : 𝕄) → g v = g u) (n : ℕ) (U : UG d) :
    (ΦSm g n U).trace = 0 := by
  have h1 : (1 : 𝕄).IsHermitian := isHermitian_one
  have hd := hasDerivAt_gSm hg n U h1
  have hconst : (fun θ => gSm g n (pathUG U h1 θ)) = fun _ => gSm g n U := by
    funext θ
    exact gSm_phase hph n U _ _ (by rw [coe_pathUG, pathU_one])
  rw [hconst] at hd
  have h0 := hd.unique (hasDerivAt_const (0 : ℝ) (gSm g n U))
  rw [Matrix.mul_one] at h0
  have hstar : star (ΦSm g n U).trace = (ΦSm g n U).trace := by
    rw [← Matrix.trace_conjTranspose, (ΦSm_herm g n U).eq]
  apply Complex.ext
  · simpa using h0
  · have := congrArg Complex.im hstar
    simp at this
    simp; linarith

/-! ## The gradient bound -/

theorem uniform_path {Γ : UG d → ℝ} (hΓ : Continuous Γ) {K : 𝕄} (hK : K.IsHermitian) {ε : ℝ}
    (hε : 0 < ε) : ∃ s0 > 0, ∀ X : UG d, ∀ r ∈ Icc (0 : ℝ) s0, Γ (pathUG X hK r) ≤ Γ X + ε := by
  set N : Set (ℝ × UG d) := {p | Γ (pathUG p.2 hK p.1) < Γ p.2 + ε} with hN
  have hNo : IsOpen N := isOpen_lt (hΓ.comp (continuous_pathUG hK))
    ((hΓ.comp continuous_snd).add continuous_const)
  have hsub : ({0} : Set ℝ) ×ˢ (univ : Set (UG d)) ⊆ N := by
    rintro ⟨r, X⟩ ⟨hr, -⟩
    have : r = 0 := hr
    subst this
    have h0 : pathUG X hK 0 = X := Subtype.ext (pathU_zero _ _)
    show Γ (pathUG X hK 0) < Γ X + ε
    rw [h0]; linarith
  obtain ⟨u, v, hu, -, h0u, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hNo hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hu 0 (h0u rfl)
  refine ⟨δ / 2, half_pos hδ, fun X r hr => ?_⟩
  have hru : r ∈ u := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; linarith [hr.2])
  have : (r, X) ∈ N := huv (Set.mk_mem_prod hru (hv (mem_univ X)))
  exact this.le

theorem gSm_path_le {g Γ : UG d → ℝ} (hg : Continuous g) (hΓ : Continuous Γ)
    (hug : ∀ u : UG d, ∀ δ > 0, ∀ᶠ v in 𝓝 u,
      |g v - g u| ≤ (Γ u + δ) * Rqc.hs ((v : 𝕄) - (u : 𝕄)))
    [NeZero d] (n : ℕ) (U : UG d) {K : 𝕄} (hK : K.IsHermitian) {ε : ℝ} (hε : 0 < ε) :
    ∃ s0 > 0, ∀ s ∈ Ioc (0 : ℝ) s0,
      |gSm g n (pathUG U hK s) - gSm g n U| ≤ s * (Rqc.hs K * (ΓSm Γ n U + ε)) := by
  obtain ⟨s0, hs0, hunif⟩ := uniform_path hΓ hK hε
  refine ⟨s0, hs0, fun s hs => ?_⟩
  set k := Rqc.hs K with hk
  have hk0 : 0 ≤ k := Rqc.hs_nonneg _
  have hpt : ∀ X : UG d, |g (pathUG X hK s) - g X| ≤ k * (s * (Γ X + ε)) := by
    intro X
    have h1 := ug_path hg hΓ hug X K hK s hs.1.le
    have hcont : Continuous fun r => Γ (pathUG X hK r) :=
      hΓ.comp ((continuous_pathUG hK).comp (continuous_id.prodMk continuous_const))
    have h2 : ∫ r in (0 : ℝ)..s, Γ (pathUG X hK r) ≤ ∫ r in (0 : ℝ)..s, (Γ X + ε) :=
      intervalIntegral.integral_mono_on hs.1.le (hcont.intervalIntegrable _ _)
        intervalIntegrable_const fun r hr => hunif X r ⟨hr.1, hr.2.trans hs.2⟩
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hk0)
  have hcg : ∀ t : ℝ, Continuous fun W : UG d => κn n W * g (W * pathUG U hK t) := fun t =>
    (continuous_κn n).mul (hg.comp (continuous_id.mul continuous_const))
  have hcg0 : Continuous fun W : UG d => κn n W * g (W * U) :=
    (continuous_κn n).mul (hg.comp (continuous_id.mul continuous_const))
  have e : gSm g n (pathUG U hK s) - gSm g n U =
      ∫ W, (κn n W * g (W * pathUG U hK s) - κn n W * g (W * U)) ∂haarU := by
    unfold gSm
    rw [integral_sub (integrable_haarU_of_continuous _ (hcg s)) (integrable_haarU_of_continuous _ hcg0)]
  have hΓc : Continuous fun W : UG d => κn n W * Γ (W * U) :=
    (continuous_κn n).mul (hΓ.comp (continuous_id.mul continuous_const))
  set B : UG d → ℝ := fun W => (s * k) * (κn n W * Γ (W * U)) + (s * k * ε) * κn n W with hB
  have hBi : Integrable B haarU :=
    ((integrable_haarU_of_continuous _ hΓc).const_mul _).add ((integrable_haarU_of_continuous _ (continuous_κn n)).const_mul _)
  have hb := norm_integral_le_of_norm_le (μ := haarU) hBi
    (f := fun W => κn n W * g (W * pathUG U hK s) - κn n W * g (W * U))
    (Eventually.of_forall fun W => by
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (κn_nonneg n W), mul_pathUG]
      have := mul_le_mul_of_nonneg_left (hpt (W * U)) (κn_nonneg n W)
      simp only [hB]
      nlinarith)
  rw [Real.norm_eq_abs] at hb
  rw [e]
  refine hb.trans (le_of_eq ?_)
  simp only [hB]
  rw [integral_add ((integrable_haarU_of_continuous _ hΓc).const_mul _) ((integrable_haarU_of_continuous _ (continuous_κn n)).const_mul _),
    integral_const_mul, integral_const_mul, integral_κn]
  unfold ΓSm
  ring

/-- a derivative bounded by one-sided difference quotients -/
theorem abs_deriv_le_of_slope {F : ℝ → ℝ} {D B : ℝ} (hF : HasDerivAt F D 0)
    (h : ∃ s0 > 0, ∀ s ∈ Ioc (0 : ℝ) s0, |F s - F 0| ≤ s * B) : |D| ≤ B := by
  obtain ⟨s0, hs0, hb⟩ := h
  have ht := (continuous_abs.tendsto D).comp hF.tendsto_slope_zero_right
  refine le_of_tendsto ht ?_
  filter_upwards [Ioc_mem_nhdsGT hs0] with t ht
  have htp : 0 < t := ht.1
  simp only [Function.comp_apply, zero_add, smul_eq_mul, abs_mul, abs_inv, abs_of_pos htp]
  rw [inv_mul_le_iff₀ htp]
  exact hb t ht

/-- `|Re tr (Φ_n U · K)| ≤ hs K · Γ_n U` -/
theorem abs_re_trace_ΦSm_le {g Γ : UG d → ℝ} (hg : Continuous g) (hΓ : Continuous Γ)
    (hug : ∀ u : UG d, ∀ δ > 0, ∀ᶠ v in 𝓝 u,
      |g v - g u| ≤ (Γ u + δ) * Rqc.hs ((v : 𝕄) - (u : 𝕄)))
    [NeZero d] (n : ℕ) (U : UG d) {K : 𝕄} (hK : K.IsHermitian) :
    |(ΦSm g n U * K).trace.re| ≤ Rqc.hs K * ΓSm Γ n U := by
  have hk0 : 0 ≤ Rqc.hs K := Rqc.hs_nonneg _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / (Rqc.hs K + 1) := div_pos hε (by linarith)
  have h := abs_deriv_le_of_slope (hasDerivAt_gSm hg n U hK) (by
    obtain ⟨s0, hs0, hb⟩ := gSm_path_le hg hΓ hug n U hK hε'
    refine ⟨s0, hs0, fun s hs => ?_⟩
    have h0 : pathUG U hK 0 = U := Subtype.ext (pathU_zero _ _)
    simp only [h0]
    exact hb s hs)
  refine h.trans ?_
  have : Rqc.hs K * (ε / (Rqc.hs K + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  nlinarith

/-- `tr (Φ_n U)² ≤ (Γ_n U)²` -/
theorem trace_ΦSm_sq_le {g Γ : UG d → ℝ} (hg : Continuous g) (hΓ : Continuous Γ)
    (hug : ∀ u : UG d, ∀ δ > 0, ∀ᶠ v in 𝓝 u,
      |g v - g u| ≤ (Γ u + δ) * Rqc.hs ((v : 𝕄) - (u : 𝕄)))
    [NeZero d] (n : ℕ) (U : UG d) :
    (ΦSm g n U * ΦSm g n U).trace.re ≤ ΓSm Γ n U ^ 2 := by
  set Φ := ΦSm g n U
  have hΦ : Φ.IsHermitian := ΦSm_herm g n U
  have h := abs_re_trace_ΦSm_le hg hΓ hug n U hΦ
  set x := Rqc.hs Φ
  have hx0 : 0 ≤ x := Rqc.hs_nonneg _
  have hsq : (Φ * Φ).trace.re = x ^ 2 := by
    have := Rqc.trace_conjTranspose_mul_self_eq Φ
    rw [hΦ.eq] at this
    rw [this, Complex.ofReal_re, Rqc.hs_sq]
  rw [hsq] at h ⊢
  rw [abs_of_nonneg (sq_nonneg x)] at h
  rcases hx0.lt_or_eq with hx | hx
  · have : x ≤ ΓSm Γ n U := by nlinarith
    nlinarith
  · rw [← hx]; nlinarith [sq_nonneg (ΓSm Γ n U)]

/-! ## Conclusion -/

theorem pathGrad_gSm {g : UG d → ℝ} (hg : Continuous g)
    (hph : ∀ (u v : UG d) (z : ℂ), (v : 𝕄) = z • (u : 𝕄) → g v = g u) (n : ℕ) :
    PathGrad (gSm g n) (ΦSm g n) where
  cont := continuous_gSm hg n
  contΦ := continuous_ΦSm hg n
  herm := ΦSm_herm g n
  trace0 := ΦSm_trace hg hph n
  deriv := fun U _ hK => hasDerivAt_gSm hg n U hK

/-- **Poincaré inequality for `2 ≤ d`**: `Var g ≤ (2/d) ∫ Γ²`. -/
theorem var_le_of_upperGrad (hd : 2 ≤ d) {g Γ : UG d → ℝ} (hg : Continuous g)
    (hΓ : Continuous Γ)
    (hph : ∀ (u v : UG d) (z : ℂ), (v : 𝕄) = z • (u : 𝕄) → g v = g u)
    (hug : ∀ u : UG d, ∀ δ > 0, ∀ᶠ v in 𝓝 u,
      |g v - g u| ≤ (Γ u + δ) * Rqc.hs ((v : 𝕄) - (u : 𝕄))) :
    varU g ≤ 2 / (d : ℝ) * ∫ U, Γ U ^ 2 ∂haarU := by
  have : NeZero d := ⟨by omega⟩
  have hd2 : (1 : ℝ) < (d : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hBd : 0 ≤ Bd d := by
    unfold Bd; split_ifs <;> positivity
  have hc0 : 0 ≤ Bd d / (2 * ((d : ℝ) ^ 2 - 1)) := div_nonneg hBd (by linarith)
  have hΓ2 : 0 ≤ ∫ U, Γ U ^ 2 ∂haarU := integral_nonneg fun U => sq_nonneg _
  have hn : ∀ n, varU (gSm g n) ≤ 2 / (d : ℝ) * ∫ U, Γ U ^ 2 ∂haarU := by
    intro n
    have h1 := var_le_of_pathGrad hd (pathGrad_gSm hg hph n)
    have hcΦ : Continuous fun U => (ΦSm g n U * ΦSm g n U).trace.re :=
      Complex.continuous_re.comp (((continuous_ΦSm hg n).mul (continuous_ΦSm hg n)).matrix_trace)
    have h2 : ∫ U, (ΦSm g n U * ΦSm g n U).trace.re ∂haarU ≤ ∫ U, ΓSm Γ n U ^ 2 ∂haarU :=
      integral_mono (integrable_haarU_of_continuous _ hcΦ) (integrable_haarU_of_continuous _ ((continuous_ΓSm hΓ n).pow 2))
        fun U => trace_ΦSm_sq_le hg hΓ hug n U
    have h3 := int_ΓSm_sq_le hΓ n
    calc varU (gSm g n) ≤ _ := h1
      _ ≤ Bd d / (2 * ((d : ℝ) ^ 2 - 1)) * ∫ U, Γ U ^ 2 ∂haarU :=
          mul_le_mul_of_nonneg_left (h2.trans h3) hc0
      _ ≤ _ := mul_le_mul_of_nonneg_right (Bd_le hd) hΓ2
  exact le_of_tendsto' (tendsto_varU_gSm hg) hn

end Rqc.Poincare

end
