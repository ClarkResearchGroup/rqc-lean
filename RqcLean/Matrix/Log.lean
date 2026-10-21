import RqcLean.Matrix.Frame
import RqcLean.Matrix.Loewner
import RqcLean.Matrix.SpecSum
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The matrix logarithm, resolvents and integral representations

* `Rqc.mlog X`: the matrix logarithm in eigenbasis form (`0` off the Hermitian matrices); `mlog_eq_eig`,
  `re_trace_mul_mlog`, `re_trace_self_mul_mlog`, `mlog_smul`, `mlog_mono`, `mlog_eq_log` (bridge to `CFC.log`,
  stated under the scoped `L2Operator` norm), `continuousOn_mlog_specIn`, `continuousOn_cfc_log`;
* scalar integrals `integral_log_resolvent : ∫₀^∞ (1/(1+u) − 1/(x+u)) du = log x`, `integral_sq_resolvent`,
  `sum_mul_log_eq_integral`;
* `Rqc.resolventAt H u = (H + u)⁻¹`: `res_eig`, entrywise bounds `norm_res_apply_le`, `push_through`,
  `hasDerivAt_re_trace_resolvent`, `re_trace_mlog_eq_integral`, and the path formula
  `log_diff_eq_iint : re tr(N(log(Ω₀+Δ) − log Ω₀)) = ∫₀¹ ∫₀^∞ resolventPhi du ds` with the explicit domination
  `norm_phi_le` (`resolventPhiK`).
-/

noncomputable section

namespace Rqc

section
open MeasureTheory Filter Topology

lemma hasDerivAt_logdiff (x u : ℝ) (hx : 0 < x) (hu : u ∈ Set.Ici (0:ℝ)) :
    HasDerivAt (fun u => Real.log (1 + u) - Real.log (x + u)) ((1 + u)⁻¹ - (x + u)⁻¹) u := by
  have h1 : (0:ℝ) < 1 + u := by simp at hu; linarith
  have h2 : (0:ℝ) < x + u := by simp at hu; linarith
  have a := ((hasDerivAt_id u).const_add 1).log h1.ne'
  have b := ((hasDerivAt_id u).const_add x).log h2.ne'
  convert a.sub b using 1
  · rfl
  · simp [one_div]

lemma tendsto_logdiff (x : ℝ) (hx : 0 < x) :
    Tendsto (fun u => Real.log (1 + u) - Real.log (x + u)) atTop (𝓝 0) := by
  have h : Tendsto (fun u : ℝ => (1 + u) / (x + u)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun u : ℝ => (x - 1) / (x + u)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop x tendsto_id)
    have h2 := (tendsto_const_nhds (x := (1:ℝ))).sub h1
    simp only [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu
    field_simp [(by linarith : x + u ≠ 0)]
    ring
  have : Tendsto (fun u => Real.log ((1 + u) / (x + u))) atTop (𝓝 (Real.log 1)) :=
    ((Real.continuousAt_log one_ne_zero).tendsto).comp h
  refine (this.congr' ?_).trans (by simp)
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [Real.log_div (by linarith) (by linarith)]

lemma integrableOn_resolvent_diff (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun u : ℝ => (1 + u)⁻¹ - (x + u)⁻¹) (Set.Ioi 0) := by
  have hF := fun u hu => hasDerivAt_logdiff x u hx hu
  have hlim := tendsto_logdiff x hx
  rcases le_total 1 x with h | h
  · refine integrableOn_Ioi_deriv_of_nonneg' hF (fun u hu => ?_) hlim
    have hu' : (0:ℝ) < u := by simpa using hu
    have : (x + u)⁻¹ ≤ (1 + u)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    linarith
  · have hF' : ∀ u ∈ Set.Ici (0:ℝ), HasDerivAt (fun u => -(Real.log (1 + u) - Real.log (x + u)))
        (-((1 + u)⁻¹ - (x + u)⁻¹)) u := fun u hu => (hF u hu).neg
    have hlim' := hlim.neg
    simp only [neg_zero] at hlim'
    have := integrableOn_Ioi_deriv_of_nonneg' hF' (fun u hu => by
      have hu' : (0:ℝ) < u := by simpa using hu
      have : (1 + u)⁻¹ ≤ (x + u)⁻¹ := inv_anti₀ (by linarith) (by linarith)
      linarith) hlim'
    exact this.neg.congr_fun (fun u _ => by simp) measurableSet_Ioi

/-- `∫₀^∞ (1/(1+u) − 1/(x+u)) du = log x`. -/
theorem integral_log_resolvent (x : ℝ) (hx : 0 < x) :
    ∫ u in Set.Ioi (0:ℝ), ((1 + u)⁻¹ - (x + u)⁻¹) = Real.log x := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (hasDerivAt_logdiff x · hx)
    (integrableOn_resolvent_diff x hx) (tendsto_logdiff x hx)]
  simp

lemma sq_resolvent_aux (a : ℝ) (ha : 0 < a) :
    (∀ u ∈ Set.Ici (0:ℝ), HasDerivAt (fun u => -(a ^ 2 / (a + u))) (a ^ 2 / (a + u) ^ 2) u) ∧
    Tendsto (fun u => -(a ^ 2 / (a + u))) atTop (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · intro u hu
    have h2 : (0:ℝ) < a + u := by simp at hu; linarith
    have := ((hasDerivAt_id u).const_add a).inv h2.ne'
    convert (this.const_mul (a ^ 2)).neg using 1
    · funext v; simp [div_eq_mul_inv]
    · simp [div_eq_mul_inv]
  · have := (tendsto_const_nhds (x := a ^ 2)).div_atTop
      (tendsto_atTop_add_const_left atTop a tendsto_id)
    simpa using this.neg

theorem integrableOn_sq_resolvent (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => a ^ 2 / (a + u) ^ 2) (Set.Ioi 0) := by
  obtain ⟨hF, hlim⟩ := sq_resolvent_aux a ha
  exact integrableOn_Ioi_deriv_of_nonneg' hF (fun u _ => by positivity) hlim

/-- `∫₀^∞ a²/(a+u)² du = a`. -/
theorem integral_sq_resolvent (a : ℝ) (ha : 0 < a) :
    ∫ u in Set.Ioi (0:ℝ), a ^ 2 / (a + u) ^ 2 = a := by
  obtain ⟨hF, hlim⟩ := sq_resolvent_aux a ha
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hF (integrableOn_sq_resolvent a ha) hlim]
  field_simp; ring

/-- Eigen-sum form of the logarithm integral. -/
theorem sum_mul_log_eq_integral {ι : Type*} (s : Finset ι) (w l : ι → ℝ)
    (hl : ∀ i, 0 < l i) :
    ∑ i ∈ s, w i * Real.log (l i)
      = ∫ u in Set.Ioi (0:ℝ), ∑ i ∈ s, w i * ((1 + u)⁻¹ - (l i + u)⁻¹) := by
  rw [integral_finsetSum _ (fun i _ => (integrableOn_resolvent_diff (l i) (hl i)).const_mul (w i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_log_resolvent _ (hl i)]

end

section
open Matrix
open scoped ComplexOrder
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- matrix logarithm (eigenbasis form; `0` off the Hermitian matrices) -/
def mlog (X : Mat) : Mat :=
  if h : X.IsHermitian then h.cfc Real.log else 0

theorem mlog_of_isHermitian {X : Mat} (hX : X.IsHermitian) : mlog X = hX.cfc Real.log := by
  simp [mlog, hX]

/-- eigenbasis form with the repo's `eigenvectorUnitary` convention -/
theorem mlog_eq_eig {X : Mat} (hX : X.IsHermitian) :
    mlog X = (hX.eigenvectorUnitary : Mat) *
      diagonal (fun i => (Real.log (hX.eigenvalues i) : ℂ)) * (hX.eigenvectorUnitary : Mat)ᴴ := by
  rw [mlog_of_isHermitian hX, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

/-- `re tr(Y log X)` as an eigen sum -/
theorem re_trace_mul_mlog (Y : Mat) {X : Mat} (hX : X.IsHermitian) :
    (Y * mlog X).trace.re = ∑ j, (((hX.eigenvectorUnitary : Mat)ᴴ * Y *
      (hX.eigenvectorUnitary : Mat)) j j).re * Real.log (hX.eigenvalues j) := by
  rw [mlog_eq_eig hX]; exact re_trace_mul_conj_diagonal _ _ _

/-- `re tr(X log X) = Σ λ log λ` -/
theorem re_trace_self_mul_mlog {X : Mat} (hX : X.IsHermitian) :
    (X * mlog X).trace.re = ∑ j, hX.eigenvalues j * Real.log (hX.eigenvalues j) := by
  rw [re_trace_mul_mlog X hX, eig_conj_self hX]
  simp

/-! ## Bridge to `CFC.log` (scoped norm/order instances confined here) -/

section CFCBridge
open scoped Matrix.Norms.L2Operator MatrixOrder

theorem mlog_eq_log (X : Mat) : mlog X = CFC.log X := by
  by_cases hX : X.IsHermitian
  · rw [mlog_of_isHermitian hX]; unfold CFC.log; exact (hX.cfc_eq _).symm
  · simp only [mlog, hX, dite_false]; unfold CFC.log
    exact (cfc_apply_of_not_predicate X (fun h => hX h)).symm

/-- `log (c X) = log c • 1 + log X` for `c > 0`, `X ≻ 0` -/
theorem mlog_smul {X : Mat} (hX : X.PosDef) {c : ℝ} (hc : 0 < c) :
    mlog (c • X) = Real.log c • (1 : Mat) + mlog X := by
  rw [mlog_eq_log, mlog_eq_log]
  have := CFC.log_smul (r := c) X
    (fun x hx => ne_of_gt (hX.isStrictlyPositive.spectrum_pos hx)) hc.ne'
    hX.isHermitian.isSelfAdjoint
  rw [this, Algebra.algebraMap_eq_smul_one]

/-- operator monotonicity of `log`, explicit `PosSemidef` form -/
theorem mlog_mono {X Y : Mat} (hX : X.PosDef) (hXY : (Y - X).PosSemidef) :
    (mlog Y - mlog X).PosSemidef := by
  rw [mlog_eq_log, mlog_eq_log, ← Matrix.le_iff]
  exact CFC.log_le_log (Matrix.le_iff.mpr hXY) hX.isStrictlyPositive

theorem continuousOn_mlog_specIn_aux {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (mlog (d := d)) (Rqc.specIn a b) := by
  have hc : ContinuousOn Real.log (Set.Icc a b) :=
    Real.continuousOn_log.mono fun x hx => (ha.trans_le hx.1).ne'
  have h := continuousOn_cfc (A := Mat) (p := IsSelfAdjoint) isCompact_Icc Real.log hc
  have e : (mlog (d := d)) = cfc Real.log := funext fun X => by rw [mlog_eq_log]; rfl
  rw [e]
  refine h.mono fun X hX => ⟨hX.1, ?_⟩
  rw [hX.1.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact Rqc.eigenvalues_mem hX i

end CFCBridge

/-- continuity of `mlog` on spectral windows `[a, b]`, `a > 0` (Pi topology) -/
theorem continuousOn_mlog_specIn {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (mlog (d := d)) (Rqc.specIn a b) :=
  continuousOn_mlog_specIn_aux ha

end

section
open MeasureTheory Matrix
open scoped ComplexOrder
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

section cfcCont
open scoped Matrix.Norms.L2Operator MatrixOrder

theorem continuousOn_cfc_log : ContinuousOn (fun X : Mat => cfc Real.log X) {X : Mat | X.PosDef} := by
  refine ContinuousOn.cfc_of_mem_nhdsSet (s := Set.Ioi (0 : ℝ)) Real.log (a := fun X : Mat => X)
    ?_ continuousOn_id ?_ ?_
  · refine isOpen_Ioi.mem_nhdsSet.mpr ?_
    simp only [Set.iUnion_subset_iff]
    intro X hX x hx
    exact hX.isStrictlyPositive.spectrum_pos hx
  · intro X hX; exact hX.isHermitian.isSelfAdjoint
  · exact Real.continuousOn_log.mono fun x hx => ne_of_gt hx

end cfcCont

end

section
open Matrix MeasureTheory Set
open scoped ComplexOrder
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- the resolvent `(H + u)⁻¹` -/
def resolventAt (H : Mat) (u : ℝ) : Mat := (H + u • (1 : Mat))⁻¹

/-- eigen form of the resolvent -/
theorem res_eig {H : Mat} (hH : H.IsHermitian) (u : ℝ) (hu : ∀ k, hH.eigenvalues k + u ≠ 0) :
    Rqc.resolventAt H u = (hH.eigenvectorUnitary : Mat) *
      diagonal (fun k => (((hH.eigenvalues k + u)⁻¹ : ℝ) : ℂ)) * (hH.eigenvectorUnitary : Mat)ᴴ := by
  set V : Mat := (hH.eigenvectorUnitary : Mat)
  have hVH : H + u • (1 : Mat) = V * diagonal (fun k => ((hH.eigenvalues k + u : ℝ) : ℂ)) * Vᴴ := by
    have hdiag : diagonal (fun k => ((hH.eigenvalues k + u : ℝ) : ℂ))
        = Vᴴ * (H + u • (1 : Mat)) * V := by
      rw [Matrix.mul_add, Matrix.add_mul, eig_conj_self hH, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, eig_unitary hH]
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
    rw [hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, eig_unitary' hH, Matrix.one_mul,
      Matrix.mul_assoc, eig_unitary' hH, Matrix.mul_one]
  unfold Rqc.resolventAt
  refine Matrix.inv_eq_right_inv ?_
  rw [hVH]
  have : V * diagonal (fun k => ((hH.eigenvalues k + u : ℝ) : ℂ)) * Vᴴ *
      (V * diagonal (fun k => (((hH.eigenvalues k + u)⁻¹ : ℝ) : ℂ)) * Vᴴ)
      = V * (diagonal (fun k => ((hH.eigenvalues k + u : ℝ) : ℂ)) * (Vᴴ * V) *
        diagonal (fun k => (((hH.eigenvalues k + u)⁻¹ : ℝ) : ℂ))) * Vᴴ := by
    simp only [Matrix.mul_assoc]
  rw [this, eig_unitary hH, Matrix.mul_one, diagonal_mul_diagonal]
  have hd : diagonal (fun k => ((hH.eigenvalues k + u : ℝ) : ℂ) *
      (((hH.eigenvalues k + u)⁻¹ : ℝ) : ℂ)) = 1 := by
    rw [← diagonal_one]; congr 1; funext k
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hu k), Complex.ofReal_one]
  rw [hd, Matrix.mul_one, eig_unitary' hH]

/-! ## Entrywise bounds -/

/-- entries of `(H + u)⁻¹` are at most `d/(c+u)` when `H ⪰ c`, `c > 0`, `u ≥ 0` -/
theorem norm_res_apply_le {H : Mat} (hH : H.IsHermitian) {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u)
    (h : (H - c • (1 : Mat)).PosSemidef) (i j : Fin d) :
    ‖Rqc.resolventAt H u i j‖ ≤ d * (c + u)⁻¹ := by
  have hge := le_eigenvalues hH h
  have hpos : ∀ k, 0 < hH.eigenvalues k + u := fun k => by linarith [hge k]
  rw [res_eig hH u (fun k => (hpos k).ne')]
  have hU := hH.eigenvectorUnitary.2
  rw [Matrix.mul_apply]
  calc ‖∑ k, ((hH.eigenvectorUnitary : Mat) *
          diagonal (fun k => (((hH.eigenvalues k + u)⁻¹ : ℝ) : ℂ))) i k *
          ((hH.eigenvectorUnitary : Mat))ᴴ k j‖
      ≤ ∑ k, ‖((hH.eigenvectorUnitary : Mat) *
          diagonal (fun k => (((hH.eigenvalues k + u)⁻¹ : ℝ) : ℂ))) i k *
          ((hH.eigenvectorUnitary : Mat))ᴴ k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin d, (c + u)⁻¹ := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Matrix.mul_diagonal, conjTranspose_apply, norm_mul, norm_mul, norm_star,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hpos k))]
        have h1 := entry_norm_bound_of_unitary hU i k
        have h2 := entry_norm_bound_of_unitary hU j k
        have h3 : (hH.eigenvalues k + u)⁻¹ ≤ (c + u)⁻¹ :=
          inv_anti₀ (by linarith) (by linarith [hge k])
        calc ‖(hH.eigenvectorUnitary : Mat) i k‖ * (hH.eigenvalues k + u)⁻¹ *
              ‖(hH.eigenvectorUnitary : Mat) j k‖
            ≤ 1 * (c + u)⁻¹ * 1 := by have := (inv_pos.2 (hpos k)).le; gcongr
          _ = (c + u)⁻¹ := by ring
    _ = d * (c + u)⁻¹ := by simp

/-- `|tr(N R Δ S)| ≤ γ²(Σ|N|)(Σ|Δ|)` for entrywise-bounded `R`, `S` -/
theorem norm_trace_mul4_le (N R Δ S : Mat) {γ : ℝ} (hR : ∀ i j, ‖R i j‖ ≤ γ)
    (hS : ∀ i j, ‖S i j‖ ≤ γ) :
    ‖(N * (R * Δ * S)).trace‖ ≤ γ ^ 2 * ((∑ i, ∑ j, ‖N i j‖) * ∑ k, ∑ l, ‖Δ k l‖) := by
  have h1 : ∀ j i, ‖(R * Δ * S) j i‖ ≤ γ ^ 2 * ∑ k, ∑ l, ‖Δ k l‖ := by
    intro j i
    have hγ : 0 ≤ γ := (norm_nonneg _).trans (hR j i)
    simp only [Matrix.mul_apply]
    calc ‖∑ l, (∑ k, R j k * Δ k l) * S l i‖
        ≤ ∑ l, ‖(∑ k, R j k * Δ k l) * S l i‖ := norm_sum_le _ _
      _ ≤ ∑ l, (∑ k, γ * ‖Δ k l‖) * γ := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [norm_mul]
          refine mul_le_mul ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)) (hS l i)
            (norm_nonneg _) (Finset.sum_nonneg fun k _ => by positivity)
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hR j k) (norm_nonneg _)
      _ = γ ^ 2 * ∑ k, ∑ l, ‖Δ k l‖ := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e : (N * (R * Δ * S)).trace = ∑ i, ∑ j, N i j * (R * Δ * S) j i := by
    simp [Matrix.trace, Matrix.mul_apply]
  rw [e]
  calc ‖∑ i, ∑ j, N i j * (R * Δ * S) j i‖
      ≤ ∑ i, ∑ j, ‖N i j‖ * (γ ^ 2 * ∑ k, ∑ l, ‖Δ k l‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h1 j i) (norm_nonneg _)
    _ = γ ^ 2 * ((∑ i, ∑ j, ‖N i j‖) * ∑ k, ∑ l, ‖Δ k l‖) := by
        simp_rw [← Finset.sum_mul]; ring

/-! ## Derivative along the line (scoped `L2Operator` norm confined to this section) -/

section Deriv
open scoped Matrix.Norms.L2Operator

/-- `d/ds (A + sΔ + u)⁻¹ = −R Δ R` (matrix-valued, `L2Operator` norm) -/
theorem hasDerivAt_resolvent (A Δ : Mat) (u s : ℝ) (h : (A + s • Δ + u • (1 : Mat)).PosDef) :
    HasDerivAt (fun t : ℝ => Rqc.resolventAt (A + t • Δ) u)
      (-(Rqc.resolventAt (A + s • Δ) u * Δ * Rqc.resolventAt (A + s • Δ) u)) s := by
  have hU : IsUnit (A + s • Δ + u • (1 : Mat)) := h.isUnit
  have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) hU.unit
  have h2 : HasDerivAt (fun t : ℝ => A + t • Δ + u • (1 : Mat)) Δ s := by
    simpa using (((hasDerivAt_id s).smul_const Δ).const_add A).add_const (u • (1 : Mat))
  have := h1.comp_hasDerivAt s h2
  have e : (fun t : ℝ => Rqc.resolventAt (A + t • Δ) u) = Ring.inverse ∘ (fun t : ℝ => A + t • Δ + u • (1 : Mat)) :=
    funext fun t => Matrix.nonsing_inv_eq_ringInverse _
  rw [e]
  convert this using 1
  simp [Rqc.resolventAt, Matrix.nonsing_inv_eq_ringInverse, Matrix.mul_assoc]

/-- instance-free trace form: `d/ds re tr(N R_s) = −re tr(N R_s Δ R_s)` -/
theorem hasDerivAt_re_trace_resolvent (N A Δ : Mat) (u s : ℝ)
    (h : (A + s • Δ + u • (1 : Mat)).PosDef) :
    HasDerivAt (fun t : ℝ => (N * Rqc.resolventAt (A + t • Δ) u).trace.re)
      (-(N * (Rqc.resolventAt (A + s • Δ) u * Δ * Rqc.resolventAt (A + s • Δ) u)).trace.re) s := by
  let L : Mat →ₗ[ℝ] ℝ :=
    { toFun := fun X => (N * X).trace.re
      map_add' := fun X Y => by simp [Matrix.mul_add]
      map_smul' := fun r X => by simp }
  have := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_resolvent A Δ u s h)
  convert this using 1
  · rfl
  · simp [L, LinearMap.coe_toContinuousLinearMap']

end Deriv

/-! ## The resolvent integral for `re tr(Y log A)` -/

lemma integrableOn_inv_sq {m : ℝ} (hm : 0 < m) :
    IntegrableOn (fun u : ℝ => ((m + u) ^ 2)⁻¹) (Ioi 0) := by
  refine IntegrableOn.congr_fun ((integrableOn_sq_resolvent m hm).const_mul (m ^ 2)⁻¹)
    (fun u _ => ?_) measurableSet_Ioi
  have : m ^ 2 ≠ 0 := by positivity
  field_simp

lemma integrableOn_logres {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ => (1 + u)⁻¹ - (x + u)⁻¹) (Ioi 0) := by
  set m := min 1 x
  have hm : 0 < m := lt_min one_pos hx
  refine Integrable.mono' ((integrableOn_inv_sq hm).const_mul |x - 1|) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
    have hu : (0:ℝ) < u := hu
    exact ((continuousAt_const.add continuousAt_id).inv₀ (by simp only [Pi.add_apply, id]; linarith)).sub
      ((continuousAt_const.add continuousAt_id).inv₀ (by simp only [Pi.add_apply, id]; linarith)) |>.continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun u hu => ?_)
    have hu : (0:ℝ) < u := hu
    have h1 : m ≤ 1 := min_le_left _ _
    have h2 : m ≤ x := min_le_right _ _
    have e : (1 + u)⁻¹ - (x + u)⁻¹ = (x - 1) * ((1 + u) * (x + u))⁻¹ := by
      field_simp; ring
    rw [Real.norm_eq_abs, e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < ((1 + u) * (x + u))⁻¹)]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (abs_nonneg _)
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

/-- pointwise eigen form of `re tr(Y((1+u)⁻¹ − (A+u)⁻¹))` -/
theorem re_trace_mul_logres (Y : Mat) {A : Mat} (hA : A.PosDef) {u : ℝ} (hu : 0 ≤ u) :
    (Y * ((1 + u)⁻¹ • (1 : Mat) - Rqc.resolventAt A u)).trace.re
      = ∑ j, (((hA.isHermitian.eigenvectorUnitary : Mat)ᴴ * Y *
          (hA.isHermitian.eigenvectorUnitary : Mat)) j j).re *
          ((1 + u)⁻¹ - (hA.isHermitian.eigenvalues j + u)⁻¹) := by
  set hH := hA.isHermitian
  have hpos : ∀ k, 0 < hH.eigenvalues k + u := fun k => by linarith [hA.eigenvalues_pos k]
  have e : (1 + u)⁻¹ • (1 : Mat) - Rqc.resolventAt A u = (hH.eigenvectorUnitary : Mat) *
      diagonal (fun k => (((1 + u)⁻¹ - (hH.eigenvalues k + u)⁻¹ : ℝ) : ℂ)) *
      (hH.eigenvectorUnitary : Mat)ᴴ := by
    have hd : diagonal (fun k => (((1 + u)⁻¹ - (hH.eigenvalues k + u)⁻¹ : ℝ) : ℂ))
        = (1 + u)⁻¹ • (1 : Mat) - diagonal (fun k => (((hH.eigenvalues k + u)⁻¹ : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
    rw [res_eig hH u (fun k => (hpos k).ne'), hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, eig_unitary' hH]
  rw [e]
  exact re_trace_mul_conj_diagonal _ _ _

theorem integrableOn_re_trace_logres (Y : Mat) {A : Mat} (hA : A.PosDef) :
    IntegrableOn (fun u : ℝ => (Y * ((1 + u)⁻¹ • (1 : Mat) - Rqc.resolventAt A u)).trace.re) (Ioi 0) := by
  refine IntegrableOn.congr_fun (integrable_finsetSum Finset.univ fun j _ =>
    (integrableOn_logres (hA.eigenvalues_pos j)).const_mul
      (((hA.isHermitian.eigenvectorUnitary : Mat)ᴴ * Y *
        (hA.isHermitian.eigenvectorUnitary : Mat)) j j).re) (fun u hu => ?_)
    measurableSet_Ioi
  exact (re_trace_mul_logres Y hA (le_of_lt hu)).symm

/-- `re tr(Y log A) = ∫₀^∞ re tr(Y((1+u)⁻¹ − (A+u)⁻¹)) du` for `A ≻ 0` -/
theorem re_trace_mlog_eq_integral (Y : Mat) {A : Mat} (hA : A.PosDef) :
    (Y * mlog A).trace.re
      = ∫ u in Ioi (0:ℝ), (Y * ((1 + u)⁻¹ • (1 : Mat) - Rqc.resolventAt A u)).trace.re := by
  rw [re_trace_mul_mlog Y hA.isHermitian,
    sum_mul_log_eq_integral _ _ _ hA.eigenvalues_pos]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  exact (re_trace_mul_logres Y hA (le_of_lt hu)).symm

/-! ## The path `Ω_s = Ω₀ + sΔ`: FTC, domination, Fubini -/

/-- the integrand `φ(s,u) = re tr(N R Δ R)`, `R = (Ω₀ + sΔ + u)⁻¹` -/
def resolventPhi (N Ω₀ Δ : Mat) (s u : ℝ) : ℝ :=
  (N * (Rqc.resolventAt (Ω₀ + s • Δ) u * Δ * Rqc.resolventAt (Ω₀ + s • Δ) u)).trace.re

/-- the explicit domination constant `K = d²·(Σ|Nᵢⱼ|)(Σ|Δₖₗ|)` -/
def resolventPhiK (N Δ : Mat) : ℝ := (d : ℝ) ^ 2 * ((∑ i, ∑ j, ‖N i j‖) * ∑ k, ∑ l, ‖Δ k l‖)

theorem isHermitian_of_shift {H : Mat} {c : ℝ} (h : (H - c • (1 : Mat)).PosSemidef) :
    H.IsHermitian := by
  simpa using h.1.add (isHermitian_real_smul_one (d := d) c)

variable {N Ω₀ Δ : Matrix (Fin d) (Fin d) ℂ} {c : ℝ}

theorem continuousOn_phi (hc : 0 < c)
    (hΩ : ∀ s ∈ Icc (0:ℝ) 1, (Ω₀ + s • Δ - c • (1 : Mat)).PosSemidef) :
    ContinuousOn (fun p : ℝ × ℝ => Rqc.resolventPhi N Ω₀ Δ p.1 p.2) (Icc 0 1 ×ˢ Ici 0) := by
  intro p hp
  obtain ⟨hs, hu⟩ := hp
  have hu : (0:ℝ) ≤ p.2 := hu
  have hPD := posDef_shift (hΩ p.1 hs) (u := p.2) (by linarith)
  have hdet : (Ω₀ + p.1 • Δ + p.2 • (1 : Mat)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit).ne_zero
  have hinv : ContinuousAt Inv.inv (Ω₀ + p.1 • Δ + p.2 • (1 : Mat)) :=
    continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)
  have hg : Continuous (fun q : ℝ × ℝ => Ω₀ + q.1 • Δ + q.2 • (1 : Mat)) := by fun_prop
  have hR : ContinuousAt (fun q : ℝ × ℝ => Rqc.resolventAt (Ω₀ + q.1 • Δ) q.2) p :=
    hinv.comp (f := fun q : ℝ × ℝ => Ω₀ + q.1 • Δ + q.2 • (1 : Mat)) hg.continuousAt
  have hF : Continuous (fun X : Mat => (N * (X * Δ * X)).trace.re) := by fun_prop
  exact (hF.continuousAt.comp hR).continuousWithinAt

/-- `|φ(s,u)| ≤ K/(c+u)²` on `[0,1] × [0,∞)` -/
theorem norm_phi_le (hc : 0 < c)
    (hΩ : ∀ s ∈ Icc (0:ℝ) 1, (Ω₀ + s • Δ - c • (1 : Mat)).PosSemidef)
    {s u : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hu : 0 ≤ u) :
    ‖Rqc.resolventPhi N Ω₀ Δ s u‖ ≤ Rqc.resolventPhiK N Δ * ((c + u) ^ 2)⁻¹ := by
  have hb := norm_res_apply_le (isHermitian_of_shift (hΩ s hs)) hc hu (hΩ s hs)
  have := norm_trace_mul4_le N _ Δ _ hb hb
  rw [Rqc.resolventPhi, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans (this.trans (le_of_eq ?_))
  rw [Rqc.resolventPhiK, mul_pow, inv_pow]; ring

theorem integrable_phi (hc : 0 < c)
    (hΩ : ∀ s ∈ Icc (0:ℝ) 1, (Ω₀ + s • Δ - c • (1 : Mat)).PosSemidef) :
    Integrable (fun p : ℝ × ℝ => Rqc.resolventPhi N Ω₀ Δ p.1 p.2)
      ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hmeas : MeasurableSet (Ioc (0:ℝ) 1 ×ˢ Ioi (0:ℝ)) := measurableSet_Ioc.prod measurableSet_Ioi
  have hsub : Ioc (0:ℝ) 1 ×ˢ Ioi (0:ℝ) ⊆ Icc 0 1 ×ˢ Ici 0 :=
    prod_mono Ioc_subset_Icc_self Ioi_subset_Ici_self
  have hK : Integrable (fun _ : ℝ => Rqc.resolventPhiK N Δ) (volume.restrict (Ioc (0:ℝ) 1)) :=
    integrableOn_const (by simp)
  refine Integrable.mono' (hK.mul_prod (integrableOn_inv_sq hc)) ?_ ?_
  · rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((continuousOn_phi hc hΩ).mono hsub).aestronglyMeasurable hmeas
  · rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine (ae_restrict_iff' hmeas).2 (Filter.Eventually.of_forall fun p hp => ?_)
    obtain ⟨hs, hu⟩ := hsub hp
    exact norm_phi_le hc hΩ hs hu

/-- fundamental theorem of calculus along the path, at fixed `u ≥ 0` -/
theorem resolvent_ftc (hc : 0 < c)
    (hΩ : ∀ s ∈ Icc (0:ℝ) 1, (Ω₀ + s • Δ - c • (1 : Mat)).PosSemidef) {u : ℝ} (hu : 0 ≤ u) :
    (N * (Rqc.resolventAt Ω₀ u - Rqc.resolventAt (Ω₀ + Δ) u)).trace.re = ∫ s in (0:ℝ)..1, Rqc.resolventPhi N Ω₀ Δ s u := by
  have hd : ∀ s ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => (N * Rqc.resolventAt (Ω₀ + t • Δ) u).trace.re)
      (-Rqc.resolventPhi N Ω₀ Δ s u) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    exact hasDerivAt_re_trace_resolvent N Ω₀ Δ u s (posDef_shift (hΩ s hs) (by linarith))
  have hcont : ContinuousOn (fun s => -Rqc.resolventPhi N Ω₀ Δ s u) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have := (continuousOn_phi (N := N) hc hΩ).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => (⟨hs, (show u ∈ Ici (0:ℝ) from hu)⟩ : (s, u) ∈ Icc (0:ℝ) 1 ×ˢ Ici 0))
    exact this.neg
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  rw [intervalIntegral.integral_neg] at this
  simp only [one_smul, zero_smul, add_zero] at this
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
  linarith

/-- `re tr(N(log(Ω₀+Δ) − log Ω₀)) = ∫₀¹ ∫₀^∞ re tr(N R Δ R) du ds` -/
theorem log_diff_eq_iint (hc : 0 < c)
    (hΩ : ∀ s ∈ Icc (0:ℝ) 1, (Ω₀ + s • Δ - c • (1 : Mat)).PosSemidef) :
    (N * (mlog (Ω₀ + Δ) - mlog Ω₀)).trace.re
      = ∫ s in (0:ℝ)..1, ∫ u in Ioi (0:ℝ), Rqc.resolventPhi N Ω₀ Δ s u := by
  have hPD0 : Ω₀.PosDef := by
    simpa using posDef_shift (hΩ 0 ⟨le_rfl, zero_le_one⟩) (u := 0) (by linarith)
  have hPD1 : (Ω₀ + Δ).PosDef := by
    simpa using posDef_shift (hΩ 1 ⟨zero_le_one, le_rfl⟩) (u := 0) (by linarith)
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, re_trace_mlog_eq_integral N hPD1,
    re_trace_mlog_eq_integral N hPD0,
    ← integral_sub (integrableOn_re_trace_logres N hPD1) (integrableOn_re_trace_logres N hPD0),
    intervalIntegral.integral_of_le zero_le_one]
  calc ∫ u in Ioi (0:ℝ), ((N * ((1 + u)⁻¹ • (1 : Mat) - Rqc.resolventAt (Ω₀ + Δ) u)).trace.re
        - (N * ((1 + u)⁻¹ • (1 : Mat) - Rqc.resolventAt Ω₀ u)).trace.re)
      = ∫ u in Ioi (0:ℝ), ∫ s in Ioc (0:ℝ) 1, Rqc.resolventPhi N Ω₀ Δ s u := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        rw [← intervalIntegral.integral_of_le zero_le_one, ← resolvent_ftc hc hΩ (le_of_lt hu)]
        simp only [Matrix.mul_sub, trace_sub, Complex.sub_re]; ring
    _ = ∫ s in Ioc (0:ℝ) 1, ∫ u in Ioi (0:ℝ), Rqc.resolventPhi N Ω₀ Δ s u :=
        (integral_integral_swap (f := fun s u => Rqc.resolventPhi N Ω₀ Δ s u) (integrable_phi hc hΩ)).symm

/-- the note's form: `re tr(Y·Mᴴ(log(Ω₀+Δ) − log Ω₀)M) = ∫₀¹∫₀^∞ φ` with `N = M Y Mᴴ` -/
theorem log_diff_eq_iint_conj (Y M : Mat) (hc : 0 < c)
    (hΩ : ∀ s ∈ Icc (0:ℝ) 1, (Ω₀ + s • Δ - c • (1 : Mat)).PosSemidef) :
    (Y * (Mᴴ * (mlog (Ω₀ + Δ) - mlog Ω₀) * M)).trace.re
      = ∫ s in (0:ℝ)..1, ∫ u in Ioi (0:ℝ), Rqc.resolventPhi (M * Y * Mᴴ) Ω₀ Δ s u := by
  rw [← log_diff_eq_iint hc hΩ]
  have e : (Y * (Mᴴ * (mlog (Ω₀ + Δ) - mlog Ω₀) * M)).trace
      = (M * Y * Mᴴ * (mlog (Ω₀ + Δ) - mlog Ω₀)).trace := by
    rw [show Y * (Mᴴ * (mlog (Ω₀ + Δ) - mlog Ω₀) * M)
        = (Y * Mᴴ * (mlog (Ω₀ + Δ) - mlog Ω₀)) * M by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e]

/-! ## Push-through -/

/-- `Jᴴ (J Jᴴ + u)⁻¹ = (Jᴴ J + u)⁻¹ Jᴴ` -/
theorem push_through (J : Mat) (u : ℝ) (h1 : IsUnit (J * Jᴴ + u • (1 : Mat)).det)
    (h2 : IsUnit (Jᴴ * J + u • (1 : Mat)).det) :
    Jᴴ * Rqc.resolventAt (J * Jᴴ) u = Rqc.resolventAt (Jᴴ * J) u * Jᴴ := by
  have key : Jᴴ * (J * Jᴴ + u • (1 : Mat)) = (Jᴴ * J + u • (1 : Mat)) * Jᴴ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
  unfold Rqc.resolventAt
  calc Jᴴ * (J * Jᴴ + u • (1 : Mat))⁻¹
      = (Jᴴ * J + u • (1 : Mat))⁻¹ * ((Jᴴ * J + u • (1 : Mat)) * Jᴴ) * (J * Jᴴ + u • (1 : Mat))⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h2, Matrix.one_mul]
    _ = (Jᴴ * J + u • (1 : Mat))⁻¹ * (Jᴴ * ((J * Jᴴ + u • (1 : Mat)) * (J * Jᴴ + u • (1 : Mat))⁻¹)) := by
        rw [← key]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.mul_nonsing_inv _ h1, Matrix.mul_one]

end

end Rqc

end
