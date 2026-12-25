import RqcLean.Entropy.Klein
import RqcLean.Matrix.Eigenvalues.Diagonalization
import RqcLean.Matrix.Functions.Log
import RqcLean.Matrix.Positive.Loewner
import RqcLean.Matrix.HilbertSchmidt.Norm
import RqcLean.Matrix.Eigenvalues.SpectralSum
import RqcLean.Haar.MatrixIntegral
import RqcLean.Probability.Integrable
import RqcLean.Analysis.Entropy
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# The Euclidean gradient of the von Neumann entropy and Jensen for the weighted norm

* `Rqc.gradS Y = −(log(Y/T) + S(Y))/T` (`T = re tr Y`, through `cfc Real.log`): `gradS_eq_eig`, `gradS_isHermitian`,
  `trace_mul_gradS : tr(Y gradS Y) = 0`, `vnEntropy_eq_trace`, continuity on positive definite matrices
  (`continuousOn_vnEntropy_posDef`, `continuousOn_gradS`);
* `Rqc.sandwichNormSq Y W = re tr(Y W Y Wᴴ) = ‖Y^{1/2} W Y^{1/2}‖₂²`: `sandwichNormSq_factor`, `frobSq_conj_eq_sandwichNormSq`,
  `sandwichNormSq_gradS : sandwichNormSq Y (gradS Y) = vnGradSq Y`;
* `Rqc.vnEntropyL_eq_gradS`, `Rqc.klein_grad` (Klein's inequality in gradient form
  `S(X′) − S(X) ≤ (T/T′) re tr(∇S(X)(X′ − X))`);
* Jensen for entrywise matrix integrals over a compact probability space: `frobSq_mint_le`, `sandwichNormSq_mint_le`.
-/

noncomputable section

namespace Rqc

section
open MeasureTheory Matrix
open scoped ComplexOrder
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## The Euclidean gradient of the entropy -/

/-- `gradS Y = −(log Y − log(tr Y) + S(Y)) / tr Y` (through `cfc Real.log`); for `Y ≻ 0` this is the
gradient `∇S(Y) = −L(Y/tr Y)/tr Y`, `L(ρ) = log ρ + S(ρ)`. -/
def gradS (Y : Mat) : Mat :=
  ((-(Y.trace.re)⁻¹ : ℝ) : ℂ) • (cfc Real.log Y + ((Rqc.vnEntropy Y - Real.log Y.trace.re : ℝ) : ℂ) • (1 : Mat))

/-- eigen weights of `gradS` -/
def gradSWeights {Y : Mat} (hY : Y.IsHermitian) : Fin d → ℝ :=
  fun i => -(Real.log (hY.eigenvalues i) + (Rqc.vnEntropy Y - Real.log Y.trace.re)) / Y.trace.re

theorem gradS_eq_eig {Y : Mat} (hY : Y.IsHermitian) :
    gradS Y = Rqc.conjDiag (hY.eigenvectorUnitary : Mat) (Rqc.gradSWeights hY) := by
  have hU := hY.eigenvectorUnitary.2
  unfold gradS
  rw [hY.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  change _ • (Rqc.conjDiag _ (fun i => Real.log (hY.eigenvalues i)) + _) = _
  rw [conjDiag_add_smul_one hU, smul_conjDiag]
  congr 1; funext i; unfold Rqc.gradSWeights; ring

theorem gradS_isHermitian (Y : Mat) (hY : Y.IsHermitian) : (gradS Y)ᴴ = gradS Y := by
  rw [gradS_eq_eig hY, conjTranspose_conjDiag]

theorem trace_re_eq_sum {Y : Mat} (hY : Y.IsHermitian) : Y.trace.re = ∑ j, hY.eigenvalues j := by
  rw [hY.trace_eq_sum_eigenvalues, Complex.re_sum]; rfl

/-- `tr(Y · gradS Y) = 0` (`tr(ρ L(ρ)) = 0`) -/
theorem trace_mul_gradS {Y : Mat} (hY : Y.PosDef) : (Y * gradS Y).trace = 0 := by
  have hH := hY.1
  rw [gradS_eq_eig hH, trace_mul_conjDiag hH.eigenvectorUnitary.2 (spec_eq hH)]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  have hp := hY.eigenvalues_pos
  have hT : 0 < Y.trace.re := by
    rw [trace_re_eq_sum hH]
    exact Finset.sum_pos (fun j _ => hp j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hS := vnEntropy_eq_log_specSum hY hd
  simp only [Rqc.specSum_of_isHermitian hH, id] at hS
  rw [← trace_re_eq_sum hH] at hS
  norm_cast
  unfold Rqc.gradSWeights
  have e : ∀ i, hH.eigenvalues i * (-(Real.log (hH.eigenvalues i) + (Rqc.vnEntropy Y - Real.log Y.trace.re))
      / Y.trace.re) = -(hH.eigenvalues i * Real.log (hH.eigenvalues i)) / Y.trace.re
        - hH.eigenvalues i * (Rqc.vnEntropy Y - Real.log Y.trace.re) / Y.trace.re := fun i => by ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul,
    ← trace_re_eq_sum hH, Finset.sum_neg_distrib, hS]
  field_simp
  ring

/-! ## The sandwich norm `sandwichNormSq` -/

/-- `sandwichNormSq Y W = re tr(Y W Y Wᴴ) = ‖Y^{1/2} W Y^{1/2}‖₂²` -/
def sandwichNormSq (Y W : Mat) : ℝ := (Y * W * Y * Wᴴ).trace.re

/-- `sandwichNormSq (G Gᴴ) W = ‖Gᴴ W G‖₂²` -/
theorem sandwichNormSq_factor (G W : Mat) : Rqc.sandwichNormSq (G * Gᴴ) W = Rqc.frobSq (Gᴴ * W * G) := by
  have h := trace_conjTranspose_mul_self_eq ((Gᴴ * W * G)ᴴ)
  rw [conjTranspose_conjTranspose] at h
  have h2 : Rqc.frobSq ((Gᴴ * W * G)ᴴ) = Rqc.frobSq (Gᴴ * W * G) := by
    unfold Rqc.frobSq
    simp only [conjTranspose_apply, norm_star]
    exact Finset.sum_comm
  rw [h2] at h
  unfold Rqc.sandwichNormSq
  have e : (Gᴴ * W * G * (Gᴴ * W * G)ᴴ).trace = (G * Gᴴ * W * (G * Gᴴ) * Wᴴ).trace := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    have e2 : G * (Gᴴ * (W * (G * (Gᴴ * Wᴴ)))) = (G * Gᴴ) * (W * (G * (Gᴴ * Wᴴ))) := by
      simp only [Matrix.mul_assoc]
    rw [e2, trace_mul_comm (G * Gᴴ)]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [← e, h, Complex.ofReal_re]

/-- `‖G W Gᴴ‖₂² = sandwichNormSq (GᴴG) W` -/
theorem frobSq_conj_eq_sandwichNormSq (G W : Mat) : Rqc.frobSq (G * W * Gᴴ) = Rqc.sandwichNormSq (Gᴴ * G) W := by
  have h := sandwichNormSq_factor Gᴴ W
  rw [conjTranspose_conjTranspose] at h
  exact h.symm

theorem sandwichNormSq_gradS {Y : Mat} (hY : Y.PosDef) : Rqc.sandwichNormSq Y (gradS Y) = Rqc.vnGradSq Y := by
  have hH := hY.1
  unfold Rqc.sandwichNormSq
  rw [gradS_isHermitian Y hH, gradS_eq_eig hH, vnGradSq_of_isHermitian hH,
    re_trace_sandwich_conjDiag hH.eigenvectorUnitary.2 (spec_eq hH)]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp [Rqc.sqLogVar]
  have hp := hY.eigenvalues_pos
  have hT : 0 < Y.trace.re := by
    rw [trace_re_eq_sum hH]
    exact Finset.sum_pos (fun j _ => hp j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  unfold Rqc.sqLogVar
  rw [← vnEntropy_eq_Sent hH]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold normEig Rqc.gradSWeights
  rw [← trace_re_eq_sum hH, Real.log_div (hp i).ne' hT.ne']
  field_simp
  ring

/-! ## Continuity of `gradS` on positive definite matrices -/

theorem cfc_log_eq_conjDiag {Y : Mat} (hY : Y.IsHermitian) :
    cfc Real.log Y = Rqc.conjDiag (hY.eigenvectorUnitary : Mat) (fun i => Real.log (hY.eigenvalues i)) := by
  rw [hY.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl

/-- `S(Y) = log T − re tr(Y log Y)/T` for `Y ≻ 0`, `d > 0` -/
theorem vnEntropy_eq_trace {Y : Mat} (hY : Y.PosDef) (hd : 0 < d) :
    Rqc.vnEntropy Y = Real.log Y.trace.re - (Y * cfc Real.log Y).trace.re / Y.trace.re := by
  have hH := hY.1
  rw [vnEntropy_eq_log_specSum hY hd, cfc_log_eq_conjDiag hH, trace_mul_conjDiag hH.eigenvectorUnitary.2 (spec_eq hH),
    Complex.ofReal_re, trace_re_eq_sum hH]
  simp only [Rqc.specSum_of_isHermitian hH, id]

theorem continuous_trace_re : Continuous fun Y : Mat => Y.trace.re :=
  Complex.continuous_re.comp (continuous_id.matrix_trace)

theorem continuousOn_vnEntropy_posDef : ContinuousOn (Rqc.vnEntropy (ι := Fin d)) {X : Mat | X.PosDef} := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · exact continuousOn_const.congr fun X _ => vnEntropy_dim_zero hd X
  have hT := continuous_trace_re (d := d)
  have hpos : ∀ X ∈ {X : Mat | X.PosDef}, X.trace.re ≠ 0 := fun X hX => (Rqc.trace_re_pos hd hX).ne'
  have h1 : ContinuousOn (fun X : Mat => (X * cfc Real.log X).trace.re) {X : Mat | X.PosDef} :=
    (Complex.continuous_re.comp (continuous_id.matrix_trace)).comp_continuousOn
      (continuousOn_id.mul continuousOn_cfc_log)
  refine ((hT.continuousOn.log hpos).sub (h1.div hT.continuousOn hpos)).congr fun X hX => ?_
  exact vnEntropy_eq_trace hX hd

theorem continuousOn_gradS : ContinuousOn (gradS (d := d)) {X : Mat | X.PosDef} := by
  have hT := continuous_trace_re (d := d)
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact continuousOn_const.congr fun X _ => Subsingleton.elim (gradS X) (0 : Matrix (Fin 0) (Fin 0) ℂ)
  have hpos : ∀ X ∈ {X : Mat | X.PosDef}, X.trace.re ≠ 0 := fun X hX => (Rqc.trace_re_pos hd hX).ne'
  unfold gradS
  refine ContinuousOn.smul (f := fun X : Mat => ((-(X.trace.re)⁻¹ : ℝ) : ℂ)) ?_
    (continuousOn_cfc_log.add ?_)
  · exact Complex.continuous_ofReal.comp_continuousOn (hT.continuousOn.inv₀ hpos).neg
  · refine ContinuousOn.smul (f := fun X : Mat => ((Rqc.vnEntropy X - Real.log X.trace.re : ℝ) : ℂ))
      (g := fun _ : Mat => (1 : Mat)) ?_ continuousOn_const
    exact Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_vnEntropy_posDef.sub (hT.continuousOn.log hpos))

/-! ## Entrywise matrix integrals over a compact probability space -/

section mint

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

variable {μ}

/-- Jensen for the Frobenius norm: `‖∫F‖₂² ≤ ∫‖F‖₂²` -/
theorem frobSq_mint_le {F : Ω → Mat} (hF : Continuous F) :
    Rqc.frobSq (mint μ F) ≤ ∫ x, Rqc.frobSq (F x) ∂μ := by
  have hent : ∀ i j, ‖∫ x, F x i j ∂μ‖ ^ 2 ≤ ∫ x, ‖F x i j‖ ^ 2 ∂μ := by
    intro i j
    have hc : Continuous fun x => ‖F x i j‖ := continuous_norm.comp (hF.matrix_elem i j)
    have h1 : ‖∫ x, F x i j ∂μ‖ ≤ ∫ x, ‖F x i j‖ ∂μ := norm_integral_le_integral_norm _
    have h2 := Rqc.sq_integral_sub μ (integrable_of_cont_re hc) (integrable_of_cont_re (hc.pow 2))
    have h3 : 0 ≤ ∫ x, (‖F x i j‖ - ∫ y, ‖F y i j‖ ∂μ) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have h4 : ‖∫ x, F x i j ∂μ‖ ^ 2 ≤ (∫ x, ‖F x i j‖ ∂μ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith
  unfold Rqc.frobSq
  simp only [mint, of_apply]
  rw [integral_finsetSum (s := Finset.univ) (f := fun i x => ∑ j, ‖F x i j‖ ^ 2)
    fun i _ => integrable_of_cont_re
      (continuous_finsetSum _ fun j _ => (continuous_norm.comp (hF.matrix_elem i j)).pow 2)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum (s := Finset.univ) (f := fun j x => ‖F x i j‖ ^ 2)
    fun j _ => integrable_of_cont_re ((continuous_norm.comp (hF.matrix_elem i j)).pow 2)]
  exact Finset.sum_le_sum fun j _ => hent i j

/-- Jensen for the weighted norm, through congruences:
`sandwichNormSq Y (∫ A F Aᴴ) ≤ ∫ sandwichNormSq (Aᴴ Y A) F` for `Y ≻ 0`. -/
theorem sandwichNormSq_mint_le {Y : Mat} (hY : Y.PosDef) {A F : Ω → Mat} (hA : Continuous A)
    (hF : Continuous F) :
    Rqc.sandwichNormSq Y (mint μ (fun x => A x * F x * (A x)ᴴ)) ≤ ∫ x, Rqc.sandwichNormSq ((A x)ᴴ * Y * A x) (F x) ∂μ := by
  obtain ⟨G, rfl, -⟩ := exists_factor_of_posDef hY
  have hAF : Continuous fun x => A x * F x * (A x)ᴴ :=
    (hA.matrix_mul hF).matrix_mul hA.matrix_conjTranspose
  rw [sandwichNormSq_factor, mint_mul_left _ hAF, mint_mul_right _ (continuous_const.matrix_mul hAF)]
  refine (frobSq_mint_le ((continuous_const.matrix_mul hAF).matrix_mul continuous_const)).trans
    (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)))
  simp only
  have e : (A x)ᴴ * (G * Gᴴ) * A x = ((A x)ᴴ * G) * ((A x)ᴴ * G)ᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e, sandwichNormSq_factor]
  congr 1
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

end mint


/-! ## Klein's inequality in gradient form -/

/-- `cfc log = mlog` on Hermitian matrices -/
theorem cfc_log_eq_mlog {X : Mat} (hX : X.IsHermitian) : cfc Real.log X = mlog X := by
  rw [hX.cfc_eq, mlog_of_isHermitian hX]

/-- `L(X) = −(re tr X) · ∇S(X)` for the entropy logarithm `vnEntropyL` -/
theorem vnEntropyL_eq_gradS (hd : 0 < d) {X : Mat} (hX : X.PosDef) :
    Rqc.vnEntropyL X = ((-X.trace.re : ℝ) : ℂ) • gradS X := by
  have hT := Rqc.trace_re_pos hd hX
  unfold Rqc.vnEntropyL gradS
  rw [mlog_smul hX (inv_pos.mpr hT), cfc_log_eq_mlog hX.1, smul_smul, ← Complex.ofReal_mul,
    neg_mul_neg, mul_inv_cancel₀ hT.ne', Complex.ofReal_one, one_smul, Real.log_inv,
    Complex.coe_smul, sub_smul, neg_smul]
  abel

/-- **Klein in gradient form**: `S(X′) − S(X) ≤ (T/T′) re tr(∇S(X)(X′ − X))` -/
theorem klein_grad (hd : 0 < d) {X' X : Mat} (hX' : X'.PosDef) (hX : X.PosDef) :
    Rqc.vnEntropy X' - Rqc.vnEntropy X ≤ X.trace.re / X'.trace.re * (gradS X * (X' - X)).trace.re := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hT := Rqc.trace_re_pos hd hX
  have hT' := Rqc.trace_re_pos hd hX'
  have tr1 : ∀ (Y : Mat), 0 < Y.trace.re → ((Y.trace.re)⁻¹ • Y).trace.re = 1 := fun Y h => by
    rw [trace_smul, Complex.real_smul, Complex.re_ofReal_mul]; field_simp
  have hD := Drel_nonneg (hX'.smul (inv_pos.mpr hT')).posSemidef (hX.smul (inv_pos.mpr hT))
    (tr1 _ hT') (tr1 _ hT)
  rw [vnEntropy_sub_eq_unnorm hd hX' hX, vnEntropyL_eq_gradS hd hX]
  have h0 := trace_mul_gradS hX
  set g := gradS X
  have e1 : ((X'.trace.re⁻¹ • X' - X.trace.re⁻¹ • X) * (((-X.trace.re : ℝ) : ℂ) • g)).trace.re
      = -(X.trace.re / X'.trace.re) * (X' * g).trace.re + (X * g).trace.re := by
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, trace_sub, trace_smul,
      Complex.sub_re, Complex.real_smul, smul_eq_mul, Complex.re_ofReal_mul]
    field_simp
    ring
  have e2 : (g * (X' - X)).trace.re = (X' * g).trace.re - (X * g).trace.re := by
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re, trace_mul_comm g X', trace_mul_comm g X]
  rw [e1, e2, h0, Complex.zero_re]
  linarith

end

end Rqc

end
