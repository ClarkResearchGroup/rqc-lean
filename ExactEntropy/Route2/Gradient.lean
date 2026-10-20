import ExactEntropy.Variance.PropA
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Matrix.Order
import RqcLean.Matrix.Frobenius
import RqcLean.Matrix.SpecSum
import RqcLean.Probability.Integrable

/-!
# The entropy gradient, its pulled-back average, and Jensen (route2 plan, row `Gradient`)

Conventions (checked numerically, `route2_note.tex` §3 with the factor form of plan §0.1):
* `gradS Y = −(log(Y/T) + S(Y))/T`, `T = re tr Y`, the Euclidean gradient of `Sm` at `Y ≻ 0`
  (`∇S(Y) = −L(Y/tr Y)/tr Y`): `Sm(Y + tE) = Sm Y + t·re tr(gradS Y · E) + O(t²)`.
  Defined by the continuous functional calculus (`cfc Real.log`), no derivative;
  `gradS_eq_eig` is the eigen form.
* `Nw Y W = re tr(Y W Y Wᴴ)` (`= ‖Y^{1/2} W Y^{1/2}‖₂²`); `Nw Y (gradS Y) = Gm Y` (`Nw_gradS`),
  `tr(Y gradS Y) = 0` (`trace_mul_gradS`).
* `push B k V Y = W_Vᴴ Y W_V` (`W = Walk.W`): the state after the `k` steps `V` started at `Y`,
  so `Pk B f k Y = ∫ f (push B k V Y) ∂P k` (`Pk_eq_integral`).
* `gradPk B k Y = E_V[W_V gradS(push V Y) W_Vᴴ]` (entrywise integrals over `Walk.P k`), the gradient
  of `Pk B Sm k` at `Y`.  With `Y = N₀ = GᴴG` (`step_swap`), the note's `Z̄ = G (gradPk B k N₀) Gᴴ`,
  whose linear term is `re tr(Z̄ C′)` and whose squared HS norm is `Nw N₀ (gradPk B k N₀)`
  (`frobSq_conj_eq_Nw`).
* Jensen: `Nw Y (gradPk B k Y) ≤ Pk B Gm k Y` (`Nw_gradPk_le`) and, for differences,
  `Nw Y (gradPk B k Y′ − gradPk B k Y) ≤ ∫ Nw (push V Y) (gradS (push V Y′) − gradS (push V Y))`
  (`jensen_N`).
* `EU_swap`: Fubini between a Haar `U`-integral and the `k`-step path integral.
-/

open Rqc
open MeasureTheory Matrix
open scoped ComplexOrder

noncomputable section

namespace Route2

open Variance

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## Topological preliminaries -/

theorem isClosed_specIn (a b : ℝ) : IsClosed (Rqc.specIn (d := d) a b) := by
  have e : Rqc.specIn (d := d) a b = {X : Mat | Xᴴ = X} ∩ ⋂ x : Fin d → ℂ,
      ({X : Mat | a * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ X *ᵥ x).re} ∩
        {X : Mat | (star x ⬝ᵥ X *ᵥ x).re ≤ b * (star x ⬝ᵥ x).re}) := by
    ext X; simp [Rqc.specIn, Matrix.IsHermitian, forall_and]
  rw [e]
  have hq : ∀ x : Fin d → ℂ, Continuous fun X : Mat => (star x ⬝ᵥ X *ᵥ x).re := fun x =>
    Complex.continuous_re.comp
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
  refine IsClosed.inter (isClosed_eq continuous_id.matrix_conjTranspose continuous_id) ?_
  exact isClosed_iInter fun x =>
    (isClosed_le continuous_const (hq x)).inter (isClosed_le (hq x) continuous_const)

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

/-! ## Diagonal algebra in a fixed unitary frame -/

/-- `U diag(x) U*` for a real vector `x` -/
def fr (U : Mat) (x : Fin d → ℝ) : Mat := U * diagonal (fun i => ((x i : ℝ) : ℂ)) * star U

theorem fr_mul_fr {U : Mat} (hU : U ∈ unitaryGroup (Fin d) ℂ) (x y : Fin d → ℝ) :
    fr U x * fr U y = fr U (fun i => x i * y i) := by
  have h : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  unfold fr
  calc U * diagonal (fun i => ((x i : ℝ) : ℂ)) * star U * (U * diagonal (fun i => ((y i : ℝ) : ℂ)) * star U)
      = U * diagonal (fun i => ((x i : ℝ) : ℂ)) * (star U * U) * diagonal (fun i => ((y i : ℝ) : ℂ))
          * star U := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [h, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
      congr 3; funext i; push_cast; ring

theorem trace_fr {U : Mat} (hU : U ∈ unitaryGroup (Fin d) ℂ) (x : Fin d → ℝ) :
    (fr U x).trace = ((∑ i, x i : ℝ) : ℂ) := by
  have h : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  unfold fr
  rw [trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul, trace_diagonal]
  push_cast; rfl

theorem fr_conjTranspose (U : Mat) (x : Fin d → ℝ) : (fr U x)ᴴ = fr U x := by
  unfold fr
  rw [conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose, Matrix.star_eq_conjTranspose,
    conjTranspose_conjTranspose, Matrix.mul_assoc]
  have : (star fun i => ((x i : ℝ) : ℂ)) = fun i => ((x i : ℝ) : ℂ) := by
    funext i; simp
  rw [this]

theorem fr_add_smul_one {U : Mat} (hU : U ∈ unitaryGroup (Fin d) ℂ) (x : Fin d → ℝ) (c : ℝ) :
    fr U x + (c : ℂ) • (1 : Mat) = fr U (fun i => x i + c) := by
  have h : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  have e : (c : ℂ) • (1 : Mat) = U * diagonal (fun _ => (c : ℂ)) * star U := by
    rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h]
  unfold fr
  rw [e, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
  congr 3; funext i; push_cast; rfl

theorem smul_fr (U : Mat) (x : Fin d → ℝ) (r : ℝ) :
    (r : ℂ) • fr U x = fr U (fun i => r * x i) := by
  unfold fr
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [diagonal_apply_ne _ hij]

theorem trace_mul_fr {Y U : Mat} (hU : U ∈ unitaryGroup (Fin d) ℂ) {lam c : Fin d → ℝ}
    (hYe : Y = fr U lam) : (Y * fr U c).trace = ((∑ i, lam i * c i : ℝ) : ℂ) := by
  subst hYe; rw [fr_mul_fr hU, trace_fr hU]

theorem Nw_fr {Y U : Mat} (hU : U ∈ unitaryGroup (Fin d) ℂ) {lam c : Fin d → ℝ}
    (hYe : Y = fr U lam) :
    (Y * fr U c * Y * fr U c).trace.re = ∑ i, lam i ^ 2 * c i ^ 2 := by
  subst hYe
  rw [fr_mul_fr hU, fr_mul_fr hU, fr_mul_fr hU, trace_fr hU, Complex.ofReal_re]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ## The Euclidean gradient of the entropy -/

/-- `gradS Y = −(log Y − log(tr Y) + S(Y)) / tr Y` (through `cfc Real.log`); for `Y ≻ 0` this is the
gradient `∇S(Y) = −L(Y/tr Y)/tr Y`, `L(ρ) = log ρ + S(ρ)`. -/
def gradS (Y : Mat) : Mat :=
  ((-(Y.trace.re)⁻¹ : ℝ) : ℂ) • (cfc Real.log Y + ((Sm Y - Real.log Y.trace.re : ℝ) : ℂ) • (1 : Mat))

/-- eigen weights of `gradS` -/
def gw {Y : Mat} (hY : Y.IsHermitian) : Fin d → ℝ :=
  fun i => -(Real.log (hY.eigenvalues i) + (Sm Y - Real.log Y.trace.re)) / Y.trace.re

theorem spectral_fr {Y : Mat} (hY : Y.IsHermitian) :
    Y = fr (hY.eigenvectorUnitary : Mat) hY.eigenvalues := by
  conv_lhs => rw [hY.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]; rfl

theorem gradS_eq_eig {Y : Mat} (hY : Y.IsHermitian) :
    gradS Y = fr (hY.eigenvectorUnitary : Mat) (gw hY) := by
  have hU := hY.eigenvectorUnitary.2
  unfold gradS
  rw [hY.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  change _ • (fr _ (fun i => Real.log (hY.eigenvalues i)) + _) = _
  rw [fr_add_smul_one hU, smul_fr]
  congr 1; funext i; unfold gw; ring

theorem gradS_isHermitian (Y : Mat) (hY : Y.IsHermitian) : (gradS Y)ᴴ = gradS Y := by
  rw [gradS_eq_eig hY, fr_conjTranspose]

theorem trace_re_eq_sum {Y : Mat} (hY : Y.IsHermitian) : Y.trace.re = ∑ j, hY.eigenvalues j := by
  rw [hY.trace_eq_sum_eigenvalues, Complex.re_sum]; rfl

/-- `tr(Y · gradS Y) = 0` (`tr(ρ L(ρ)) = 0`) -/
theorem trace_mul_gradS {Y : Mat} (hY : Y.PosDef) : (Y * gradS Y).trace = 0 := by
  have hH := hY.1
  rw [gradS_eq_eig hH, trace_mul_fr hH.eigenvectorUnitary.2 (spectral_fr hH)]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  have hp := hY.eigenvalues_pos
  have hT : 0 < Y.trace.re := by
    rw [trace_re_eq_sum hH]
    exact Finset.sum_pos (fun j _ => hp j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hS := Sm_eq_log hY hd
  simp only [Rqc.specSum_of_isHermitian hH, id] at hS
  rw [← trace_re_eq_sum hH] at hS
  norm_cast
  unfold gw
  have e : ∀ i, hH.eigenvalues i * (-(Real.log (hH.eigenvalues i) + (Sm Y - Real.log Y.trace.re))
      / Y.trace.re) = -(hH.eigenvalues i * Real.log (hH.eigenvalues i)) / Y.trace.re
        - hH.eigenvalues i * (Sm Y - Real.log Y.trace.re) / Y.trace.re := fun i => by ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul,
    ← trace_re_eq_sum hH, Finset.sum_neg_distrib, hS]
  field_simp
  ring

/-! ## The weighted norm `Nw` -/

/-- `Nw Y W = re tr(Y W Y Wᴴ) = ‖Y^{1/2} W Y^{1/2}‖₂²` -/
def Nw (Y W : Mat) : ℝ := (Y * W * Y * Wᴴ).trace.re

/-- `Nw (G Gᴴ) W = ‖Gᴴ W G‖₂²` -/
theorem Nw_factor (G W : Mat) : Nw (G * Gᴴ) W = Rqc.frobSq (Gᴴ * W * G) := by
  have h := trace_conjTranspose_mul_self_eq ((Gᴴ * W * G)ᴴ)
  rw [conjTranspose_conjTranspose] at h
  have h2 : Rqc.frobSq ((Gᴴ * W * G)ᴴ) = Rqc.frobSq (Gᴴ * W * G) := by
    unfold Rqc.frobSq
    simp only [conjTranspose_apply, norm_star]
    exact Finset.sum_comm
  rw [h2] at h
  unfold Nw
  have e : (Gᴴ * W * G * (Gᴴ * W * G)ᴴ).trace = (G * Gᴴ * W * (G * Gᴴ) * Wᴴ).trace := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    have e2 : G * (Gᴴ * (W * (G * (Gᴴ * Wᴴ)))) = (G * Gᴴ) * (W * (G * (Gᴴ * Wᴴ))) := by
      simp only [Matrix.mul_assoc]
    rw [e2, trace_mul_comm (G * Gᴴ)]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [← e, h, Complex.ofReal_re]

/-- the note's `‖Z̄‖₂²`: `‖G W Gᴴ‖₂² = Nw (GᴴG) W` -/
theorem frobSq_conj_eq_Nw (G W : Mat) : Rqc.frobSq (G * W * Gᴴ) = Nw (Gᴴ * G) W := by
  have h := Nw_factor Gᴴ W
  rw [conjTranspose_conjTranspose] at h
  exact h.symm

theorem Nw_gradS {Y : Mat} (hY : Y.PosDef) : Nw Y (gradS Y) = Gm Y := by
  have hH := hY.1
  unfold Nw
  rw [gradS_isHermitian Y hH, gradS_eq_eig hH, Gm_of_isHermitian hH,
    Nw_fr hH.eigenvectorUnitary.2 (spectral_fr hH)]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp [Pointwise.G]
  have hp := hY.eigenvalues_pos
  have hT : 0 < Y.trace.re := by
    rw [trace_re_eq_sum hH]
    exact Finset.sum_pos (fun j _ => hp j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  unfold Pointwise.G
  rw [← Sm_eq_Sent hH]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold normEig gw
  rw [← trace_re_eq_sum hH, Real.log_div (hp i).ne' hT.ne']
  field_simp
  ring

/-! ## Continuity of `gradS` on positive definite matrices -/

theorem cfc_log_eq_fr {Y : Mat} (hY : Y.IsHermitian) :
    cfc Real.log Y = fr (hY.eigenvectorUnitary : Mat) (fun i => Real.log (hY.eigenvalues i)) := by
  rw [hY.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl

/-- `S(Y) = log T − re tr(Y log Y)/T` for `Y ≻ 0`, `d > 0` -/
theorem Sm_eq_trace {Y : Mat} (hY : Y.PosDef) (hd : 0 < d) :
    Sm Y = Real.log Y.trace.re - (Y * cfc Real.log Y).trace.re / Y.trace.re := by
  have hH := hY.1
  rw [Sm_eq_log hY hd, cfc_log_eq_fr hH, trace_mul_fr hH.eigenvectorUnitary.2 (spectral_fr hH),
    Complex.ofReal_re, trace_re_eq_sum hH]
  simp only [Rqc.specSum_of_isHermitian hH, id]

theorem continuous_trace_re : Continuous fun Y : Mat => Y.trace.re :=
  Complex.continuous_re.comp (continuous_id.matrix_trace)

theorem trace_re_pos {Y : Mat} (hY : Y.PosDef) (hd : 0 < d) : 0 < Y.trace.re := by
  rw [trace_re_eq_sum hY.1]
  exact Finset.sum_pos (fun j _ => hY.eigenvalues_pos j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩

theorem continuousOn_Sm_posDef : ContinuousOn (Sm (d := d)) {X : Mat | X.PosDef} := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · exact continuousOn_const.congr fun X _ => Sm_dim_zero hd X
  have hT := continuous_trace_re (d := d)
  have hpos : ∀ X ∈ {X : Mat | X.PosDef}, X.trace.re ≠ 0 := fun X hX => (trace_re_pos hX hd).ne'
  have h1 : ContinuousOn (fun X : Mat => (X * cfc Real.log X).trace.re) {X : Mat | X.PosDef} :=
    (Complex.continuous_re.comp (continuous_id.matrix_trace)).comp_continuousOn
      (continuousOn_id.mul continuousOn_cfc_log)
  refine ((hT.continuousOn.log hpos).sub (h1.div hT.continuousOn hpos)).congr fun X hX => ?_
  exact Sm_eq_trace hX hd

theorem continuousOn_gradS : ContinuousOn (gradS (d := d)) {X : Mat | X.PosDef} := by
  have hT := continuous_trace_re (d := d)
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact continuousOn_const.congr fun X _ => Subsingleton.elim (gradS X) (0 : Matrix (Fin 0) (Fin 0) ℂ)
  have hpos : ∀ X ∈ {X : Mat | X.PosDef}, X.trace.re ≠ 0 := fun X hX => (trace_re_pos hX hd).ne'
  unfold gradS
  refine ContinuousOn.smul (f := fun X : Mat => ((-(X.trace.re)⁻¹ : ℝ) : ℂ)) ?_
    (continuousOn_cfc_log.add ?_)
  · exact Complex.continuous_ofReal.comp_continuousOn (hT.continuousOn.inv₀ hpos).neg
  · refine ContinuousOn.smul (f := fun X : Mat => ((Sm X - Real.log X.trace.re : ℝ) : ℂ))
      (g := fun _ : Mat => (1 : Mat)) ?_ continuousOn_const
    exact Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_Sm_posDef.sub (hT.continuousOn.log hpos))

/-! ## Entrywise matrix integrals over a compact probability space -/

section mint

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- entrywise integral of a matrix-valued function -/
def mint (F : Ω → Mat) : Mat := Matrix.of fun i j => ∫ x, F x i j ∂μ

variable {μ}

theorem integrable_of_cont {f : Ω → ℂ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integrable_of_cont_re {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mint_mul_left (A : Mat) {F : Ω → Mat} (hF : Continuous F) :
    A * mint μ F = mint μ (fun x => A * F x) := by
  ext i j
  simp only [mint, mul_apply, of_apply]
  rw [integral_finsetSum _ fun k _ => (integrable_of_cont (hF.matrix_elem k j)).const_mul _]
  exact Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm

theorem mint_mul_right (A : Mat) {F : Ω → Mat} (hF : Continuous F) :
    mint μ F * A = mint μ (fun x => F x * A) := by
  ext i j
  simp only [mint, mul_apply, of_apply]
  rw [integral_finsetSum _ fun k _ => (integrable_of_cont (hF.matrix_elem i k)).mul_const _]
  exact Finset.sum_congr rfl fun k _ => (integral_mul_const _ _).symm

theorem mint_sub {F F' : Ω → Mat} (hF : Continuous F) (hF' : Continuous F') :
    mint μ F - mint μ F' = mint μ (fun x => F x - F' x) := by
  ext i j
  simp only [mint, Matrix.sub_apply, of_apply]
  exact (integral_sub (integrable_of_cont (hF.matrix_elem i j))
    (integrable_of_cont (hF'.matrix_elem i j))).symm

theorem trace_mint {F : Ω → Mat} (hF : Continuous F) :
    (mint μ F).trace = ∫ x, (F x).trace ∂μ := by
  simp only [trace, diag, mint, of_apply]
  rw [integral_finsetSum _ fun i _ => integrable_of_cont (hF.matrix_elem i i)]

theorem continuous_frobSq : Continuous (Rqc.frobSq (d := d)) := by
  unfold Rqc.frobSq
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_norm.comp ((continuous_apply j).comp (continuous_apply i))).pow 2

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
`Nw Y (∫ A F Aᴴ) ≤ ∫ Nw (Aᴴ Y A) F` for `Y ≻ 0`. -/
theorem Nw_mint_le {Y : Mat} (hY : Y.PosDef) {A F : Ω → Mat} (hA : Continuous A)
    (hF : Continuous F) :
    Nw Y (mint μ (fun x => A x * F x * (A x)ᴴ)) ≤ ∫ x, Nw ((A x)ᴴ * Y * A x) (F x) ∂μ := by
  obtain ⟨G, rfl, -⟩ := exists_factor_of_posDef hY
  have hAF : Continuous fun x => A x * F x * (A x)ᴴ :=
    (hA.matrix_mul hF).matrix_mul hA.matrix_conjTranspose
  rw [Nw_factor, mint_mul_left _ hAF, mint_mul_right _ (continuous_const.matrix_mul hAF)]
  refine (frobSq_mint_le ((continuous_const.matrix_mul hAF).matrix_mul continuous_const)).trans
    (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)))
  simp only
  have e : (A x)ᴴ * (G * Gᴴ) * A x = ((A x)ᴴ * G) * ((A x)ᴴ * G)ᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e, Nw_factor]
  congr 1
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

end mint

/-! ## The path push-forward `push` and the averaged gradient `gradPk` -/

/-- the state after the steps `V` (the walk's increments), started at `Y`: `W_Vᴴ Y W_V` -/
def push (B : Mat) (k : ℕ) (V : Fin k → HaarTwirl.UG d) (Y : Mat) : Mat :=
  (Walk.W B k V)ᴴ * Y * Walk.W B k V

theorem push_zero (B : Mat) (V : Fin 0 → HaarTwirl.UG d) (Y : Mat) : push B 0 V Y = Y := by
  simp [push, Walk.W]

theorem push_cons (B : Mat) (k : ℕ) (u : HaarTwirl.UG d) (V : Fin k → HaarTwirl.UG d) (Y : Mat) :
    push B (k + 1) (Fin.cons u V) Y = HaarTwirl.step B u (push B k V Y) := by
  unfold push
  rw [Walk.W_cons, step_eq]
  simp only [conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]

theorem push_posDef {B : Mat} (hB : IsUnit B.det) (k : ℕ) (V : Fin k → HaarTwirl.UG d) {Y : Mat}
    (hY : Y.PosDef) : (push B k V Y).PosDef :=
  hY.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (Walk.isUnit_W B hB k V))

theorem continuous_push (B : Mat) (k : ℕ) :
    Continuous fun p : Mat × (Fin k → HaarTwirl.UG d) => push B k p.2 p.1 := by
  unfold push
  have hW : Continuous fun p : Mat × (Fin k → HaarTwirl.UG d) => Walk.W B k p.2 :=
    (Walk.continuous_W B k).comp continuous_snd
  exact (hW.matrix_conjTranspose.matrix_mul continuous_fst).matrix_mul hW

theorem continuous_push_left (B : Mat) (k : ℕ) (Y : Mat) :
    Continuous fun V : Fin k → HaarTwirl.UG d => push B k V Y := by
  unfold push
  have hW := Walk.continuous_W B k
  exact (hW.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hW

theorem push_mem_specIn {B : Mat} (hB : IsUnit B.det) (k : ℕ) {a b : ℝ} (ha : 0 < a) :
    ∃ a' b' : ℝ, 0 < a' ∧ ∀ Y ∈ Rqc.specIn (d := d) a b, ∀ V : Fin k → HaarTwirl.UG d,
      push B k V Y ∈ Rqc.specIn a' b' := by
  induction k with
  | zero => exact ⟨a, b, ha, fun Y hY V => by rwa [push_zero]⟩
  | succ k ih =>
    obtain ⟨a', b', ha', h⟩ := ih
    refine ⟨a' / (Rqc.frobSq B⁻¹ + 1), max b' 0 * Rqc.frobSq B,
      div_pos ha' (by linarith [Rqc.frobSq_nonneg B⁻¹]), fun Y hY V => ?_⟩
    rw [← Fin.cons_self_tail V, push_cons]
    exact step_mem_specIn hB ha' (h Y hY _) _

/-- `P^k f (Y) = E f(W_Vᴴ Y W_V)` over the path measure -/
theorem Pk_eq_integral {f : Mat → ℝ} (hf : WinReg f) {B : Mat} (hB : IsUnit B.det) (k : ℕ)
    {Y : Mat} (hY : Y.PosDef) :
    Pk B f k Y = ∫ V, f (push B k V Y) ∂Walk.P k := by
  induction k generalizing f with
  | zero =>
    simp only [Pk_zero, push_zero, integral_const, probReal_univ, one_smul]
  | succ k ih =>
    rw [Pk_succ, ih (hf.P1step hB)]
    obtain ⟨a, b, ha, hab⟩ := posDef_mem_specIn hY
    obtain ⟨a', b', ha', hm⟩ := push_mem_specIn hB (k + 1) ha
    have hc : Continuous fun U : Fin (k + 1) → HaarTwirl.UG d => f (push B (k + 1) U Y) :=
      (hf a' b' ha').1.comp_continuous (continuous_push_left B (k + 1) Y) fun U => hm Y hab U
    rw [Rate.integral_cons k _ hc]
    simp only [P1, push_cons]

/-- the averaged pulled-back gradient `E_V[W_V gradS(W_Vᴴ Y W_V) W_Vᴴ]` (entrywise integrals) -/
def gradPk (B : Mat) (k : ℕ) (Y : Mat) : Mat :=
  mint (Walk.P k) fun V => Walk.W B k V * gradS (push B k V Y) * (Walk.W B k V)ᴴ

theorem gradPk_zero (B Y : Mat) : gradPk B 0 Y = gradS Y := by
  ext i j
  simp [gradPk, mint, push_zero, Walk.W, integral_const]

theorem continuous_gradPk_integrand {B : Mat} (hB : IsUnit B.det) (k : ℕ) {Y : Mat}
    (hY : Y.PosDef) :
    Continuous fun V : Fin k → HaarTwirl.UG d =>
      Walk.W B k V * gradS (push B k V Y) * (Walk.W B k V)ᴴ := by
  have hW := Walk.continuous_W B k
  have hg : Continuous fun V : Fin k → HaarTwirl.UG d => gradS (push B k V Y) :=
    continuousOn_gradS.comp_continuous (continuous_push_left B k Y) fun V => push_posDef hB k V hY
  exact (hW.matrix_mul hg).matrix_mul hW.matrix_conjTranspose

/-- continuity of `gradPk` on every spectral window -/
theorem continuousOn_gradPk {B : Mat} (hB : IsUnit B.det) (k : ℕ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (gradPk B k) (Rqc.specIn (d := d) a b) := by
  set S := Rqc.specIn (d := d) a b
  have : LocallyCompactSpace S := (isClosed_specIn a b).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hPD : ∀ Y ∈ S, Y.PosDef := fun Y hY => specIn_posDef ha hY
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have hW' : Continuous fun p : S × (Fin k → HaarTwirl.UG d) => Walk.W B k p.2 :=
    (Walk.continuous_W B k).comp continuous_snd
  have hY' : Continuous fun p : S × (Fin k → HaarTwirl.UG d) => (p.1 : Mat) :=
    continuous_subtype_val.comp continuous_fst
  have hg : Continuous fun p : S × (Fin k → HaarTwirl.UG d) =>
      (Walk.W B k p.2 * gradS (push B k p.2 p.1) * (Walk.W B k p.2)ᴴ) i j := by
    have hp : Continuous fun p : S × (Fin k → HaarTwirl.UG d) => push B k p.2 (p.1 : Mat) := by
      unfold push
      exact (hW'.matrix_conjTranspose.matrix_mul hY').matrix_mul hW'
    have hgr : Continuous fun p : S × (Fin k → HaarTwirl.UG d) => gradS (push B k p.2 p.1) :=
      continuousOn_gradS.comp_continuous hp fun p => push_posDef hB k p.2 (hPD _ p.1.2)
    exact (((hW'.matrix_mul hgr).matrix_mul hW'.matrix_conjTranspose).matrix_elem i j)
  have h := continuous_parametric_integral_of_continuous (μ := Walk.P (d := d) k)
    (f := fun (Y : S) (V : Fin k → HaarTwirl.UG d) =>
      (Walk.W B k V * gradS (push B k V Y) * (Walk.W B k V)ᴴ) i j) hg isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

/-- `tr(Y · gradPk B k Y) = 0` (the note's `tr Z̄ = 0`) -/
theorem trace_mul_gradPk {B : Mat} (hB : IsUnit B.det) (k : ℕ) {Y : Mat} (hY : Y.PosDef) :
    (Y * gradPk B k Y).trace = 0 := by
  have hc := continuous_gradPk_integrand hB k hY
  unfold gradPk
  rw [mint_mul_left _ hc, trace_mint (continuous_const.matrix_mul hc)]
  have h0 : ∀ V : Fin k → HaarTwirl.UG d,
      (Y * (Walk.W B k V * gradS (push B k V Y) * (Walk.W B k V)ᴴ)).trace = 0 := by
    intro V
    have e : (Y * (Walk.W B k V * gradS (push B k V Y) * (Walk.W B k V)ᴴ)).trace
        = (push B k V Y * gradS (push B k V Y)).trace := by
      unfold push
      rw [← Matrix.mul_assoc, trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e, trace_mul_gradS (push_posDef hB k V hY)]
  simp only [h0, integral_zero]

/-- **Jensen**: `‖Z̄‖₂² = Nw Y (gradPk B k Y) ≤ P^k Gm (Y)` -/
theorem Nw_gradPk_le {B : Mat} (hB : IsUnit B.det) (k : ℕ) {Y : Mat} (hY : Y.PosDef) :
    Nw Y (gradPk B k Y) ≤ Pk B Gm k Y := by
  have hW := Walk.continuous_W B k
  have hg : Continuous fun V : Fin k → HaarTwirl.UG d => gradS (push B k V Y) :=
    continuousOn_gradS.comp_continuous (continuous_push_left B k Y) fun V => push_posDef hB k V hY
  refine (Nw_mint_le hY hW hg).trans (le_of_eq ?_)
  rw [Pk_eq_integral WinReg_Gm hB k hY]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  exact Nw_gradS (push_posDef hB k V hY)

/-- **Jensen for differences** (`jensen_N`):
`Nw Y (gradPk Y′ − gradPk Y) ≤ E_V Nw (push V Y) (gradS (push V Y′) − gradS (push V Y))`. -/
theorem jensen_N {B : Mat} (hB : IsUnit B.det) (k : ℕ) {Y Y' : Mat} (hY : Y.PosDef)
    (hY' : Y'.PosDef) :
    Nw Y (gradPk B k Y' - gradPk B k Y) ≤
      ∫ V, Nw (push B k V Y) (gradS (push B k V Y') - gradS (push B k V Y)) ∂Walk.P k := by
  have hW := Walk.continuous_W B k
  have hg : ∀ {Z : Mat}, Z.PosDef →
      Continuous fun V : Fin k → HaarTwirl.UG d => gradS (push B k V Z) := fun hZ =>
    continuousOn_gradS.comp_continuous (continuous_push_left B k _) fun V => push_posDef hB k V hZ
  unfold gradPk
  rw [mint_sub (continuous_gradPk_integrand hB k hY') (continuous_gradPk_integrand hB k hY)]
  have e : (fun V : Fin k → HaarTwirl.UG d =>
      Walk.W B k V * gradS (push B k V Y') * (Walk.W B k V)ᴴ
        - Walk.W B k V * gradS (push B k V Y) * (Walk.W B k V)ᴴ)
      = fun V => Walk.W B k V * (gradS (push B k V Y') - gradS (push B k V Y)) * (Walk.W B k V)ᴴ := by
    funext V; rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [e]
  exact Nw_mint_le hY hW ((hg hY').sub (hg hY))

/-- **Fubini** between a Haar `U`-integral and the `k`-step path integral -/
theorem EU_swap (k : ℕ) {Φ : HaarTwirl.UG d → (Fin k → HaarTwirl.UG d) → ℝ}
    (hΦ : Continuous (Function.uncurry Φ)) :
    ∫ u, ∫ V, Φ u V ∂Walk.P k ∂HaarTwirl.haarU = ∫ V, ∫ u, Φ u V ∂HaarTwirl.haarU ∂Walk.P k :=
  integral_integral_swap (hΦ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

end Route2

#print axioms Route2.gradS_eq_eig
#print axioms Route2.trace_mul_gradS
#print axioms Route2.Nw_gradS
#print axioms Route2.frobSq_conj_eq_Nw
#print axioms Route2.continuousOn_gradS
#print axioms Route2.Pk_eq_integral
#print axioms Route2.continuousOn_gradPk
#print axioms Route2.trace_mul_gradPk
#print axioms Route2.Nw_gradPk_le
#print axioms Route2.jensen_N
#print axioms Route2.EU_swap
