import ExactEntropy.Variance.Klein2
import ExactEntropy.Variance.Telescope
import RqcLean.Matrix.HilbertSchmidt.Norm
import RqcLean.Matrix.Eigenvalues.SpectralSum
import RqcLean.Probability.Integrable
import RqcLean.Channel.HaarStep
import RqcLean.Analysis.Entropy
import RqcLean.Matrix.Eigenvalues.Diagonalization
import RqcLean.Entropy.Basic
import RqcLean.Entropy.Klein
import RqcLean.Matrix.Positive.AffineInvariantForm
import RqcLean.Matrix.Positive.Loewner
import RqcLean.Matrix.Eigenvalues.UnitaryInvariant

/-!
# Observables that are regular on spectral windows, along the walk

The entropy `Sm` and the entropy gradient `Gm` are not continuous on all matrices.  They are continuous and bounded on every
spectral window `specIn a b`, `0 < a` (`WinReg`), and the walk stays surely in such a window (`Walk.X_mem_specIn`).

* `WinReg` is preserved by the one-step Markov operator `P1` and by `Pk` (`WinReg.P1step`, `WinReg.Pkstep`), by squares,
  multiples and differences, and holds for `Sm`, `√Gm` and `Gm`.
* For window-regular observables: continuity along the walk (`WinReg.continuous_X`), the tower property (`tower_W`) and the
  telescope of the variance (`var_telescope_W`).
* The set-up of the per-step variance bounds: `walk_setup` (eigenvalues of `Bᴴ B` within `ε < 1` of `1`),
  `isUnit_det_of_BB`, and `step_swap`: `F (step B u Y) = F (Gᴴ (u A uᴴ) G)` for spectral `F`, `Y = G Gᴴ`, `A = B Bᴴ`.
-/

open Rqc
open MeasureTheory Matrix
open scoped ComplexOrder

noncomputable section

namespace Variance

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## One step on spectral windows -/

theorem step_mem_specIn {B : Mat} (hB : IsUnit B.det) {a b : ℝ} (ha : 0 < a) {N : Mat}
    (hN : N ∈ Rqc.specIn a b) (u : Rqc.UG d) :
    HaarStep.step B u N ∈
      Rqc.specIn (a / (Rqc.frobSq B⁻¹ + 1)) (max b 0 * Rqc.frobSq B) := by
  have hK : HaarStep.step B u N = ((u : Mat) * B)ᴴ * N * ((u : Mat) * B) := by
    rw [step_eq]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  refine ⟨?_, fun x => ?_⟩
  · rw [hK]; exact isHermitian_conjTranspose_mul_mul _ hN.1
  rw [hK, quad_congr, re_dot_self]
  set y := ((u : Mat) * B) *ᵥ x
  obtain ⟨h1, h2⟩ := hN.2 y
  rw [re_dot_self] at h1 h2
  have hu : (u : Mat)ᴴ * (u : Mat) = 1 := conjTranspose_mul_self_of_mem_unitaryGroup u.2
  have hy : Rqc.vecNormSq y = Rqc.vecNormSq (B *ᵥ x) := by
    simp only [y, ← mulVec_mulVec]; exact vecNormSq_mulVec_of_isometry hu _
  have hup : Rqc.vecNormSq (B *ᵥ x) ≤ Rqc.frobSq B * Rqc.vecNormSq x := Rqc.normSq_mulVec_le B x
  have hlo : Rqc.vecNormSq x ≤ Rqc.frobSq B⁻¹ * Rqc.vecNormSq (B *ᵥ x) := by
    have h := Rqc.normSq_mulVec_le B⁻¹ (B *ᵥ x)
    rwa [mulVec_mulVec, nonsing_inv_mul _ hB, one_mulVec] at h
  have hf := Rqc.frobSq_nonneg B⁻¹
  have hBx0 := vecNormSq_nonneg (B *ᵥ x)
  rw [hy] at h1 h2
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  · have hb : b * Rqc.vecNormSq (B *ᵥ x) ≤ max b 0 * Rqc.vecNormSq (B *ᵥ x) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hBx0
    have := mul_le_mul_of_nonneg_left hup (le_max_right b 0)
    nlinarith

theorem continuous_step_left (B N : Mat) :
    Continuous fun u : Rqc.UG d => HaarStep.step B u N := by
  have hu : Continuous fun u : Rqc.UG d => (u : Mat) := Rqc.continuous_coe
  simp only [step_eq]
  exact (((continuous_const.matrix_mul hu.star).matrix_mul continuous_const).matrix_mul
    hu).matrix_mul continuous_const

theorem continuous_step_right (B : Mat) (u : Rqc.UG d) :
    Continuous fun N : Mat => HaarStep.step B u N := by
  simp only [step_eq]
  exact ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_mul
    continuous_const

theorem step_posDef {B : Mat} (hB : IsUnit B.det) {N : Mat} (hN : N.PosDef)
    (u : Rqc.UG d) : (HaarStep.step B u N).PosDef := by
  obtain ⟨a, b, ha, hab⟩ := posDef_mem_specIn hN
  exact specIn_posDef (div_pos ha (by linarith [Rqc.frobSq_nonneg B⁻¹])) (step_mem_specIn hB ha hab u)

/-! ## Regularity on spectral windows -/

/-- continuity and boundedness on every spectral window `specIn a b`, `0 < a` -/
def WinReg (F : Mat → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a →
    ContinuousOn F (Rqc.specIn a b) ∧ ∃ M : ℝ, ∀ X ∈ Rqc.specIn a b, |F X| ≤ M

/-- along the walk, `V ↦ f (X_t V)` is continuous for window-regular `f` -/
theorem WinReg.continuous_X {f : Mat → ℝ} (hf : WinReg f) {B : Mat} (hB : IsUnit B.det) (t : ℕ) :
    Continuous fun V => f (Walk.X B t V) :=
  (hf _ _ (Walk.winLo_pos B t)).1.comp_continuous (Walk.continuous_X B t) (Walk.X_mem_specIn B hB t)

theorem WinReg.continuous_comp {F : Mat → ℝ} (hF : WinReg F) {B : Mat} (hB : IsUnit B.det)
    {a b : ℝ} (ha : 0 < a) {N : Mat} (hN : N ∈ Rqc.specIn a b) :
    Continuous fun u : Rqc.UG d => F (HaarStep.step B u N) :=
  (hF _ (max b 0 * Rqc.frobSq B) (div_pos ha (by linarith [Rqc.frobSq_nonneg B⁻¹]))).1.comp_continuous
    (continuous_step_left B N) (fun u => step_mem_specIn hB ha hN u)

theorem WinReg.continuous_comp_posDef {F : Mat → ℝ} (hF : WinReg F) {B : Mat}
    (hB : IsUnit B.det) {N : Mat} (hN : N.PosDef) :
    Continuous fun u : Rqc.UG d => F (HaarStep.step B u N) := by
  obtain ⟨a, b, ha, hab⟩ := posDef_mem_specIn hN
  exact hF.continuous_comp hB ha hab

theorem integrable_comp_step {F : Mat → ℝ} (hF : WinReg F) {B : Mat} (hB : IsUnit B.det)
    {N : Mat} (hN : N.PosDef) :
    Integrable (fun u : Rqc.UG d => F (HaarStep.step B u N)) Rqc.haarU :=
  Rqc.integrable_of_continuous _ (hF.continuous_comp_posDef hB hN)

theorem WinReg.P1step {F : Mat → ℝ} (hF : WinReg F) {B : Mat} (hB : IsUnit B.det) :
    WinReg (P1 B F) := by
  intro a b ha
  have ha' : 0 < a / (Rqc.frobSq B⁻¹ + 1) := div_pos ha (by linarith [Rqc.frobSq_nonneg B⁻¹])
  obtain ⟨hc, M, hM⟩ := hF _ (max b 0 * Rqc.frobSq B) ha'
  have hmem := fun {N : Mat} (hN : N ∈ Rqc.specIn a b) (u : Rqc.UG d) =>
    step_mem_specIn hB ha hN u
  refine ⟨?_, M, fun X hX => ?_⟩
  · refine continuousOn_of_dominated (bound := fun _ => M) (fun X hX => ?_) (fun X hX => ?_)
      (integrable_const _) (Filter.Eventually.of_forall fun u => ?_)
    · exact (hF.continuous_comp hB ha hX).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]; exact hM _ (hmem hX u)
    · exact hc.comp (continuous_step_right B u).continuousOn fun N hN => hmem hN u
  · have h := norm_integral_le_of_norm_le_const (μ := Rqc.haarU (d := d))
      (f := fun u => F (HaarStep.step B u X)) (C := M)
      (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hM _ (hmem hX u))
    simpa [Variance.P1, probReal_univ] using h

theorem WinReg.Pkstep {F : Mat → ℝ} (hF : WinReg F) {B : Mat} (hB : IsUnit B.det) (k : ℕ) :
    WinReg (Pk B F k) := by
  induction k generalizing F with
  | zero => exact hF
  | succ k ih => exact ih (hF.P1step hB)

theorem WinReg.sq {f : Mat → ℝ} (hf : WinReg f) : WinReg (fun X => f X ^ 2) := by
  intro a b ha
  obtain ⟨hc, M, hM⟩ := hf a b ha
  refine ⟨hc.pow 2, M ^ 2, fun X hX => ?_⟩
  show |f X ^ 2| ≤ M ^ 2
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hM X hX) 2

theorem WinReg.const_mul {f : Mat → ℝ} (hf : WinReg f) (c : ℝ) : WinReg (fun X => c * f X) := by
  intro a b ha
  obtain ⟨hc, M, hM⟩ := hf a b ha
  refine ⟨continuousOn_const.mul hc, |c| * M, fun X hX => ?_⟩
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM X hX) (abs_nonneg c)

theorem WinReg.sub {f g : Mat → ℝ} (hf : WinReg f) (hg : WinReg g) :
    WinReg (fun X => f X - g X) := by
  intro a b ha
  obtain ⟨hc, M, hM⟩ := hf a b ha
  obtain ⟨hc', M', hM'⟩ := hg a b ha
  refine ⟨hc.sub hc', M + M', fun X hX => ?_⟩
  exact (abs_sub _ _).trans (add_le_add (hM X hX) (hM' X hX))

theorem WinReg_Sm : WinReg (Rqc.vnEntropy (ι := Fin d)) := by
  intro a b ha
  rcases Nat.eq_zero_or_pos d with hd | hd
  · refine ⟨continuousOn_const (c := (0 : ℝ)) |>.congr fun X _ => vnEntropy_dim_zero hd X, 0,
      fun X _ => by rw [vnEntropy_dim_zero hd X]; simp⟩
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun _ hx => lt_of_lt_of_le ha hx.1
  have clog : ContinuousOn Real.log (Set.Icc a b) :=
    Real.continuousOn_log.mono fun x hx => (hsub hx).ne'
  have c2 := Rqc.continuousOn_specSum (d := d) (fun x => x * Real.log x)
    (continuousOn_id.mul clog)
  have c5 := Rqc.continuousOn_specSum (d := d) (a := a) (b := b) id continuousOn_id
  have hpos : ∀ X ∈ (Rqc.specIn a b : Set Mat), 0 < Rqc.specSum id X := by
    intro X hX
    have hP := specIn_posDef ha hX
    rw [Rqc.specSum_of_isHermitian hP.1]
    exact Finset.sum_pos (fun j _ => hP.eigenvalues_pos j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  refine ⟨?_, Real.log d, fun X hX => ?_⟩
  · refine ((c5.log fun X hX => (hpos X hX).ne').sub (c2.div c5 fun X hX => (hpos X hX).ne'))
      |>.congr fun X hX => ?_
    exact vnEntropy_eq_log_specSum (specIn_posDef ha hX) hd
  · have hP := specIn_posDef ha hX
    rw [vnEntropy_eq_Sent hP.1]
    have h0 := Rqc.Sent_nonneg (normEig_pos hP) (normEig_sum hP hd)
    have h1 := Rqc.Sent_le_log (normEig_pos hP) (normEig_sum hP hd)
    rw [abs_of_nonneg h0]; exact h1

theorem WinReg_sqrtGm : WinReg (fun X : Mat => Real.sqrt (Rqc.vnGradSq X)) := by
  intro a b ha
  refine ⟨(continuousOn_vnGradSq ha).sqrt, Real.sqrt (4 * Real.exp (-2) + Real.log d ^ 2),
    fun X hX => ?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rcases Nat.eq_zero_or_pos d with hd | hd
  · rw [vnGradSq_dim_zero hd X]; positivity
  have hP := specIn_posDef ha hX
  have hpos := normEig_pos hP
  have hsum := normEig_sum hP hd
  rw [vnGradSq_of_isHermitian hP.1]
  have h := Pointwise.G_le_aux hpos hsum 1 (Rqc.entry_le_one_of_sum_eq_one hpos hsum)
  have h0 := Rqc.Sent_nonneg hpos hsum
  have h1 := Rqc.Sent_le_log hpos hsum
  have : Rqc.Sent (normEig hP.1) ^ 2 ≤ Real.log d ^ 2 := pow_le_pow_left₀ h0 h1 2
  linarith

theorem WinReg_Gm : WinReg (Rqc.vnGradSq (d := d)) := by
  have h := (WinReg_sqrtGm (d := d)).sq
  have e : (fun X : Mat => Real.sqrt (Rqc.vnGradSq X) ^ 2) = Rqc.vnGradSq := funext fun X => Real.sq_sqrt (vnGradSq_nonneg X)
  rwa [e] at h

/-! ## Window-regular observables along the walk -/

theorem integral_X_succ_W {g : Mat → ℝ} (hg : WinReg g) {B : Mat} (hB : IsUnit B.det) (t : ℕ) :
    ∫ V, g (Walk.X B (t + 1) V) ∂Walk.P (t + 1)
      = ∫ V, ∫ u, g (HaarStep.step B u (Walk.X B t V)) ∂Rqc.haarU ∂Walk.P t :=
  integral_X_succ (hg.continuous_X hB) t

theorem tower_W {f : Mat → ℝ} (hf : WinReg f) {B : Mat} (hB : IsUnit B.det) (s j : ℕ) :
    ∫ V, f (Walk.X B (j + s) V) ∂Walk.P (j + s) = ∫ V, Pk B f s (Walk.X B j V) ∂Walk.P j :=
  tower (hf.continuous_X hB) s j

theorem var_telescope_W {f : Mat → ℝ} (hf : WinReg f) {B : Mat} (hB : IsUnit B.det) (t : ℕ) :
    pvar t (f ∘ Walk.X B t)
      = ∑ j ∈ Finset.range t, ∫ V, cvar B (Pk B f (t - 1 - j)) (Walk.X B j V) ∂Walk.P j :=
  var_telescope (hf.continuous_X hB) t

/-! ## Spectral and nonnegative observables -/

theorem IsSpectral.Pk {f : Mat → ℝ} (hf : IsSpectral f) (B : Mat) (k : ℕ) :
    IsSpectral (Variance.Pk B f k) := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih => exact ih (isSpectral_P1_step f B)

theorem Pk_nonneg {f : Mat → ℝ} (hf : ∀ X, 0 ≤ f X) (B : Mat) (k : ℕ) (X : Mat) :
    0 ≤ Variance.Pk B f k X := by
  induction k generalizing f with
  | zero => exact hf X
  | succ k ih => exact ih (fun Y => integral_nonneg fun u => hf _)

/-! ## Set-up of the per-step bounds -/

theorem isUnit_det_of_BB {B C : Mat} {ε : ℝ} (hε1 : ε < 1) (hBB : B * Bᴴ = 1 + C)
    (hlo : (ε • (1 : Mat) + C).PosSemidef) : IsUnit B.det := by
  have h1ε : 0 < 1 - ε := by linarith
  have hApd : (1 + C).PosDef := by
    have e : 1 + C = (1 - ε) • (1 : Mat) + (ε • (1 : Mat) + C) := by
      rw [sub_smul, one_smul]; abel
    rw [e]
    exact (PosDef.one.smul h1ε).add_posSemidef hlo
  have hdet := hApd.det_pos
  rw [← hBB, det_mul, det_conjTranspose] at hdet
  rw [isUnit_iff_ne_zero]
  intro h0
  rw [h0, zero_mul] at hdet
  exact lt_irrefl _ hdet

/-- **Set-up of the per-step bounds.**  If the eigenvalues of `Bᴴ B` lie within `ε < 1` of `1`, then `B`
is invertible and `C = B Bᴴ − 1` is Hermitian with `−ε ⪯ C ⪯ ε`. -/
theorem walk_setup {B : Mat} {ε : ℝ} (hε1 : ε < 1)
    (heig : ∀ i, |(isHermitian_conjTranspose_mul_self B).eigenvalues i - 1| ≤ ε) :
    IsUnit B.det ∧ (B * Bᴴ - 1)ᴴ = B * Bᴴ - 1 ∧
      (ε • (1 : Mat) - (B * Bᴴ - 1)).PosSemidef ∧ (ε • (1 : Mat) + (B * Bᴴ - 1)).PosSemidef := by
  have heig' : ∀ i, 1 - ε ≤ (isHermitian_conjTranspose_mul_self B).eigenvalues i ∧
      (isHermitian_conjTranspose_mul_self B).eigenvalues i ≤ 1 + ε := fun i => by
    have := abs_le.mp (heig i); constructor <;> linarith
  have hlo : 0 < 1 - ε := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hApd : (Bᴴ * B).PosDef := by
      have e : Bᴴ * B = (1 - ε) • (1 : Mat) + (Bᴴ * B - (1 - ε) • (1 : Mat)) := by abel
      rw [e]
      exact (PosDef.one.smul hlo).add_posSemidef
        (psd_sub_of_eig_ge (isHermitian_conjTranspose_mul_self B) fun i => (heig' i).1)
    have hdet := hApd.det_pos
    rw [det_mul, det_conjTranspose] at hdet
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h0, mul_zero] at hdet
    exact lt_irrefl _ hdet
  · rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  · have hH' := isHermitian_mul_conjTranspose_self B
    have heigBB : ∀ i, 1 - ε ≤ hH'.eigenvalues i ∧ hH'.eigenvalues i ≤ 1 + ε := fun i => by
      rw [eig_mul_conj_eq B]; exact heig' i
    have e : ε • (1 : Mat) - (B * Bᴴ - 1) = (1 + ε) • (1 : Mat) - B * Bᴴ := by
      rw [add_smul, one_smul]; abel
    rw [e]; exact psd_sub_of_eig_le hH' fun i => (heigBB i).2
  · have hH' := isHermitian_mul_conjTranspose_self B
    have heigBB : ∀ i, 1 - ε ≤ hH'.eigenvalues i ∧ hH'.eigenvalues i ≤ 1 + ε := fun i => by
      rw [eig_mul_conj_eq B]; exact heig' i
    have e : ε • (1 : Mat) + (B * Bᴴ - 1) = B * Bᴴ - (1 - ε) • (1 : Mat) := by
      rw [sub_smul, one_smul]; abel
    rw [e]; exact psd_sub_of_eig_ge hH' fun i => (heigBB i).1

/-- `F (step B u Y) = F (Gᴴ (u A uᴴ) G)` for spectral `F`, `Y = G Gᴴ`, `A = B Bᴴ`. -/
theorem step_swap {F : Mat → ℝ} (hF : IsSpectral F) (B G : Mat) (u : Rqc.UG d) :
    F (HaarStep.step B u (G * Gᴴ)) = F (Gᴴ * ((u : Mat) * (B * Bᴴ) * (u : Mat)ᴴ) * G) := by
  have h := hF.swap (Bᴴ * (u : Mat)ᴴ * G)
  have e1 : HaarStep.step B u (G * Gᴴ) = (Bᴴ * (u : Mat)ᴴ * G) * (Bᴴ * (u : Mat)ᴴ * G)ᴴ := by
    rw [step_eq]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have e2 : (Bᴴ * (u : Mat)ᴴ * G)ᴴ * (Bᴴ * (u : Mat)ᴴ * G) =
      Gᴴ * ((u : Mat) * (B * Bᴴ) * (u : Mat)ᴴ) * G := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e1, h, e2]

end Variance
