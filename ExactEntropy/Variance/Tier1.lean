import ExactEntropy.Variance.OneStep1
import RqcLean.Haar.Poincare.Statement
import ExactEntropy.Variance.Telescope
import ExactEntropy.Walk.Moments
import RqcLean.Matrix.SpecSum
import RqcLean.Probability.Integrable
import ExactEntropy.HaarStep
import RqcLean.Matrix.Frame
import RqcLean.Matrix.Klein
import RqcLean.Matrix.Loewner
import RqcLean.Matrix.UnitaryInvariant

/-!
# Tier 1 variance bound: `Var S_t ≤ 138 t ε² log² d / d`

Setting: `A = Bᴴ B` with eigenvalues in `[1 − ε, 1 + ε]`, `0 ≤ ε ≤ 1/33`, `2 ≤ d`, `PoincareU d`.

* The entropy `Sm` is not continuous on all matrices (it jumps off the Hermitian matrices and at
  `0`), so the telescope of `Telescope.lean` (which asks for global continuity) is re-run here for
  observables that are only *window-continuous*: `WinCont f` = continuous on every Rayleigh window
  `specIn a b`, `a > 0`.  The walk stays surely in such a window (`Walk.X_mem_specIn`) and one step
  maps `specIn a b` into `specIn (a(1−ε)) (b(1+ε))` (`step_specIn`); `WinCont` is preserved by `P1`
  (`WinCont.P1`, parametric integral over the compact `U(d)` on the closed, hence locally compact,
  window).
* `Modulus F M` is the Loewner modulus `X ≻ 0, aX ⪯ Y ⪯ bX ⇒ |F X − F Y| ≤ (b/a − a/b)·M`;
  `modulus_P1` (congruence preserves the sandwich, then integrate), `modulus_Pk`.
* `var_S_tier1`: telescope, then each conditional variance is the Haar variance of
  `g u = Pk Sm s (step B u Y)` (Lipschitz by `g_lipschitz` with `M = log d`, phase invariant by
  `g_phase`), bounded by `PoincareU_lip`; numerics `(2/d) L² ≤ 138 ε² log² d / d`.
* Reconciliation of `Bᴴ B` (walk, `ε`) vs `B Bᴴ` (`g_lipschitz`): the two have the same
  characteristic polynomial, hence the same eigenvalues (`eig_mul_conj_eq`).
-/

open MeasureTheory Matrix Rqc
open scoped ComplexOrder

noncomputable section

namespace Variance

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## Eigenvalue bounds ⇒ Loewner / Rayleigh bounds -/

theorem psd_sub_of_eig_ge {H : Mat} (hH : H.IsHermitian) {c : ℝ}
    (h : ∀ i, c ≤ hH.eigenvalues i) : (H - c • (1 : Mat)).PosSemidef := by
  set V : Mat := (hH.eigenvectorUnitary : Mat)
  have hV : V ∈ unitaryGroup (Fin d) ℂ := hH.eigenvectorUnitary.2
  have h1 : V * star V = 1 := mem_unitaryGroup_iff.mp hV
  have e : H - c • (1 : Mat) =
      V * diagonal (fun i => (((hH.eigenvalues i - c : ℝ)) : ℂ)) * Vᴴ := by
    have hd : diagonal (fun i => (((hH.eigenvalues i - c : ℝ)) : ℂ)) =
        diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) - (c : ℂ) • (1 : Mat) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← Matrix.star_eq_conjTranspose, h1]
    conv_lhs => rw [spec_eq hH]
    simp [Complex.coe_smul, V]
  rw [e]
  refine PosSemidef.mul_mul_conjTranspose_same ?_ V
  rw [posSemidef_diagonal_iff]
  intro i
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr (h i))

theorem psd_sub_of_eig_le {H : Mat} (hH : H.IsHermitian) {c : ℝ}
    (h : ∀ i, hH.eigenvalues i ≤ c) : (c • (1 : Mat) - H).PosSemidef := by
  set V : Mat := (hH.eigenvectorUnitary : Mat)
  have hV : V ∈ unitaryGroup (Fin d) ℂ := hH.eigenvectorUnitary.2
  have h1 : V * star V = 1 := mem_unitaryGroup_iff.mp hV
  have e : c • (1 : Mat) - H =
      V * diagonal (fun i => (((c - hH.eigenvalues i : ℝ)) : ℂ)) * Vᴴ := by
    have hd : diagonal (fun i => (((c - hH.eigenvalues i : ℝ)) : ℂ)) =
        (c : ℂ) • (1 : Mat) - diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← Matrix.star_eq_conjTranspose, h1]
    conv_lhs => rw [spec_eq hH]
    simp [Complex.coe_smul, V]
  rw [e]
  refine PosSemidef.mul_mul_conjTranspose_same ?_ V
  rw [posSemidef_diagonal_iff]
  intro i
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr (h i))

theorem t1_re_dot_self (x : Fin d → ℂ) : (star x ⬝ᵥ x).re = Rqc.vecNormSq x := by
  rw [← re_quad_one, one_mulVec]

theorem mem_specIn_of_eig {H : Mat} (hH : H.IsHermitian) {lo hi : ℝ}
    (h : ∀ i, lo ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ hi) : H ∈ Rqc.specIn lo hi := by
  refine ⟨hH, fun x => ?_⟩
  have h1 := re_quad_nonneg (psd_sub_of_eig_ge hH fun i => (h i).1) x
  have h2 := re_quad_nonneg (psd_sub_of_eig_le hH fun i => (h i).2) x
  rw [re_quad_sub, re_quad_smul, re_quad_one] at h1
  rw [re_quad_sub, re_quad_smul, re_quad_one] at h2
  rw [t1_re_dot_self]
  constructor <;> linarith

theorem specIn_mono {a b b' : ℝ} (hb : b ≤ b') :
    Rqc.specIn (d := d) a b ⊆ Rqc.specIn a b' := by
  intro X hX
  refine ⟨hX.1, fun x => ⟨(hX.2 x).1, ?_⟩⟩
  have h0 : 0 ≤ (star x ⬝ᵥ x).re := by rw [t1_re_dot_self]; exact nsq_nonneg x
  have := (hX.2 x).2
  nlinarith

theorem isClosed_specIn (a b : ℝ) : IsClosed (Rqc.specIn (d := d) a b) := by
  have hq : ∀ x : Fin d → ℂ, Continuous fun X : Mat => (star x ⬝ᵥ X *ᵥ x).re := fun x =>
    Complex.continuous_re.comp (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
  have e : Rqc.specIn (d := d) a b = {X : Mat | Xᴴ = X} ∩ ⋂ x : Fin d → ℂ,
      ({X : Mat | a * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ X *ᵥ x).re} ∩
        {X : Mat | (star x ⬝ᵥ X *ᵥ x).re ≤ b * (star x ⬝ᵥ x).re}) := by
    ext X
    simp only [Rqc.specIn, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rfl
  rw [e]
  refine (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    (isClosed_iInter fun x => ?_)
  exact (isClosed_le continuous_const (hq x)).inter (isClosed_le (hq x) continuous_const)

/-- a positive definite matrix lies in some window `specIn a b` with `a > 0` -/
theorem t1_posDef_mem_specIn {X : Mat} (hX : X.PosDef) :
    ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ X ∈ Rqc.specIn a b := by
  have hp := hX.eigenvalues_pos
  set lam := hX.1.eigenvalues
  have hS : 0 ≤ ∑ i, (lam i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hp i)).le
  refine ⟨1 / (1 + ∑ i, (lam i)⁻¹), ∑ i, lam i, by positivity,
    Finset.sum_nonneg fun i _ => (hp i).le, mem_specIn_of_eig hX.1 fun i => ⟨?_, ?_⟩⟩
  · have hi : (lam i)⁻¹ ≤ ∑ j, (lam j)⁻¹ :=
      Finset.single_le_sum (f := fun j => (lam j)⁻¹) (fun j _ => (inv_pos.2 (hp j)).le)
        (Finset.mem_univ i)
    rw [div_le_iff₀ (by positivity)]
    have := hp i
    have h2 : lam i * (lam i)⁻¹ = 1 := mul_inv_cancel₀ (hp i).ne'
    nlinarith
  · exact Finset.single_le_sum (f := lam) (fun j _ => (hp j).le) (Finset.mem_univ i)

/-- `B Bᴴ` and `Bᴴ B` have the same eigenvalues -/
theorem eig_mul_conj_eq (B : Mat) :
    (isHermitian_mul_conjTranspose_self B).eigenvalues =
      (isHermitian_conjTranspose_mul_self B).eigenvalues :=
  ((isHermitian_mul_conjTranspose_self B).eigenvalues_eq_eigenvalues_iff
    (isHermitian_conjTranspose_mul_self B)).mpr (charpoly_mul_comm _ _)

/-! ## One step on windows and on the Loewner order -/

theorem step_conj (B : Mat) (u : UG d) (Z : Mat) :
    HaarTwirl.step B u Z = ((u : Mat) * B)ᴴ * Z * ((u : Mat) * B) := by
  rw [step_eq]
  simp only [conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]

theorem step_specIn {B : Mat} {lo hi a b : ℝ} (hA : Bᴴ * B ∈ Rqc.specIn lo hi)
    {Y : Mat} (hY : Y ∈ Rqc.specIn a b) (ha : 0 ≤ a) (hb : 0 ≤ b) (u : UG d) :
    HaarTwirl.step B u Y ∈ Rqc.specIn (a * lo) (b * hi) := by
  rw [step_conj]
  set K : Mat := (u : Mat) * B
  have hKK : Kᴴ * K = Bᴴ * B := by
    have hu : star (u : Mat) * (u : Mat) = 1 := mem_unitaryGroup_iff'.mp u.2
    simp only [K, ← Matrix.star_eq_conjTranspose]
    rw [star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star (u : Mat)), hu, Matrix.one_mul]
  refine ⟨isHermitian_conjTranspose_mul_mul K hY.1, fun x => ?_⟩
  have e1 : (star x ⬝ᵥ (Kᴴ * Y * K) *ᵥ x) = star (K *ᵥ x) ⬝ᵥ Y *ᵥ (K *ᵥ x) := quad_congr K Y x
  have e2 : star (K *ᵥ x) ⬝ᵥ (K *ᵥ x) = star x ⬝ᵥ (Bᴴ * B) *ᵥ x := by
    rw [← hKK, ← Matrix.mul_one Kᴴ, quad_congr K 1 x, one_mulVec]
  rw [e1]
  have hY2 := hY.2 (K *ᵥ x)
  have hA2 := hA.2 x
  rw [e2] at hY2
  constructor
  · calc a * lo * (star x ⬝ᵥ x).re = a * (lo * (star x ⬝ᵥ x).re) := by ring
      _ ≤ a * (star x ⬝ᵥ (Bᴴ * B) *ᵥ x).re := mul_le_mul_of_nonneg_left hA2.1 ha
      _ ≤ _ := hY2.1
  · calc _ ≤ b * (star x ⬝ᵥ (Bᴴ * B) *ᵥ x).re := hY2.2
      _ ≤ b * (hi * (star x ⬝ᵥ x).re) := mul_le_mul_of_nonneg_left hA2.2 hb
      _ = b * hi * (star x ⬝ᵥ x).re := by ring

theorem step_psd {B Z : Mat} (hZ : Z.PosSemidef) (u : UG d) : (HaarTwirl.step B u Z).PosSemidef := by
  rw [step_conj]; exact hZ.conjTranspose_mul_mul_same _

theorem t1_step_posDef {B Z : Mat} (hB : IsUnit B.det) (hZ : Z.PosDef) (u : UG d) :
    (HaarTwirl.step B u Z).PosDef := by
  rw [step_conj]
  refine hZ.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 ?_)
  rw [isUnit_iff_isUnit_det, det_mul]
  exact (isUnit_det_of_right_inverse (mem_unitaryGroup_iff.mp u.2)).mul hB

theorem step_sub_smul (B Y X : Mat) (u : UG d) (a : ℝ) :
    HaarTwirl.step B u (Y - a • X) = HaarTwirl.step B u Y - a • HaarTwirl.step B u X := by
  simp only [step_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem step_smul_sub (B Y X : Mat) (u : UG d) (b : ℝ) :
    HaarTwirl.step B u (b • X - Y) = b • HaarTwirl.step B u X - HaarTwirl.step B u Y := by
  simp only [step_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

/-! ## Window continuity -/

/-- continuity on every Rayleigh window `specIn a b` with `a > 0` -/
def WinCont (f : Mat → ℝ) : Prop := ∀ a b : ℝ, 0 < a → ContinuousOn f (Rqc.specIn a b)

theorem WinCont.pow {f : Mat → ℝ} (hf : WinCont f) : WinCont fun Y => f Y ^ 2 :=
  fun a b ha => (hf a b ha).pow 2

theorem WinCont.comp_X {f : Mat → ℝ} (hf : WinCont f) (B : Mat) (hB : IsUnit B.det) (t : ℕ) :
    Continuous fun V => f (Walk.X B t V) := by
  have h1 : ContinuousOn f (Rqc.specIn (Walk.winLo B t) (Walk.winHi B t)) :=
    hf _ _ (Walk.winLo_pos B t)
  exact h1.comp_continuous (Walk.continuous_X B t) (Walk.X_mem_specIn B hB t)

theorem continuous_step_Y (B Y : Mat) : Continuous fun u : UG d => HaarTwirl.step B u Y := by
  have hu : Continuous fun u : UG d => (u : Mat) := Rqc.continuous_coe
  simp only [step_eq]
  exact (((continuous_const.matrix_mul hu.star).matrix_mul continuous_const).matrix_mul
    hu).matrix_mul continuous_const

theorem WinCont.cont_step {f : Mat → ℝ} (hf : WinCont f) {B : Mat} {lo hi : ℝ}
    (hA : Bᴴ * B ∈ Rqc.specIn lo hi) (hlo : 0 < lo) {Y : Mat} {a b : ℝ}
    (hY : Y ∈ Rqc.specIn a b) (ha : 0 < a) (hb : 0 ≤ b) :
    Continuous fun u : UG d => f (HaarTwirl.step B u Y) := by
  have h1 : ContinuousOn f (Rqc.specIn (a * lo) (b * hi)) := hf _ _ (mul_pos ha hlo)
  have h2 : ∀ u : UG d, HaarTwirl.step B u Y ∈ Rqc.specIn (a * lo) (b * hi) :=
    fun u => step_specIn hA hY ha.le hb u
  exact h1.comp_continuous (continuous_step_Y B Y) h2

theorem WinCont.cont_step_pd {f : Mat → ℝ} (hf : WinCont f) {B : Mat} {lo hi : ℝ}
    (hA : Bᴴ * B ∈ Rqc.specIn lo hi) (hlo : 0 < lo) {Y : Mat} (hY : Y.PosDef) :
    Continuous fun u : UG d => f (HaarTwirl.step B u Y) := by
  obtain ⟨a, b, ha, hb, hYab⟩ := t1_posDef_mem_specIn hY
  exact hf.cont_step hA hlo hYab ha hb

theorem WinCont.P1 {f : Mat → ℝ} (hf : WinCont f) {B : Mat} {lo hi : ℝ}
    (hA : Bᴴ * B ∈ Rqc.specIn lo hi) (hlo : 0 < lo) : WinCont (P1 B f) := by
  intro a b ha
  refine ContinuousOn.mono ?_ (specIn_mono (a := a) (le_max_left b 0))
  set b' := max b 0
  have : LocallyCompactSpace (Rqc.specIn (d := d) a b') :=
    (isClosed_specIn a b').locallyCompactSpace
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (Function.uncurry fun (Y : Rqc.specIn (d := d) a b') (u : UG d) =>
      f (HaarTwirl.step B u (Y : Mat))) := by
    have hmap : Continuous fun p : Rqc.specIn (d := d) a b' × UG d =>
        HaarTwirl.step B p.2 (p.1 : Mat) := by
      have hu : Continuous fun p : Rqc.specIn (d := d) a b' × UG d => ((p.2 : UG d) : Mat) :=
        Rqc.continuous_coe.comp continuous_snd
      have hY : Continuous fun p : Rqc.specIn (d := d) a b' × UG d => ((p.1 : _) : Mat) :=
        continuous_subtype_val.comp continuous_fst
      simp only [step_eq]
      exact (((continuous_const.matrix_mul hu.star).matrix_mul hY).matrix_mul hu).matrix_mul
        continuous_const
    have h1 : ContinuousOn f (Rqc.specIn (a * lo) (b' * hi)) := hf _ _ (mul_pos ha hlo)
    have h2 : ∀ p : Rqc.specIn (d := d) a b' × UG d,
        HaarTwirl.step B p.2 (p.1 : Mat) ∈ Rqc.specIn (a * lo) (b' * hi) :=
      fun p => step_specIn hA p.1.2 ha.le (le_max_right b 0) p.2
    exact h1.comp_continuous hmap h2
  have h := continuous_parametric_integral_of_continuous (μ := haarU (d := d)) hc isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

/-- the entropy `Sm` is window-continuous (for `d > 0`) -/
theorem entVec_eq {lam : Fin d → ℝ} (hl : ∀ i, 0 < lam i) (hs : 0 < ∑ j, lam j) :
    entVec lam = Real.log (∑ j, lam j) - (∑ i, lam i * Real.log (lam i)) / ∑ j, lam j := by
  have hl1 : Real.log (∑ j, lam j) = ∑ i, lam i / (∑ j, lam j) * Real.log (∑ j, lam j) := by
    rw [← Finset.sum_mul, ← Finset.sum_div, div_self hs.ne', one_mul]
  have hs0 : (∑ j, lam j) ≠ 0 := hs.ne'
  unfold entVec
  rw [hl1, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_div (hl i).ne' hs0]
  field_simp
  ring

theorem winCont_Sm (hd : 0 < d) : WinCont (Rqc.vnEntropy (d := d)) := by
  intro a b ha
  have hsum := Rqc.continuousOn_specSum (d := d) (a := a) (b := b) id continuousOn_id
  have hxl := Rqc.continuousOn_specSum (d := d) (a := a) (b := b) (fun x => x * Real.log x)
    Real.continuous_mul_log.continuousOn
  have hpos : ∀ X ∈ Rqc.specIn (d := d) a b, 0 < Rqc.specSum id X := by
    intro X hX
    rw [Rqc.specSum_of_isHermitian hX.1]
    exact Finset.sum_pos (fun i _ => lt_of_lt_of_le ha (Rqc.eigenvalues_mem hX i).1)
      ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  refine ((hsum.log fun X hX => (hpos X hX).ne').sub
    (hxl.div hsum fun X hX => (hpos X hX).ne')).congr fun X hX => ?_
  have hl : ∀ i, 0 < hX.1.eigenvalues i := fun i =>
    lt_of_lt_of_le ha (Rqc.eigenvalues_mem hX i).1
  have hs := hpos X hX
  rw [Rqc.specSum_of_isHermitian hX.1] at hs
  rw [Sm_of_isHermitian hX.1, entVec_eq hl hs]
  simp only [Pi.sub_apply, Pi.div_apply, Rqc.specSum_of_isHermitian hX.1, id]

/-! ## Telescope for window-continuous observables -/

section Telescope

variable {B : Matrix (Fin d) (Fin d) ℂ} (hB : IsUnit B.det) {lo hi : ℝ} (hA : Bᴴ * B ∈ Rqc.specIn lo hi)
  (hlo : 0 < lo)
include hB hA hlo

omit hA hlo in
theorem wintegral_X_succ {g : Mat → ℝ} (hg : WinCont g) (t : ℕ) :
    ∫ V, g (Walk.X B (t + 1) V) ∂Walk.P (t + 1)
      = ∫ V, ∫ u, g (HaarTwirl.step B u (Walk.X B t V)) ∂haarU ∂Walk.P t := by
  rw [Rate.integral_cons (d := d) t (fun V => g (Walk.X B (t + 1) V)) (hg.comp_X B hB (t + 1))]
  simp_rw [Rate.X_cons]

theorem wvar_succ {f : Mat → ℝ} (hf : WinCont f) (t : ℕ) :
    pvar (t + 1) (f ∘ Walk.X B (t + 1))
      = ∫ V, cvar B f (Walk.X B t V) ∂Walk.P t + pvar t (P1 B f ∘ Walk.X B t) := by
  have hf2 : WinCont fun Y => f Y ^ 2 := hf.pow
  have hP : WinCont (P1 B f) := hf.P1 hA hlo
  have hP2 : WinCont (P1 B fun Y => f Y ^ 2) := hf2.P1 hA hlo
  unfold pvar
  simp only [Function.comp]
  rw [wintegral_X_succ hB hf2, wintegral_X_succ hB hf]
  have hin : Integrable (fun V => ∫ u, f (HaarTwirl.step B u (Walk.X B t V)) ^ 2 ∂haarU)
      (Walk.P t) := Rqc.integrable_of_continuous _ (hP2.comp_X B hB t)
  have hPi : Integrable (fun V => P1 B f (Walk.X B t V) ^ 2) (Walk.P t) :=
    Rqc.integrable_of_continuous _ (hP.pow.comp_X B hB t)
  have hc : ∫ V, cvar B f (Walk.X B t V) ∂Walk.P t
      = ∫ V, ∫ u, f (HaarTwirl.step B u (Walk.X B t V)) ^ 2 ∂haarU ∂Walk.P t
        - ∫ V, P1 B f (Walk.X B t V) ^ 2 ∂Walk.P t := by
    unfold cvar
    exact integral_sub hin hPi
  rw [hc]
  simp only [P1]
  ring

theorem wvar_telescope {f : Mat → ℝ} (hf : WinCont f) (t : ℕ) :
    pvar t (f ∘ Walk.X B t)
      = ∑ j ∈ Finset.range t, ∫ V, cvar B (Pk B f (t - 1 - j)) (Walk.X B j V) ∂Walk.P j := by
  induction t generalizing f with
  | zero => simp [pvar_zero]
  | succ t ih =>
    rw [wvar_succ hB hA hlo hf, ih (hf.P1 hA hlo), Finset.sum_range_succ, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < t := Finset.mem_range.mp hj
      have : t + 1 - 1 - j = (t - 1 - j) + 1 := by omega
      rw [this, Pk_succ]
    · have : t + 1 - 1 - t = 0 := by omega
      rw [this, Pk_zero]

end Telescope

/-! ## The Loewner modulus is preserved by `P1` -/

/-- Loewner modulus `X ≻ 0, 0 < a ≤ b, aX ⪯ Y ⪯ bX ⇒ |F X − F Y| ≤ (b/a − a/b)·M` -/
def Modulus (F : Mat → ℝ) (M : ℝ) : Prop :=
  ∀ X Y : Mat, ∀ a b : ℝ, X.PosDef → 0 < a → a ≤ b →
    (Y - a • X).PosSemidef → (b • X - Y).PosSemidef → |F X - F Y| ≤ (b / a - a / b) * M

theorem t1_Pk_succ' (B : Mat) (f : Mat → ℝ) (k : ℕ) : Pk B f (k + 1) = P1 B (Pk B f k) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    show Pk B (P1 B f) (k + 1) = _
    rw [ih]; rfl

theorem modulus_P1 {F : Mat → ℝ} {M : ℝ} (hmod : Modulus F M) (hFc : WinCont F) {B : Mat}
    (hB : IsUnit B.det) {lo hi : ℝ} (hA : Bᴴ * B ∈ Rqc.specIn lo hi) (hlo : 0 < lo) :
    Modulus (P1 B F) M := by
  intro X Y a b hX ha hab h1 h2
  have hY : Y.PosDef := by
    have e : Y = a • X + (Y - a • X) := by abel
    rw [e]; exact (hX.smul ha).add_posSemidef h1
  set K := (b / a - a / b) * M
  have hpt : ∀ u : UG d, |F (HaarTwirl.step B u X) - F (HaarTwirl.step B u Y)| ≤ K := by
    intro u
    refine hmod _ _ a b (t1_step_posDef hB hX u) ha hab ?_ ?_
    · rw [← step_sub_smul]; exact step_psd h1 u
    · rw [← step_smul_sub]; exact step_psd h2 u
  have iX : Integrable (fun u : UG d => F (HaarTwirl.step B u X)) haarU :=
    Rqc.integrable_of_continuous _ (hFc.cont_step_pd hA hlo hX)
  have iY : Integrable (fun u : UG d => F (HaarTwirl.step B u Y)) haarU :=
    Rqc.integrable_of_continuous _ (hFc.cont_step_pd hA hlo hY)
  unfold P1
  rw [abs_le]
  constructor
  · have h : ∫ u, F (HaarTwirl.step B u Y) ∂haarU ≤ ∫ u, (F (HaarTwirl.step B u X) + K) ∂haarU :=
      integral_mono iY (iX.add (integrable_const K)) fun u => by
        have := (abs_le.mp (hpt u)).1; linarith
    rw [integral_add iX (integrable_const K), integral_const] at h
    simp only [probReal_univ, one_smul] at h
    linarith
  · have h : ∫ u, F (HaarTwirl.step B u X) ∂haarU ≤ ∫ u, (F (HaarTwirl.step B u Y) + K) ∂haarU :=
      integral_mono iX (iY.add (integrable_const K)) fun u => by
        have := (abs_le.mp (hpt u)).2; linarith
    rw [integral_add iY (integrable_const K), integral_const] at h
    simp only [probReal_univ, one_smul] at h
    linarith

/-- `Pk B Sm k` is window-continuous, spectral, and has the Loewner modulus with `M = log d`. -/
theorem Pk_Sm_props (hd : 0 < d) {B : Mat} (hB : IsUnit B.det) {lo hi : ℝ}
    (hA : Bᴴ * B ∈ Rqc.specIn lo hi) (hlo : 0 < lo) (k : ℕ) :
    WinCont (Pk B Rqc.vnEntropy k) ∧ IsSpectral (Pk B Rqc.vnEntropy k) ∧ Modulus (Pk B Rqc.vnEntropy k) (Real.log d) := by
  induction k with
  | zero =>
    refine ⟨winCont_Sm hd, Sm_spectral, ?_⟩
    intro X Y a b hX ha hab h1 h2
    have hY : Y.PosDef := by
      have e : Y = a • X + (Y - a • X) := by abel
      rw [e]; exact (hX.smul ha).add_posSemidef h1
    exact S_loewner_log hd hX hY ha hab h1 h2
  | succ k ih =>
    obtain ⟨hc, hs, hm⟩ := ih
    rw [t1_Pk_succ']
    exact ⟨hc.P1 hA hlo, isSpectral_P1_step _ B, modulus_P1 hm hc hB hA hlo⟩

/-- **`modulus_Pk`** -/
theorem modulus_Pk (hd : 0 < d) {B : Mat} (hB : IsUnit B.det) {lo hi : ℝ}
    (hA : Bᴴ * B ∈ Rqc.specIn lo hi) (hlo : 0 < lo) (k : ℕ) :
    Modulus (Pk B Rqc.vnEntropy k) (Real.log d) :=
  (Pk_Sm_props hd hB hA hlo k).2.2

/-! ## The numerical constant -/

theorem tier1_numeric {ε M : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) (_hM : 0 ≤ M) :
    2 * (8 * ε * M / ((1 - ε) * (1 - (2 * ε / (1 - ε)) ^ 2))) ^ 2 ≤ 138 * ε ^ 2 * M ^ 2 := by
  have h1ε : 32 / 33 ≤ 1 - ε := by linarith
  have h1εp : 0 < 1 - ε := by linarith
  have hη0 : 0 ≤ 2 * ε / (1 - ε) := div_nonneg (by linarith) h1εp.le
  have hη : 2 * ε / (1 - ε) ≤ 1 / 16 := by
    rw [div_le_iff₀ h1εp]; linarith
  have hη2 : 255 / 256 ≤ 1 - (2 * ε / (1 - ε)) ^ 2 := by nlinarith
  set D := (1 - ε) * (1 - (2 * ε / (1 - ε)) ^ 2)
  have hD : 255 / 264 ≤ D := by
    calc (255 / 264 : ℝ) = 32 / 33 * (255 / 256) := by norm_num
      _ ≤ D := mul_le_mul h1ε hη2 (by norm_num) h1εp.le
  have hDp : 0 < D := lt_of_lt_of_le (by norm_num) hD
  rw [div_pow, mul_div_assoc']
  rw [div_le_iff₀ (by positivity)]
  have hD2 : (255 / 264 : ℝ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by norm_num) hD 2
  have hx : 0 ≤ ε ^ 2 * M ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hD2 hx]

/-! ## The Tier 1 variance bound -/

/-- **Tier 1** (library form): if the eigenvalues of `Bᴴ B` lie in `[1 − ε, 1 + ε]` with
`0 ≤ ε ≤ 1/33`, `2 ≤ d` and `PoincareU d`, then `Var S_t ≤ 138 t ε² log² d / d`. -/
theorem var_S_tier1 (hd : 2 ≤ d) (hP : PoincareU d) (B : Mat) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 33)
    (heig : ∀ i, |(isHermitian_conjTranspose_mul_self B).eigenvalues i - 1| ≤ ε) (t : ℕ) :
    pvar t (Rqc.vnEntropy ∘ Walk.X B t) ≤ 138 * t * ε ^ 2 * Real.log d ^ 2 / d := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hlog : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hε3 : 3 * ε < 1 := by linarith
  -- `Bᴴ B ∈ specIn (1 − ε) (1 + ε)`
  have heig' : ∀ i, 1 - ε ≤ (isHermitian_conjTranspose_mul_self B).eigenvalues i ∧
      (isHermitian_conjTranspose_mul_self B).eigenvalues i ≤ 1 + ε := fun i => by
    have := abs_le.mp (heig i); constructor <;> linarith
  have hA : Bᴴ * B ∈ Rqc.specIn (1 - ε) (1 + ε) :=
    mem_specIn_of_eig (isHermitian_conjTranspose_mul_self B) heig'
  have hlo : 0 < 1 - ε := by linarith
  -- invertibility of `B`
  have hB : IsUnit B.det := by
    have hApd : (Bᴴ * B).PosDef := by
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
  -- `B Bᴴ = 1 + C`, `−ε ⪯ C ⪯ ε`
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
  -- the per-step bound
  set L := 8 * ε * Real.log d / ((1 - ε) * (1 - (2 * ε / (1 - ε)) ^ 2)) with hL
  have hcv : ∀ (s : ℕ) (Y : Mat), Y.PosDef →
      0 ≤ cvar B (Pk B Rqc.vnEntropy s) Y ∧ cvar B (Pk B Rqc.vnEntropy s) Y ≤ 2 / (d : ℝ) * L ^ 2 := by
    intro s Y hY
    obtain ⟨hc, hs, hm⟩ := Pk_Sm_props hd0 hB hA hlo s
    set g : UG d → ℝ := fun u => Pk B Rqc.vnEntropy s (HaarTwirl.step B u Y)
    have hg : Continuous g := hc.cont_step_pd hA hlo hY
    have he : cvar B (Pk B Rqc.vnEntropy s) Y = ∫ u, (g u - ∫ w, g w ∂haarU) ^ 2 ∂haarU := by
      unfold cvar P1
      rw [Rqc.sq_integral_sub _ (Rqc.integrable_of_continuous _ hg)
        (Rqc.integrable_of_continuous _ (hg.pow 2))]
    rw [he]
    refine ⟨integral_nonneg fun _ => sq_nonneg _, ?_⟩
    refine PoincareU_lip hP g L hg (fun u v z hv => ?_) (fun u v => ?_)
    · have hz : star z * z = 1 := by
        have h1 := congrArg (fun M : Mat => star M * M) hv
        rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          mem_unitaryGroup_iff'.mp v.2, mem_unitaryGroup_iff'.mp u.2] at h1
        have h2 := congrFun (congrFun h1 ⟨0, hd0⟩) ⟨0, hd0⟩
        simpa using h2.symm
      exact g_phase _ B Y hz u v hv
    · exact g_lipschitz hs hlog hm hε0 hε3 hC hBB hup hlw hY u v
  -- assemble
  rw [wvar_telescope hB hA hlo (winCont_Sm hd0) t]
  calc ∑ j ∈ Finset.range t, ∫ V, cvar B (Pk B Rqc.vnEntropy (t - 1 - j)) (Walk.X B j V) ∂Walk.P j
      ≤ ∑ _j ∈ Finset.range t, 2 / (d : ℝ) * L ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h := integral_mono_of_nonneg (μ := Walk.P j)
          (f := fun V => cvar B (Pk B Rqc.vnEntropy (t - 1 - j)) (Walk.X B j V))
          (Filter.Eventually.of_forall fun V => (hcv _ _ (Walk.X_posDef B hB j V)).1)
          (integrable_const (2 / (d : ℝ) * L ^ 2))
          (Filter.Eventually.of_forall fun V => (hcv _ _ (Walk.X_posDef B hB j V)).2)
        rw [integral_const] at h
        simpa only [probReal_univ, one_smul] using h
    _ = t * (2 * L ^ 2) / d := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ t * (138 * ε ^ 2 * Real.log d ^ 2) / d := by
        refine div_le_div_of_nonneg_right ?_ hdR.le
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg t)
        exact tier1_numeric hε0 hε hlog
    _ = 138 * t * ε ^ 2 * Real.log d ^ 2 / d := by ring

end Variance

#print axioms Variance.modulus_P1
#print axioms Variance.modulus_Pk
#print axioms Variance.wvar_telescope
#print axioms Variance.var_S_tier1
