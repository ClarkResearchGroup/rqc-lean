import ExactEntropy.ThetaFree.EntropyPath
import ExactEntropy.ThetaFree.IncrTwirl
import ExactEntropy.ThetaFree.Increment
import ExactEntropy.ThetaFree.Scalar
import RqcLean.Haar.Poincare.Coupling
import RqcLean.Matrix.HilbertSchmidt.Norm
import RqcLean.Matrix.Eigenvalues.SpectralSum
import RqcLean.Probability.Integrable
import RqcLean.Probability.Minkowski
import RqcLean.Entropy.Gradient
import RqcLean.Matrix.Eigenvalues.Diagonalization
import RqcLean.Entropy.Klein
import RqcLean.Matrix.Positive.Loewner
import RqcLean.Matrix.Eigenvalues.UnitaryInvariant

/-!
# One martingale step

At a positive definite state `Y` (factored `Y = G Gᴴ`, `N₀ = Gᴴ G`), with `B Bᴴ = 1 + C`,
`tr C = 0`, `p₂ = re tr C²`, `P = p₂/(d²−1)`:

  `cvar (P^s S)(Y) ≤ (√(P · P^s Gm (Y)) + √(8ε²/d · P · (1−ε)⁻⁴ · P^s LamSq (Y)))²`

(`cvar_step_le`), where `LamSq X = Λ₀(Gm X, qf X, δ)²`, `qf X = tr X²/(tr X)²` (`= tr ρ²`),
`Λ₀ = IncrTwirl.Lam0` evaluated with `Ḡ := G(ρ)` itself.

Proof.  Given the later gates `V`, the entropy after the step is `S(Fᴴ (1 + C′) F)` with `F = G W_V` and
`C′ = cj u C`.
* `var_frame_le`, for one fixed `F`: the part of `S` that is linear in `C′` has mean square `P · Gm (Fᴴ F)`
  (`integral_trace_conj_sq_real` for the traceless Hermitian `Y0 F`); the rest is `remS F C`, whose variance is at most
  `(8ε²/d) ∫ ‖Dinc F C′‖₂²` (`var_remS_le`), and `int_Dinc_sq_le` bounds the integral by the Haar-averaged increment
  bound `EU_D_sq_le`.  Minkowski in `L²(U)` adds the two parts.
* `var_average_le`: the variance of an average over `V` is at most the average of the variances, so the bound for fixed
  `F` can be averaged over `V` (`mink_two`, `Pk_eq_integral` and the spectral swap).
-/

open Rqc
open MeasureTheory Matrix Rqc
open scoped ComplexOrder

noncomputable section

namespace ThetaFree

open Variance

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## The spectral statistics `qf` and `LamSq` -/

/-- `qf X = tr X² / (tr X)²` (`= tr ρ²` for `ρ = X / tr X`) -/
def qf (X : Mat) : ℝ := (X * X).trace.re / X.trace.re ^ 2

/-- `LamSq ε X = Λ₀(G(ρ), tr ρ², δ)²`, `δ = log((1+ε)/(1-ε))` -/
def LamSq (ε : ℝ) (X : Mat) : ℝ :=
  Lam0 d (Rqc.vnGradSq X) (qf X) (Real.log ((1 + ε) / (1 - ε))) ^ 2

theorem qf_spectral : IsSpectral (qf (d := d)) := by
  intro Q hQ X
  have hQ' : Qᴴ * Q = 1 := conjTranspose_mul_self_of_mem_unitaryGroup hQ
  unfold qf
  have e2 : Q * X * Qᴴ * (Q * X * Qᴴ) = Q * (X * X) * Qᴴ := by
    calc Q * X * Qᴴ * (Q * X * Qᴴ) = Q * X * (Qᴴ * Q) * X * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQ']; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [e2, Rqc.trace_conj_of_isometry hQ', Rqc.trace_conj_of_isometry hQ']

theorem LamSq_spectral (ε : ℝ) : IsSpectral (LamSq (d := d) ε) := by
  intro Q hQ X
  unfold LamSq
  rw [isSpectral_vnGradSq Q hQ X, qf_spectral Q hQ X]

theorem qf_nonneg {X : Mat} (hX : X.IsHermitian) : 0 ≤ qf X := by
  unfold qf
  rw [Rqc.trace_sq_eq_sum hX]
  exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _)

theorem qf_le_one {X : Mat} (hX : X.PosDef) (hd : 0 < d) : qf X ≤ 1 := by
  unfold qf
  rw [Rqc.trace_sq_eq_sum hX.1, Rqc.re_trace_eq_sum_eigenvalues hX.1]
  have hp := hX.eigenvalues_pos
  have hs : 0 < ∑ i, hX.1.eigenvalues i :=
    Finset.sum_pos (fun j _ => hp j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  rw [div_le_one (by positivity)]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => (hp i).le

theorem continuous_trace_sq_re : Continuous fun X : Mat => (X * X).trace.re :=
  Complex.continuous_re.comp ((continuous_id.matrix_mul continuous_id).matrix_trace)

theorem continuousOn_qf {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (qf (d := d)) (Rqc.specIn a b) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact (continuous_const (y := qf (0 : Matrix (Fin 0) (Fin 0) ℂ))).continuousOn.congr
      fun X _ => by rw [Subsingleton.elim X 0]
  refine continuous_trace_sq_re.continuousOn.div ((continuous_trace_re.pow 2).continuousOn) ?_
  intro X hX
  exact pow_ne_zero _ (Rqc.trace_re_pos hd (specIn_posDef ha hX)).ne'

theorem abs_Lam0_le {g q δ M : ℝ} (hg : g ≤ M) (hq : q ≤ 1) :
    |Lam0 d g q δ| ≤ 1 + (2 * Real.sqrt M + 1) + |δ| * Real.sqrt d := by
  unfold Lam0
  have h1 : Real.sqrt q ≤ 1 := Real.sqrt_le_one.mpr hq
  have h2 : Real.sqrt g ≤ Real.sqrt M := Real.sqrt_le_sqrt hg
  have h3 : Real.sqrt (d * q) ≤ Real.sqrt d := Real.sqrt_le_sqrt (by
    nlinarith)
  have hsq := Real.sqrt_nonneg q
  have hsdq := Real.sqrt_nonneg (d * q)
  have ha : |δ * Real.sqrt (d * q)| ≤ |δ| * Real.sqrt d := by
    rw [abs_mul, abs_of_nonneg hsdq]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  have hb : 0 ≤ (2 * Real.sqrt g + 1) * Real.sqrt q := by positivity
  have hc : (2 * Real.sqrt g + 1) * Real.sqrt q ≤ 2 * Real.sqrt M + 1 := by
    calc (2 * Real.sqrt g + 1) * Real.sqrt q ≤ (2 * Real.sqrt M + 1) * 1 :=
          mul_le_mul (by linarith) h1 hsq (by positivity)
      _ = _ := by ring
  have := abs_add_le (1 + (2 * Real.sqrt g + 1) * Real.sqrt q) (δ * Real.sqrt (d * q))
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 + (2 * Real.sqrt g + 1) * Real.sqrt q)] at this
  linarith

theorem WinReg_LamSq (ε : ℝ) : WinReg (LamSq (d := d) ε) := by
  intro a b ha
  obtain ⟨hGc, M, hM⟩ := (WinReg_Gm (d := d)) a b ha
  have hq := continuousOn_qf (d := d) (b := b) ha
  refine ⟨?_, (1 + (2 * Real.sqrt M + 1) + |Real.log ((1 + ε) / (1 - ε))| * Real.sqrt d) ^ 2,
    fun X hX => ?_⟩
  · unfold LamSq Lam0
    refine ContinuousOn.pow ?_ 2
    refine (continuousOn_const.add ?_).add (continuousOn_const.mul ?_)
    · exact (continuousOn_const.mul hGc.sqrt |>.add continuousOn_const).mul hq.sqrt
    · exact (continuousOn_const.mul hq).sqrt
  · rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      rw [Subsingleton.elim X 0]
      have h0 : LamSq ε (0 : Matrix (Fin 0) (Fin 0) ℂ) = 1 := by
        simp [LamSq, Lam0, qf]
      rw [h0]
      have : (1 : ℝ) ≤ 1 + (2 * Real.sqrt M + 1) + |Real.log ((1 + ε) / (1 - ε))| * Real.sqrt 0 := by
        have : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
        simp; linarith
      simp only [abs_one]
      nlinarith
    have hP := specIn_posDef ha hX
    have hg := (abs_le.mp (hM X hX)).2
    have hL := abs_Lam0_le (d := d) (δ := Real.log ((1 + ε) / (1 - ε))) hg
      (qf_le_one hP hd)
    unfold LamSq
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hL 2

/-! ## The variance for one fixed frame `F` -/

variable {B G C : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ}

theorem q_eq_qf {F : Mat} (hT : 0 < Tr F) :
    ((Mfr F)ᴴ * Mfr F * ((Mfr F)ᴴ * Mfr F)).trace.re = qf (Fᴴ * F) := by
  rw [Gam_eq hT]
  unfold qf
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, Complex.smul_re, smul_eq_mul]
  have e : (F * Fᴴ * (F * Fᴴ)).trace = (Fᴴ * F * (Fᴴ * F)).trace := by
    rw [show F * Fᴴ * (F * Fᴴ) = F * (Fᴴ * F * Fᴴ) by simp only [Matrix.mul_assoc],
      trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e]
  have hT' : Tr F = (Fᴴ * F).trace.re := rfl
  rw [← hT']
  field_simp

theorem push_conj (B G X : Mat) (s : ℕ) (V : Fin s → Rqc.UG d) :
    push B s V (Gᴴ * X * G) = (G * Walk.W B s V)ᴴ * X * (G * Walk.W B s V) := by
  unfold push; rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]

theorem push_N0 (B G : Mat) (s : ℕ) (V : Fin s → Rqc.UG d) :
    push B s V (Gᴴ * G) = (G * Walk.W B s V)ᴴ * (G * Walk.W B s V) := by
  unfold push; rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]

theorem p2_div_nonneg (hd : 2 ≤ d) (hC : Cᴴ = C) : 0 ≤ (C * C).trace.re / ((d : ℝ) ^ 2 - 1) := by
  have hd1 : (0 : ℝ) ≤ (d : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith only [this]
  rw [re_trace_mul_self_eq_frobSq hC]
  exact div_nonneg (Rqc.frobSq_nonneg _) hd1

section rem

variable (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hC : Cᴴ = C)
    (hup : (ε • (1 : Matrix (Fin d) (Fin d) ℂ) - C).PosSemidef)
    (hlo : (ε • (1 : Matrix (Fin d) (Fin d) ℂ) + C).PosSemidef)
include hε0 hε1 hC hup hlo

/-- `∫_U ‖Dinc F (U C Uᴴ)‖₂² ≤ P (1-ε)⁻⁴ LamSq(Fᴴ F)` -/
theorem int_Dinc_sq_le (hd : 2 ≤ d) (hC0 : C.trace = 0) {F : Mat} (hF : IsUnit F.det) :
    ∫ u, Rqc.frobSq (Dinc F (cj u C)) ∂Rqc.haarU
      ≤ (C * C).trace.re / ((d : ℝ) ^ 2 - 1) * (1 - ε)⁻¹ ^ 4 * LamSq ε (Fᴴ * F) := by
  have hT : 0 < Tr F := Tr_pos (by omega) hF
  have hp0' : 0 ≤ (C * C).trace.re := by
    rw [re_trace_mul_self_eq_frobSq hC]; exact Rqc.frobSq_nonneg _
  rcases hp0'.lt_or_eq with hp0 | hp0
  · have hδ := (r_facts hε0 hε1).2.2
    have key := EU_D_sq_le hd (Mfr F) (Y0 F) C (Y0_isHermitian F) hC (trace_Gam hT) (trace_Y0 hF)
      hC0 (((Mfr F)ᴴ * Mfr F * ((Mfr F)ᴴ * Mfr F)).trace.re) (Rqc.vnGradSq (Fᴴ * F)) (Rqc.vnGradSq (Fᴴ * F))
      ((C * C).trace.re) (Real.log ((1 + ε) / (1 - ε))) ε (trace_Gam_sq F) (q_le_one hT)
      (trace_Y0_sq hF) (vnGradSq_nonneg _) le_rfl (Rqc.trace_mul_eq_ofReal hC hC) hp0 hδ hε1
      (fun U => Rqc.frobSq (Dinc F (cj U C))) (fun U => Rqc.frobSq_nonneg _) (fun U => by
        have hhi' : (ε • (1 : Mat) - cj U C).PosSemidef := by
          rw [← conj_sub_smul]; exact hup.mul_mul_conjTranspose_same _
        have h := D_hs_le (by omega) hF (isHermitian_cj hC U) hε0 hε1 (cj_add_smul_posSemidef hlo U) hhi'
        rw [Nw_eq_frobSq_Dinc, trace_Y0_sq hF, Complex.ofReal_re] at h
        unfold ptBound reTrCpCp reTrCp reTrCpSq
        exact h)
    refine key.trans (le_of_eq ?_)
    rw [LamSq, q_eq_qf hT]
  · -- `p₂ = 0` forces `C = 0`, and then the increment vanishes
    have hC0' : C = 0 := by
      have h2 : (Cᴴ * C).trace = 0 := by
        rw [hC, Rqc.trace_mul_eq_ofReal hC hC, ← hp0, Complex.ofReal_zero]
      exact (Matrix.trace_conjTranspose_mul_self_eq_zero_iff).mp h2
    have hz : ∀ u : Rqc.UG d, Rqc.frobSq (Dinc F (cj u C)) = 0 := fun u => by
      have h0 : cj u C = 0 := by
        rw [hC0']
        show (u : Mat) * 0 * (u : Mat)ᴴ = 0
        rw [Matrix.mul_zero, Matrix.zero_mul]
      rw [h0]
      unfold Dinc
      rw [add_zero, Matrix.mul_one, sub_self, Matrix.mul_zero, Matrix.zero_mul]
      simp [Rqc.frobSq]
    simp_rw [hz, integral_zero]
    rw [← hp0]; simp

/-- **The variance for one fixed frame**:
`Var_u S(Fᴴ (1 + u C uᴴ) F) ≤ (√(P · Gm(Fᴴ F)) + √(8ε²/d · P (1-ε)⁻⁴ · LamSq(Fᴴ F)))²`. -/
theorem var_frame_le (hd : 2 ≤ d) (hC0 : C.trace = 0) {F : Mat} (hF : IsUnit F.det) :
    ∫ u, (Rqc.vnEntropy (Fᴴ * (1 + cj u C) * F)
        - ∫ w, Rqc.vnEntropy (Fᴴ * (1 + cj w C) * F) ∂Rqc.haarU) ^ 2 ∂Rqc.haarU
      ≤ (Real.sqrt ((C * C).trace.re / ((d : ℝ) ^ 2 - 1) * Rqc.vnGradSq (Fᴴ * F))
        + Real.sqrt (8 * ε ^ 2 / d * ((C * C).trace.re / ((d : ℝ) ^ 2 - 1)) * (1 - ε)⁻¹ ^ 4
            * LamSq ε (Fᴴ * F))) ^ 2 := by
  have hP := p2_div_nonneg hd hC
  have hRc : Continuous (remS F C) := (continuous_entS hF hε1 hlo).add (continuous_linS F C)
  obtain ⟨l, hl⟩ : ∃ l : Rqc.UG d → ℝ, ∀ u, l u = (Y0 F * cj u C).trace.re := ⟨_, fun _ => rfl⟩
  have hlc : Continuous l := by
    rw [show l = fun u => (Y0 F * cj u C).trace.re from funext hl]
    exact continuous_linS F C
  set A := (C * C).trace.re / ((d : ℝ) ^ 2 - 1) * Rqc.vnGradSq (Fᴴ * F) with hA
  set Bv := 8 * ε ^ 2 / d * ((C * C).trace.re / ((d : ℝ) ^ 2 - 1)) * (1 - ε)⁻¹ ^ 4 * LamSq ε (Fᴴ * F) with hBv
  have hA0 : 0 ≤ A := mul_nonneg hP (vnGradSq_nonneg _)
  have hB0 : 0 ≤ Bv := by
    have h1 : 0 ≤ LamSq ε (Fᴴ * F) := sq_nonneg _
    have h2 : 0 ≤ (1 - ε)⁻¹ := inv_nonneg.2 (by linarith only [hε1])
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hP) (pow_nonneg h2 4)) h1
  have il := integrable_haarU_of_continuous _ hlc
  have iR := integrable_haarU_of_continuous _ hRc
  have hsplit : ∀ u, Rqc.vnEntropy (Fᴴ * (1 + cj u C) * F) = remS F C u - l u := fun u => by
    rw [hl]; unfold remS; ring
  have hint : ∫ w, Rqc.vnEntropy (Fᴴ * (1 + cj w C) * F) ∂Rqc.haarU
      = (∫ w, remS F C w ∂Rqc.haarU) - ∫ w, l w ∂Rqc.haarU := by
    simp_rw [hsplit]
    exact integral_sub iR il
  -- the linear part
  have hVl : ∫ u, (l u - ∫ w, l w ∂Rqc.haarU) ^ 2 ∂Rqc.haarU ≤ A := by
    have h := Rqc.integral_trace_conj_sq_real (Y0 F) C (Y0_isHermitian F) hC (trace_Y0 hF) hd
    have h2 : ∫ u, l u ^ 2 ∂Rqc.haarU = A := by
      simp only [hl]
      rw [h, hC0, Complex.zero_re, trace_Y0_sq hF, Complex.ofReal_re, hA]
      ring
    rw [Rqc.sq_integral_sub _ il (integrable_haarU_of_continuous _ (hlc.pow 2)), h2]
    linarith only [sq_nonneg (∫ w, l w ∂Rqc.haarU)]
  -- the rest
  have hVR : ∫ u, (remS F C u - ∫ w, remS F C w ∂Rqc.haarU) ^ 2 ∂Rqc.haarU ≤ Bv := by
    refine (var_remS_le hd hF hε1 hC hup hlo).trans ?_
    calc 8 * ε ^ 2 / d * ∫ u, Rqc.frobSq (Dinc F (cj u C)) ∂Rqc.haarU
        ≤ 8 * ε ^ 2 / d * ((C * C).trace.re / ((d : ℝ) ^ 2 - 1) * (1 - ε)⁻¹ ^ 4 * LamSq ε (Fᴴ * F)) :=
          mul_le_mul_of_nonneg_left (int_Dinc_sq_le hε0 hε1 hC hup hlo hd hC0 hF) (by positivity)
      _ = Bv := by rw [hBv]; ring
  have key := Rqc.integral_le_sq_sum_of_integral_sq_le Rqc.haarU (Finset.univ : Finset (Fin 2))
    (fun i u => if i = 0 then -(l u - ∫ w, l w ∂Rqc.haarU)
      else remS F C u - ∫ w, remS F C w ∂Rqc.haarU)
    (fun i => if i = 0 then Real.sqrt A else Real.sqrt Bv)
    (fun i _ => by split_ifs <;> exact Real.sqrt_nonneg _)
    (fun i _ => by
      split_ifs
      · exact integrable_haarU_of_continuous _ ((hlc.sub continuous_const).neg.pow 2)
      · exact integrable_haarU_of_continuous _ ((hRc.sub continuous_const).pow 2))
    (fun i _ => by
      split_ifs
      · simp only [neg_sq]
        rw [Real.sq_sqrt hA0]; exact hVl
      · rw [Real.sq_sqrt hB0]; exact hVR)
    (fun u => (Rqc.vnEntropy (Fᴴ * (1 + cj u C) * F)
      - ∫ w, Rqc.vnEntropy (Fᴴ * (1 + cj w C) * F) ∂Rqc.haarU) ^ 2)
    (fun u => sq_nonneg _)
    (fun u => by
      simp only [Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero, ite_false]
      rw [hint, hsplit]
      exact le_of_eq (by ring))
  simpa [Fin.sum_univ_two] using key

end rem

/-! ## Averaging over the later gates -/

/-- continuity of a parameter integral over the path measure -/
theorem continuous_pint {s : ℕ} {f : Rqc.UG d → (Fin s → Rqc.UG d) → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Continuous fun u => ∫ V, f u V ∂Walk.P s := by
  have h := continuous_parametric_integral_of_continuous (μ := Walk.P (d := d) s) hf isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

/-- the variance (in `u`) of an average over `V` is at most the average of the variances -/
theorem var_average_le {s : ℕ} {h : Rqc.UG d → (Fin s → Rqc.UG d) → ℝ}
    (hh : Continuous (Function.uncurry h)) :
    ∫ u, ((∫ V, h u V ∂Walk.P s) - ∫ w, ∫ V, h w V ∂Walk.P s ∂Rqc.haarU) ^ 2 ∂Rqc.haarU
      ≤ ∫ V, ∫ u, (h u V - ∫ w, h w V ∂Rqc.haarU) ^ 2 ∂Rqc.haarU ∂Walk.P s := by
  have hm : Continuous fun V : Fin s → Rqc.UG d => ∫ w, h w V ∂Rqc.haarU :=
    Rqc.Poincare.cont_param (F := fun (V : Fin s → Rqc.UG d) (w : Rqc.UG d) => h w V) (hh.comp continuous_swap)
  have hk : Continuous (Function.uncurry fun (u : Rqc.UG d) (V : Fin s → Rqc.UG d) =>
      (h u V - ∫ w, h w V ∂Rqc.haarU) ^ 2) :=
    (hh.sub (hm.comp continuous_snd)).pow 2
  have hu : ∀ u, ((∫ V, h u V ∂Walk.P s) - ∫ w, ∫ V, h w V ∂Walk.P s ∂Rqc.haarU) ^ 2
      ≤ ∫ V, (h u V - ∫ w, h w V ∂Rqc.haarU) ^ 2 ∂Walk.P s := fun u => by
    have h1 : Continuous (h u) := hh.uncurry_left u
    have h2 : Continuous fun V => h u V - ∫ w, h w V ∂Rqc.haarU := h1.sub hm
    rw [EU_swap s hh, ← integral_sub (Walk.integrable_of_continuous_path h1)
      (Walk.integrable_of_continuous_path hm)]
    exact Rqc.Poincare.sq_integral_le (Walk.integrable_of_continuous_path h2)
      (Walk.integrable_of_continuous_path (h2.pow 2))
  rw [← EU_swap s hk]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => sq_nonneg _)
    (integrable_haarU_of_continuous _ (continuous_pint hk)) (Filter.Eventually.of_forall hu)

theorem mink_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (a b : Ω → ℝ)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x) (ha : Integrable a μ) (hb : Integrable b μ) :
    ∫ x, (Real.sqrt (a x) + Real.sqrt (b x)) ^ 2 ∂μ
      ≤ (Real.sqrt (∫ x, a x ∂μ) + Real.sqrt (∫ x, b x ∂μ)) ^ 2 := by
  have Ia : 0 ≤ ∫ x, a x ∂μ := integral_nonneg ha0
  have Ib : 0 ≤ ∫ x, b x ∂μ := integral_nonneg hb0
  have key := Rqc.integral_le_sq_sum_of_integral_sq_le μ (Finset.univ : Finset (Fin 2))
    (fun i x => ![Real.sqrt (a x), Real.sqrt (b x)] i)
    ![Real.sqrt (∫ x, a x ∂μ), Real.sqrt (∫ x, b x ∂μ)]
    (fun i _ => by fin_cases i <;> simp)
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

variable (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hC : Cᴴ = C)
    (hup : (ε • (1 : Matrix (Fin d) (Fin d) ℂ) - C).PosSemidef)
    (hlo : (ε • (1 : Matrix (Fin d) (Fin d) ℂ) + C).PosSemidef)
include hε0 hε1 hC hup hlo

/-- **One martingale step** (factor form `Y = G Gᴴ`). -/
theorem cvar_step_le_G (hd : 2 ≤ d) (hBB : B * Bᴴ = 1 + C) (hG : IsUnit G.det)
    (hC0 : C.trace = 0) (s : ℕ) :
    cvar B (Pk B Rqc.vnEntropy s) (G * Gᴴ)
      ≤ (Real.sqrt ((C * C).trace.re / ((d : ℝ) ^ 2 - 1) * Pk B Rqc.vnGradSq s (G * Gᴴ))
        + Real.sqrt (8 * ε ^ 2 / d * ((C * C).trace.re / ((d : ℝ) ^ 2 - 1)) * (1 - ε)⁻¹ ^ 4
            * Pk B (LamSq ε) s (G * Gᴴ))) ^ 2 := by
  have hB := isUnit_det_of_BB hε1 hBB hlo
  have hN0 : (Gᴴ * G).PosDef := posDef_conjTranspose_mul_self_of_isUnit hG
  have hF : ∀ V : Fin s → Rqc.UG d, IsUnit (G * Walk.W B s V).det := fun V => by
    rw [det_mul]; exact hG.mul (Walk.isUnit_det_W B hB s V)
  have hP := p2_div_nonneg hd hC
  set P := (C * C).trace.re / ((d : ℝ) ^ 2 - 1)
  set K := 8 * ε ^ 2 / d * P * (1 - ε)⁻¹ ^ 4
  have hK0 : 0 ≤ K :=
    mul_nonneg (mul_nonneg (by positivity) hP) (pow_nonneg (inv_nonneg.2 (by linarith only [hε1])) 4)
  -- the entropy after the step, given the later gates
  set h : Rqc.UG d → (Fin s → Rqc.UG d) → ℝ := fun u V =>
    Rqc.vnEntropy ((G * Walk.W B s V)ᴴ * (1 + cj u C) * (G * Walk.W B s V)) with hh
  have hhc : Continuous (Function.uncurry h) := by
    have hW : Continuous fun p : Rqc.UG d × (Fin s → Rqc.UG d) => G * Walk.W B s p.2 :=
      continuous_const.matrix_mul ((Walk.continuous_W B s).comp continuous_snd)
    have hcj : Continuous fun p : Rqc.UG d × (Fin s → Rqc.UG d) => 1 + cj p.1 C :=
      continuous_const.add ((continuous_cj C).comp continuous_fst)
    have hc := continuousOn_vnEntropy_posDef.comp_continuous
      ((hW.matrix_conjTranspose.matrix_mul hcj).matrix_mul hW)
      fun p => ThetaFree.step_posDef (hF p.2) hε1 (cj_add_smul_posSemidef hlo p.1)
    exact hc
  have hstep : ∀ u, Pk B Rqc.vnEntropy s (HaarStep.step B u (G * Gᴴ)) = ∫ V, h u V ∂Walk.P s := fun u => by
    rw [step_swap (IsSpectral.Pk isSpectral_vnEntropy B s), hBB, unitary_one_add,
      Pk_eq_integral WinReg_Sm hB s (ThetaFree.step_posDef hG hε1 (cj_add_smul_posSemidef hlo u))]
    simp only [push_conj, hh]
  have hcv : cvar B (Pk B Rqc.vnEntropy s) (G * Gᴴ)
      = ∫ u, ((∫ V, h u V ∂Walk.P s) - ∫ w, ∫ V, h w V ∂Walk.P s ∂Rqc.haarU) ^ 2 ∂Rqc.haarU := by
    have hc := continuous_pint hhc
    rw [Rqc.sq_integral_sub _ (integrable_haarU_of_continuous _ hc)
      (integrable_haarU_of_continuous _ (hc.pow 2))]
    unfold cvar P1
    simp_rw [hstep]
  -- the two averaged bounds
  have ha : Continuous fun V : Fin s → Rqc.UG d => P * Rqc.vnGradSq (push B s V (Gᴴ * G)) := by
    obtain ⟨a, b, ha, hab⟩ := posDef_mem_specIn hN0
    obtain ⟨a', b', ha', hm⟩ := push_mem_specIn hB s ha (b := b)
    exact continuous_const.mul (((WinReg_Gm (d := d)) a' b' ha').1.comp_continuous
      (continuous_push_left B s _) fun V => hm _ hab V)
  have hb : Continuous fun V : Fin s → Rqc.UG d => K * LamSq ε (push B s V (Gᴴ * G)) := by
    obtain ⟨a, b, ha, hab⟩ := posDef_mem_specIn hN0
    obtain ⟨a', b', ha', hm⟩ := push_mem_specIn hB s ha (b := b)
    exact continuous_const.mul (((WinReg_LamSq ε) a' b' ha').1.comp_continuous
      (continuous_push_left B s _) fun V => hm _ hab V)
  have ea : ∫ V, P * Rqc.vnGradSq (push B s V (Gᴴ * G)) ∂Walk.P s = P * Pk B Rqc.vnGradSq s (G * Gᴴ) := by
    rw [integral_const_mul, ← Pk_eq_integral WinReg_Gm hB s hN0, (IsSpectral.Pk isSpectral_vnGradSq B s).swap G]
  have eb : ∫ V, K * LamSq ε (push B s V (Gᴴ * G)) ∂Walk.P s = K * Pk B (LamSq ε) s (G * Gᴴ) := by
    rw [integral_const_mul, ← Pk_eq_integral (WinReg_LamSq ε) hB s hN0,
      (IsSpectral.Pk (LamSq_spectral ε) B s).swap G]
  rw [hcv, ← ea, ← eb]
  refine (var_average_le hhc).trans (le_trans ?_ (mink_two (Walk.P (d := d) s)
    (fun V => P * Rqc.vnGradSq (push B s V (Gᴴ * G))) (fun V => K * LamSq ε (push B s V (Gᴴ * G)))
    (fun V => mul_nonneg hP (vnGradSq_nonneg _)) (fun V => mul_nonneg hK0 (sq_nonneg _))
    (Walk.integrable_of_continuous_path ha) (Walk.integrable_of_continuous_path hb)))
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun V => integral_nonneg fun u => sq_nonneg _)
    (Walk.integrable_of_continuous_path ((ha.sqrt.add hb.sqrt).pow 2)) (Filter.Eventually.of_forall fun V => ?_)
  have hV := var_frame_le hε0 hε1 hC hup hlo hd hC0 (hF V)
  rw [← push_N0] at hV
  exact hV

/-- **One martingale step** at a positive definite state `Y`:
`cvar (P^s S)(Y) ≤ (√(P · P^s Gm Y) + √(8ε²/d · P (1-ε)⁻⁴ · P^s LamSq Y))²`, `P = p₂/(d²−1)`. -/
theorem cvar_step_le (hd : 2 ≤ d) (hBB : B * Bᴴ = 1 + C) (hC0 : C.trace = 0) {Y : Mat}
    (hY : Y.PosDef) (s : ℕ) :
    cvar B (Pk B Rqc.vnEntropy s) Y
      ≤ (Real.sqrt ((C * C).trace.re / ((d : ℝ) ^ 2 - 1) * Pk B Rqc.vnGradSq s Y)
        + Real.sqrt (8 * ε ^ 2 / d * ((C * C).trace.re / ((d : ℝ) ^ 2 - 1)) * (1 - ε)⁻¹ ^ 4
            * Pk B (LamSq ε) s Y)) ^ 2 := by
  obtain ⟨G, rfl, hG⟩ := exists_factor_of_posDef hY
  exact cvar_step_le_G hε0 hε1 hC hup hlo hd hBB hG hC0 s

end steps

end ThetaFree
