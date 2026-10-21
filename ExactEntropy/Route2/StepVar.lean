import ExactEntropy.Route2.RUpperGrad
import ExactEntropy.Route2.IncrTwirl
import ExactEntropy.Route2.Increment
import ExactEntropy.Route2.Scalar
import RqcLean.Haar.Poincare.Coupling
import RqcLean.Haar.Poincare.Main
import RqcLean.Matrix.Frobenius
import RqcLean.Matrix.SpecSum
import RqcLean.Probability.Integrable
import RqcLean.Matrix.EntropyGrad
import RqcLean.Matrix.Frame
import RqcLean.Matrix.Klein
import RqcLean.Matrix.Loewner
import RqcLean.Matrix.SchurTest
import RqcLean.Matrix.UnitaryInvariant

/-!
# One martingale step (route2 plan, row `StepVar`)

At a positive definite state `Y` (factored `Y = G Gᴴ`, `N₀ = Gᴴ G`), with `B Bᴴ = 1 + C`,
`tr C = 0`, `p₂ = re tr C²`, `P = p₂/(d²−1)`:

  `cvar (P^s S)(Y) ≤ (√(P · P^s Gm (Y)) + √(8ε²/d · P · (1−ε)⁻⁴ · P^s LamSq (Y)))²`

(`cvar_step_le`), where `LamSq X = Λ₀(Gm X, qf X, δ)²`, `qf X = tr X²/(tr X)²` (`= tr ρ²`),
`Λ₀ = IncrTwirl.Lam0` evaluated with `Ḡ := G(ρ)` itself.

Proof: `h = hR = RR + ℓ + const` (`RUpperGrad`), Minkowski in `L²(U)` (`IncrTwirl.mink`);
* linear part: exact twirl `integral_trace_conj_sq_real` on `Z̄` (traceless, Hermitian), then
  `Nw_gradPk_le` (Jensen) and spectral swap;
* remainder: `poincareU` with `Γ = GammaR`, `(E_V f)² ≤ E_V f²`, `EU_swap`, and for every future
  path `V` the Haar-averaged increment bound `EU_D_sq_le` fed with the pointwise `D_hs_le`
  (frame `F = G W_V`), then `Pk_eq_integral` and the spectral swap.
-/

open Rqc
open MeasureTheory Matrix Rqc
open scoped ComplexOrder

noncomputable section

namespace Route2

open Variance

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## The spectral statistics `qf` and `LamSq` -/

/-- `qf X = tr X² / (tr X)²` (`= tr ρ²` for `ρ = X / tr X`) -/
def qf (X : Mat) : ℝ := (X * X).trace.re / X.trace.re ^ 2

/-- `LamSq ε X = Λ₀(G(ρ), tr ρ², δ)²`, `δ = log((1+ε)/(1-ε))` -/
def LamSq (ε : ℝ) (X : Mat) : ℝ :=
  Lam0 d (Rqc.vnGradSq X) (qf X) (Real.log ((1 + ε) / (1 - ε))) ^ 2

theorem trace_conj_unitary {Q : Mat} (hQ : Q ∈ unitaryGroup (Fin d) ℂ) (X : Mat) :
    (Q * X * Qᴴ).trace = X.trace := by
  have hQ' : Qᴴ * Q = 1 := by
    have := (mem_unitaryGroup_iff').mp hQ; rwa [Matrix.star_eq_conjTranspose] at this
  rw [trace_mul_comm, ← Matrix.mul_assoc, hQ', Matrix.one_mul]

theorem qf_spectral : IsSpectral (qf (d := d)) := by
  intro Q hQ X
  have hQ' : Qᴴ * Q = 1 := by
    have := (mem_unitaryGroup_iff').mp hQ; rwa [Matrix.star_eq_conjTranspose] at this
  unfold qf
  have e2 : Q * X * Qᴴ * (Q * X * Qᴴ) = Q * (X * X) * Qᴴ := by
    calc Q * X * Qᴴ * (Q * X * Qᴴ) = Q * X * (Qᴴ * Q) * X * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQ']; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [e2, trace_conj_unitary hQ, trace_conj_unitary hQ]

theorem LamSq_spectral (ε : ℝ) : IsSpectral (LamSq (d := d) ε) := by
  intro Q hQ X
  unfold LamSq
  rw [Gm_spectral Q hQ X, qf_spectral Q hQ X]

theorem trace_sq_eq_specSum {X : Mat} (hX : X.IsHermitian) :
    (X * X).trace.re = ∑ i, hX.eigenvalues i ^ 2 := by
  have h := Rqc.specSum_pow hX 2
  rw [Rqc.specSum_of_isHermitian hX, pow_two] at h
  exact h.symm

theorem trace_eq_specSum {X : Mat} (hX : X.IsHermitian) :
    X.trace.re = ∑ i, hX.eigenvalues i := by
  have h := Rqc.specSum_id hX
  rw [Rqc.specSum_of_isHermitian hX] at h
  exact h.symm

theorem qf_nonneg {X : Mat} (hX : X.IsHermitian) : 0 ≤ qf X := by
  unfold qf
  rw [trace_sq_eq_specSum hX]
  exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _)

theorem qf_le_one {X : Mat} (hX : X.PosDef) (hd : 0 < d) : qf X ≤ 1 := by
  unfold qf
  rw [trace_sq_eq_specSum hX.1, trace_eq_specSum hX.1]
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

theorem abs_Lam0_le {g q δ M : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ M) (hq0 : 0 ≤ q) (hq : q ≤ 1) :
    |Lam0 d g q δ| ≤ 1 + (2 * Real.sqrt M + 1) + |δ| * Real.sqrt d := by
  unfold Lam0
  have h1 : Real.sqrt q ≤ 1 := Real.sqrt_le_one.mpr hq
  have h2 : Real.sqrt g ≤ Real.sqrt M := Real.sqrt_le_sqrt hg
  have h3 : Real.sqrt (d * q) ≤ Real.sqrt d := Real.sqrt_le_sqrt (by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith)
  have hsq := Real.sqrt_nonneg q
  have hsg := Real.sqrt_nonneg g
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
    have hL := abs_Lam0_le (d := d) (δ := Real.log ((1 + ε) / (1 - ε))) (Gm_nonneg X) hg
      (qf_nonneg hP.1) (qf_le_one hP hd)
    unfold LamSq
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hL 2

/-! ## The linear part -/

variable {B G C : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ}

theorem mint_conjTranspose {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → Mat) : (mint μ F)ᴴ = mint μ (fun x => (F x)ᴴ) := by
  ext i j
  simp only [mint, conjTranspose_apply, Matrix.of_apply, RCLike.star_def]
  exact (integral_conj).symm

theorem gradPk_herm (B : Mat) (k : ℕ) {Y : Mat} (hY : Y.IsHermitian) :
    (gradPk B k Y)ᴴ = gradPk B k Y := by
  unfold gradPk
  rw [mint_conjTranspose]
  congr 1
  funext V
  have hp : (push B k V Y).IsHermitian := by
    unfold push Matrix.IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hY.eq, Matrix.mul_assoc]
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, gradS_isHermitian _ hp,
    Matrix.mul_assoc]

theorem Zbar_herm (B G : Mat) (s : ℕ) : (Zbar B G s)ᴴ = Zbar B G s := by
  unfold Zbar
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    gradPk_herm B s (isHermitian_conjTranspose_mul_self G), Matrix.mul_assoc]

theorem trace_Zbar (hB : IsUnit B.det) (hG : IsUnit G.det) (s : ℕ) : (Zbar B G s).trace = 0 := by
  unfold Zbar
  rw [trace_mul_comm, ← Matrix.mul_assoc]
  exact trace_mul_gradPk hB s (N0_posDef hG)

/-- `re tr(Z̄²) ≤ P^s G (G Gᴴ)` (Jensen and the spectral swap) -/
theorem trace_Zbar_sq_le (hB : IsUnit B.det) (hG : IsUnit G.det) (s : ℕ) :
    (Zbar B G s * Zbar B G s).trace.re ≤ Pk B Rqc.vnGradSq s (G * Gᴴ) := by
  rw [frobSq_herm (Zbar_herm B G s)]
  unfold Zbar
  rw [frobSq_conj_eq_Nw, (IsSpectral.Pk Gm_spectral B s).swap G]
  exact Nw_gradPk_le hB s (N0_posDef hG)

theorem trace_herm_sq (C : Mat) (hC : Cᴴ = C) : (C * C).trace = (((C * C).trace.re : ℝ) : ℂ) := by
  have h := Rqc.trace_conjTranspose_mul_self_eq C
  rw [hC] at h
  rw [h, Complex.ofReal_re]

/-- the linear part: `∫ ℓ² = P · re tr(Z̄²)` -/
theorem int_ellR_sq (hd : 2 ≤ d) (hB : IsUnit B.det) (hG : IsUnit G.det) (hC : Cᴴ = C)
    (hC0 : C.trace = 0) (s : ℕ) :
    ∫ u, ellR B G C s u ^ 2 ∂Rqc.haarU
      = (C * C).trace.re / ((d : ℝ) ^ 2 - 1) * (Zbar B G s * Zbar B G s).trace.re := by
  have h := Rqc.integral_trace_conj_sq_real (Zbar B G s) C (Zbar_herm B G s) hC
    (trace_Zbar hB hG s) hd
  have e : ∀ u : Rqc.UG d, ellR B G C s u
      = (Zbar B G s * ((u : Mat) * C * star (u : Mat))).trace.re := fun u => by
    unfold ellR Cu; rw [Matrix.star_eq_conjTranspose]
  simp_rw [e]
  rw [h, hC0, Complex.zero_re]
  ring

/-! ## The remainder: frame along a future path -/

theorem unitary_one_add (C : Mat) (u : Rqc.UG d) :
    (u : Mat) * (1 + C) * (u : Mat)ᴴ = 1 + Cu C u := by
  have hu : (u : Mat) * (u : Mat)ᴴ = 1 := mem_unitaryGroup_iff.mp u.2
  unfold Cu; rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hu]

theorem cp_eq_Cu (C : Mat) (u : Rqc.UG d) : cp C u = Cu C u := by
  unfold cp Cu; rw [Matrix.star_eq_conjTranspose]

theorem conj_add_smul (C : Mat) (ε : ℝ) (u : Rqc.UG d) :
    (u : Mat) * (ε • (1 : Mat) + C) * (u : Mat)ᴴ = cp C u + ε • (1 : Mat) := by
  have hu : (u : Mat) * (u : Mat)ᴴ = 1 := mem_unitaryGroup_iff.mp u.2
  rw [cp_eq_Cu]; unfold Cu
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hu]
  abel

theorem conj_sub_smul (C : Mat) (ε : ℝ) (u : Rqc.UG d) :
    (u : Mat) * (ε • (1 : Mat) - C) * (u : Mat)ᴴ = ε • (1 : Mat) - cp C u := by
  have hu : (u : Mat) * (u : Mat)ᴴ = 1 := mem_unitaryGroup_iff.mp u.2
  rw [cp_eq_Cu]; unfold Cu
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hu]

theorem push_N0 (B G : Mat) (s : ℕ) (V : Fin s → Rqc.UG d) :
    push B s V (Gᴴ * G) = (G * Walk.W B s V)ᴴ * (G * Walk.W B s V) := by
  unfold push; rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]

theorem push_Nst (B G C : Mat) (s : ℕ) (V : Fin s → Rqc.UG d) (u : Rqc.UG d) :
    push B s V (Nst G C u) = (G * Walk.W B s V)ᴴ * (1 + Cu C u) * (G * Walk.W B s V) := by
  unfold push Nst; rw [unitary_one_add, conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- `Φ(u, V) = ‖D_K(u)‖₂²` along the future path `V` -/
def Phi (B G C : Mat) (s : ℕ) (u : Rqc.UG d) (V : Fin s → Rqc.UG d) : ℝ :=
  Rqc.sandwichNormSq (push B s V (Gᴴ * G)) (DK B G C s V u)

theorem Phi_eq (B G C : Mat) (s : ℕ) (u : Rqc.UG d) (V : Fin s → Rqc.UG d) :
    Phi B G C s u V = Rqc.sandwichNormSq ((G * Walk.W B s V)ᴴ * (G * Walk.W B s V))
      (gradS ((G * Walk.W B s V)ᴴ * (1 + Cu C u) * (G * Walk.W B s V))
        - gradS ((G * Walk.W B s V)ᴴ * (G * Walk.W B s V))) := by
  unfold Phi DK; rw [push_N0, push_Nst]

theorem Phi_nonneg (B G C : Mat) (s : ℕ) (u : Rqc.UG d) (V : Fin s → Rqc.UG d) :
    0 ≤ Phi B G C s u V := by
  rw [Phi_eq, Nw_eq_frobSq_Dinc]; exact Rqc.frobSq_nonneg _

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

theorem hsp_sq (B G C : Mat) (s : ℕ) (u : Rqc.UG d) (V : Fin s → Rqc.UG d) :
    hs (pb B G s V (DK B G C s V u)) ^ 2 = Phi B G C s u V := by
  rw [hs_pb]; exact Real.sq_sqrt (Phi_nonneg B G C s u V)

theorem continuous_LamSq_push (hB : IsUnit B.det) (hG : IsUnit G.det) (s : ℕ) :
    Continuous fun V : Fin s → Rqc.UG d => LamSq ε (push B s V (Gᴴ * G)) := by
  obtain ⟨a, b, ha, hab⟩ := posDef_mem_specIn (N0_posDef hG)
  obtain ⟨a', b', ha', hm⟩ := push_mem_specIn hB s ha (b := b)
  exact ((WinReg_LamSq ε) a' b' ha').1.comp_continuous (continuous_push_left B s _)
    fun V => hm _ hab V

section rem

variable (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hC : Cᴴ = C)
    (hup : (ε • (1 : Matrix (Fin d) (Fin d) ℂ) - C).PosSemidef)
    (hlo : (ε • (1 : Matrix (Fin d) (Fin d) ℂ) + C).PosSemidef)
include hε0 hε1 hC hup hlo

/-- per future path: `∫_U Φ(U, V) ≤ P (1-ε)⁻⁴ LamSq(push V N₀)` -/
theorem int_Phi_le (hd : 2 ≤ d) (hB : IsUnit B.det) (hG : IsUnit G.det) (hC0 : C.trace = 0)
    (s : ℕ) (V : Fin s → Rqc.UG d) :
    ∫ u, Phi B G C s u V ∂Rqc.haarU
      ≤ (C * C).trace.re / ((d : ℝ) ^ 2 - 1) * (1 - ε)⁻¹ ^ 4
        * LamSq ε (push B s V (Gᴴ * G)) := by
  set F := G * Walk.W B s V with hFdef
  have hF : IsUnit F.det := by
    rw [hFdef, det_mul]; exact hG.mul (Walk.isUnit_det_W B hB s V)
  have hT : 0 < Tr F := Tr_pos (by omega) hF
  have hp0' : 0 ≤ (C * C).trace.re := by
    have h := Rqc.trace_conjTranspose_mul_self_eq C
    rw [hC] at h; rw [h, Complex.ofReal_re]; exact Rqc.frobSq_nonneg _
  rcases hp0'.lt_or_eq with hp0 | hp0
  · have hδ := (r_facts hε0 hε1).2.2
    have key := EU_D_sq_le hd (Mfr F) (Y0 F) C (Y0_isHermitian F) hC (trace_Gam hT) (trace_Y0 hF)
      hC0 (((Mfr F)ᴴ * Mfr F * ((Mfr F)ᴴ * Mfr F)).trace.re) (Rqc.vnGradSq (Fᴴ * F)) (Rqc.vnGradSq (Fᴴ * F))
      ((C * C).trace.re) (Real.log ((1 + ε) / (1 - ε))) ε (trace_Gam_sq F) (q_le_one hT)
      (trace_Y0_sq hF) (Gm_nonneg _) le_rfl (trace_herm_sq C hC) hp0 hδ hε1
      (fun U => Phi B G C s U V) (fun U => Phi_nonneg B G C s U V) (fun U => by
        have hlo' : (cp C U + ε • (1 : Mat)).PosSemidef := by
          rw [← conj_add_smul]; exact hlo.mul_mul_conjTranspose_same _
        have hhi' : (ε • (1 : Mat) - cp C U).PosSemidef := by
          rw [← conj_sub_smul]; exact hup.mul_mul_conjTranspose_same _
        have h := D_hs_le (by omega) hF (cp_herm hC U) hε0 hε1 hlo' hhi'
        rw [trace_Y0_sq hF, Complex.ofReal_re, cp_eq_Cu] at h
        rw [Phi_eq]
        unfold ptBound t1 t2 t3
        simp only [cp_eq_Cu]
        exact h)
    refine key.trans (le_of_eq ?_)
    rw [push_N0, LamSq, q_eq_qf hT]
  · -- `p₂ = 0` forces `C = 0`, and then `Φ ≡ 0`
    have hC0' : C = 0 := by
      have h := Rqc.trace_conjTranspose_mul_self_eq C
      rw [hC] at h
      have h2 : (Cᴴ * C).trace = 0 := by
        rw [hC, trace_herm_sq C hC, ← hp0, Complex.ofReal_zero]
      exact (Matrix.trace_conjTranspose_mul_self_eq_zero_iff).mp h2
    have hz : ∀ u, Phi B G C s u V = 0 := fun u => by
      unfold Phi DK Nst
      have hu : (u : Mat) * (u : Mat)ᴴ = 1 := mem_unitaryGroup_iff.mp u.2
      rw [hC0', add_zero, Matrix.mul_one, hu, Matrix.mul_one, sub_self]
      simp [Rqc.sandwichNormSq]
    simp_rw [hz, integral_zero]
    rw [← hp0]; simp

theorem continuous_hsp (hB : IsUnit B.det) (hG : IsUnit G.det) (s : ℕ) :
    Continuous fun p : Rqc.UG d × (Fin s → Rqc.UG d) =>
      hs (pb B G s p.2 (DK B G C s p.2 p.1)) := by
  have hX' := continuous_push_gen B G C s
    (w := fun p : Rqc.UG d × (Fin s → Rqc.UG d) => p.1) (V := fun p => p.2)
    continuous_fst continuous_snd
  have hX0 : Continuous fun p : Rqc.UG d × (Fin s → Rqc.UG d) =>
      push B s p.2 (Gᴴ * G) := (continuous_push_left B s _).comp continuous_snd
  have hg' := continuousOn_gradS.comp_continuous hX'
    fun p => push_posDef hB s p.2 (Nst_posDef hG hε1 hlo p.1)
  have hg0 := continuousOn_gradS.comp_continuous hX0 fun p => push_posDef hB s p.2 (N0_posDef hG)
  unfold DK
  exact continuous_hs.comp (continuous_pb B G s continuous_snd (hg'.sub hg0))

/-- **Remainder (Poincaré step)**:
`Var_U R ≤ 8ε²/d · P (1-ε)⁻⁴ · P^s LamSq (G Gᴴ)`. -/
theorem var_RR_le (hd : 2 ≤ d) (hB : IsUnit B.det) (hG : IsUnit G.det) (hC0 : C.trace = 0)
    (s : ℕ) :
    ∫ u, (RR B G C s u - ∫ w, RR B G C s w ∂Rqc.haarU) ^ 2 ∂Rqc.haarU
      ≤ 8 * ε ^ 2 / d * ((C * C).trace.re / ((d : ℝ) ^ 2 - 1)) * (1 - ε)⁻¹ ^ 4
        * Pk B (LamSq ε) s (G * Gᴴ) := by
  set K := (C * C).trace.re / ((d : ℝ) ^ 2 - 1) * (1 - ε)⁻¹ ^ 4 with hK
  have hPo := Rqc.poincareU d (fun u => RR B G C s u) (fun u => GammaR B G C ε s u)
    (continuous_RR hB hG hε1 hlo s) (continuous_GammaR hB hG hε1 hlo s)
    (fun u v z h => RR_phase s u v z h) (RR_upperGrad hB hG hε0 hε1 hC hup hlo s)
  refine hPo.trans ?_
  set hsp : Rqc.UG d → (Fin s → Rqc.UG d) → ℝ :=
    fun u V => hs (pb B G s V (DK B G C s V u)) with hhsp
  have hc : Continuous (Function.uncurry hsp) := continuous_hsp hε0 hε1 hC hup hlo hB hG s
  have hc2 : Continuous (Function.uncurry fun u V => hsp u V ^ 2) := hc.pow 2
  have hGe : ∀ u, GammaR B G C ε s u = 2 * ε * ∫ V, hsp u V ∂Walk.P s := fun u => by
    unfold GammaR; simp only [hhsp, hs_pb]
  have h1 : ∀ u, GammaR B G C ε s u ^ 2 ≤ 4 * ε ^ 2 * ∫ V, hsp u V ^ 2 ∂Walk.P s := fun u => by
    rw [hGe, mul_pow]
    have hcu : Continuous (hsp u) := hc.uncurry_left u
    have := Rqc.Poincare.sq_integral_le (μ := Walk.P (d := d) s)
      (Walk.integrable_of_continuous_path hcu) (Walk.integrable_of_continuous_path (hcu.pow 2))
    have e : (2 * ε) ^ 2 = 4 * ε ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have h2 : ∫ u, GammaR B G C ε s u ^ 2 ∂Rqc.haarU
      ≤ ∫ u, 4 * ε ^ 2 * ∫ V, hsp u V ^ 2 ∂Walk.P s ∂Rqc.haarU :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => sq_nonneg _)
      (integrable_haarU_of_continuous _ ((continuous_pint hc2).const_mul _))
      (Filter.Eventually.of_forall h1)
  rw [integral_const_mul, EU_swap s hc2] at h2
  have h4 : ∫ V, ∫ u, hsp u V ^ 2 ∂Rqc.haarU ∂Walk.P s
      ≤ ∫ V, K * LamSq ε (push B s V (Gᴴ * G)) ∂Walk.P s := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun V =>
      integral_nonneg fun u => sq_nonneg _)
      (Walk.integrable_of_continuous_path ((continuous_LamSq_push hB hG s).const_mul K))
      (Filter.Eventually.of_forall fun V => ?_)
    simp only [hhsp, hsp_sq]
    exact int_Phi_le hε0 hε1 hC hup hlo hd hB hG hC0 s V
  have h5 : ∫ V, K * LamSq ε (push B s V (Gᴴ * G)) ∂Walk.P s = K * Pk B (LamSq ε) s (G * Gᴴ) := by
    rw [integral_const_mul, ← Pk_eq_integral (WinReg_LamSq ε) hB s (N0_posDef hG),
      (IsSpectral.Pk (LamSq_spectral ε) B s).swap G]
  have h2d : (0 : ℝ) ≤ 2 / d := by positivity
  calc 2 / (d : ℝ) * ∫ u, GammaR B G C ε s u ^ 2 ∂Rqc.haarU
      ≤ 2 / (d : ℝ) * (4 * ε ^ 2 * (K * Pk B (LamSq ε) s (G * Gᴴ))) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) h2d
        exact mul_le_mul_of_nonneg_left (h4.trans h5.le) (by positivity)
    _ = _ := by rw [hK]; ring

/-- **One martingale step** (factor form `Y = G Gᴴ`). -/
theorem cvar_step_le_G (hd : 2 ≤ d) (hBB : B * Bᴴ = 1 + C) (hG : IsUnit G.det)
    (hC0 : C.trace = 0) (s : ℕ) :
    cvar B (Pk B Rqc.vnEntropy s) (G * Gᴴ)
      ≤ (Real.sqrt ((C * C).trace.re / ((d : ℝ) ^ 2 - 1) * Pk B Rqc.vnGradSq s (G * Gᴴ))
        + Real.sqrt (8 * ε ^ 2 / d * ((C * C).trace.re / ((d : ℝ) ^ 2 - 1)) * (1 - ε)⁻¹ ^ 4
            * Pk B (LamSq ε) s (G * Gᴴ))) ^ 2 := by
  have hB := isUnit_det_of_BB hε1 hBB hlo
  set A := (C * C).trace.re / ((d : ℝ) ^ 2 - 1) * Pk B Rqc.vnGradSq s (G * Gᴴ) with hA
  set Bv := 8 * ε ^ 2 / d * ((C * C).trace.re / ((d : ℝ) ^ 2 - 1)) * (1 - ε)⁻¹ ^ 4
    * Pk B (LamSq ε) s (G * Gᴴ) with hBv
  set c := Pk B Rqc.vnEntropy s (Gᴴ * G) with hc
  have hRc := continuous_RR hB hG hε1 hlo s
  have hlc : Continuous fun u : Rqc.UG d => ellR B G C s u := by
    unfold ellR
    exact Complex.continuous_re.comp ((continuous_const.matrix_mul (continuous_Cu C)).matrix_trace)
  have hsplit : ∀ u, hR B G C s u = RR B G C s u + c + ellR B G C s u := fun u => by
    unfold RR; ring
  have hhc : Continuous fun u : Rqc.UG d => hR B G C s u := by
    simp_rw [hsplit]; exact (hRc.add continuous_const).add hlc
  have iR := integrable_haarU_of_continuous _ hRc
  have il := integrable_haarU_of_continuous _ hlc
  have ih := integrable_haarU_of_continuous _ hhc
  -- cvar as a variance of `hR`
  have hcv : cvar B (Pk B Rqc.vnEntropy s) (G * Gᴴ)
      = ∫ u, (hR B G C s u - ∫ w, hR B G C s w ∂Rqc.haarU) ^ 2 ∂Rqc.haarU := by
    rw [Rqc.sq_integral_sub _ ih (integrable_haarU_of_continuous _ (hhc.pow 2))]
    unfold cvar P1
    simp_rw [hR_eq_step hBB]
  have hint : ∫ w, hR B G C s w ∂Rqc.haarU
      = (∫ w, RR B G C s w ∂Rqc.haarU) + c + ∫ w, ellR B G C s w ∂Rqc.haarU := by
    simp_rw [hsplit]
    have i2 : Integrable (fun w => RR B G C s w + c) Rqc.haarU := iR.add (integrable_const c)
    rw [integral_add i2 il, integral_add iR (integrable_const c), integral_const]
    simp
  -- the two variances
  have hVl : ∫ u, (ellR B G C s u - ∫ w, ellR B G C s w ∂Rqc.haarU) ^ 2 ∂Rqc.haarU
      ≤ A := by
    rw [Rqc.sq_integral_sub _ il (integrable_haarU_of_continuous _ (hlc.pow 2)),
      int_ellR_sq hd hB hG hC hC0 s]
    have hP : 0 ≤ (C * C).trace.re / ((d : ℝ) ^ 2 - 1) := by
      have h := Rqc.trace_conjTranspose_mul_self_eq C
      rw [hC] at h
      have hd1 : (0 : ℝ) ≤ (d : ℝ) ^ 2 - 1 := by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        nlinarith
      rw [h, Complex.ofReal_re]; exact div_nonneg (Rqc.frobSq_nonneg _) hd1
    have := mul_le_mul_of_nonneg_left (trace_Zbar_sq_le hB hG s) hP
    nlinarith [sq_nonneg (∫ w, ellR B G C s w ∂Rqc.haarU)]
  have hVR := var_RR_le hε0 hε1 hC hup hlo hd hB hG hC0 s
  have hA0 : 0 ≤ A := le_trans (integral_nonneg fun _ => sq_nonneg _) hVl
  have hB0 : 0 ≤ Bv := le_trans (integral_nonneg fun _ => sq_nonneg _) hVR
  rw [hcv]
  have key := mink (Finset.univ : Finset (Fin 2))
    (fun i u => if i = 0 then ellR B G C s u - ∫ w, ellR B G C s w ∂Rqc.haarU
      else RR B G C s u - ∫ w, RR B G C s w ∂Rqc.haarU)
    (fun i => if i = 0 then Real.sqrt A else Real.sqrt Bv)
    (fun i _ => by split_ifs <;> exact Real.sqrt_nonneg _)
    (fun i _ => by
      split_ifs
      · exact integrable_haarU_of_continuous _ ((hlc.sub continuous_const).pow 2)
      · exact integrable_haarU_of_continuous _ ((hRc.sub continuous_const).pow 2))
    (fun i _ => by
      split_ifs
      · rw [Real.sq_sqrt hA0]; exact hVl
      · rw [Real.sq_sqrt hB0]; exact hVR)
    (fun u => (hR B G C s u - ∫ w, hR B G C s w ∂Rqc.haarU) ^ 2)
    (fun u => sq_nonneg _)
    (fun u => by
      simp only [Fin.sum_univ_two, Fin.isValue, if_true, one_ne_zero, if_false]
      rw [hint, hsplit]
      exact le_of_eq (by ring))
  simpa [Fin.sum_univ_two] using key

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

end rem

end Route2

#print axioms Route2.cvar_step_le
