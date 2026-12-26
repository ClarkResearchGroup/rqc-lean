import RqcLean.Matrix.HilbertSchmidt.Norm
import RqcLean.Analysis.LogTaylor
import RqcLean.Matrix.Basic
import RqcLean.Entropy.Gradient
import RqcLean.Matrix.Eigenvalues.Diagonalization
import RqcLean.Entropy.Klein
import RqcLean.Matrix.Positive.Loewner
import RqcLean.Matrix.Functions.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import ExactEntropy.ThetaFree.Gradient

/-!
# The pointwise increment bound (`route2_alt.tex` §3)

**The increment.**  For an invertible `F` (in the application `F = G W_V`, the factor of the pushed state along the
future path `V`) and a Hermitian `C′` (`= U C Uᴴ`) put `Y = Fᴴ F`, `Y′ = Fᴴ (1 + C′) F` and
  `Dinc F C′ = F (gradS Y′ − gradS Y) Fᴴ`
(`gradS` from `RqcLean/Entropy/Gradient.lean`); `Nw Y (gradS Y′ − gradS Y) = ‖Dinc F C′‖₂²` (`Nw_eq_frobSq_Dinc`).

**The frame.**  `T = re tr Y`, `M = Mfr F = T^{-1/2} Fᴴ`, so `ρ = M Mᴴ = Y/T` and
`Γ = Mᴴ M = F Fᴴ / T` (`tr Γ = 1`), `a = re tr(Γ C′)`, `T′ = re tr Y′ = T (1 + a)`,
`Y0 F = −F gradS(Y) Fᴴ = Mᴴ L(ρ) M` (`tr Y0 = 0`, `tr Y0² = Gm Y`).

* `log_sandwich_le`: `tr(D A D B) ≤ ‖B − A‖₂²` for `A, B ≻ 0` and `D = log B − log A` (entrywise in the two eigenbases,
  `αβ(log β − log α)² ≤ (β − α)²`), and its consequence `logterm_hs_le`:
  `‖Mᴴ(log(M(1+C)Mᴴ) − log(MMᴴ))M‖₂ ≤ (1−ε)⁻¹ √(re tr(ΓCΓC))` for `−ε ⪯ C ⪯ ε`;
* `D_split`: `−Dinc = κ • W + (κ c) • Γ + (κ − 1) • Y0` with `κ = T/T′ = (1+a)⁻¹`,
  `W = Mᴴ(log(M(1+C′)Mᴴ) − log(MMᴴ))M`, `c = S(Y′) − S(Y) − log(T′/T)` (Lemma split);
* `S_diff_frame`: `S(Y′) − S(Y) = −κ re tr(Y0 C′) − D(ρ′‖ρ)` and `Drel_frame_le`:
  `0 ≤ D(ρ′‖ρ) ≤ κ δ √(re tr(Γ C′²))`, `δ = log((1+ε)/(1−ε))` (Lemma Sdiff, Klein + Loewner sandwich
  `ρ/r ⪯ ρ′ ⪯ rρ`);
* `hs_Dinc_le`: `‖Dinc F C′‖₂ ≤ (1−ε)⁻² [√t1 + √q|t2(Y0)| + δ√q√t3 + √q|a| + |a|√G]`
  (Corollary pointwise);
* `D_hs_le`: the same squared, for a general Hermitian `C′`.  With `C′ = cj U C` its right side is definitionally
  `ptBound ((Mfr F)ᴴ * Mfr F) (Y0 F) C q G δ ε U ^ 2`, the hypothesis `hD` of `IncrTwirl.EU_D_sq_le`.
-/

open Rqc
open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace ThetaFree

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## Hilbert–Schmidt norm: triangle inequality -/

section frob
open scoped Matrix.Norms.Frobenius

theorem hs_eq_norm (A : Mat) : Rqc.hs A = ‖A‖ := by
  rw [Matrix.frobenius_norm_def, Rqc.hs, Rqc.frobSq, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact (Real.rpow_two _).symm

theorem hs_add_le (A B : Mat) : Rqc.hs (A + B) ≤ Rqc.hs A + Rqc.hs B := by
  simp only [hs_eq_norm]; exact norm_add_le _ _

end frob

/-- `hs X = √(re tr X²)` for Hermitian `X` -/
theorem hs_herm {X : Mat} (hX : Xᴴ = X) : Rqc.hs X = Real.sqrt ((X * X).trace.re) := by
  rw [re_trace_mul_self_eq_frobSq hX]; rfl

/-! ## The logarithm term -/

/-- the logarithmic mean dominates the geometric mean: `ab(log b − log a)² ≤ (b − a)²` -/
theorem mul_sq_log_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * b * (Real.log b - Real.log a) ^ 2 ≤ (b - a) ^ 2 := by
  have key : ∀ {x y : ℝ}, 0 < x → x ≤ y → x * y * (Real.log y - Real.log x) ^ 2 ≤ (y - x) ^ 2 := by
    intro x y hx hxy
    have hy : 0 < y := hx.trans_le hxy
    have hr : 0 < y / x := div_pos hy hx
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = Real.sqrt (y / x) := ⟨_, rfl⟩
    have hz0 : 0 < z := by rw [hz]; exact Real.sqrt_pos.2 hr
    have hz2 : z ^ 2 = y / x := by rw [hz]; exact Real.sq_sqrt hr.le
    have hl : Real.log z = (Real.log y - Real.log x) / 2 := by
      rw [hz, Real.log_sqrt hr.le, Real.log_div hy.ne' hx.ne']
    have h0 : Real.log x ≤ Real.log y := Real.log_le_log hx hxy
    -- `log z ≤ sinh (log z) = (z − z⁻¹)/2`
    have h1 := Real.self_le_sinh_iff.2 (show 0 ≤ Real.log z by rw [hl]; linarith only [h0])
    rw [Real.sinh_log hz0, hl] at h1
    have h2 : (Real.log y - Real.log x) ^ 2 ≤ (z - z⁻¹) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.2 h0) (by linarith only [h1]) 2
    have e1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0.ne'
    have e2 : z ^ 2 * x = y := by rw [hz2]; exact div_mul_cancel₀ y hx.ne'
    have e3 : z⁻¹ ^ 2 * y = x := by
      calc z⁻¹ ^ 2 * y = (z * z⁻¹) ^ 2 * x := by rw [← e2]; ring
        _ = x := by rw [e1]; ring
    calc x * y * (Real.log y - Real.log x) ^ 2 ≤ x * y * (z - z⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (mul_pos hx hy).le
      _ = y * (z ^ 2 * x) - 2 * x * y * (z * z⁻¹) + x * (z⁻¹ ^ 2 * y) := by ring
      _ = (y - x) ^ 2 := by rw [e1, e2, e3]; ring
  rcases le_total a b with h | h
  · exact key ha h
  · calc a * b * (Real.log b - Real.log a) ^ 2 = b * a * (Real.log a - Real.log b) ^ 2 := by ring
      _ ≤ (a - b) ^ 2 := key hb h
      _ = (b - a) ^ 2 := by ring

/-- `re tr(N diag(α) Nᴴ diag(β)) = Σⱼᵢ αᵢ βⱼ |Nⱼᵢ|²` -/
theorem re_trace_mul_diagonal_sandwich (N : Mat) (α β : Fin d → ℝ) :
    (N * diagonal (fun i => (α i : ℂ)) * Nᴴ * diagonal (fun j => (β j : ℂ))).trace.re
      = ∑ j, ∑ i, α i * β j * ‖N j i‖ ^ 2 := by
  have h : (N * diagonal (fun i => (α i : ℂ)) * Nᴴ * diagonal (fun j => (β j : ℂ))).trace
      = ((∑ j, ∑ i, α i * β j * ‖N j i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, conjTranspose_apply, ← Complex.conj_mul', Complex.star_def]
    ring
  rw [h, Complex.ofReal_re]

/-- **The logarithm against its two arguments**: `re tr(D A D B) ≤ ‖B − A‖₂²` with `D = log B − log A`, `A, B ≻ 0`. -/
theorem log_sandwich_le {A B : Mat} (hA : A.PosDef) (hB : B.PosDef) :
    ((mlog B - mlog A) * A * (mlog B - mlog A) * B).trace.re ≤ Rqc.frobSq (B - A) := by
  have hDh : (mlog B - mlog A)ᴴ = mlog B - mlog A := by
    rw [conjTranspose_sub, mlog_conjTranspose, mlog_conjTranspose]
  set D := mlog B - mlog A with hD
  set V : Mat := (hA.1.eigenvectorUnitary : Mat) with hV
  set U : Mat := (hB.1.eigenvectorUnitary : Mat) with hU
  set α := hA.1.eigenvalues with hα
  set β := hB.1.eigenvalues with hβ
  have hVu : V ∈ unitaryGroup (Fin d) ℂ := hA.1.eigenvectorUnitary.2
  have hUu : U ∈ unitaryGroup (Fin d) ℂ := hB.1.eigenvectorUnitary.2
  have hV1 : Vᴴ * V = 1 := eig_unitary hA.1
  have hU1 : Uᴴ * U = 1 := eig_unitary hB.1
  have eA : A = V * diagonal (fun i => (α i : ℂ)) * Vᴴ := spec_eq hA.1
  have eB : B = U * diagonal (fun i => (β i : ℂ)) * Uᴴ := spec_eq hB.1
  have lA : mlog A = V * diagonal (fun i => (Real.log (α i) : ℂ)) * Vᴴ := mlog_eq_eig hA.1
  have lB : mlog B = U * diagonal (fun i => (Real.log (β i) : ℂ)) * Uᴴ := mlog_eq_eig hB.1
  -- both differences are multiples of the overlap matrix `Uᴴ V`, entry by entry
  have hent : ∀ (a b : Fin d → ℂ) (j i : Fin d),
      (Uᴴ * (U * diagonal b * Uᴴ - V * diagonal a * Vᴴ) * V) j i = (b j - a i) * (Uᴴ * V) j i := by
    intro a b j i
    have e : Uᴴ * (U * diagonal b * Uᴴ - V * diagonal a * Vᴴ) * V
        = diagonal b * (Uᴴ * V) - Uᴴ * V * diagonal a := by
      calc Uᴴ * (U * diagonal b * Uᴴ - V * diagonal a * Vᴴ) * V
          = (Uᴴ * U) * diagonal b * (Uᴴ * V) - Uᴴ * V * diagonal a * (Vᴴ * V) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = _ := by rw [hU1, hV1, Matrix.one_mul, Matrix.mul_one]
    rw [e, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have hDe : ∀ j i, (Uᴴ * D * V) j i = ((Real.log (β j) - Real.log (α i) : ℝ) : ℂ) * (Uᴴ * V) j i := by
    intro j i
    rw [hD, lA, lB, hent, Complex.ofReal_sub]
  have hEe : ∀ j i, (Uᴴ * (B - A) * V) j i = ((β j - α i : ℝ) : ℂ) * (Uᴴ * V) j i := by
    intro j i
    have h : B - A = U * diagonal (fun i => (β i : ℂ)) * Uᴴ - V * diagonal (fun i => (α i : ℂ)) * Vᴴ := by
      rw [← eA, ← eB]
    rw [h, hent, Complex.ofReal_sub]
  -- the left side in the eigenbases
  have hL : (D * A * D * B).trace.re = ∑ j, ∑ i, α i * β j * ‖(Uᴴ * D * V) j i‖ ^ 2 := by
    rw [← re_trace_mul_diagonal_sandwich (Uᴴ * D * V) α β]
    refine congrArg Complex.re ?_
    have h1 : D * A * D * B = D * V * diagonal (fun i => (α i : ℂ)) * Vᴴ * D * U
        * diagonal (fun i => (β i : ℂ)) * Uᴴ := by
      conv_lhs => rw [eA, eB]
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hDh, Matrix.mul_assoc]
  have hR : Rqc.frobSq (B - A) = ∑ j, ∑ i, ‖(Uᴴ * (B - A) * V) j i‖ ^ 2 := by
    rw [← frobSq_mul_left (conjTranspose_mem_unitaryGroup hUu) (B - A), ← frobSq_mul_right hVu (Uᴴ * (B - A))]
    rfl
  rw [hL, hR]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  rw [hDe, hEe, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_sq_log_sub_le (hA.eigenvalues_pos i) (hB.eigenvalues_pos j)) (sq_nonneg _)

/-- **The logarithm term** (`route2_alt`, Proposition log, crude form):
`‖Mᴴ(log(M(1+C)Mᴴ) − log(MMᴴ))M‖₂ ≤ (1−ε)⁻¹ √(re tr(ΓCΓC))`, `Γ = MᴴM`.  With `A = MMᴴ`, `B = M(1+C)Mᴴ ⪰ (1−ε)A` the
square of the left side is `re tr(DADA) ≤ (1−ε)⁻¹ re tr(DADB)`, and `log_sandwich_le` applies. -/
theorem logterm_hs_le {M C : Mat} (hM : IsUnit M.det) (hC : C.IsHermitian) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hlo : (C + ε • (1 : Mat)).PosSemidef) :
    Rqc.hs (Mᴴ * (mlog (M * (1 + C) * Mᴴ) - mlog (M * Mᴴ)) * M)
      ≤ (1 - ε)⁻¹ * Real.sqrt ((Mᴴ * M * C * (Mᴴ * M) * C).trace.re) := by
  have hε1' : 0 < 1 - ε := by linarith only [hε1]
  have hA : (M * Mᴴ).PosDef := posDef_mul_conjTranspose_self_of_isUnit hM
  have hB : (M * (1 + C) * Mᴴ).PosDef := by
    have h := (Rqc.posDef_one_add hε1 hlo).conjTranspose_mul_mul_same (B := Mᴴ)
      (mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det Mᴴ).mpr (by rw [det_conjTranspose]; exact hM.star)))
    rwa [conjTranspose_conjTranspose] at h
  have key := log_sandwich_le hA hB
  have hDh : (mlog (M * (1 + C) * Mᴴ) - mlog (M * Mᴴ))ᴴ = mlog (M * (1 + C) * Mᴴ) - mlog (M * Mᴴ) := by
    rw [conjTranspose_sub, mlog_conjTranspose, mlog_conjTranspose]
  set D := mlog (M * (1 + C) * Mᴴ) - mlog (M * Mᴴ)
  set t1 := (Mᴴ * M * C * (Mᴴ * M) * C).trace.re with ht1
  -- `‖B − A‖₂² = t1`
  have hBA : Rqc.frobSq (M * (1 + C) * Mᴴ - M * Mᴴ) = t1 := by
    have e : M * (1 + C) * Mᴴ - M * Mᴴ = M * C * Mᴴ := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, add_sub_cancel_left]
    have hh : (M * C * Mᴴ)ᴴ = M * C * Mᴴ := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hC.eq, Matrix.mul_assoc]
    rw [e, ← re_trace_mul_self_eq_frobSq hh, ht1]
    refine congrArg Complex.re ?_
    rw [show M * C * Mᴴ * (M * C * Mᴴ) = M * (C * (Mᴴ * M) * C * Mᴴ) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, show C * (Mᴴ * M) * C * Mᴴ * M = C * ((Mᴴ * M) * C * (Mᴴ * M)) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  -- `(1 − ε) A ⪯ B`, paired with `D A D ⪰ 0`
  have hlow : (1 - ε) * Rqc.frobSq (Mᴴ * D * M) ≤ (D * (M * Mᴴ) * D * (M * (1 + C) * Mᴴ)).trace.re := by
    have hP : (M * (1 + C) * Mᴴ - (1 - ε) • (M * Mᴴ)).PosSemidef := by
      have e : M * (1 + C) * Mᴴ - (1 - ε) • (M * Mᴴ) = M * (C + ε • (1 : Mat)) * Mᴴ := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, sub_smul,
          one_smul]
        abel
      rw [e]; exact hlo.mul_mul_conjTranspose_same M
    have hQ : (D * (M * Mᴴ) * D).PosSemidef := by
      have h := hA.posSemidef.mul_mul_conjTranspose_same D
      rwa [hDh] at h
    have h := Rqc.re_trace_mul_nonneg hQ hP
    have hW : Rqc.frobSq (Mᴴ * D * M) = (D * (M * Mᴴ) * D * (M * Mᴴ)).trace.re := by
      rw [← sandwichNormSq_factor, Rqc.sandwichNormSq, hDh]
      refine congrArg Complex.re ?_
      rw [show M * Mᴴ * D * (M * Mᴴ) * D = M * Mᴴ * (D * (M * Mᴴ) * D) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
    rw [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul,
      ← hW] at h
    linarith only [h]
  have h1 : (1 - ε) * Rqc.frobSq (Mᴴ * D * M) ≤ t1 := hlow.trans (key.trans_eq hBA)
  have hK1 : 1 ≤ (1 - ε)⁻¹ := (one_le_inv₀ hε1').mpr (by linarith only [hε0])
  have hK0 : 0 ≤ (1 - ε)⁻¹ := zero_le_one.trans hK1
  have ht0 : 0 ≤ t1 := (mul_nonneg hε1'.le (Rqc.frobSq_nonneg _)).trans h1
  have h2 : Rqc.frobSq (Mᴴ * D * M) ≤ (1 - ε)⁻¹ ^ 2 * t1 := by
    calc Rqc.frobSq (Mᴴ * D * M) = (1 - ε)⁻¹ * ((1 - ε) * Rqc.frobSq (Mᴴ * D * M)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hε1'.ne', one_mul]
      _ ≤ (1 - ε)⁻¹ * t1 := mul_le_mul_of_nonneg_left h1 hK0
      _ ≤ (1 - ε)⁻¹ * ((1 - ε)⁻¹ * t1) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ht0 hK1) hK0
      _ = (1 - ε)⁻¹ ^ 2 * t1 := by ring
  calc Rqc.hs (Mᴴ * D * M) ≤ Real.sqrt ((1 - ε)⁻¹ ^ 2 * t1) := Real.sqrt_le_sqrt h2
    _ = (1 - ε)⁻¹ * Real.sqrt t1 := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK0]

/-! ## Definitions -/

/-- `T = re tr(Fᴴ F)` -/
def Tr (F : Mat) : ℝ := (Fᴴ * F).trace.re

/-- the normalised frame `M = T^{-1/2} Fᴴ` (`M Mᴴ = ρ`, `Mᴴ M = Γ`) -/
def Mfr (F : Mat) : Mat := (Real.sqrt (Tr F))⁻¹ • Fᴴ

/-- `Y0 = −F gradS(Fᴴ F) Fᴴ` (`= Mᴴ L(ρ) M`) -/
def Y0 (F : Mat) : Mat := -(F * gradS (Fᴴ * F) * Fᴴ)

/-- the increment `F (gradS(Fᴴ(1+C′)F) − gradS(FᴴF)) Fᴴ` of the pulled-back gradient -/
def Dinc (F C' : Mat) : Mat := F * (gradS (Fᴴ * (1 + C') * F) - gradS (Fᴴ * F)) * Fᴴ

theorem Nw_eq_frobSq_Dinc (F C' : Mat) :
    Rqc.sandwichNormSq (Fᴴ * F) (gradS (Fᴴ * (1 + C') * F) - gradS (Fᴴ * F)) = Rqc.frobSq (Dinc F C') :=
  (frobSq_conj_eq_sandwichNormSq F _).symm

/-! ## Frame facts -/

theorem Tr_eq_frobSq (F : Mat) : Tr F = Rqc.frobSq F := by
  unfold Tr; rw [Rqc.trace_conjTranspose_mul_self_eq, Complex.ofReal_re]

theorem trace_cmul (F : Mat) : (Fᴴ * F).trace = ((Tr F : ℝ) : ℂ) := by
  rw [Rqc.trace_conjTranspose_mul_self_eq, Tr_eq_frobSq]

theorem trace_mulc (F : Mat) : (F * Fᴴ).trace = ((Tr F : ℝ) : ℂ) := by
  rw [Matrix.trace_mul_comm, trace_cmul]

theorem Tr_pos (hd : 0 < d) {F : Mat} (hF : IsUnit F.det) : 0 < Tr F := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact (Complex.pos_iff.mp (posDef_conjTranspose_mul_self_of_isUnit hF).trace_pos).1

theorem Mfr_conjTranspose (F : Mat) : (Mfr F)ᴴ = (Real.sqrt (Tr F))⁻¹ • F := by
  unfold Mfr; rw [conjTranspose_smul, conjTranspose_conjTranspose, star_trivial]

theorem sqrt_inv_mul_self {T : ℝ} (hT : 0 < T) : (Real.sqrt T)⁻¹ * (Real.sqrt T)⁻¹ = T⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt hT.le]

theorem Mfr_conj_left {F : Mat} (hT : 0 < Tr F) (X : Mat) :
    (Mfr F)ᴴ * X * Mfr F = (Tr F)⁻¹ • (F * X * Fᴴ) := by
  rw [Mfr_conjTranspose, Mfr]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sqrt_inv_mul_self hT]

theorem Mfr_conj_right {F : Mat} (hT : 0 < Tr F) (X : Mat) :
    Mfr F * X * (Mfr F)ᴴ = (Tr F)⁻¹ • (Fᴴ * X * F) := by
  rw [Mfr_conjTranspose, Mfr]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sqrt_inv_mul_self hT]

theorem Gam_eq {F : Mat} (hT : 0 < Tr F) : (Mfr F)ᴴ * Mfr F = (Tr F)⁻¹ • (F * Fᴴ) := by
  have := Mfr_conj_left hT 1
  rwa [Matrix.mul_one, Matrix.mul_one] at this

theorem trace_Gam {F : Mat} (hT : 0 < Tr F) : ((Mfr F)ᴴ * Mfr F).trace = 1 := by
  rw [Gam_eq hT, trace_smul, trace_mulc, Complex.real_smul]
  push_cast
  exact inv_mul_cancel₀ (by exact_mod_cast hT.ne')

theorem Gam_herm (F : Mat) : ((Mfr F)ᴴ * Mfr F)ᴴ = (Mfr F)ᴴ * Mfr F := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose]

theorem Gam_psd (F : Mat) : ((Mfr F)ᴴ * Mfr F).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

theorem gradS_eq (X : Mat) :
    gradS X = ((-(X.trace.re)⁻¹ : ℝ) : ℂ) • (mlog X + ((Rqc.vnEntropy X - Real.log X.trace.re : ℝ) : ℂ) • (1 : Mat)) := by
  unfold gradS; rw [mlog_eq_log]; rfl

theorem Y0_herm (F : Mat) : (Y0 F)ᴴ = Y0 F := by
  unfold Y0
  have h := gradS_isHermitian (Fᴴ * F) (isHermitian_conjTranspose_mul_self F)
  rw [conjTranspose_neg, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h,
    Matrix.mul_assoc]

theorem Y0_isHermitian (F : Mat) : (Y0 F).IsHermitian := Y0_herm F

theorem trace_Y0 {F : Mat} (hF : IsUnit F.det) : (Y0 F).trace = 0 := by
  unfold Y0
  rw [trace_neg, Matrix.trace_mul_comm, ← Matrix.mul_assoc, trace_mul_gradS (posDef_conjTranspose_mul_self_of_isUnit hF), neg_zero]

theorem trace_Y0_sq {F : Mat} (hF : IsUnit F.det) :
    (Y0 F * Y0 F).trace = ((Rqc.vnGradSq (Fᴴ * F) : ℝ) : ℂ) := by
  have h := Rqc.trace_conjTranspose_mul_self_eq (Y0 F)
  rw [Y0_herm] at h
  rw [h, ← sandwichNormSq_gradS (posDef_conjTranspose_mul_self_of_isUnit hF), ← frobSq_conj_eq_sandwichNormSq, Y0, Rqc.frobSq_neg]

/-- `q = tr Γ² ≤ 1` -/
theorem q_le_one {F : Mat} (hT : 0 < Tr F) :
    ((Mfr F)ᴴ * Mfr F * ((Mfr F)ᴴ * Mfr F)).trace.re ≤ 1 := by
  set Γ := (Mfr F)ᴴ * Mfr F with hΓ
  have hH : Γ.IsHermitian := Gam_herm F
  have hpsd : Γ.PosSemidef := Gam_psd F
  have hU := hH.eigenvectorUnitary.2
  have hsp : Γ = conjDiag (hH.eigenvectorUnitary : Mat) hH.eigenvalues := spec_eq hH
  have h1 : ∑ i, hH.eigenvalues i = 1 := by
    have := trace_conjDiag hU hH.eigenvalues
    rw [← hsp, trace_Gam hT] at this
    exact_mod_cast this.symm
  have hsq : (Γ * Γ).trace.re = ∑ i, hH.eigenvalues i ^ 2 := by
    conv_lhs => rw [hsp]
    rw [conjDiag_mul_conjDiag hU, trace_conjDiag hU, Complex.ofReal_re]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [hsq]
  have h0 : ∀ i, 0 ≤ hH.eigenvalues i := hpsd.eigenvalues_nonneg
  have hle : ∀ i, hH.eigenvalues i ≤ 1 := fun i => by
    rw [← h1]; exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  calc ∑ i, hH.eigenvalues i ^ 2 ≤ ∑ i, hH.eigenvalues i := Finset.sum_le_sum fun i _ => by
        nlinarith [h0 i, hle i]
    _ = 1 := h1

theorem trace_Gam_sq (F : Mat) :
    ((Mfr F)ᴴ * Mfr F * ((Mfr F)ᴴ * Mfr F)).trace
      = ((((Mfr F)ᴴ * Mfr F * ((Mfr F)ᴴ * Mfr F)).trace.re : ℝ) : ℂ) := by
  have := re_trace_mul_self_eq_frobSq (Gam_herm F)
  rw [this]
  have h := Rqc.trace_conjTranspose_mul_self_eq ((Mfr F)ᴴ * Mfr F)
  rw [Gam_herm F] at h
  exact h

/-! ## The step: traces, Loewner facts, split -/

section step

variable {F C' : Matrix (Fin d) (Fin d) ℂ}

theorem Tr_step (hT : 0 < Tr F) :
    (Fᴴ * (1 + C') * F).trace.re = Tr F * (1 + ((Mfr F)ᴴ * Mfr F * C').trace.re) := by
  rw [Gam_eq hT, Matrix.smul_mul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  have e : (Fᴴ * (1 + C') * F).trace = (Fᴴ * F).trace + (F * Fᴴ * C').trace := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, trace_add, Matrix.trace_mul_comm (Fᴴ * C'),
      ← Matrix.mul_assoc, Matrix.trace_mul_comm (F * Fᴴ)]
  rw [e, Complex.add_re]
  unfold Tr
  have hT0 : (Fᴴ * F).trace.re ≠ 0 := hT.ne'
  field_simp

theorem abs_a_le (hT : 0 < Tr F) {ε : ℝ} (hlo : (C' + ε • (1 : Mat)).PosSemidef)
    (hhi : (ε • (1 : Mat) - C').PosSemidef) :
    |((Mfr F)ᴴ * Mfr F * C').trace.re| ≤ ε := by
  have h1 := Rqc.re_trace_mul_nonneg (Gam_psd F) hhi
  have h2 := Rqc.re_trace_mul_nonneg (Gam_psd F) hlo
  have htr : ((Mfr F)ᴴ * Mfr F).trace.re = 1 := by rw [trace_Gam hT]; simp
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_add,
    trace_smul, Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, htr] at h1 h2
  rw [abs_le]; constructor <;> linarith

theorem step_posDef {ε : ℝ} (hF : IsUnit F.det) (hε1 : ε < 1)
    (hlo : (C' + ε • (1 : Mat)).PosSemidef) : (Fᴴ * (1 + C') * F).PosDef :=
  (Rqc.posDef_one_add hε1 hlo).conjTranspose_mul_mul_same
    (mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det F).mpr hF))

/-- the logarithm term `W = Mᴴ(log(M(1+C′)Mᴴ) − log(MMᴴ))M` of Lemma split -/
def Wlog (F C' : Mat) : Mat :=
  (Mfr F)ᴴ * (mlog (Mfr F * (1 + C') * (Mfr F)ᴴ) - mlog (Mfr F * (Mfr F)ᴴ)) * Mfr F

theorem Wlog_eq (hT : 0 < Tr F) (hY' : (Fᴴ * (1 + C') * F).PosDef) (hY : (Fᴴ * F).PosDef) :
    Wlog F C' = (Tr F)⁻¹ • (F * (mlog (Fᴴ * (1 + C') * F) - mlog (Fᴴ * F)) * Fᴴ) := by
  have h1 := Mfr_conj_right hT (1 + C')
  have h0 := Mfr_conj_right hT 1
  rw [Matrix.mul_one, Matrix.mul_one] at h0
  unfold Wlog
  rw [h1, h0, mlog_smul hY' (inv_pos.2 hT), mlog_smul hY (inv_pos.2 hT), add_sub_add_left_eq_sub,
    Mfr_conj_left hT]

/-- **Lemma split**: `−Dinc = κ • W + (κ c) • Γ + (κ − 1) • Y0`, `κ = T/T′`,
`c = S(Y′) − S(Y) − (log T′ − log T)`. -/
theorem D_split (hT : 0 < Tr F) (hY' : (Fᴴ * (1 + C') * F).PosDef) (hY : (Fᴴ * F).PosDef)
    (hT' : 0 < (Fᴴ * (1 + C') * F).trace.re) :
    -Dinc F C' = (Tr F / (Fᴴ * (1 + C') * F).trace.re) • Wlog F C'
      + (Tr F / (Fᴴ * (1 + C') * F).trace.re *
          (Rqc.vnEntropy (Fᴴ * (1 + C') * F) - Rqc.vnEntropy (Fᴴ * F)
            - (Real.log (Fᴴ * (1 + C') * F).trace.re - Real.log (Tr F)))) • ((Mfr F)ᴴ * Mfr F)
      + (Tr F / (Fᴴ * (1 + C') * F).trace.re - 1) • Y0 F := by
  rw [Wlog_eq hT hY' hY, Gam_eq hT]
  unfold Dinc Y0
  rw [gradS_eq, gradS_eq]
  have hTe : (Fᴴ * F).trace.re = Tr F := rfl
  rw [hTe]
  set T := Tr F
  set T' := (Fᴴ * (1 + C') * F).trace.re
  set S' := Rqc.vnEntropy (Fᴴ * (1 + C') * F)
  set S := Rqc.vnEntropy (Fᴴ * F)
  set L' := mlog (Fᴴ * (1 + C') * F)
  set L := mlog (Fᴴ * F)
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, real_smul_eq, smul_sub, smul_add, smul_smul, neg_add, neg_sub,
    smul_neg]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

/-! ## The entropy difference -/

theorem FLmF (hT : 0 < Tr F) (hY : (Fᴴ * F).PosDef) :
    F * Rqc.vnEntropyL (Fᴴ * F) * Fᴴ = Tr F • Y0 F := by
  unfold Rqc.vnEntropyL Y0
  have hTe : (Fᴴ * F).trace.re = Tr F := rfl
  rw [gradS_eq, hTe, mlog_smul hY (inv_pos.2 hT), Real.log_inv]
  set T := Tr F
  set S := Rqc.vnEntropy (Fᴴ * F)
  set L := mlog (Fᴴ * F)
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    real_smul_eq, smul_add, smul_smul, smul_neg]
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- **Entropy difference in the frame**: `S(Y′) − S(Y) = −(T/T′) re tr(Y0 C′) − D(ρ′‖ρ)`. -/
theorem S_diff_frame (hd : 0 < d) (hF : IsUnit F.det) (hY' : (Fᴴ * (1 + C') * F).PosDef) :
    Rqc.vnEntropy (Fᴴ * (1 + C') * F) - Rqc.vnEntropy (Fᴴ * F)
      = -(Tr F / (Fᴴ * (1 + C') * F).trace.re * (Y0 F * C').trace.re)
        - Drel (((Fᴴ * (1 + C') * F).trace.re)⁻¹ • (Fᴴ * (1 + C') * F)) ((Tr F)⁻¹ • (Fᴴ * F)) := by
  have hY := posDef_conjTranspose_mul_self_of_isUnit hF
  have hT := Tr_pos hd hF
  rw [vnEntropy_sub_eq_unnorm hd hY' hY]
  congr 2
  have hFL := FLmF hT hY
  set L := Rqc.vnEntropyL (Fᴴ * F)
  have e1 : (Fᴴ * (1 + C') * F * L).trace = (Tr F : ℂ) * (Y0 F * C').trace := by
    rw [show Fᴴ * (1 + C') * F * L = Fᴴ * ((1 + C') * F * L) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm,
      show (1 + C') * F * L * Fᴴ = (1 + C') * (F * L * Fᴴ) by simp only [Matrix.mul_assoc], hFL,
      Matrix.add_mul, Matrix.one_mul, trace_add, trace_smul, trace_Y0 hF, smul_zero, zero_add,
      Matrix.mul_smul, trace_smul,
      Matrix.trace_mul_comm C', Complex.real_smul]
  have e0 : (Fᴴ * F * L).trace = 0 := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, hFL, trace_smul, trace_Y0 hF, smul_zero]
  have hTe : (Fᴴ * F).trace.re = Tr F := rfl
  rw [hTe, Matrix.sub_mul, trace_sub, Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul,
    e1, e0, smul_zero, sub_zero, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul]
  ring

/-! ## The relative-entropy bound (Klein + Loewner sandwich + Cauchy–Schwarz) -/

theorem frobSq_eq_re (A : Mat) : Rqc.frobSq A = (Aᴴ * A).trace.re := by
  rw [Rqc.trace_conjTranspose_mul_self_eq, Complex.ofReal_re]

/-- Cauchy–Schwarz in Hilbert–Schmidt: `re tr(Aᴴ B) ≤ ‖A‖₂ ‖B‖₂` -/
theorem re_trace_cmul_le (A B : Mat) :
    (Aᴴ * B).trace.re ≤ Real.sqrt (Rqc.frobSq A) * Real.sqrt (Rqc.frobSq B) := by
  have h : Rqc.hs Aᴴ = Rqc.hs A := by
    unfold Rqc.hs Rqc.frobSq
    rw [Finset.sum_comm]
    simp only [conjTranspose_apply, norm_star]
  have h2 := (le_abs_self _).trans (abs_re_trace_mul_le Aᴴ B)
  rw [h] at h2
  exact h2

theorem r_facts {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    0 < (1 + ε) / (1 - ε) ∧ (1 + ε) / (1 - ε) * (1 - ε) = 1 + ε ∧
      0 ≤ Real.log ((1 + ε) / (1 - ε)) := by
  have h1 : 0 < 1 - ε := by linarith
  refine ⟨div_pos (by linarith) h1, by field_simp, Real.log_nonneg ?_⟩
  rw [le_div_iff₀ h1]; linarith

theorem scalar_cs {T t3 a2 Q δ : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ) (ha2 : 0 ≤ a2) (hQ : Q ≤ T * δ ^ 2) :
    Real.sqrt (T * (t3 - a2)) * Real.sqrt Q ≤ T * (δ * Real.sqrt t3) := by
  have h1 : Real.sqrt (T * (t3 - a2)) ≤ Real.sqrt T * Real.sqrt t3 := by
    rw [← Real.sqrt_mul hT]; exact Real.sqrt_le_sqrt (by nlinarith)
  have h2 : Real.sqrt Q ≤ Real.sqrt T * δ := by
    calc Real.sqrt Q ≤ Real.sqrt (T * δ ^ 2) := Real.sqrt_le_sqrt hQ
      _ = Real.sqrt T * δ := by rw [Real.sqrt_mul hT, Real.sqrt_sq hδ]
  calc Real.sqrt (T * (t3 - a2)) * Real.sqrt Q ≤ (Real.sqrt T * Real.sqrt t3) * (Real.sqrt T * δ) :=
        mul_le_mul h1 h2 (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = (Real.sqrt T * Real.sqrt T) * (δ * Real.sqrt t3) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hT]

/-- **Relative-entropy bound**: `D(ρ′‖ρ) ≤ (T/T′) δ √(re tr(Γ C′²))`, `δ = log((1+ε)/(1−ε))`. -/
theorem Drel_frame_le (hd : 0 < d) (hF : IsUnit F.det) (hC : C'.IsHermitian) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hlo : (C' + ε • (1 : Mat)).PosSemidef)
    (hhi : (ε • (1 : Mat) - C').PosSemidef) :
    Drel (((Fᴴ * (1 + C') * F).trace.re)⁻¹ • (Fᴴ * (1 + C') * F)) ((Tr F)⁻¹ • (Fᴴ * F))
      ≤ Tr F / (Fᴴ * (1 + C') * F).trace.re
        * (Real.log ((1 + ε) / (1 - ε)) * Real.sqrt (((Mfr F)ᴴ * Mfr F * C' * C').trace.re)) := by
  have hY := posDef_conjTranspose_mul_self_of_isUnit hF
  have hY' := step_posDef hF hε1 hlo
  have hT := Tr_pos hd hF
  have hstep := Tr_step (C' := C') hT
  have ha := abs_a_le hT hlo hhi
  obtain ⟨hr, hr1, hδ⟩ := r_facts hε0 hε1
  have hΓe := Gam_eq hT
  set Γ := (Mfr F)ᴴ * Mfr F with hΓ
  set T := Tr F with hTdef
  set a := (Γ * C').trace.re with hadef
  set T' := (Fᴴ * (1 + C') * F).trace.re with hT'def
  set r := (1 + ε) / (1 - ε) with hrdef
  set δ := Real.log r with hδdef
  have ha1 : 0 < 1 + a := by rw [abs_le] at ha; linarith
  have hT' : 0 < T' := by rw [hstep]; positivity
  set ρ' := T'⁻¹ • (Fᴴ * (1 + C') * F) with hρ'
  set ρ := T⁻¹ • (Fᴴ * F) with hρ
  have hρ'PD : ρ'.PosDef := hY'.smul (inv_pos.2 hT')
  have hρPD : ρ.PosDef := hY.smul (inv_pos.2 hT)
  have htr' : ρ'.trace.re = 1 := by
    rw [hρ', trace_smul, Complex.real_smul, Complex.re_ofReal_mul, ← hT'def, inv_mul_cancel₀ hT'.ne']
  have htr : ρ.trace.re = 1 := by
    rw [hρ, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    exact inv_mul_cancel₀ hT.ne'
  have ha0 : (1 + (a : ℂ)) ≠ 0 := by exact_mod_cast ha1.ne'
  -- Loewner sandwich `ρ/r ⪯ ρ′ ⪯ rρ`
  have hup : (r • ρ - ρ').PosSemidef := by
    have e : r • ρ - ρ' = Fᴴ * (T'⁻¹ • ((r * (1 + a) - 1 - ε) • (1 : Mat) + (ε • (1 : Mat) - C'))) * F := by
      rw [hρ, hρ', hstep]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, real_smul_eq, smul_add, smul_sub, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      field_simp
      ring
    rw [e]
    refine PosSemidef.conjTranspose_mul_mul_same ?_ F
    refine PosSemidef.smul (PosSemidef.add (PosSemidef.one.smul ?_) hhi) (inv_nonneg.2 hT'.le)
    rw [abs_le] at ha
    nlinarith
  have hdn : (ρ' - r⁻¹ • ρ).PosSemidef := by
    have e : ρ' - r⁻¹ • ρ = Fᴴ * (T'⁻¹ • ((1 - (1 + a) / r - ε) • (1 : Mat) + (C' + ε • (1 : Mat)))) * F := by
      rw [hρ, hρ', hstep]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, real_smul_eq, smul_add, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      field_simp
      ring
    rw [e]
    refine PosSemidef.conjTranspose_mul_mul_same ?_ F
    refine PosSemidef.smul (PosSemidef.add (PosSemidef.one.smul ?_) hlo) (inv_nonneg.2 hT'.le)
    rw [abs_le] at ha
    have : (1 + a) / r ≤ 1 - ε := by
      rw [div_le_iff₀ hr]; nlinarith
    linarith
  -- `−δ ⪯ Ξ ⪯ δ`
  set Ξ := mlog ρ' - mlog ρ with hΞ
  have hm1 := mlog_mono hρ'PD hup
  rw [mlog_smul hρPD hr] at hm1
  have hΞhi : (δ • (1 : Mat) - Ξ).PosSemidef := by
    have e : δ • (1 : Mat) - Ξ = Real.log r • (1 : Mat) + mlog ρ - mlog ρ' := by rw [hΞ]; abel
    rw [e]; exact hm1
  have hm2 := mlog_mono (hρPD.smul (inv_pos.2 hr)) hdn
  rw [mlog_smul hρPD (inv_pos.2 hr), Real.log_inv] at hm2
  have hΞlo : (Ξ + δ • (1 : Mat)).PosSemidef := by
    have e : Ξ + δ • (1 : Mat) = mlog ρ' - ((-Real.log r) • (1 : Mat) + mlog ρ) := by
      rw [hΞ, neg_smul]; abel
    rw [e]; exact hm2
  have hΞsq := sq_le_of_abs_le hΞlo hΞhi hρPD.posSemidef htr
  have hΞh : Ξᴴ = Ξ := by rw [hΞ, conjTranspose_sub, mlog_conjTranspose, mlog_conjTranspose]
  -- Klein
  refine (Drel_le_sym hρ'PD hρPD htr' htr).trans ?_
  set X := C' - a • (1 : Mat) with hX
  have hXh : Xᴴ = X := by
    rw [hX, conjTranspose_sub, hC.eq, conjTranspose_smul, conjTranspose_one, star_trivial]
  have hdiff : ρ' - ρ = T'⁻¹ • (Fᴴ * X * F) := by
    rw [hρ, hρ', hX, hstep]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, real_smul_eq, smul_add, smul_sub, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  rw [hdiff, Matrix.smul_mul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  -- Cauchy–Schwarz
  have hcs : (Fᴴ * X * F * Ξ).trace.re
      ≤ Real.sqrt (Rqc.frobSq (Fᴴ * X)) * Real.sqrt (Rqc.frobSq (Ξ * Fᴴ)) := by
    have e : (Fᴴ * X * F * Ξ).trace = ((Fᴴ * X)ᴴ * (Ξ * Fᴴ)).trace := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, hXh,
        show Fᴴ * X * F * Ξ = Fᴴ * (X * F * Ξ) by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e]; exact re_trace_cmul_le _ _
  have hP : Rqc.frobSq (Fᴴ * X) = T * ((Γ * C' * C').trace.re - a ^ 2) := by
    have htrΓ : Γ.trace.re = 1 := by rw [hΓ, trace_Gam hT]; simp
    rw [frobSq_eq_re, conjTranspose_mul, conjTranspose_conjTranspose, hXh,
      show X * F * (Fᴴ * X) = X * ((F * Fᴴ) * X) by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm,
      Matrix.mul_assoc]
    have hFF : F * Fᴴ = T • Γ := by
      rw [hΓe, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
    rw [hFF, Matrix.smul_mul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul, hX]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, trace_sub, trace_smul, Complex.sub_re, Complex.real_smul,
      Complex.re_ofReal_mul, htrΓ]
    rw [← Matrix.mul_assoc, ← hadef]
    ring
  have hQ : Rqc.frobSq (Ξ * Fᴴ) ≤ T * δ ^ 2 := by
    rw [frobSq_eq_re, conjTranspose_mul, conjTranspose_conjTranspose, hΞh,
      show F * Ξ * (Ξ * Fᴴ) = F * (Ξ * Ξ * Fᴴ) by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm,
      show Ξ * Ξ * Fᴴ * F = Ξ * Ξ * (Fᴴ * F) by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    have hYρ : Fᴴ * F = T • ρ := by rw [hρ, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
    rw [hYρ, Matrix.smul_mul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left hΞsq hT.le
  have hbd : Real.sqrt (Rqc.frobSq (Fᴴ * X)) * Real.sqrt (Rqc.frobSq (Ξ * Fᴴ))
      ≤ T * (δ * Real.sqrt ((Γ * C' * C').trace.re)) := by
    rw [hP]
    exact scalar_cs hT.le hδ (sq_nonneg a) hQ
  calc T'⁻¹ * (Fᴴ * X * F * Ξ).trace.re ≤ T'⁻¹ * (T * (δ * Real.sqrt ((Γ * C' * C').trace.re))) :=
        mul_le_mul_of_nonneg_left (hcs.trans hbd) (inv_nonneg.2 hT'.le)
    _ = _ := by rw [div_eq_inv_mul]; simp only [mul_assoc]

end step

/-! ## The pointwise bound -/

theorem isUnit_det_Mfr (hd : 0 < d) {F : Mat} (hF : IsUnit F.det) : IsUnit (Mfr F).det := by
  have hT := Tr_pos hd hF
  rw [Mfr, real_smul_eq, Matrix.det_smul, det_conjTranspose]
  refine isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ ?_) ?_)
  · have : (Real.sqrt (Tr F))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hT).ne'
    exact_mod_cast this
  · have h := isUnit_iff_ne_zero.mp hF
    intro h0; apply h
    have := congrArg star h0
    simpa using this

/-- **Pointwise increment bound** (`route2_alt`, Corollary pointwise, uniform `(1−ε)⁻²` form):
`‖Dinc F C′‖₂ ≤ (1−ε)⁻² [√t1 + √q |t2| + δ √q √t3 + √q |a| + |a| √G]` with `Γ = (Mfr F)ᴴ Mfr F`,
`t1 = re tr(ΓC′ΓC′)`, `t2 = re tr(Y0 C′)`, `t3 = re tr(ΓC′²)`, `a = re tr(ΓC′)`, `q = re tr Γ²`,
`G = re tr Y0²`, `δ = log((1+ε)/(1−ε))`. -/
theorem hs_Dinc_le (hd : 0 < d) {F C' : Mat} (hF : IsUnit F.det) (hC : C'.IsHermitian) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hlo : (C' + ε • (1 : Mat)).PosSemidef)
    (hhi : (ε • (1 : Mat) - C').PosSemidef) :
    Rqc.hs (Dinc F C') ≤ ((1 - ε)⁻¹ ^ 2) *
      (Real.sqrt (((Mfr F)ᴴ * Mfr F * C' * ((Mfr F)ᴴ * Mfr F) * C').trace.re)
        + Real.sqrt (((Mfr F)ᴴ * Mfr F * ((Mfr F)ᴴ * Mfr F)).trace.re) * |(Y0 F * C').trace.re|
        + Real.log ((1 + ε) / (1 - ε)) * Real.sqrt (((Mfr F)ᴴ * Mfr F * ((Mfr F)ᴴ * Mfr F)).trace.re)
            * Real.sqrt (((Mfr F)ᴴ * Mfr F * C' * C').trace.re)
        + Real.sqrt (((Mfr F)ᴴ * Mfr F * ((Mfr F)ᴴ * Mfr F)).trace.re) * |((Mfr F)ᴴ * Mfr F * C').trace.re|
        + |((Mfr F)ᴴ * Mfr F * C').trace.re| * Real.sqrt ((Y0 F * Y0 F).trace.re)) := by
  have hY := posDef_conjTranspose_mul_self_of_isUnit hF
  have hY' := step_posDef hF hε1 hlo
  have hT := Tr_pos hd hF
  have hstep := Tr_step (C' := C') hT
  have ha := abs_a_le hT hlo hhi
  obtain ⟨hr, _, hδ⟩ := r_facts hε0 hε1
  have hε1' : 0 < 1 - ε := by linarith
  have hsplit := D_split hT hY' hY (by rw [hstep]; have := abs_le.mp ha; nlinarith)
  have hSd := S_diff_frame hd hF hY'
  have hDr := Drel_frame_le hd hF hC hε0 hε1 hlo hhi
  have hDr0 := Drel_nonneg (hY'.smul (inv_pos.2 (show 0 < (Fᴴ * (1 + C') * F).trace.re by
      rw [hstep]; have := abs_le.mp ha; nlinarith))).posSemidef
    (hY.smul (inv_pos.2 hT))
    (by rw [trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
        exact inv_mul_cancel₀ (by rw [hstep]; have := abs_le.mp ha; nlinarith))
    (by rw [trace_smul, Complex.real_smul, Complex.re_ofReal_mul]; exact inv_mul_cancel₀ hT.ne')
  have hW := logterm_hs_le (isUnit_det_Mfr hd hF) hC hε0 hε1 hlo
  have hlog := Rqc.abs_log_one_add_le ha hε1
  set Γ := (Mfr F)ᴴ * Mfr F with hΓ
  set T := Tr F
  set a := (Γ * C').trace.re with hadef
  set T' := (Fᴴ * (1 + C') * F).trace.re with hT'def
  set δ := Real.log ((1 + ε) / (1 - ε))
  set t1 := (Γ * C' * Γ * C').trace.re
  set t2 := (Y0 F * C').trace.re
  set t3 := (Γ * C' * C').trace.re
  set q := (Γ * Γ).trace.re
  set G := (Y0 F * Y0 F).trace.re
  set K := (1 - ε)⁻¹ with hK
  set Dr := Drel (T'⁻¹ • (Fᴴ * (1 + C') * F)) (T⁻¹ • (Fᴴ * F))
  have ha1 : 0 < 1 + a := by have := abs_le.mp ha; linarith
  have hK1 : 1 ≤ K := one_le_inv₀ hε1' |>.mpr (by linarith)
  have hK0 : 0 ≤ K := by positivity
  set κ := T / T' with hκ
  have hκe : κ = (1 + a)⁻¹ := by
    rw [hκ, hstep]; field_simp
  have hκ0 : 0 ≤ κ := by rw [hκe]; positivity
  have hκK : κ ≤ K := by
    rw [hκe, hK]; exact inv_anti₀ hε1' (by have := abs_le.mp ha; linarith)
  have hκ1 : |κ - 1| = κ * |a| := by
    rw [hκe]
    have : (1 + a)⁻¹ - 1 = -(a * (1 + a)⁻¹) := by field_simp; ring
    rw [this, abs_neg, abs_mul, abs_of_pos (inv_pos.2 ha1), mul_comm]
  have hlogT : Real.log T' - Real.log T = Real.log (1 + a) := by
    rw [hstep, Real.log_mul hT.ne' ha1.ne']; ring
  -- the scalar `c`
  set c := Rqc.vnEntropy (Fᴴ * (1 + C') * F) - Rqc.vnEntropy (Fᴴ * F) - (Real.log T' - Real.log T) with hc
  have hcb : |c| ≤ κ * |t2| + κ * (δ * Real.sqrt t3) + K * |a| := by
    rw [hc, hSd, hlogT]
    have h1 : |-(κ * t2) - Dr - Real.log (1 + a)| ≤ |κ * t2| + |Dr| + |Real.log (1 + a)| := by
      calc |-(κ * t2) - Dr - Real.log (1 + a)| ≤ |-(κ * t2) - Dr| + |Real.log (1 + a)| := abs_sub _ _
        _ ≤ |-(κ * t2)| + |Dr| + |Real.log (1 + a)| := by gcongr; exact abs_sub _ _
        _ = _ := by rw [abs_neg]
    rw [abs_mul, abs_of_nonneg hκ0, abs_of_nonneg hDr0] at h1
    have : |Real.log (1 + a)| ≤ K * |a| := by rw [hK, ← div_eq_inv_mul]; exact hlog
    linarith
  -- triangle inequality on the split
  have hq : Rqc.hs Γ = Real.sqrt q := hs_herm (Gam_herm F)
  have hG : Rqc.hs (Y0 F) = Real.sqrt G := hs_herm (Y0_herm F)
  have htri : Rqc.hs (Dinc F C') ≤ κ * Rqc.hs (Wlog F C') + |κ * c| * Real.sqrt q
      + κ * |a| * Real.sqrt G := by
    rw [← Rqc.hs_neg, hsplit]
    refine (hs_add_le _ _).trans ?_
    refine add_le_add ((hs_add_le _ _).trans (le_of_eq ?_)) (le_of_eq ?_)
    · rw [Rqc.hs_real_smul, Rqc.hs_real_smul, abs_of_nonneg hκ0, hq]
    · rw [Rqc.hs_real_smul, hκ1, hG]
  have hWb : Rqc.hs (Wlog F C') ≤ K * Real.sqrt t1 := hW
  have hsq : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  have hsG : 0 ≤ Real.sqrt G := Real.sqrt_nonneg _
  have hs3 : 0 ≤ Real.sqrt t3 := Real.sqrt_nonneg _
  have e1 : κ * Rqc.hs (Wlog F C') ≤ K * (K * Real.sqrt t1) :=
    mul_le_mul hκK hWb (Rqc.hs_nonneg _) hK0
  have e2 : |κ * c| * Real.sqrt q ≤ K * (K * |t2| + K * (δ * Real.sqrt t3) + K * |a|) * Real.sqrt q := by
    rw [abs_mul, abs_of_nonneg hκ0]
    refine mul_le_mul_of_nonneg_right (mul_le_mul hκK (hcb.trans ?_) (abs_nonneg _) hK0) hsq
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hκK (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hκK (mul_nonneg hδ hs3))) le_rfl
  have e3 : κ * |a| * Real.sqrt G ≤ K * K * |a| * Real.sqrt G := by
    have : κ ≤ K * K := hκK.trans (le_mul_of_one_le_left hK0 hK1)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (abs_nonneg _)) hsG
  calc Rqc.hs (Dinc F C') ≤ _ := htri
    _ ≤ K * (K * Real.sqrt t1) + K * (K * |t2| + K * (δ * Real.sqrt t3) + K * |a|) * Real.sqrt q
        + K * K * |a| * Real.sqrt G := by linarith
    _ = _ := by ring

/-- **The pointwise bound in the form of `IncrTwirl.EU_D_sq_le`'s hypothesis `hD`**, for a general
Hermitian `C′` (take `C′ = cj U C`; then the right side is literally
`ptBound ((Mfr F)ᴴ * Mfr F) (Y0 F) C q G δ ε U ^ 2`, `q = re tr Γ²`, `G = re tr (Y0 F)²`). -/
theorem D_hs_le (hd : 0 < d) {F C' : Mat} (hF : IsUnit F.det) (hC : C'.IsHermitian) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hlo : (C' + ε • (1 : Mat)).PosSemidef)
    (hhi : (ε • (1 : Mat) - C').PosSemidef) :
    Rqc.sandwichNormSq (Fᴴ * F) (gradS (Fᴴ * (1 + C') * F) - gradS (Fᴴ * F)) ≤ (((1 - ε)⁻¹ ^ 2) *
      (Real.sqrt (((Mfr F)ᴴ * Mfr F * C' * ((Mfr F)ᴴ * Mfr F) * C').trace.re)
        + Real.sqrt (((Mfr F)ᴴ * Mfr F * ((Mfr F)ᴴ * Mfr F)).trace.re) * |(Y0 F * C').trace.re|
        + Real.log ((1 + ε) / (1 - ε)) * Real.sqrt (((Mfr F)ᴴ * Mfr F * ((Mfr F)ᴴ * Mfr F)).trace.re)
            * Real.sqrt (((Mfr F)ᴴ * Mfr F * C' * C').trace.re)
        + Real.sqrt (((Mfr F)ᴴ * Mfr F * ((Mfr F)ᴴ * Mfr F)).trace.re) * |((Mfr F)ᴴ * Mfr F * C').trace.re|
        + |((Mfr F)ᴴ * Mfr F * C').trace.re| * Real.sqrt ((Y0 F * Y0 F).trace.re))) ^ 2 := by
  rw [Nw_eq_frobSq_Dinc, ← Rqc.hs_sq]
  exact pow_le_pow_left₀ (Rqc.hs_nonneg _) (hs_Dinc_le hd hF hC hε0 hε1 hlo hhi) 2

end ThetaFree
