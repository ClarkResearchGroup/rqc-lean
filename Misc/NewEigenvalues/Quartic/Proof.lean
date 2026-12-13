import Mathlib
import Misc.NewEigenvalues.Quartic.Statement

/-!
# The image quartic: proofs of K1, K2, K4 (note Lemma 5.4)

Proves the statements of `Quartic/Statement.lean`:
`fThetaEval`, `k1Invariants`, `k2Formula`, `vvNull`, `qOfEval`, `k4IJ`, `k4Product`, `k4Diag`.
All are polynomial identities, closed by `ring` / `linear_combination` modulo
`cos² + sin² = 1` or `I² = -1`.
-/

open Matrix Complex

noncomputable section

namespace NewEigenvalues

theorem fThetaEval : FThetaEval := by
  intro θ ξ₀ ξ₁
  simp [qEval, fTheta, Fin.sum_univ_five]
  ring

private lemma k1_aux (c s : ℝ) (h0 : c ^ 2 + s ^ 2 = 1) :
    qI ![0, -(c * s : ℝ), (c ^ 2 - s ^ 2 : ℝ), (c * s : ℝ), 0] = ((3 + (c ^ 2 - s ^ 2) ^ 2) / 48 : ℝ) ∧
    qJ ![0, -(c * s : ℝ), (c ^ 2 - s ^ 2 : ℝ), (c * s : ℝ), 0] =
      (-((c ^ 2 - s ^ 2) * (9 - (c ^ 2 - s ^ 2) ^ 2)) / 1728 : ℝ) := by
  have h : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast h0
  constructor
  · simp [qI, qa]
    linear_combination ((c : ℂ) ^ 2 / 16 + (s : ℂ) ^ 2 / 16 + 1 / 16) * h
  · simp [qJ, qa]
    linear_combination (-(c : ℂ) ^ 4 / 192 - (c : ℂ) ^ 2 / 192 + (s : ℂ) ^ 4 / 192 + (s : ℂ) ^ 2 / 192) * h

theorem k1Invariants : K1Invariants := by
  intro θ
  have hC : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
  obtain ⟨hI, hJ⟩ := k1_aux _ _ (Real.cos_sq_add_sin_sq θ)
  have hne : (3 + Real.cos (2 * θ) ^ 2 : ℝ) ≠ 0 := by positivity
  have hI' : qI (fTheta θ) = ((3 + Real.cos (2 * θ) ^ 2) / 48 : ℝ) := by
    rw [hC]; exact hI
  have hJ' : qJ (fTheta θ) = (-(Real.cos (2 * θ) * (9 - Real.cos (2 * θ) ^ 2)) / 1728 : ℝ) := by
    rw [hC]; exact hJ
  refine ⟨hI', hJ', ?_⟩
  rw [hI', hJ']
  generalize Real.cos (2 * θ) = C at *
  have hne' : (3 + (C : ℂ) ^ 2 : ℂ) ≠ 0 := by exact_mod_cast hne
  unfold tauC
  push_cast
  field_simp
  ring

theorem vvNull : VvNull := by
  intro ξ₀ ξ₁
  simp only [dotProduct, Fin.sum_univ_three, vv]
  simp
  linear_combination ((ξ₀ ^ 2 - ξ₁ ^ 2) ^ 2 + 4 * ξ₀ ^ 2 * ξ₁ ^ 2) * Complex.I_sq

private lemma symm_entries (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : Mᵀ = M) :
    M 1 0 = M 0 1 ∧ M 2 0 = M 0 2 ∧ M 2 1 = M 1 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> [have h := congrFun (congrFun hM 0) 1; have h := congrFun (congrFun hM 0) 2;
    have h := congrFun (congrFun hM 1) 2] <;> simpa using h

theorem qOfEval : QOfEval := by
  intro M hM ξ₀ ξ₁
  obtain ⟨h10, h20, h21⟩ := symm_entries M hM
  simp only [qEval, qOf, vv, dotProduct, mulVec, Fin.sum_univ_three, Fin.sum_univ_five, h10, h20, h21]
  simp
  linear_combination (-((M 1 1) * (ξ₀ ^ 2 - ξ₁ ^ 2) ^ 2 + 4 * (M 2 2) * ξ₀ ^ 2 * ξ₁ ^ 2 + 4 * (M 1 2) * ξ₀ * ξ₁ * (ξ₀ ^ 2 - ξ₁ ^ 2))) * Complex.I_sq

theorem k4IJ : K4IJ := by
  intro M hM
  obtain ⟨h10, h20, h21⟩ := symm_entries M hM
  constructor
  · simp [qI, qa, qOf, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, h10, h20, h21]
    linear_combination (-4*(M 0 1)^2 - 4*(M 0 2)^2) * Complex.I_sq
  · simp [qJ, qa, qOf, Matrix.trace, Matrix.det_fin_three, Fin.sum_univ_three, h10, h20, h21]
    linear_combination (-4*(M 0 0)*(M 0 1)^2/3 - 4*(M 0 0)*(M 0 2)^2/3 - 4*(M 0 1)^2*(M 1 1)/3 + 8*(M 0 1)^2*(M 2 2)/3 - 8*(M 0 1)*(M 0 2)*(M 1 2) + 8*(M 0 2)^2*(M 1 1)/3 - 4*(M 0 2)^2*(M 2 2)/3) * Complex.I_sq

theorem k4Diag : K4Diag := by
  intro ν
  constructor
  · simp [qI, qa, qOf,]
    ring
  · simp [qJ, qI, qa, qOf,]
    ring

theorem k4Product : K4Product := by
  intro α ξ₀ ξ₁
  refine ⟨?_, ?_⟩
  · have : ∃ x y : Fin 3 → ℝ, α = fun a => (x a : ℂ) + y a * Complex.I :=
      ⟨fun a => (α a).re, fun a => (α a).im, funext fun a => (Complex.re_add_im _).symm⟩
    obtain ⟨x, y, rfl⟩ := this
    simp only [dotProduct, mulVec, Fin.sum_univ_three, vv, Pi.star_apply]
    simp
    linear_combination (-ξ₀^4*Complex.I^2*(y 1 : ℂ)^2 - 2*ξ₀^4*Complex.I*(y 0 : ℂ)*(y 1 : ℂ) - ξ₀^4*(y 0 : ℂ)^2 - 4*ξ₀^3*ξ₁*Complex.I^2*(y 1 : ℂ)*(y 2 : ℂ) - 4*ξ₀^3*ξ₁*Complex.I*(y 0 : ℂ)*(y 2 : ℂ) + 2*ξ₀^2*ξ₁^2*Complex.I^2*(y 1 : ℂ)^2 - 4*ξ₀^2*ξ₁^2*Complex.I^2*(y 2 : ℂ)^2 - 2*ξ₀^2*ξ₁^2*(y 0 : ℂ)^2 + 4*ξ₀*ξ₁^3*Complex.I^2*(y 1 : ℂ)*(y 2 : ℂ) - 4*ξ₀*ξ₁^3*Complex.I*(y 0 : ℂ)*(y 2 : ℂ) - ξ₁^4*Complex.I^2*(y 1 : ℂ)^2 + 2*ξ₁^4*Complex.I*(y 0 : ℂ)*(y 1 : ℂ) - ξ₁^4*(y 0 : ℂ)^2) * Complex.I_sq
  · intro ξ₀ ξ₁
    simp only [dotProduct, Fin.sum_univ_three, vv, Pi.star_apply]
    simp
    ring

private lemma pencil_matrix (U : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ) (θ : ℝ) (ξ : Fin 2 → ℂ) :
    (Matrix.of fun (r j : Fin 4) =>
    mcol U j ξ (finProdFinEquiv.symm (Fin.cast (by norm_num) r : Fin (2 * 2))).1 *
      bvec θ j (finProdFinEquiv.symm (Fin.cast (by norm_num) r : Fin (2 * 2))).2) =
    !![mcol U 0 ξ 0 * 1, mcol U 1 ξ 0 * 0, mcol U 2 ξ 0 * (Real.cos θ : ℂ), mcol U 3 ξ 0 * (-(Real.sin θ : ℂ));
       mcol U 0 ξ 0 * 0, mcol U 1 ξ 0 * 1, mcol U 2 ξ 0 * (Real.sin θ : ℂ), mcol U 3 ξ 0 * (Real.cos θ : ℂ);
       mcol U 0 ξ 1 * 1, mcol U 1 ξ 1 * 0, mcol U 2 ξ 1 * (Real.cos θ : ℂ), mcol U 3 ξ 1 * (-(Real.sin θ : ℂ));
       mcol U 0 ξ 1 * 0, mcol U 1 ξ 1 * 1, mcol U 2 ξ 1 * (Real.sin θ : ℂ), mcol U 3 ξ 1 * (Real.cos θ : ℂ)] := by
  have f0 : (finProdFinEquiv.symm (0 : Fin (2 * 2))) = (0, 0) := by decide
  have f1 : (finProdFinEquiv.symm (1 : Fin (2 * 2))) = (0, 1) := by decide
  have f2 : (finProdFinEquiv.symm (2 : Fin (2 * 2))) = (1, 0) := by decide
  have f3 : (finProdFinEquiv.symm (3 : Fin (2 * 2))) = (1, 1) := by decide
  ext r j
  fin_cases r <;> fin_cases j <;> simp [bvec, f0, f1, f2, f3]

theorem k2Formula : K2Formula := by
  intro U θ ξ
  have h : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hC : (Real.cos (2 * θ) : ℂ) = (Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 := by
    rw [Real.cos_two_mul']; push_cast; ring
  unfold pencilDet
  rw [pencil_matrix, Matrix.det_succ_row_zero, hC]
  clear hC
  generalize ((Real.cos θ : ℝ) : ℂ) = c at h ⊢
  generalize ((Real.sin θ : ℝ) : ℂ) = s at h ⊢
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Fin.succAbove, Pij]
  linear_combination ((mcol U 0 ξ 0)*(mcol U 1 ξ 0)*(mcol U 2 ξ 1)*(mcol U 3 ξ 1) - (mcol U 0 ξ 0)*(mcol U 2 ξ 0)*(mcol U 1 ξ 1)*(mcol U 3 ξ 1)/2 - (mcol U 0 ξ 0)*(mcol U 3 ξ 0)*(mcol U 1 ξ 1)*(mcol U 2 ξ 1)/2 - (mcol U 1 ξ 0)*(mcol U 2 ξ 0)*(mcol U 0 ξ 1)*(mcol U 3 ξ 1)/2 - (mcol U 1 ξ 0)*(mcol U 3 ξ 0)*(mcol U 0 ξ 1)*(mcol U 2 ξ 1)/2 + (mcol U 2 ξ 0)*(mcol U 3 ξ 0)*(mcol U 0 ξ 1)*(mcol U 1 ξ 1)) * h

end NewEigenvalues
