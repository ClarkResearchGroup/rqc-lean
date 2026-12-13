import Mathlib
import Misc.NewEigenvalues.Symbols.Statement

/-!
# Proofs for the B and B' cusp symbols (note §6.1, Props. 6.4, 6.5)

Proves `SymbolBExpect`, `SymbolBCharpoly`, `SymbolBSpectrum`, `SymbolBValue`, `SymbolB'Expect`,
`SymbolB'Charpoly`, `SymbolB'Top`, `SymbolB'Spectrum` (statements in `Symbols/Statement.lean`).
-/

open MeasureTheory Matrix Polynomial Real

noncomputable section

namespace NewEigenvalues

private lemma int_lin (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : Integrable id ν)
    (h : ∫ x, x ∂ν = 1 / 2) (p q : ℝ) : ∫ x, (p + q * x) ∂ν = p + q * (1 / 2) := by
  have hν' : Integrable (fun x : ℝ => x) ν := hν
  rw [integral_add (integrable_const _) (hν'.const_mul q), integral_const_mul, h]
  simp

private lemma int_affine (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (h1 : ∫ g, g ∂μ = 1 / 2)
    (h2 : ∫ x, x ∂ν = 1 / 2) (a b c d : ℝ) :
    ∫ g, ∫ x, (a + b * g + c * x + d * (g * x)) ∂ν ∂μ = a + b / 2 + c / 2 + d / 4 := by
  have hin : ∀ g : ℝ, ∫ x, (a + b * g + c * x + d * (g * x)) ∂ν
      = (a + c * (1 / 2)) + (b + d * (1 / 2)) * g := by
    intro g
    have := int_lin ν hν h2 (a + b * g) (c + d * g)
    calc ∫ x, (a + b * g + c * x + d * (g * x)) ∂ν
        = ∫ x, ((a + b * g) + (c + d * g) * x) ∂ν := by congr 1; funext x; ring
      _ = _ := by rw [this]; ring
  simp_rw [hin]
  rw [int_lin μ hμ h1]
  ring

private lemma entry_expect {n : ℕ} (F : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (a b c d : Fin n → Fin n → ℝ)
    (hF : ∀ g x i j, F g x i j = a i j + b i j * g + c i j * x + d i j * (g * x))
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (h1 : ∫ g, g ∂μ = 1 / 2)
    (h2 : ∫ x, x ∂ν = 1 / 2) :
    (fun i j => ∫ g, ∫ x, F g x i j ∂ν ∂μ) = fun i j => a i j + b i j / 2 + c i j / 2 + d i j / 4 := by
  funext i j
  simp_rw [hF]
  exact int_affine μ ν hμ hν h1 h2 _ _ _ _

theorem symbolBExpect : SymbolBExpect := by
  intro μ ν _ _ hμ hν h1 h2
  rw [entry_expect TB (fun i j => -vecMulVec ![0, 1, 0] ![0, 1, 0] i j)
    (fun i j => (1 / 2) * vecMulVec ![1, 1, 0] ![0, 1, 1] i j)
    (fun i j => (1 / 2) * vecMulVec ![0, 1, 1] ![1, 1, 0] i j) (fun _ _ => 0)
    (by
      intro g x i j
      fin_cases i <;> fin_cases j <;> (simp [TB, vecMulVec_apply]; try ring)) μ ν hμ hν h1 h2]
  funext i j
  fin_cases i <;> fin_cases j <;> simp [MB, vecMulVec_apply] <;> norm_num

private lemma eval_MB_charpoly (r : ℝ) :
    MB.charpoly.eval r = (r + 1 / 4) * (r ^ 2 + r / 4 - 1 / 4) := by
  rw [Matrix.eval_charpoly, Matrix.det_fin_three]
  simp [MB, Matrix.scalar_apply]
  ring

theorem symbolBCharpoly : SymbolBCharpoly := by
  unfold SymbolBCharpoly
  apply Polynomial.funext
  intro r
  rw [eval_MB_charpoly]
  simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C, eval_pow]
  ring

private lemma quad_iff (r : ℝ) :
    r ^ 2 + r / 4 - 1 / 4 = 0 ↔ r = (-1 + √17) / 8 ∨ r = (-1 - √17) / 8 := by
  have hs : √17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    have : (r - (-1 + √17) / 8) * (r - (-1 - √17) / 8) = 0 := by linear_combination h - hs / 64
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> subst h <;> linear_combination hs / 64

theorem symbolBSpectrum : SymbolBSpectrum := by
  unfold SymbolBSpectrum
  ext r
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, IsRoot, eval_MB_charpoly, mul_eq_zero,
    quad_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h | h)
    · right; right; linarith
    · left; exact h
    · right; left; exact h
  · rintro (h | h | h)
    · right; left; exact h
    · right; right; exact h
    · left; linarith

private lemma sqrt17_bounds : 4.123105 < √17 ∧ √17 < 4.123106 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma pi_sq_bounds : 9.8696 < π ^ 2 ∧ π ^ 2 < 9.869607 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  constructor <;> nlinarith

theorem symbolBValue : SymbolBValue := by
  obtain ⟨hs1, hs2⟩ := sqrt17_bounds
  obtain ⟨hp1, hp2⟩ := pi_sq_bounds
  refine ⟨by ring, ?_, ?_⟩
  · nlinarith [mul_pos (sub_pos.2 hp1) (sub_pos.2 hs1)]
  · nlinarith [mul_pos (sub_pos.2 hp2) (sub_pos.2 hs2)]

private lemma TB'_apply (g x : ℝ) (i j : Fin 4) :
    TB' g x i j = vecMulVec ![1, 0, 0, 0] ![1, 0, 0, 0] i j
      + (1 / 2) * vecMulVec ![-1, 0, 1, 0] ![1, 1, 0, 0] i j * g
      + (1 / 2) * vecMulVec ![1, 1, 0, 0] ![-1, 0, 1, 0] i j * x
      + (1 / 2) * vecMulVec wB' wB' i j * (g * x) := by
  simp only [TB', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem symbolB'Expect : SymbolB'Expect := by
  intro μ ν _ _ hμ hν h1 h2
  rw [entry_expect TB' (fun i j => vecMulVec ![1, 0, 0, 0] ![1, 0, 0, 0] i j)
    (fun i j => (1 / 2) * vecMulVec ![-1, 0, 1, 0] ![1, 1, 0, 0] i j)
    (fun i j => (1 / 2) * vecMulVec ![1, 1, 0, 0] ![-1, 0, 1, 0] i j)
    (fun i j => (1 / 2) * vecMulVec wB' wB' i j)
    (fun g x i j => TB'_apply g x i j) μ ν hμ hν h1 h2]
  funext i j
  rw [MB', TB'_apply]
  ring

private lemma eval_MB'_charpoly (r : ℝ) :
    MB'.charpoly.eval r = (r - 1 / 4) * (r ^ 3 - 11 / 16 * r ^ 2 - r / 64 + 1 / 64) := by
  have ht : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [Matrix.eval_charpoly, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, MB', TB', wB', Fin.succAbove,
    Matrix.scalar_apply, Matrix.diagonal_apply]
  linear_combination (-r ^ 3 / 8 + r ^ 2 / 16 + 3 * r / 128 - 1 / 128) * ht

theorem symbolB'Charpoly : SymbolB'Charpoly := by
  unfold SymbolB'Charpoly
  apply Polynomial.funext
  intro r
  rw [eval_MB'_charpoly]
  simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C, eval_pow]
  ring

private lemma cubic_roots : ∃ r₁ r₂ r₃ : ℝ,
    64 * r₁ ^ 3 - 44 * r₁ ^ 2 - r₁ + 1 = 0 ∧ 64 * r₂ ^ 3 - 44 * r₂ ^ 2 - r₂ + 1 = 0 ∧
    64 * r₃ ^ 3 - 44 * r₃ ^ 2 - r₃ + 1 = 0 ∧
    0.676451 < r₁ ∧ r₁ < 0.676453 ∧ 0.157606 < r₂ ∧ r₂ < 0.157607 ∧
    -0.146559 < r₃ ∧ r₃ < -0.146558 ∧
    ∀ m : ℝ, 64 * m ^ 3 - 44 * m ^ 2 - m + 1 = 0 → m = r₁ ∨ m = r₂ ∨ m = r₃ := by
  have hc : Continuous (fun x : ℝ => 64 * x ^ 3 - 44 * x ^ 2 - x + 1) := by fun_prop
  obtain ⟨r₁, ⟨a1, b1⟩, e1⟩ := (intermediate_value_Ioo (a := (0.676451 : ℝ))
    (b := (0.676453 : ℝ)) (by norm_num) hc.continuousOn)
    (show (0 : ℝ) ∈ Set.Ioo _ _ by simp only [Set.mem_Ioo]; norm_num)
  obtain ⟨r₂, ⟨a2, b2⟩, e2⟩ := (intermediate_value_Ioo' (a := (0.157606 : ℝ))
    (b := (0.157607 : ℝ)) (by norm_num) hc.continuousOn)
    (show (0 : ℝ) ∈ Set.Ioo _ _ by simp only [Set.mem_Ioo]; norm_num)
  obtain ⟨r₃, ⟨a3, b3⟩, e3⟩ := (intermediate_value_Ioo (a := (-0.146559 : ℝ))
    (b := (-0.146558 : ℝ)) (by norm_num) hc.continuousOn)
    (show (0 : ℝ) ∈ Set.Ioo _ _ by simp only [Set.mem_Ioo]; norm_num)
  simp only at e1 e2 e3
  refine ⟨r₁, r₂, r₃, e1, e2, e3, a1, b1, a2, b2, a3, b3, ?_⟩
  intro m hm
  have n12 : r₂ - r₁ ≠ 0 := by intro h; linarith
  have n13 : r₃ - r₁ ≠ 0 := by intro h; linarith
  have n23 : r₂ - r₃ ≠ 0 := by intro h; linarith
  have g2 : 64 * r₂ ^ 2 + (64 * r₁ - 44) * r₂ + (64 * r₁ ^ 2 - 44 * r₁ - 1) = 0 := by
    refine (mul_left_cancel₀ n12 ?_)
    linear_combination e2 - e1
  have g3 : 64 * r₃ ^ 2 + (64 * r₁ - 44) * r₃ + (64 * r₁ ^ 2 - 44 * r₁ - 1) = 0 := by
    refine (mul_left_cancel₀ n13 ?_)
    linear_combination e3 - e1
  have s : 64 * r₂ + 64 * r₃ + 64 * r₁ - 44 = 0 := by
    refine (mul_left_cancel₀ n23 ?_)
    linear_combination g2 - g3
  have hg : 64 * m ^ 2 + (64 * r₁ - 44) * m + (64 * r₁ ^ 2 - 44 * r₁ - 1)
      = 64 * (m - r₂) * (m - r₃) := by
    linear_combination (m - r₂) * s + g2
  have hf : (m - r₁) * (64 * (m - r₂) * (m - r₃)) = 0 := by
    rw [← hg]; linear_combination hm - e1
  rcases mul_eq_zero.1 hf with h | h
  · left; linarith
  · rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · norm_num at h
      · right; left; linarith
    · right; right; linarith

theorem symbolB'Top : SymbolB'Top := by
  obtain ⟨r₁, r₂, r₃, e1, -, -, a1, b1, a2, b2, a3, b3, hall⟩ := cubic_roots
  obtain ⟨hp1, hp2⟩ := pi_sq_bounds
  refine ⟨r₁, e1, a1, b1, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    rcases hall m hm with h | h | h <;> linarith
  · nlinarith [mul_pos (sub_pos.2 hp1) (sub_pos.2 a1)]
  · nlinarith [mul_pos (sub_pos.2 hp2) (show (0:ℝ) < r₁ by linarith)]
  · nlinarith [mul_pos (sub_pos.2 hp1) (sub_pos.2 a1)]
  · nlinarith [mul_pos (sub_pos.2 hp2) (show (0:ℝ) < r₁ by linarith)]

theorem symbolB'Spectrum : SymbolB'Spectrum := by
  obtain ⟨r₁, r₂, r₃, e1, e2, e3, a1, b1, a2, b2, a3, b3, hall⟩ := cubic_roots
  refine ⟨r₁, r₂, r₃, ?_, a1, b1, a2, b2, a3, b3, ?_⟩
  · ext m
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, IsRoot, eval_MB'_charpoly, mul_eq_zero]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · left; linarith
      · have := hall m (by linarith)
        tauto
    · rintro (h | h | h | h)
      · left; linarith
      · right; subst h; linarith
      · right; subst h; linarith
      · right; subst h; linarith
  · intro m hm
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, IsRoot, eval_MB'_charpoly, mul_eq_zero] at hm
    rcases hm with h | h
    · linarith
    · rcases hall m (by linarith) with h | h | h <;> linarith

end NewEigenvalues
