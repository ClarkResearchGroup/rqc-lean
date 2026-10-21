import RqcLean.Haar.Basic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Short Hermitian logarithms of unitary matrices

Every `W ∈ U(d)` is `exp(iH)` with `H` Hermitian (`Rqc.Poincare.exists_log_unitary`, via the continuous functional
calculus of the normal element `W` and `Complex.arg`).  Re-branching the eigenphases by multiples of `2π` to
`c + wrap(θᵢ − c)`, where `wrap x ∈ (−π, π]` (`Rqc.Poincare.wrap`), and choosing the centre `c` by an averaging argument
(`exists_good_shift`: `∫_{−π}^{π} Σ wrap(θᵢ−c)² dc = 2dπ³/3`) gives `Rqc.Poincare.exists_short_log`:
`tr H² − (tr H)²/d ≤ Bd d` with `Bd 2 = π²/2` and `Bd d = dπ²/3` otherwise; `Rqc.Poincare.Bd_le` says
`Bd d / (2(d²−1)) ≤ 2/d` for `2 ≤ d`.

Part 1 of the Poincaré inequality on `U(d)`; all declarations are in the namespace `Rqc.Poincare`.
-/

open Real MeasureTheory Matrix

namespace Rqc.Poincare

/-- the representative of `x` modulo `2π` in `(-π, π]` -/
noncomputable def wrap (x : ℝ) : ℝ := toIocMod two_pi_pos (-π) x

lemma wrap_mem (x : ℝ) : wrap x ∈ Set.Ioc (-π) π := by
  have := toIocMod_mem_Ioc two_pi_pos (-π) x
  rw [show -π + 2 * π = π by ring] at this
  exact this

lemma wrap_sq_le (x : ℝ) : wrap x ^ 2 ≤ π ^ 2 := by
  obtain ⟨h1, h2⟩ := wrap_mem x
  exact sq_le_sq' h1.le h2

lemma wrap_sq_periodic : Function.Periodic (fun x => wrap x ^ 2) (2 * π) := by
  intro x; simp [wrap, toIocMod_add_right]

lemma measurable_wrap : Measurable wrap := by
  have : wrap = fun x => x + (⌊(-π + 2 * π - x) / (2 * π)⌋ : ℝ) * (2 * π) := by
    funext x
    simp [wrap, toIocMod, toIocDiv_eq_neg_floor, sub_eq_add_neg]
  rw [this]
  exact measurable_id.add ((measurable_from_top.comp
    ((measurable_const.sub measurable_id).div_const _).floor).mul_const _)

lemma wrap_sq_eq {x : ℝ} (hx : x ∈ Set.Icc (-π) π) : wrap x ^ 2 = x ^ 2 := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · subst h
    simp only [wrap, toIocMod_apply_left]
    ring
  · rw [wrap, (toIocMod_eq_self two_pi_pos).2 ⟨h, by linarith [hx.2]⟩]

lemma integral_wrap_sq (θ : ℝ) : ∫ c in (-π)..π, wrap (θ - c) ^ 2 = 2 * π ^ 3 / 3 := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => wrap x ^ 2) θ]
  have h := wrap_sq_periodic.intervalIntegral_add_eq (θ - π) (-π)
  rw [show θ - π + 2 * π = θ - -π by ring, show -π + 2 * π = π by ring] at h
  rw [h, intervalIntegral.integral_congr (g := fun x => x ^ 2)]
  · rw [integral_pow]; ring
  · intro x hx
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hx
    exact wrap_sq_eq hx

lemma exists_good_shift {d : ℕ} (θ : Fin d → ℝ) :
    ∃ c : ℝ, ∑ i, wrap (θ i - c) ^ 2 ≤ d * π ^ 2 / 3 := by
  set F : ℝ → ℝ := fun c => ∑ i, wrap (θ i - c) ^ 2 with hF
  have hmeas : Measurable F := Finset.measurable_sum _ fun i _ =>
    (measurable_wrap.comp (measurable_const.sub measurable_id)).pow_const 2
  have hvol : volume (Set.Icc (-π) π) = ENNReal.ofReal (2 * π) := by
    rw [Real.volume_Icc]; ring_nf
  have hint : IntegrableOn F (Set.Icc (-π) π) volume := by
    refine Measure.integrableOn_of_bounded (M := d * π ^ 2) (by rw [hvol]; exact ENNReal.ofReal_ne_top)
      hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun c => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    calc F c ≤ ∑ _i : Fin d, π ^ 2 := Finset.sum_le_sum fun i _ => wrap_sq_le _
      _ = d * π ^ 2 := by simp
  obtain ⟨c, -, hc⟩ := exists_le_setAverage (by rw [hvol]; simp [pi_pos])
    (by rw [hvol]; exact ENNReal.ofReal_ne_top) hint
  refine ⟨c, hc.trans (le_of_eq ?_)⟩
  have hII : ∀ i, IntervalIntegrable (fun c => wrap (θ i - c) ^ 2) volume (-π) π := by
    intro i
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).2 ?_
    refine Measure.integrableOn_of_bounded (M := π ^ 2) (by rw [hvol]; exact ENNReal.ofReal_ne_top)
      ((measurable_wrap.comp (measurable_const.sub measurable_id)).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun c => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact wrap_sq_le _
  rw [setAverage_eq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by linarith [pi_pos]), hF, intervalIntegral.integral_finsetSum fun i _ => hII i]
  simp only [integral_wrap_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Measure.real, hvol, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by linarith [pi_pos])]
  field_simp

/-! ### Matrix part -/

variable {d : ℕ}

section L2
open scoped Matrix.Norms.L2Operator

/-- every unitary matrix has a Hermitian logarithm (CFC of the normal element `W`) -/
theorem exists_log_unitary (W : Matrix (Fin d) (Fin d) ℂ) (hW : W ∈ unitaryGroup (Fin d) ℂ) :
    ∃ H : Matrix (Fin d) (Fin d) ℂ, IsSelfAdjoint H ∧ NormedSpace.exp (Complex.I • H) = W := by
  have : IsStarNormal W := isStarNormal_of_mem_unitary hW
  have hfin := Matrix.finite_spectrum (R := ℂ) W
  set f : ℂ → ℂ := fun z => ((Complex.arg z : ℝ) : ℂ)
  refine ⟨cfc f W, ?_, ?_⟩
  · rw [IsSelfAdjoint, ← cfc_star]
    refine cfc_congr fun z _ => ?_
    simp [f, Complex.conj_ofReal]
  · have h1 : Complex.I • cfc f W = cfc (fun z => Complex.I * f z) W := by
      rw [cfc_const_mul _ _ _ (hfin.continuousOn _)]
    rw [h1, ← CFC.complex_exp_eq_normedSpace_exp, ← cfc_comp (hg := (hfin.image _).continuousOn _)
      (hf := hfin.continuousOn _)]
    conv_rhs => rw [← cfc_id' ℂ W]
    refine cfc_congr fun z hz => ?_
    have hz1 : ‖z‖ = 1 := by
      have := spectrum.subset_circle_of_unitary (𝕜 := ℂ) hW hz
      simpa using this
    simp only [Function.comp, f]
    calc Complex.exp (Complex.I * (z.arg : ℂ)) = ‖z‖ * Complex.exp (z.arg * Complex.I) := by
          rw [hz1, Complex.ofReal_one, one_mul, mul_comm]
      _ = z := Complex.norm_mul_exp_arg_mul_I z

end L2

lemma exp_conj_diag (U : Matrix (Fin d) (Fin d) ℂ) (hU2 : U * star U = 1) (μ : Fin d → ℝ) :
    NormedSpace.exp (Complex.I • (U * diagonal (fun i => (μ i : ℂ)) * star U)) =
      U * diagonal (fun i => Complex.exp (Complex.I * μ i)) * star U := by
  have hinv : U⁻¹ = star U := Matrix.inv_eq_right_inv hU2
  have hu : IsUnit U := IsUnit.of_mul_eq_one _ hU2
  have h : Complex.I • (U * diagonal (fun i => (μ i : ℂ)) * star U) =
      U * diagonal (fun i => Complex.I * μ i) * U⁻¹ := by
    rw [hinv, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    rfl
  rw [h, Matrix.exp_conj _ _ hu, Matrix.exp_diagonal, hinv]
  congr 3
  funext i
  simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

lemma herm_conj_diag (U : Matrix (Fin d) (Fin d) ℂ) (μ : Fin d → ℝ) :
    (U * diagonal (fun i => (μ i : ℂ)) * star U).IsHermitian := by
  rw [star_eq_conjTranspose]
  refine isHermitian_mul_mul_conjTranspose _ (isHermitian_diagonal_of_self_adjoint _ ?_)
  ext i; simp [Complex.conj_ofReal]

lemma trace_conj_diag (U : Matrix (Fin d) (Fin d) ℂ) (hU1 : star U * U = 1) (v : Fin d → ℂ) :
    (U * diagonal v * star U).trace = ∑ i, v i := by
  rw [trace_mul_cycle, hU1, Matrix.one_mul, trace_diagonal]

lemma sq_conj_diag (U : Matrix (Fin d) (Fin d) ℂ) (hU1 : star U * U = 1) (v : Fin d → ℂ) :
    (U * diagonal v * star U) * (U * diagonal v * star U) = U * diagonal (fun i => v i ^ 2) * star U := by
  calc (U * diagonal v * star U) * (U * diagonal v * star U)
        = U * (diagonal v * (star U * U) * diagonal v) * star U := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU1, Matrix.mul_one, diagonal_mul_diagonal]; simp [sq]

/-- the traceless part of a real vector is dominated by its spread about any centre `c` -/
lemma var_le_shift (hd : 0 < d) (μ : Fin d → ℝ) (c : ℝ) :
    ∑ i, μ i ^ 2 - (∑ i, μ i) ^ 2 / d ≤ ∑ i, (μ i - c) ^ 2 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h : ∑ i, (μ i - c) ^ 2 = ∑ i, μ i ^ 2 - 2 * c * ∑ i, μ i + d * c ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring_nf
    rw [show ∑ x, c * μ x * 2 = ∑ x, μ x * c * 2 from Finset.sum_congr rfl fun x _ => by ring]
  rw [h]
  have : 0 ≤ (∑ i, μ i - d * c) ^ 2 / d := div_nonneg (sq_nonneg _) hdR.le
  have e : (∑ i, μ i - d * c) ^ 2 / d = (∑ i, μ i) ^ 2 / d - 2 * c * ∑ i, μ i + d * c ^ 2 := by
    field_simp; ring
  linarith

/-- the bound on the traceless part of a short logarithm -/
noncomputable def Bd (d : ℕ) : ℝ := if d = 2 then π ^ 2 / 2 else d * π ^ 2 / 3

theorem Bd_le (hd : 2 ≤ d) : Bd d / (2 * ((d : ℝ) ^ 2 - 1)) ≤ 2 / d := by
  have hp := pi_lt_d2
  have hp0 := pi_pos
  rcases (show d = 2 ∨ 3 ≤ d by omega) with rfl | h3
  · simp only [Bd, ite_true]
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    push_cast; nlinarith
  · have h3R : (3 : ℝ) ≤ d := by exact_mod_cast h3
    simp only [Bd, show d ≠ 2 by omega, ite_false]
    rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
    have hq : π ^ 2 < 10 := by nlinarith
    have hdd : (9 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hq.le) (sub_nonneg.2 hdd)]

theorem exists_short_log (W : Rqc.UG d) (hd : 2 ≤ d) :
    ∃ H : Matrix (Fin d) (Fin d) ℂ, H.IsHermitian ∧
      NormedSpace.exp (Complex.I • H) = (W : Matrix (Fin d) (Fin d) ℂ) ∧
      ((H * H).trace.re - (H.trace.re) ^ 2 / d) ≤ Bd d := by
  obtain ⟨H₁, hsa, hexp⟩ := exists_log_unitary W.1 W.2
  have hH : H₁.IsHermitian := hsa.isHermitian
  set U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hUdef
  have hU1 : star U * U = 1 := hH.eigenvectorUnitary.2.1
  have hU2 : U * star U = 1 := hH.eigenvectorUnitary.2.2
  set θ := hH.eigenvalues
  have hW : (W : Matrix (Fin d) (Fin d) ℂ) =
      U * diagonal (fun i => Complex.exp (Complex.I * θ i)) * star U := by
    rw [← hexp, ← exp_conj_diag U hU2 θ]
    congr 2
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  -- every re-branching of the eigenphases gives a logarithm
  have key : ∀ μ : Fin d → ℝ, (∀ i, ∃ k : ℤ, μ i = θ i + k * (2 * π)) →
      ∃ H : Matrix (Fin d) (Fin d) ℂ, H.IsHermitian ∧
        NormedSpace.exp (Complex.I • H) = (W : Matrix (Fin d) (Fin d) ℂ) ∧
        (H * H).trace.re - (H.trace.re) ^ 2 / d = ∑ i, μ i ^ 2 - (∑ i, μ i) ^ 2 / d := by
    intro μ hμ
    refine ⟨U * diagonal (fun i => (μ i : ℂ)) * star U, herm_conj_diag U μ, ?_, ?_⟩
    · rw [exp_conj_diag U hU2 μ, hW]
      congr 3
      funext i
      obtain ⟨k, hk⟩ := hμ i
      rw [hk]
      push_cast
      rw [show Complex.I * (θ i + k * (2 * π)) = Complex.I * θ i + k * (2 * π * Complex.I) by ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · rw [sq_conj_diag U hU1, trace_conj_diag U hU1, trace_conj_diag U hU1]
      simp [← Complex.ofReal_pow]
  -- the re-branching centred at `c`
  have branch : ∀ c : ℝ, ∀ i, ∃ k : ℤ, c + wrap (θ i - c) = θ i + k * (2 * π) := by
    intro c i
    refine ⟨-toIocDiv two_pi_pos (-π) (θ i - c), ?_⟩
    simp only [wrap, toIocMod, zsmul_eq_mul, Int.cast_neg]
    ring
  rcases (show d = 2 ∨ 3 ≤ d by omega) with rfl | h3
  · obtain ⟨H, h1, h2, h3⟩ := key _ (branch (θ 0))
    refine ⟨H, h1, h2, ?_⟩
    rw [h3, Fin.sum_univ_two, Fin.sum_univ_two, sub_self]
    have h0 : wrap 0 = 0 := by
      rw [wrap, (toIocMod_eq_self two_pi_pos).2 ⟨by linarith [pi_pos], by linarith [pi_pos]⟩]
    have := wrap_sq_le (θ 1 - θ 0)
    simp only [Bd, ite_true, h0]
    push_cast
    nlinarith
  · obtain ⟨c, hc⟩ := exists_good_shift θ
    obtain ⟨H, h1, h2, h3⟩ := key _ (branch c)
    refine ⟨H, h1, h2, ?_⟩
    rw [h3]
    refine (var_le_shift (by omega) _ c).trans ?_
    simp only [add_sub_cancel_left, Bd, show d ≠ 2 by omega, ite_false]
    exact hc

end Rqc.Poincare
