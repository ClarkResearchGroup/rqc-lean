import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Continuity of spectral sums

For `f : ℝ → ℝ` and a Hermitian `X : Matrix (Fin d) (Fin d) ℂ` we set
`specSum f X = Σᵢ f (λᵢ(X))` (and `0` if `X` is not Hermitian).

Main results:
* `Rqc.specSum_pow`, `Rqc.specSum_polynomial`: for polynomial `f` the spectral sum is
  the real part of a trace of a polynomial in `X` (hence continuous in the entries of `X`);
* `Rqc.eigenvalues_mem`: matrices in `specIn a b` (Rayleigh-quotient bounds) have their
  eigenvalues in `[a, b]`;
* `Rqc.isClosed_specIn`: `specIn a b` is a closed set;
* `Rqc.continuousOn_specSum`: if `f` is continuous on `[a, b]`, `specSum f` is continuous
  on `specIn a b` (Weierstrass approximation + uniform limits);
* `Rqc.continuous_specSum_comp`, `Rqc.measurable_specSum_comp`: composition with a
  continuous matrix-valued map landing in `specIn a b`;
* `Rqc.specSum_id`, `Rqc.specSum_log`: `Σ λᵢ = Re tr X`, `Σ log λᵢ = log Re det X`
  for `X ≻ 0`.
-/

open Matrix Polynomial
open scoped ComplexOrder

namespace Rqc

variable {d : ℕ}

/-- `Σ f(λᵢ)` over the eigenvalues of a Hermitian matrix (`0` if not Hermitian). -/
noncomputable def specSum (f : ℝ → ℝ) (X : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  if h : X.IsHermitian then ∑ i, f (h.eigenvalues i) else 0

/-- Matrices with spectrum in `[a, b]`, described without eigenvalues (Rayleigh bounds). -/
def specIn (a b : ℝ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {X | X.IsHermitian ∧ ∀ x : Fin d → ℂ,
    a * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ X *ᵥ x).re ∧ (star x ⬝ᵥ X *ᵥ x).re ≤ b * (star x ⬝ᵥ x).re}

theorem specSum_of_isHermitian {f : ℝ → ℝ} {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.IsHermitian) : specSum f X = ∑ i, f (hX.eigenvalues i) := by
  simp [specSum, hX]

/-- Eigenvalues of a matrix in `specIn a b` lie in `[a, b]`. -/
theorem eigenvalues_mem {a b : ℝ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ specIn a b)
    (i : Fin d) : a ≤ hX.1.eigenvalues i ∧ hX.1.eigenvalues i ≤ b := by
  set v : Fin d → ℂ := ⇑(hX.1.eigenvectorBasis i) with hv
  have hnorm : (star v ⬝ᵥ v).re = 1 := by
    have h1 : ‖hX.1.eigenvectorBasis i‖ = 1 := hX.1.eigenvectorBasis.orthonormal.1 i
    have h2 : star v ⬝ᵥ v = ((‖hX.1.eigenvectorBasis i‖ : ℝ) : ℂ) ^ 2 := by
      rw [hv, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K]
      rfl
    rw [h2, h1]; simp
  have hlam : hX.1.eigenvalues i = (star v ⬝ᵥ X *ᵥ v).re := hX.1.eigenvalues_eq i
  obtain ⟨h₁, h₂⟩ := hX.2 v
  rw [hnorm, mul_one] at h₁ h₂
  exact ⟨hlam ▸ h₁, hlam ▸ h₂⟩

theorem mem_Icc_eigenvalues {a b : ℝ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ specIn a b)
    (i : Fin d) : hX.1.eigenvalues i ∈ Set.Icc a b :=
  eigenvalues_mem hX i

/-- `Σ λᵢ^k = Re tr (X^k)`. -/
theorem specSum_pow {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) (k : ℕ) :
    specSum (fun x => x ^ k) X = (X ^ k).trace.re := by
  rw [specSum_of_isHermitian hX]
  have hXk : X ^ k = (hX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      diagonal (fun i => ((hX.eigenvalues i : ℂ)) ^ k) *
      star (hX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
    conv_lhs => rw [hX.spectral_theorem]
    rw [← map_pow, diagonal_pow, Unitary.conjStarAlgAut_apply]
    rfl
  rw [hXk, trace_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul, trace_diagonal,
    Complex.re_sum]
  simp [← Complex.ofReal_pow]

/-- For a polynomial `p`, `Σ p(λᵢ) = Re tr p(X)`. -/
theorem specSum_polynomial {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) (p : ℝ[X]) :
    specSum (fun x => p.eval x) X = (aeval X p).trace.re := by
  rw [aeval_eq_sum_range, trace_sum, Complex.re_sum, specSum_of_isHermitian hX]
  simp_rw [eval_eq_sum_range]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [trace_smul, ← Finset.mul_sum]
  have := specSum_pow hX k
  rw [specSum_of_isHermitian hX] at this
  rw [this]
  simp [Complex.real_smul]

/-- `Σ λᵢ = Re tr X`. -/
theorem specSum_id {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) :
    specSum id X = X.trace.re := by
  have h := specSum_pow hX 1
  simp only [pow_one] at h
  exact h

/-- `Σ log λᵢ = log Re det X` for `X ≻ 0`. -/
theorem specSum_log {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) :
    specSum Real.log X = Real.log X.det.re := by
  have h : (X.det).re = ∏ i, hX.1.eigenvalues i := by
    rw [hX.1.det_eq_prod_eigenvalues, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_prod,
      Complex.ofReal_re]
  rw [specSum_of_isHermitian hX.1, h, Real.log_prod]
  intro i _
  exact (hX.eigenvalues_pos i).ne'

/-- Polynomial spectral sums are continuous in the matrix. -/
theorem continuous_trace_aeval (p : ℝ[X]) :
    Continuous fun X : Matrix (Fin d) (Fin d) ℂ => (aeval X p).trace.re :=
  Complex.continuous_re.comp (p.continuous_aeval.matrix_trace)

/-- **Continuity of spectral sums.** -/
theorem continuousOn_specSum {a b : ℝ} (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc a b)) :
    ContinuousOn (specSum f) (specIn a b : Set (Matrix (Fin d) (Fin d) ℂ)) := by
  -- polynomial approximants with error `1/(n+1)`
  have hP : ∀ n : ℕ, ∃ p : ℝ[X], ∀ x ∈ Set.Icc a b, |p.eval x - f x| < 1 / ((n : ℝ) + 1) :=
    fun n => exists_polynomial_near_of_continuousOn a b f hf _ (by positivity)
  choose P hP using hP
  let F : ℕ → Matrix (Fin d) (Fin d) ℂ → ℝ := fun n X => (aeval X (P n)).trace.re
  have hunif : TendstoUniformlyOn F (specSum f) Filter.atTop (specIn a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((d + 1) / ε)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn X hX
    rw [Real.dist_eq]
    show |specSum f X - (aeval X (P n)).trace.re| < ε
    rw [← specSum_polynomial hX.1, specSum_of_isHermitian hX.1,
      specSum_of_isHermitian hX.1, ← Finset.sum_sub_distrib]
    have hn' : ((d : ℝ) + 1) / ε < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hη : (d : ℝ) * (1 / ((n : ℝ) + 1)) < ε := by
      rw [div_lt_iff₀ hε] at hn'
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      nlinarith
    calc |∑ i, (f (hX.1.eigenvalues i) - (P n).eval (hX.1.eigenvalues i))|
        ≤ ∑ i, |f (hX.1.eigenvalues i) - (P n).eval (hX.1.eigenvalues i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, 1 / ((n : ℝ) + 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_sub_comm]
          exact (hP n _ (mem_Icc_eigenvalues hX i)).le
      _ = d * (1 / ((n : ℝ) + 1)) := by simp
      _ < ε := hη
  exact hunif.continuousOn
    (Filter.Frequently.of_forall fun n => (continuous_trace_aeval (P n)).continuousOn)

/-- Corollary: a continuous matrix-valued map with spectrum in `[a, b]` gives a continuous
spectral sum. -/
theorem continuous_specSum_comp {Ω : Type*} [TopologicalSpace Ω] {a b : ℝ} (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc a b)) {F : Ω → Matrix (Fin d) (Fin d) ℂ}
    (hF : Continuous F) (hFs : ∀ ω, F ω ∈ specIn a b) :
    Continuous fun ω => specSum f (F ω) :=
  (continuousOn_specSum f hf).comp_continuous hF hFs

theorem measurable_specSum_comp {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {a b : ℝ} (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc a b)) {F : Ω → Matrix (Fin d) (Fin d) ℂ}
    (hF : Continuous F) (hFs : ∀ ω, F ω ∈ specIn a b) :
    Measurable fun ω => specSum f (F ω) :=
  (continuous_specSum_comp f hf hF hFs).measurable

/-- the spectral window `specIn a b` is closed -/
theorem isClosed_specIn (a b : ℝ) : IsClosed (Rqc.specIn (d := d) a b) := by
  have e : Rqc.specIn (d := d) a b = {X : Matrix (Fin d) (Fin d) ℂ | Xᴴ = X} ∩ ⋂ x : Fin d → ℂ,
      ({X : Matrix (Fin d) (Fin d) ℂ | a * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ X *ᵥ x).re} ∩
        {X : Matrix (Fin d) (Fin d) ℂ | (star x ⬝ᵥ X *ᵥ x).re ≤ b * (star x ⬝ᵥ x).re}) := by
    ext X; simp [Rqc.specIn, Matrix.IsHermitian, forall_and]
  rw [e]
  have hq : ∀ x : Fin d → ℂ, Continuous fun X : Matrix (Fin d) (Fin d) ℂ => (star x ⬝ᵥ X *ᵥ x).re := fun x =>
    Complex.continuous_re.comp
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
  refine IsClosed.inter (isClosed_eq continuous_id.matrix_conjTranspose continuous_id) ?_
  exact isClosed_iInter fun x =>
    (isClosed_le continuous_const (hq x)).inter (isClosed_le (hq x) continuous_const)

end Rqc
