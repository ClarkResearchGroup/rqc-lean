import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Instances.Matrix
import RqcLean.Matrix.Adjoint

/-!
# The Frobenius (Hilbert–Schmidt) norm of a square complex matrix

`frobSq M = Σᵢⱼ ‖Mᵢⱼ‖²` and `hs M = √(frobSq M)`, written out elementarily (no scoped norm instance), so
that every proof unfolds to the double sum.  The bodies of `frobSq` and `hs` must not change: downstream statement files
identify their own Frobenius norm with `Rqc.hs` by `rfl`.

* `frobSq_nonneg`, `normSq_mulVec_le`: `‖M x‖² ≤ frobSq M ‖x‖²`;
* `hs_sq`, `hs_nonneg`, `hs_neg`, `hs_sub_comm`, `hs_real_smul`, `continuous_hs`;
* `trace_conjTranspose_mul_self_eq`: `tr(Mᴴ M) = frobSq M`; `re_trace_mul_self_eq_frobSq`: `re tr(W W) = frobSq W` for Hermitian `W`;
* `abs_re_trace_mul_le`: Cauchy-Schwarz `|re tr(A M)| ≤ hs A hs M`;
* `frobSq_mul_left`, `frobSq_mul_right` (unitary invariance), `frobSq_neg`.
-/

open Matrix

noncomputable section

namespace Rqc

variable {d : ℕ}

local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- squared Frobenius norm `Σ_{ij} |M_ij|²` -/
def frobSq (M : Matrix (Fin d) (Fin d) ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2

theorem frobSq_nonneg (M : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ frobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `|M x|² ≤ ‖M‖_F² |x|²` -/
theorem normSq_mulVec_le (M : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) :
    ∑ i, ‖(M *ᵥ x) i‖ ^ 2 ≤ frobSq M * ∑ i, ‖x i‖ ^ 2 := by
  unfold frobSq
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(M *ᵥ x) i‖ ≤ ∑ j, ‖M i j‖ * ‖x j‖ := by
    simp only [mulVec, dotProduct]
    exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖M i j‖) (fun j => ‖x j‖)
  calc ‖(M *ᵥ x) i‖ ^ 2 ≤ (∑ j, ‖M i j‖ * ‖x j‖) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-- Hilbert–Schmidt norm -/
noncomputable def hs (E : 𝕄) : ℝ := Real.sqrt (frobSq E)

theorem hs_sq (E : 𝕄) : hs E ^ 2 = frobSq E :=
  Real.sq_sqrt (frobSq_nonneg E)

theorem hs_nonneg (E : 𝕄) : 0 ≤ hs E := Real.sqrt_nonneg _

theorem trace_conjTranspose_mul_self_eq (M : 𝕄) :
    trace (Mᴴ * M) = ((frobSq M : ℝ) : ℂ) := by
  unfold frobSq
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply, RCLike.star_def]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.conj_mul']

/-- `re tr(W W) = frobSq W` for Hermitian `W` -/
theorem re_trace_mul_self_eq_frobSq {W : 𝕄} (hW : Wᴴ = W) : (W * W).trace.re = frobSq W := by
  have h := trace_conjTranspose_mul_self_eq W
  rw [hW] at h
  rw [h, Complex.ofReal_re]

theorem frobSq_mul_left {U : 𝕄} (hU : U ∈ unitaryGroup (Fin d) ℂ) (M : 𝕄) :
    frobSq (U * M) = frobSq M := by
  have h1 : Uᴴ * U = 1 := conjTranspose_mul_self_of_mem_unitaryGroup hU
  have h := trace_conjTranspose_mul_self_eq (U * M)
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U M] at h
  rw [show Uᴴ * U = 1 from h1, Matrix.one_mul, trace_conjTranspose_mul_self_eq] at h
  exact_mod_cast h.symm

theorem frobSq_mul_right {U : 𝕄} (hU : U ∈ unitaryGroup (Fin d) ℂ) (M : 𝕄) :
    frobSq (M * U) = frobSq M := by
  have h1 : U * Uᴴ = 1 := mul_conjTranspose_self_of_mem_unitaryGroup hU
  have h := trace_conjTranspose_mul_self_eq (M * U)
  rw [conjTranspose_mul, trace_mul_comm, Matrix.mul_assoc M U (Uᴴ * Mᴴ),
    ← Matrix.mul_assoc U Uᴴ Mᴴ, show U * Uᴴ = 1 from h1, Matrix.one_mul,
    trace_mul_comm, trace_conjTranspose_mul_self_eq] at h
  exact_mod_cast h.symm

theorem frobSq_neg (M : 𝕄) : frobSq (-M) = frobSq M := by
  simp [frobSq]

theorem hs_neg (M : 𝕄) : hs (-M) = hs M := by simp [hs, frobSq_neg]

theorem hs_sub_comm (M N : 𝕄) : hs (M - N) = hs (N - M) := by
  rw [← neg_sub, hs_neg]

theorem hs_real_smul (c : ℝ) (M : 𝕄) : hs (c • M) = |c| * hs M := by
  unfold hs frobSq
  have : ∑ i, ∑ j, ‖(c • M) i j‖ ^ 2 = c ^ 2 * ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
    simp only [Matrix.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]
  rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem continuous_hs : Continuous (hs : 𝕄 → ℝ) := by
  unfold hs frobSq
  refine Real.continuous_sqrt.comp ?_
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (continuous_norm.comp ((continuous_apply j).comp (continuous_apply i))).pow 2

/-- Cauchy–Schwarz in HS: `|re tr(A M)| ≤ hs A · hs M` -/
theorem abs_re_trace_mul_le (A M : 𝕄) : |(A * M).trace.re| ≤ hs A * hs M := by
  have h1 : |(A * M).trace.re| ≤ ∑ i, ∑ j, ‖A i j‖ * ‖M j i‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    simp only [trace, diag, mul_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => (norm_mul _ _).le))
  have h2 : ∑ i, ∑ j, ‖A i j‖ * ‖M j i‖ ≤
      Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) * Real.sqrt (∑ i, ∑ j, ‖M j i‖ ^ 2) := by
    rw [← Fintype.sum_prod_type' (fun i j => ‖A i j‖ * ‖M j i‖),
      ← Fintype.sum_prod_type' (fun i j => ‖A i j‖ ^ 2),
      ← Fintype.sum_prod_type' (fun i j => ‖M j i‖ ^ 2)]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have h3 : ∑ i, ∑ j, ‖M j i‖ ^ 2 = Rqc.frobSq M := by
    unfold Rqc.frobSq; exact Finset.sum_comm
  rw [h3] at h2
  exact h1.trans h2

end Rqc

end
