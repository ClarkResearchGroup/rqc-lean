import RqcLean.Haar.Weingarten.AllDegrees
import RqcLean.Haar.Index
import Designs.Model.TwoQueries.Statement

/-!
# The Haar moment `∫ |tr U|^{2k} ≤ k!`

`∫ (tr U)^k conj(tr U)^k` is the trace of the degree-`k` twirl, a projection onto the commutant of `U^{⊗k}`, which
is spanned by the `k!` permutation operators.

## Main results

* `integral_trace_pow_le`: on `Fin d`.
* `integral_norm_trace_pow_le`: `∫ ‖tr U‖^{2k} ≤ k!` on `U(ι)` for any finite index type.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign.OrderLower

open Rqc Rqc.Weingarten

variable {d k : ℕ}

theorem integrable_twirlK_integrand (X : Matrix (Idx d k) (Idx d k) ℂ) (i j : Idx d k) :
    Integrable (fun U : Rqc.UG d =>
      (tpow k (U : Matrix (Fin d) (Fin d) ℂ) * X * (tpow k (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) i j) haarU :=
  ((continuous_tpow_conj k X).matrix_elem i j).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The degree-`k` twirl as a linear map. -/
def twirlLin (d k : ℕ) : Matrix (Idx d k) (Idx d k) ℂ →ₗ[ℂ] Matrix (Idx d k) (Idx d k) ℂ where
  toFun := twirlK k
  map_add' X Y := by
    ext i j
    rw [Matrix.add_apply, twirlK_apply, twirlK_apply, twirlK_apply,
      ← integral_add (integrable_twirlK_integrand X i j) (integrable_twirlK_integrand Y i j)]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  map_smul' c X := by
    ext i j
    rw [RingHom.id_apply, Matrix.smul_apply, twirlK_apply, twirlK_apply, ← integral_smul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]

/-- The trace of a linear map on matrices, in the matrix units. -/
theorem trace_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    LinearMap.trace ℂ _ f = ∑ a, ∑ b, f (Matrix.single a b 1) a b := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ ι ι), Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single]
  simp [Matrix.stdBasis, Module.Basis.map_repr, Pi.basis_repr]

/-- `∫ (tr U)^k (conj tr U)^k` is the dimension of the commutant, at most `k!`. -/
theorem integral_trace_pow_le (d k : ℕ) :
    ∃ m : ℕ, m ≤ k.factorial ∧
      ∫ U : Rqc.UG d, (U : Matrix (Fin d) (Fin d) ℂ).trace ^ k
        * (star (U : Matrix (Fin d) (Fin d) ℂ).trace) ^ k ∂haarU = m := by
  set W := Submodule.span ℂ (Set.range (permOp d (k := k))) with hW
  have hproj : LinearMap.IsProj W (twirlLin d k) :=
    ⟨fun X => mem_span_permOp (twirlK_inCommutant k X),
      fun X hX => twirlK_eq_self (inCommutant_iff_mem_span.mpr hX)⟩
  refine ⟨Module.finrank ℂ W, ?_, ?_⟩
  · refine (finrank_range_le_card (R := ℂ) (permOp d (k := k))).trans ?_
    rw [Fintype.card_perm, Fintype.card_fin]
  · have h1 : ∀ U : Rqc.UG d, (U : Matrix (Fin d) (Fin d) ℂ).trace ^ k
        * (star (U : Matrix (Fin d) (Fin d) ℂ).trace) ^ k
        = ∑ a : Idx d k, ∑ b : Idx d k, (∏ m, (U : Matrix (Fin d) (Fin d) ℂ) (a m) (a m))
          * ∏ m, star ((U : Matrix (Fin d) (Fin d) ℂ) (b m) (b m)) := by
      intro U
      rw [Matrix.trace, star_sum, Fintype.sum_pow, Fintype.sum_pow, Finset.sum_mul_sum]
      rfl
    have hint : ∀ a b : Idx d k, Integrable (fun U : Rqc.UG d =>
        (∏ m, (U : Matrix (Fin d) (Fin d) ℂ) (a m) (a m))
          * ∏ m, star ((U : Matrix (Fin d) (Fin d) ℂ) (b m) (b m))) haarU := by
      intro a b
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      have hc : ∀ i : Fin d, Continuous fun U : Rqc.UG d => (U : Matrix (Fin d) (Fin d) ℂ) i i :=
        fun i => continuous_subtype_val.matrix_elem i i
      exact (continuous_finsetProd _ fun m _ => hc _).mul
        (continuous_finsetProd _ fun m _ => (hc _).star)
    simp only [h1]
    rw [← hproj.trace, trace_eq_sum_single,
      integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hint a b]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact (twirlK_single_apply a b a b).symm

/-- **`∫ |tr U|^{2k} ≤ k!`** on the unitary group of any finite index type. -/
theorem integral_norm_trace_pow_le (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    ∫ U, ‖(U : Matrix ι ι ℂ).trace‖ ^ (2 * k) ∂StrongDesign.haar ι ≤ (k.factorial : ℝ) := by
  have htr : ∀ U : StrongDesign.UG ι,
      ((reindexUG (Fintype.equivFin ι) U : Rqc.UG (Fintype.card ι)) :
        Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ).trace = (U : Matrix ι ι ℂ).trace := by
    intro U
    exact Equiv.sum_comp (Fintype.equivFin ι).symm (fun i => (U : Matrix ι ι ℂ) i i)
  obtain ⟨m, hm, hI⟩ := integral_trace_pow_le (Fintype.card ι) k
  have h2 : ∫ U, ‖(U : Matrix ι ι ℂ).trace‖ ^ (2 * k) ∂StrongDesign.haar ι
      = ∫ V : Rqc.UG (Fintype.card ι),
          ‖(V : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ).trace‖ ^ (2 * k) ∂haarU := by
    rw [haarU_eq_haarι, ← integral_reindexUG (Fintype.equivFin ι)]
    simp only [htr]
    rfl
  have h3 : ∀ z : ℂ, z ^ k * (star z) ^ k = ((‖z‖ ^ (2 * k) : ℝ) : ℂ) := by
    intro z
    rw [← mul_pow, pow_mul]
    push_cast
    rw [← Complex.mul_conj']
    rfl
  have h4 : ∫ V : Rqc.UG (Fintype.card ι),
      ‖(V : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ).trace‖ ^ (2 * k) ∂haarU = (m : ℝ) := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp only [← h3]
    rw [hI]
    norm_num
  rw [h2, h4]
  exact_mod_cast hm

end StrongKDesign.OrderLower
