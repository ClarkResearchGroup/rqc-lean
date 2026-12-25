import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite sums: geometric exponential sums, double counting, summation by parts

* `Rqc.one_sub_exp_mul_sum_exp_neg`: `(1 − e^{−a}) Σ_{j=1}^{N} e^{−a j} = e^{−a} − e^{−a (N+1)}`;
* `Rqc.sum_exp_neg_le`: `Σ_{j=1}^{N} e^{−a j} ≤ 1/a` for `a > 0`;
* `Rqc.sum_sum_le_mul_sum_of_card_le` (double counting): if each `j < M` lies in at most `g` of the sets
  `S_i ⊆ [0, M)`, then `Σ_{i<M} Σ_{j∈S_i} a_j ≤ g Σ_{j<M} a_j` for `a ≥ 0`;
* `StrongKDesign.sum_by_parts`: summation by parts with the weights `ω^t`;
* `StrongKDesign.sum_comp_le_of_injective`: a sum of nonnegative terms over an injective reindexing is
  at most the full sum;
* `StrongKDesign.smul_sum_sum_add`: a multiple of a double sum of `a X_{ij} + b Y_{ij}` is split into the two parts.
-/

open Real Finset BigOperators

namespace Rqc

/-- Closed form of the finite geometric sum with ratio `e^{−a}`:
`(1 − e^{−a}) Σ_{j=1}^{N} e^{−a j} = e^{−a} − e^{−a (N+1)}`. -/
theorem one_sub_exp_mul_sum_exp_neg (a : ℝ) (N : ℕ) :
    (1 - exp (-a)) * ∑ j ∈ Finset.Icc 1 N, exp (-(a * j)) = exp (-a) - exp (-(a * (N + 1))) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    have h : exp (-(a * ((n + 1 : ℕ) : ℝ))) = exp (-(a * (n + 1))) := by push_cast; ring_nf
    have h' : exp (-(a * (((n + 1 : ℕ) : ℝ) + 1))) = exp (-(a * (n + 1))) * exp (-a) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [h, h']
    ring

/-- `Σ_{j=1}^{N} e^{−a j} ≤ 1/a` for `a > 0` (geometric series, `e^a − 1 ≥ a`) -/
theorem sum_exp_neg_le (a : ℝ) (ha : 0 < a) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, exp (-(a * j)) ≤ 1 / a := by
  have hr0 : 0 < exp (-a) := Real.exp_pos _
  have hr1 : exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1r : 0 < 1 - exp (-a) := sub_pos.2 hr1
  have hsum : (1 - exp (-a)) * ∑ j ∈ Finset.Icc 1 N, exp (-(a * j)) ≤ exp (-a) := by
    rw [one_sub_exp_mul_sum_exp_neg]
    linarith [Real.exp_pos (-(a * (N + 1)))]
  have hS : ∑ j ∈ Finset.Icc 1 N, exp (-(a * j)) ≤ exp (-a) / (1 - exp (-a)) := by
    rw [le_div_iff₀ h1r, mul_comm]; exact hsum
  -- `e^{−a}/(1 − e^{−a}) ≤ 1/a ⟺ a e^{−a} ≤ 1 − e^{−a} ⟺ (a + 1) e^{−a} ≤ e^{a} e^{−a} = 1`
  have hprod : exp a * exp (-a) = 1 := by rw [← Real.exp_add]; simp
  have hae : (a + 1) * exp (-a) ≤ exp a * exp (-a) :=
    mul_le_mul_of_nonneg_right (Real.add_one_le_exp a) hr0.le
  have hfrac : exp (-a) / (1 - exp (-a)) ≤ 1 / a := by
    rw [div_le_div_iff₀ h1r ha]
    nlinarith
  exact hS.trans hfrac

/-- **Double counting.** If `S_i ⊆ [0, M)` and each `j < M` lies in at most `g` of the sets `S_i`, `i < M`, then
`Σ_{i<M} Σ_{j∈S_i} a_j ≤ g Σ_{j<M} a_j` for `a ≥ 0`. -/
theorem sum_sum_le_mul_sum_of_card_le {M g : ℕ} (S : ℕ → Finset ℕ) (a : ℕ → ℝ)
    (hS : ∀ i < M, S i ⊆ Finset.range M) (ha : ∀ j < M, 0 ≤ a j)
    (hcnt : ∀ j < M, ((Finset.range M).filter (fun i => j ∈ S i)).card ≤ g) :
    ∑ i ∈ Finset.range M, ∑ j ∈ S i, a j ≤ g * ∑ j ∈ Finset.range M, a j := by
  have h1 : ∀ i ∈ Finset.range M, ∑ j ∈ S i, a j = ∑ j ∈ Finset.range M, if j ∈ S i then a j else 0 := by
    intro i hi
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hS i (Finset.mem_range.1 hi))]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt j (Finset.mem_range.1 hj))
    (ha j (Finset.mem_range.1 hj))

end Rqc

namespace StrongKDesign

/-- Summation by parts with geometric weights. -/
theorem sum_by_parts (x : ℕ → ℝ) (om : ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), om ^ t * (x t - x (t + 1)) + om ^ T * x (T + 1)
      = x 0 + ∑ t ∈ Finset.range T, (om ^ (t + 1) - om ^ t) * x (t + 1) := by
  induction T with
  | zero => simp
  | succ n ih =>
    have : ∑ t ∈ Finset.range (n + 1), om ^ t * (x t - x (t + 1)) =
        x 0 + ∑ t ∈ Finset.range n, (om ^ (t + 1) - om ^ t) * x (t + 1) - om ^ n * x (n + 1) := by
      linarith
    rw [Finset.sum_range_succ _ (n + 1), this, Finset.sum_range_succ _ n]
    ring

/-- A sum over an injective reindexing of nonnegative terms is at most the full sum. -/
theorem sum_comp_le_of_injective {κ ι : Type*} [Fintype κ] [Fintype ι] {φ : κ → ι}
    (hφ : Function.Injective φ) {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) : ∑ z, g (φ z) ≤ ∑ i, g i := by
  have h := Finset.sum_map Finset.univ ⟨φ, hφ⟩ g
  calc ∑ z, g (φ z) = ∑ x ∈ Finset.univ.map ⟨φ, hφ⟩, g x := h.symm
    _ ≤ ∑ i, g i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hg i

/-- A combination `P⁻¹ Σ_{ij} (a X_{ij} + b Y_{ij}) = a (P⁻¹ Σ X) + b (P⁻¹ Σ Y)`. -/
theorem smul_sum_sum_add {ι κ M : Type*} [Fintype ι] [Fintype κ] [AddCommGroup M] [Module ℂ M] (c a b : ℂ)
    (X Y : ι → κ → M) :
    c • ∑ i, ∑ j, (a • X i j + b • Y i j) = a • (c • ∑ i, ∑ j, X i j) + b • (c • ∑ i, ∑ j, Y i j) := by
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, smul_add]
  rw [smul_comm c a, smul_comm c b]

end StrongKDesign
