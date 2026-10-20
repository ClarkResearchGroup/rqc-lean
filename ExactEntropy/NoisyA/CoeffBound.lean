import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic

/-!
# NoisyA/CoeffBound: coefficients of a polynomial bounded on an interval (probe, plan §3)

**`coeff_bound`**: for every `n` there is `K` such that, if `p(s) = ∑_{k ≤ n} c_k s^k` satisfies `|p(s)| ≤ M`
for `s ∈ [0, R]`, then `|c_k| R^k ≤ K M` for every `k ≤ n`.

Proof: `b_k = c_k R^k` solves the Vandermonde system at the nodes `x_j = j/(n+1)` with right-hand side
`p(R x_j)`, so `b = V⁻¹ p(R x)` and `K = ∑_{k,j} |(V⁻¹)_{kj}|`.

This is what replaces the word-by-word Schatten–Hölder bounds of Lemma 5, Step 1: the remainder of
`s ↦ tr(Γ + sM)ⁿ` (monitoring, frame form) or `s' ↦ tr(Z + s'𝒩(σ))ⁿ` (noise) beyond the computed orders is bounded
by `K M R^{-3}` (resp. `R'^{-2}`) once the function is bounded by `M = Cⁿ tr σⁿ` on `[0, R]`, `R ≍ 1/ε` (resp. `1/η`).
-/

open Finset Matrix

noncomputable section

namespace NoisyA

/-- **Coefficient bound for polynomials bounded on `[0, R]`.** -/
theorem coeff_bound (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : ℕ → ℂ) (R M : ℝ), 0 < R →
    (∀ s : ℝ, 0 ≤ s → s ≤ R → ‖∑ k ∈ range (n + 1), c k * (s : ℂ) ^ k‖ ≤ M) →
    ∀ k ≤ n, ‖c k‖ * R ^ k ≤ K * M := by
  set x : Fin (n + 1) → ℂ := fun j => ((j : ℝ) / (n + 1) : ℝ)
  set V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.vandermonde x
  have hx : Function.Injective x := by
    intro i j hij
    simp only [x, Complex.ofReal_inj] at hij
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [div_left_inj' this] at hij
    exact Fin.ext (by exact_mod_cast hij)
  have hdet : IsUnit V.det := by
    rw [isUnit_iff_ne_zero]; exact det_vandermonde_ne_zero_iff.mpr hx
  refine ⟨∑ k, ∑ j, ‖V⁻¹ k j‖, sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
  intro c R M hR hp k hk
  set b : Fin (n + 1) → ℂ := fun k => c k * (R : ℂ) ^ (k : ℕ)
  set h : Fin (n + 1) → ℂ := fun j => ∑ k ∈ range (n + 1), c k * ((R * ((j : ℝ) / (n + 1)) : ℝ) : ℂ) ^ k
  have hVb : V *ᵥ b = h := by
    ext j
    simp only [V, b, h, mulVec, dotProduct, vandermonde_apply, x]
    rw [← Fin.sum_univ_eq_sum_range (fun k => c k * ((R * ((j : ℝ) / (n + 1)) : ℝ) : ℂ) ^ k)]
    refine sum_congr rfl fun i _ => ?_
    push_cast; ring
  have hb : b = V⁻¹ *ᵥ h := by
    rw [← hVb, mulVec_mulVec, nonsing_inv_mul V hdet, one_mulVec]
  have hM : ∀ j, ‖h j‖ ≤ M := by
    intro j
    have hj : (j : ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.lt_succ_iff.mp j.2 |>.trans (Nat.le_succ n)
    exact hp _ (by positivity) (by nlinarith [show (0 : ℝ) ≤ (j : ℝ) / (n + 1) by positivity])
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set kk : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have hbk : ‖c k‖ * R ^ k = ‖b kk‖ := by
    simp only [b, kk, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  rw [hbk, hb]
  calc ‖(V⁻¹ *ᵥ h) kk‖ = ‖∑ j, V⁻¹ kk j * h j‖ := rfl
    _ ≤ ∑ j, ‖V⁻¹ kk j‖ * ‖h j‖ := (norm_sum_le _ _).trans (sum_le_sum fun j _ => (norm_mul _ _).le)
    _ ≤ ∑ j, ‖V⁻¹ kk j‖ * M := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM j) (norm_nonneg _)
    _ = (∑ j, ‖V⁻¹ kk j‖) * M := (sum_mul _ _ _).symm
    _ ≤ (∑ k, ∑ j, ‖V⁻¹ k j‖) * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM0
        exact single_le_sum (f := fun k => ∑ j, ‖V⁻¹ k j‖) (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
          (mem_univ kk)

end NoisyA

#print axioms NoisyA.coeff_bound
