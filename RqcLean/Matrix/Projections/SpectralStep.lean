import RqcLean.Matrix.InvariantSubspace
import RqcLean.Matrix.NearJointEigenvector

/-!
# The spectral projection to small eigenvalues

For a self-adjoint operator `A` on a finite-dimensional Hilbert space, `specLow A τ` is the orthogonal projection to the
eigenvectors with eigenvalue at most `τ`. Two operators are equal if they agree on all eigenvectors of `A`
(`clm_ext_of_eigenvectors`), and identities between such projections are checked in this way.

## Main results

* `clm_ext_of_eigenvectors`, `specLow_apply_of_le`, `specLow_apply_of_lt`;
* `isStarProjection_specLow`, `specLow_mul_specLow`, `commute_specLow`;
* `mul_specLow_eq_self`, `specLow_mul_eq_self`: how an operator that commutes with `A` is compared with `specLow A τ`.
-/

noncomputable section

namespace Rqc

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The spectral projection of a self-adjoint operator to the eigenvalues at most `τ`. -/
def specLow (A : H →L[ℂ] H) (τ : ℝ) : H →L[ℂ] H := cfc (fun x : ℝ => if x ≤ τ then (1 : ℝ) else 0) A

/-- An operator that commutes with `A` commutes with the spectral projections of `A`. -/
theorem commute_specLow {T A : H →L[ℂ] H} (h : Commute T A) (τ : ℝ) : Commute T (specLow A τ) :=
  (h.symm.cfc_real _).symm

theorem isSelfAdjoint_specLow (A : H →L[ℂ] H) (τ : ℝ) : IsSelfAdjoint (specLow A τ) := cfc_predicate _ _

variable [FiniteDimensional ℂ H] {A : H →L[ℂ] H}

/-- **Two operators that agree on the eigenvectors of a self-adjoint operator are equal.** -/
theorem clm_ext_of_eigenvectors (hA : IsSelfAdjoint A) {S T : H →L[ℂ] H}
    (h : ∀ (c : ℝ) (v : H), A v = (c : ℂ) • v → S v = T v) : S = T := by
  have hs : (A : H →ₗ[ℂ] H).IsSymmetric := fun x y => hA.isSymmetric x y
  let b := hs.eigenvectorBasis rfl
  have key : (S : H →ₗ[ℂ] H) = (T : H →ₗ[ℂ] H) := by
    refine b.toBasis.ext fun i => ?_
    have hi : A (b i) = ((hs.eigenvalues rfl i : ℝ) : ℂ) • b i := hs.apply_eigenvectorBasis rfl i
    simp only [ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis]
    exact h _ _ hi
  exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun key x

theorem specLow_apply_of_le (hA : IsSelfAdjoint A) {c τ : ℝ} {v : H} (hv : A v = (c : ℂ) • v) (h : c ≤ τ) :
    specLow A τ v = v := by
  rw [specLow, cfc_apply_of_eigenvector hA hv, ite_eq_left h, Complex.ofReal_one, one_smul]

theorem specLow_apply_of_lt (hA : IsSelfAdjoint A) {c τ : ℝ} {v : H} (hv : A v = (c : ℂ) • v) (h : τ < c) :
    specLow A τ v = 0 := by
  rw [specLow, cfc_apply_of_eigenvector hA hv, ite_eq_right (not_le.2 h), Complex.ofReal_zero, zero_smul]

/-- Larger thresholds give larger projections. -/
theorem specLow_mul_specLow (hA : IsSelfAdjoint A) {τ τ' : ℝ} (h : τ ≤ τ') :
    specLow A τ * specLow A τ' = specLow A τ :=
  clm_ext_of_eigenvectors hA fun c v hv => by
    rw [mul_apply_eq_comp]
    rcases le_or_gt c τ' with hc | hc
    · rw [specLow_apply_of_le hA hv hc]
    · rw [specLow_apply_of_lt hA hv hc, map_zero, specLow_apply_of_lt hA hv (h.trans_lt hc)]

/-- Larger thresholds give larger projections, in the other order. -/
theorem specLow_mul_specLow_of_ge (hA : IsSelfAdjoint A) {τ τ' : ℝ} (h : τ ≤ τ') :
    specLow A τ' * specLow A τ = specLow A τ :=
  clm_ext_of_eigenvectors hA fun c v hv => by
    rw [mul_apply_eq_comp]
    rcases le_or_gt c τ with hc | hc
    · rw [specLow_apply_of_le hA hv hc, specLow_apply_of_le hA hv (hc.trans h)]
    · rw [specLow_apply_of_lt hA hv hc, map_zero]

theorem isStarProjection_specLow (hA : IsSelfAdjoint A) (τ : ℝ) : IsStarProjection (specLow A τ) where
  isIdempotentElem := specLow_mul_specLow hA le_rfl
  isSelfAdjoint := isSelfAdjoint_specLow A τ

/-- If `P` fixes all eigenvectors of `A` with eigenvalue at most `τ`, then it fixes the range of `specLow A τ`. -/
theorem mul_specLow_eq_self (hA : IsSelfAdjoint A) {P : H →L[ℂ] H} {τ : ℝ}
    (h : ∀ (c : ℝ) (v : H), A v = (c : ℂ) • v → c ≤ τ → P v = v) : P * specLow A τ = specLow A τ :=
  clm_ext_of_eigenvectors hA fun c v hv => by
    rw [mul_apply_eq_comp]
    rcases le_or_gt c τ with hc | hc
    · rw [specLow_apply_of_le hA hv hc, h c v hv hc]
    · rw [specLow_apply_of_lt hA hv hc, map_zero]

/-- Let `P` be idempotent and commute with `A`. If all eigenvectors of `A` in the range of `P` have an eigenvalue at
most `τ`, then `specLow A τ` fixes the range of `P`. -/
theorem specLow_mul_eq_self (hA : IsSelfAdjoint A) {P : H →L[ℂ] H} (hP : IsIdempotentElem P) (hPA : Commute P A) {τ : ℝ}
    (h : ∀ (c : ℝ) (v : H), A v = (c : ℂ) • v → P v = v → v ≠ 0 → c ≤ τ) : specLow A τ * P = P :=
  clm_ext_of_eigenvectors hA fun c v hv => by
    rw [mul_apply_eq_comp]
    have h1 : A (P v) = (c : ℂ) • P v := apply_eigenvector_of_commute hPA hv
    have h2 : P (P v) = P v := by
      rw [← mul_apply_eq_comp, hP.eq]
    rcases eq_or_ne (P v) 0 with h0 | h0
    · rw [h0, map_zero]
    · exact specLow_apply_of_le hA h1 (h c _ h1 h2 h0)

end Rqc

end
