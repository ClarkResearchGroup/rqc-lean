import RqcLean.Matrix.Projections.Chain

/-!
# Eigenvectors of symmetric operators

Consequences of the diagonalisation of a symmetric operator on a finite-dimensional complex inner product space.

## Main results

* **`exists_joint_eigenvector_of_isSymmetric`**: let `A` and `B` commute, let `B` be symmetric, and let `W` be a
  subspace stable under `B`. If `W` contains an eigenvector of `A` with eigenvalue `x`, then it contains a joint
  eigenvector of `A` and `B` whose `A`-eigenvalue is `x`;
* **`exists_joint_eigenvector`**: the same for linear maps on matrices and the pairing `tr (Xᴴ Y)`;
* **`hsRe_le_of_eigenvalue_le`**: if a linear map `T` on matrices is self-adjoint for the pairing `tr (Xᴴ Y)` and every
  eigenvalue of `T` is at most `c`, then `re tr (Xᴴ T X) ≤ c re tr (Xᴴ X)`.
-/

open Matrix

noncomputable section

namespace Rqc

/-- **Joint eigenvectors.** Let `A` and `B` commute, let `B` be symmetric, and let the subspace `W` be stable under `B`.
If `W` contains an eigenvector of `A` with eigenvalue `x`, then it contains one that is also an eigenvector of `B`. -/
theorem exists_joint_eigenvector_of_isSymmetric {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {A B : V →ₗ[ℂ] V} (hAB : ∀ v, A (B v) = B (A v)) (hB : B.IsSymmetric)
    {W : Submodule ℂ V} (hW : ∀ v ∈ W, B v ∈ W) {x : ℂ} {u : V} (hu : u ∈ W) (hu0 : u ≠ 0) (hx : A u = x • u) :
    ∃ (L : ℝ) (w : V), w ∈ W ∧ w ≠ 0 ∧ A w = x • w ∧ B w = (L : ℂ) • w := by
  -- `B` acts on the `x`-eigenspace of `A` in `W`
  let K : Submodule ℂ V := W ⊓ Module.End.eigenspace A x
  have hK : ∀ v ∈ K, B v ∈ K := fun v hv => by
    refine ⟨hW v hv.1, Module.End.mem_eigenspace_iff.2 ?_⟩
    rw [hAB, Module.End.mem_eigenspace_iff.1 hv.2, map_smul]
  have hS : (B.restrict hK).IsSymmetric := hB.restrict_invariant hK
  have huK : u ∈ K := ⟨hu, Module.End.mem_eigenspace_iff.2 hx⟩
  have : Nontrivial K := ⟨⟨u, huK⟩, 0, fun h => hu0 (congrArg Subtype.val h)⟩
  let i : Fin (Module.finrank ℂ K) := ⟨0, Module.finrank_pos⟩
  have hb := congrArg Subtype.val (hS.apply_eigenvectorBasis rfl i)
  refine ⟨hS.eigenvalues rfl i, hS.eigenvectorBasis rfl i, (hS.eigenvectorBasis rfl i).2.1, fun h => ?_,
    Module.End.mem_eigenspace_iff.1 (hS.eigenvectorBasis rfl i).2.2, hb⟩
  exact (hS.eigenvectorBasis rfl).orthonormal.ne_zero i (Subtype.ext h)

/-- **Joint eigenvectors on operators.** Let `A` and `B` be commuting linear maps on matrices, `B` self-adjoint for
`tr (Xᴴ Y)`, and let the subspace `W` be stable under `B`. If `W` contains an eigenvector of `A` with eigenvalue `x`,
then it contains one that is also an eigenvector of `B`, with a real `B`-eigenvalue. -/
theorem exists_joint_eigenvector {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hAB : ∀ X, A (B X) = B (A X)) (hB : ∀ X Y, ((B X)ᴴ * Y).trace = (Xᴴ * B Y).trace)
    {W : Submodule ℂ (Matrix ι ι ℂ)} (hW : ∀ X ∈ W, B X ∈ W) {x : ℂ} {X : Matrix ι ι ℂ}
    (hX : X ∈ W) (hX0 : X ≠ 0) (hx : A X = x • X) :
    ∃ (L : ℝ) (Y : Matrix ι ι ℂ), Y ∈ W ∧ Y ≠ 0 ∧ A Y = x • Y ∧ B Y = (L : ℂ) • Y := by
  have hsym : (hsOp B).IsSymmetric := fun v w => by
    obtain ⟨Y, rfl⟩ := vecE.surjective v
    obtain ⟨Z, rfl⟩ := vecE.surjective w
    rw [hsOp_vecE, hsOp_vecE, inner_vecE, inner_vecE, hB]
  obtain ⟨L, w, ⟨Y, hY, rfl⟩, hw0, hA, hBw⟩ := exists_joint_eigenvector_of_isSymmetric (A := hsOp A) (B := hsOp B)
    (W := W.map vecE.toLinearMap) (x := x) (u := vecE X)
    (fun v => by
      obtain ⟨Y, rfl⟩ := vecE.surjective v
      simp only [hsOp_vecE, hAB])
    hsym
    (by
      rintro _ ⟨Y, hY, rfl⟩
      exact ⟨B Y, hW Y hY, (hsOp_vecE B Y).symm⟩)
    ⟨X, hX, rfl⟩ (vecE.map_ne_zero_iff.2 hX0) (by rw [hsOp_vecE, hx, map_smul])
  refine ⟨L, Y, hY, fun h => hw0 (by rw [h, map_zero]), vecE.injective ?_, vecE.injective ?_⟩
  · rw [map_smul, ← hsOp_vecE]
    exact hA
  · rw [map_smul, ← hsOp_vecE]
    exact hBw

/-- If every eigenvalue of a linear map `T` on matrices, self-adjoint for `tr (Xᴴ Y)`, is at most `c`, then
`re tr (Xᴴ T X) ≤ c re tr (Xᴴ X)`. -/
theorem hsRe_le_of_eigenvalue_le {ι : Type*} [Fintype ι] {T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hT : ∀ X Y, ((T X)ᴴ * Y).trace = (Xᴴ * T Y).trace) {c : ℝ}
    (hev : ∀ (x : ℝ) (X : Matrix ι ι ℂ), X ≠ 0 → T X = (x : ℂ) • X → x ≤ c) (X : Matrix ι ι ℂ) :
    hsRe X (T X) ≤ c * hsRe X X := by
  -- `H = c − T` has nonnegative eigenvalues
  have hH : (hsOp ((c : ℂ) • LinearMap.id - T)).IsSymmetric := fun v w => by
    obtain ⟨Y, rfl⟩ := vecE.surjective v
    obtain ⟨Z, rfl⟩ := vecE.surjective w
    rw [hsOp_vecE, hsOp_vecE, inner_vecE, inner_vecE]
    simp [Matrix.sub_mul, Matrix.mul_sub, conjTranspose_sub, conjTranspose_smul, hT]
  have h := gap_of_eigenvalues_ge (F := LinearMap.id) hH ⟨rfl, LinearMap.IsSymmetric.id⟩ (fun _ _ => rfl) le_rfl
    (fun i => Or.inr ?_) (vecE X)
  · rw [zero_mul, hsOp_vecE, re_inner_vecE] at h
    simpa [hsRe, Matrix.mul_sub] using h
  · obtain ⟨Y, hY⟩ := vecE.surjective (hH.eigenvectorBasis rfl i)
    have h1 := hH.apply_eigenvectorBasis rfl i
    rw [← hY, hsOp_vecE] at h1
    have h2 : (c : ℂ) • Y - T Y = ((hH.eigenvalues rfl i : ℝ) : ℂ) • Y :=
      vecE.injective (h1.trans (map_smul _ _ _).symm)
    have h3 := hev (c - hH.eigenvalues rfl i) Y ?_ ?_
    · linarith only [h3]
    · rintro rfl
      exact (hH.eigenvectorBasis rfl).orthonormal.ne_zero i (by rw [← hY, map_zero])
    · rw [Complex.ofReal_sub, sub_smul, ← h2, sub_sub_cancel]

end Rqc

end
