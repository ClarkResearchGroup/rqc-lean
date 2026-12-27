import RqcLean.Matrix.Projections.Chain

/-!
# Eigenvectors of symmetric operators

Consequences of the diagonalisation of a symmetric operator on a finite-dimensional complex inner product space.

## Main results

* **`exists_joint_eigenvector_of_isSymmetric`**: let `A` and `B` commute, let `B` be symmetric, and let `W` be a
  subspace stable under `B`. If `W` contains an eigenvector of `A` with eigenvalue `x`, then it contains a joint
  eigenvector of `A` and `B` whose `A`-eigenvalue is `x`;
* **`exists_joint_eigenvector`**: the same for linear maps on matrices and the pairing `tr (Xᴴ Y)`;
* `re_inner_le_of_eigenvalue_le`: the quadratic form of a symmetric operator is at most any upper bound of its
  eigenvalues; `le_re_inner_of_le_eigenvalue`: the lower bound, on an invariant subspace;
* **`hsRe_le_of_eigenvalue_le`**: if a linear map `T` on matrices is self-adjoint for the pairing `tr (Xᴴ Y)` and every
  eigenvalue of `T` is at most `c`, then `re tr (Xᴴ T X) ≤ c re tr (Xᴴ X)`; `hsRe_le_of_eigenvalue_le_on` is the
  same on an invariant subspace.
-/

open Matrix
open scoped InnerProductSpace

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

/-- The quadratic form of a symmetric operator is bounded by any upper bound of its eigenvalues. -/
theorem re_inner_le_of_eigenvalue_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) {C : ℝ}
    (h : ∀ (lam : ℝ) (u : E), u ≠ 0 → T u = (lam : ℂ) • u → lam ≤ C) (u : E) :
    (⟪u, T u⟫_ℂ).re ≤ C * ‖u‖ ^ 2 := by
  let b := hT.eigenvectorBasis rfl
  have hb : ∀ i, T (b i) = (hT.eigenvalues rfl i : ℂ) • b i := fun i => hT.apply_eigenvectorBasis rfl i
  have h1 : ⟪u, T u⟫_ℂ = ((∑ i, hT.eigenvalues rfl i * ‖⟪b i, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← b.sum_inner_mul_inner u (T u), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hT (b i) u, hb, inner_smul_left, Complex.conj_ofReal, ← inner_conj_symm u (b i), Complex.ofReal_mul,
      Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  rw [h1, Complex.ofReal_re, ← b.sum_sq_norm_inner_right u, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact h _ (b i) (b.orthonormal.ne_zero i) (hb i)

/-- On an invariant subspace, the quadratic form of a symmetric operator is bounded below by any lower bound of the
eigenvalues that have an eigenvector in the subspace. -/
theorem le_re_inner_of_le_eigenvalue {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) {S : Submodule ℂ E} (hS : ∀ x ∈ S, T x ∈ S) {b : ℝ}
    (h : ∀ (L : ℝ) (x : E), x ∈ S → x ≠ 0 → T x = (L : ℂ) • x → b ≤ L) {x : E} (hx : x ∈ S) :
    b * ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re := by
  have h0 : (-(T.restrict hS)).IsSymmetric := fun y z => by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right, hT.restrict_invariant hS y z]
  have h1 := re_inner_le_of_eigenvalue_le h0 (C := -b) (fun lam u hu hlam => by
    have h2 : -(T u) = (lam : ℂ) • (u : E) := congrArg Subtype.val hlam
    have h3 : T u = ((-lam : ℝ) : ℂ) • (u : E) := by rw [Complex.ofReal_neg, neg_smul, ← h2, neg_neg]
    linarith only [h _ _ u.2 (fun h4 => hu (Subtype.ext h4)) h3]) ⟨x, hx⟩
  have h2 : (⟪x, -(T x)⟫_ℂ).re ≤ -b * ‖x‖ ^ 2 := h1
  rw [inner_neg_right, Complex.neg_re] at h2
  linarith only [h2]

/-- **A symmetric map on an invariant subspace is bounded by its eigenvalues.** Let `T` be symmetric for `tr (Xᴴ Y)` and
preserve the subspace `S`. If the eigenvalue of every eigenvector of `T` in `S` is at most `C`, then
`⟨X, T X⟩ ≤ C ⟨X, X⟩` for all `X ∈ S`. -/
theorem hsRe_le_of_eigenvalue_le_on {ι : Type*} [Fintype ι] {T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hT : ∀ X Y, ((T X)ᴴ * Y).trace = (Xᴴ * T Y).trace) {S : Submodule ℂ (Matrix ι ι ℂ)} (hS : ∀ X ∈ S, T X ∈ S)
    {C : ℝ} (h : ∀ (lam : ℝ), ∀ X ∈ S, X ≠ 0 → T X = (lam : ℂ) • X → lam ≤ C) {X : Matrix ι ι ℂ} (hX : X ∈ S) :
    hsRe X (T X) ≤ C * hsRe X X := by
  have hsym : (hsOp T).IsSymmetric := fun v w => by
    obtain ⟨Y, rfl⟩ := vecE.surjective v
    obtain ⟨Z, rfl⟩ := vecE.surjective w
    rw [hsOp_vecE, hsOp_vecE, inner_vecE, inner_vecE, hT]
  have hV : ∀ v ∈ S.map vecE.toLinearMap, hsOp T v ∈ S.map vecE.toLinearMap := by
    rintro _ ⟨Y, hY, rfl⟩
    exact ⟨T Y, hS Y hY, (hsOp_vecE T Y).symm⟩
  have h1 := re_inner_le_of_eigenvalue_le (hsym.restrict_invariant hV) (C := C) ?_ ⟨vecE X, X, hX, rfl⟩
  · change (inner ℂ (vecE X) (hsOp T (vecE X))).re ≤ C * ‖vecE X‖ ^ 2 at h1
    rwa [hsOp_vecE, re_inner_vecE, norm_sq_vecE] at h1
  · rintro lam ⟨_, Y, hY, rfl⟩ hne he
    refine h lam Y hY (fun h0 => hne (Subtype.ext ?_)) (vecE.injective ?_)
    · change vecE Y = 0
      rw [h0, map_zero]
    · have he' : hsOp T (vecE Y) = (lam : ℂ) • vecE Y := congrArg Subtype.val he
      rw [← hsOp_vecE, he', map_smul]

/-- If every eigenvalue of a linear map `T` on matrices, self-adjoint for `tr (Xᴴ Y)`, is at most `c`, then
`re tr (Xᴴ T X) ≤ c re tr (Xᴴ X)`. -/
theorem hsRe_le_of_eigenvalue_le {ι : Type*} [Fintype ι] {T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hT : ∀ X Y, ((T X)ᴴ * Y).trace = (Xᴴ * T Y).trace) {c : ℝ}
    (hev : ∀ (x : ℝ) (X : Matrix ι ι ℂ), X ≠ 0 → T X = (x : ℂ) • X → x ≤ c) (X : Matrix ι ι ℂ) :
    hsRe X (T X) ≤ c * hsRe X X :=
  hsRe_le_of_eigenvalue_le_on hT (S := ⊤) (fun _ _ => Submodule.mem_top) (fun x Y _ => hev x Y) Submodule.mem_top

end Rqc

end
