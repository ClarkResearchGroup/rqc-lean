import RqcLean.Haar.DegreeFiltration
import RqcLean.Matrix.Projections.Eigenspaces

/-!
# Operators restricted to an invariant subspace, and joint eigenvectors

All operators act on a complex Hilbert space `H`.

* `compress S T`: the operator `x ↦ P_S (T x)` on a subspace `S`, where `P_S` is the orthogonal projection onto `S`.
  It is linear in `T`. If `T` maps `S` to `S`, it is the restriction of `T` (`coe_compress_apply`). It is nonnegative
  or self-adjoint if `T` is (`compress_nonneg`, `isSelfAdjoint_compress`), and `norm_compress_le`,
  `norm_compress_commutator_le` bound norms on `S` by estimates for the vectors of `S`.
* `jointEigenspace A B a b`: the subspace of the vectors `x` with `A x = a x` and `B x = b x`. An operator that commutes
  with `A` and `B` maps it to itself (`mem_jointEigenspace_of_commute`).
* **`le_of_joint_eigenvectors`**: let `A ≤ B` be the claim for two self-adjoint operators that commute with two
  commuting self-adjoint operators `V` and `W`. It is enough to compare the quadratic forms of `A` and `B` at the joint
  eigenvectors of `V` and `W`.
-/

open scoped InnerProductSpace

noncomputable section

namespace Rqc

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- a real multiple of an operator, written with a complex scalar -/
theorem real_smul_clm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (r : ℝ) (T : E →L[ℂ] E) :
    r • T = ((r : ℝ) : ℂ) • T := by
  ext x
  simp

section Compress

variable (S : Submodule ℂ H) [CompleteSpace S]

/-- The operator `x ↦ P_S (T x)` on the subspace `S`, as a function of `T`; `compress` is the same as a linear map. -/
def compressCLM (T : H →L[ℂ] H) : S →L[ℂ] S := (ContinuousLinearMap.adjoint S.subtypeL) ∘L T ∘L S.subtypeL

theorem compressCLM_add (A B : H →L[ℂ] H) : compressCLM S (A + B) = compressCLM S A + compressCLM S B := by
  unfold compressCLM
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

theorem compressCLM_smul (c : ℂ) (A : H →L[ℂ] H) : compressCLM S (c • A) = c • compressCLM S A := by
  unfold compressCLM
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]

/-- The operator `x ↦ P_S (T x)` on the subspace `S`, where `P_S` is the orthogonal projection onto `S`. If `T` maps `S`
to `S`, it is the restriction of `T` to `S`. -/
def compress : (H →L[ℂ] H) →ₗ[ℂ] (S →L[ℂ] S) where
  toFun := compressCLM S
  map_add' := compressCLM_add S
  map_smul' := compressCLM_smul S

theorem compress_eq (T : H →L[ℂ] H) :
    compress S T = (ContinuousLinearMap.adjoint S.subtypeL) ∘L T ∘L S.subtypeL := rfl

theorem inner_compress (T : H →L[ℂ] H) (x y : S) : ⟪x, compress S T y⟫_ℂ = ⟪(x : H), T y⟫_ℂ := by
  change ⟪x, ContinuousLinearMap.adjoint S.subtypeL (T y)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  rfl

variable {S}

/-- If `T` maps `S` to `S`, then `compress S T` is the restriction of `T`. -/
theorem coe_compress_apply {T : H →L[ℂ] H} (hT : ∀ x ∈ S, T x ∈ S) (x : S) : (compress S T x : H) = T x := by
  have h : compress S T x = ⟨T x, hT x x.2⟩ := ext_inner_left ℂ fun y => by
    rw [inner_compress]
    rfl
  rw [h]

variable (S)

theorem compress_nonneg {T : H →L[ℂ] H} (hT : 0 ≤ T) : 0 ≤ compress S T :=
  ContinuousLinearMap.nonneg_iff_isPositive.2
    ((ContinuousLinearMap.nonneg_iff_isPositive.1 hT).adjoint_conj S.subtypeL)

theorem compress_mono {A B : H →L[ℂ] H} (h : A ≤ B) : compress S A ≤ compress S B := by
  have h1 := compress_nonneg S (sub_nonneg.2 h)
  rw [map_sub] at h1
  exact sub_nonneg.1 h1

theorem isSelfAdjoint_compress {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) : IsSelfAdjoint (compress S T) :=
  hT.adjoint_conj S.subtypeL

theorem compress_real_smul (r : ℝ) (T : H →L[ℂ] H) : compress S (r • T) = r • compress S T := by
  rw [real_smul_clm_eq, real_smul_clm_eq, map_smul]

variable {S}

/-- If `T` maps `S` to `S` and `‖T x‖ ≤ C ‖x‖` on `S`, then the restriction has norm at most `C`. -/
theorem norm_compress_le {T : H →L[ℂ] H} (hT : ∀ x ∈ S, T x ∈ S) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ S, ‖T x‖ ≤ C * ‖x‖) : ‖compress S T‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun x => by
    rw [show ‖compress S T x‖ = ‖(compress S T x : H)‖ from rfl, coe_compress_apply hT]
    exact h x x.2

/-- If `A` and `B` map `S` to `S`, the commutator of the restrictions is bounded by the commutator on `S`. -/
theorem norm_compress_commutator_le {A B : H →L[ℂ] H} (hA : ∀ x ∈ S, A x ∈ S) (hB : ∀ x ∈ S, B x ∈ S) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x ∈ S, ‖(A * B - B * A) x‖ ≤ C * ‖x‖) :
    ‖compress S A * compress S B - compress S B * compress S A‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun x => by
    have h1 : (((compress S A * compress S B - compress S B * compress S A) x : S) : H) = (A * B - B * A) x := by
      rw [_root_.sub_apply, _root_.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
        mul_apply_eq_comp, Submodule.coe_sub, coe_compress_apply hA, coe_compress_apply hB, coe_compress_apply hB,
        coe_compress_apply hA]
    exact (congrArg norm h1).trans_le (h x x.2)

/-- If `T` is the number `r` on the subspace `S`, then the restriction is `r • 1`. -/
theorem compress_eq_smul_one {T : H →L[ℂ] H} {r : ℝ} (h : ∀ x ∈ S, T x = (r : ℂ) • x) :
    compress S T = r • (1 : S →L[ℂ] S) := by
  ext x
  rw [coe_compress_apply (fun y hy => by rw [h y hy]; exact S.smul_mem _ hy), h x x.2]
  simp

end Compress

section Joint

omit [CompleteSpace H] in
/-- The subspace of the vectors `x` with `A x = a x` and `B x = b x`. -/
def jointEigenspace (A B : H →L[ℂ] H) (a b : ℝ) : Submodule ℂ H where
  carrier := {x | A x = (a : ℂ) • x ∧ B x = (b : ℂ) • x}
  add_mem' := fun {x y} hx hy => ⟨by rw [map_add, hx.1, hy.1, smul_add], by rw [map_add, hx.2, hy.2, smul_add]⟩
  zero_mem' := ⟨by rw [map_zero, smul_zero], by rw [map_zero, smul_zero]⟩
  smul_mem' := fun c x hx => ⟨by rw [map_smul, hx.1, smul_comm], by rw [map_smul, hx.2, smul_comm]⟩

omit [CompleteSpace H] in
theorem mem_jointEigenspace {A B : H →L[ℂ] H} {a b : ℝ} {x : H} :
    x ∈ jointEigenspace A B a b ↔ A x = (a : ℂ) • x ∧ B x = (b : ℂ) • x := Iff.rfl

omit [CompleteSpace H] in
instance completeSpace_jointEigenspace [FiniteDimensional ℂ H] (A B : H →L[ℂ] H) (a b : ℝ) :
    CompleteSpace (jointEigenspace A B a b) := FiniteDimensional.complete ℂ _

omit [CompleteSpace H] in
/-- an operator that commutes with `A` maps an eigenvector of `A` to an eigenvector -/
theorem apply_eigenvector_of_commute {T A : H →L[ℂ] H} (h : Commute T A) {a : ℂ} {x : H} (hx : A x = a • x) :
    A (T x) = a • T x := by
  rw [← mul_apply_eq_comp, ← h.eq, mul_apply_eq_comp, hx, map_smul]

omit [CompleteSpace H] in
/-- An operator that commutes with `A` and `B` maps the joint eigenspaces of `A` and `B` to themselves. -/
theorem mem_jointEigenspace_of_commute {T A B : H →L[ℂ] H} (hA : Commute T A) (hB : Commute T B) {a b : ℝ} :
    ∀ x ∈ jointEigenspace A B a b, T x ∈ jointEigenspace A B a b := fun _ hx =>
  ⟨apply_eigenvector_of_commute hA hx.1, apply_eigenvector_of_commute hB hx.2⟩

/-- **Comparison at joint eigenvectors.** Let `A` and `B` be self-adjoint operators that commute with two commuting
self-adjoint operators `V` and `W`. If the quadratic form of `A` is at most that of `B` at every joint eigenvector of
`V` and `W`, then `A ≤ B`. -/
theorem le_of_joint_eigenvectors [FiniteDimensional ℂ H] {A B V W : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hV : IsSelfAdjoint V) (hW : IsSelfAdjoint W) (hVW : Commute V W) (hAV : Commute A V)
    (hAW : Commute A W) (hBV : Commute B V) (hBW : Commute B W)
    (h : ∀ (v w : ℝ) (ψ : H), ψ ≠ 0 → V ψ = (v : ℂ) • ψ → W ψ = (w : ℂ) • ψ →
      (⟪ψ, A ψ⟫_ℂ).re ≤ (⟪ψ, B ψ⟫_ℂ).re) : A ≤ B := by
  have hD : IsSelfAdjoint (A - B) := hA.sub hB
  have hDV : Commute (A - B) V := hAV.sub_left hBV
  have hDW : Commute (A - B) W := hAW.sub_left hBW
  have hap : ∀ {S T : H →L[ℂ] H}, Commute S T → ∀ x, S (T x) = T (S x) := fun {S T} hST x => by
    rw [← mul_apply_eq_comp, hST.eq, mul_apply_eq_comp]
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨hB.sub hA, fun x => ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_re_symm]
  have key := re_inner_le_of_eigenvalue_le (T := ((A - B : H →L[ℂ] H) : H →ₗ[ℂ] H)) hD.isSymmetric (C := 0)
    (fun L y hy0 hy => ?_) x
  · have h1 : (⟪x, A x - B x⟫_ℂ).re ≤ 0 * ‖x‖ ^ 2 := key
    rw [inner_sub_right, Complex.sub_re, zero_mul] at h1
    rw [_root_.sub_apply, inner_sub_right, RCLike.re_eq_complex_re, Complex.sub_re]
    linarith only [h1]
  · obtain ⟨v, y₁, -, hy₁0, hy₁, hy₁V⟩ := exists_joint_eigenvector_of_isSymmetric
      (A := ((A - B : H →L[ℂ] H) : H →ₗ[ℂ] H)) (B := (V : H →ₗ[ℂ] H)) (hap hDV) hV.isSymmetric (W := ⊤)
      (fun _ _ => Submodule.mem_top) Submodule.mem_top hy0 hy
    obtain ⟨w, ψ, hψV, hψ0, hψ, hψW⟩ := exists_joint_eigenvector_of_isSymmetric
      (A := ((A - B : H →L[ℂ] H) : H →ₗ[ℂ] H)) (B := (W : H →ₗ[ℂ] H)) (hap hDW) hW.isSymmetric
      (W := jointEigenspace V V v v) (mem_jointEigenspace_of_commute hVW.symm hVW.symm)
      (mem_jointEigenspace.2 ⟨hy₁V, hy₁V⟩) hy₁0 hy₁
    have h1 := h v w ψ hψ0 hψV.1 hψW
    have h2 : A ψ - B ψ = (L : ℂ) • ψ := hψ
    have h3 : (⟪ψ, A ψ⟫_ℂ).re - (⟪ψ, B ψ⟫_ℂ).re = L * ‖ψ‖ ^ 2 := by
      rw [← Complex.sub_re, ← inner_sub_right, h2, inner_smul_right, Complex.re_ofReal_mul,
        show (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) ψ]
    have h4 : 0 < ‖ψ‖ ^ 2 := by positivity
    by_contra hL
    linarith only [h1, h3, mul_pos (not_le.1 hL) h4]

end Joint

end Rqc

end
