import RqcLean.Haar.Weingarten.RowOverlap

/-!
# The Casimir operators of two regions with a large common part

Let `A`, `B`, `C` be three disjoint regions of a register, and let `N` be the dimension of `B`. All operators act on `t`
copies. The Casimir operators of the regions `AB`, `BC` and `ABC`, each divided by its dimension, are denoted by
`V_AB`, `V_BC` and `V_ABC` (`normCas`). If `N` is large compared with a power of `t`, then `V_AB` and `V_BC` almost
commute, and `V_ABC` is almost bounded by their sum. No bound depends on the dimensions of `A` and `C`.

## Main results

* **`re_inner_normCas_union_le`**: `V_ABC ≤ V_AB + V_BC + 8 t² / N`;
* **`norm_commutator_normCas_le`**: `‖V_AB V_BC - V_BC V_AB‖ ≤ 40 t⁴ / N`;
* `conjTranspose_regionPairProj`, `hsRe_regionPairProj_comp_col_le`, `regionPairProj_comm_of_ne`: contractions with the
  same column copy, and with different copies.

**Proof idea.** Up to errors of order `t² / N`, the operator `V` of a region is `2 t` minus twice the sum over all pairs
of copies of the contractions `Ω` of the region (`regionCas_eq`). For one pair of copies the contractions of `A`, `B`,
`C` are commuting projections `a`, `b`, `c`, and those of the unions are products. So
`a b + b c - a b c = b (1 - (1 - a) (1 - c)) ≤ b`, and the sum of the contractions of `B` is almost bounded by `t`
(`hsRe_rowOverlap_le`). For the commutator, contractions for the same pair of copies commute, and so do those for two
pairs without a common copy. If the pairs have one common copy, then the product has norm at most `1 / N`.
-/

open Matrix
open scoped Kronecker InnerProductSpace

noncomputable section

namespace Rqc.Weingarten

/-! ## Norms of maps on matrices -/

section Norms

variable {m : Type*} [Fintype m]

/-- A bound of the Hilbert–Schmidt norm of all values of a map as a bound of the operator norm. -/
theorem opNorm_hsCLM_le {E : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ} {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ X, hsRe (E X) (E X) ≤ η ^ 2 * hsRe X X) : ‖hsCLM E‖ ≤ η :=
  ContinuousLinearMap.opNorm_le_bound _ hη fun x => by
    obtain ⟨X, rfl⟩ := vecE.surjective x
    rw [hsCLM_vecE]
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hη (norm_nonneg _))).1 ?_
    rw [mul_pow, norm_sq_vecE, norm_sq_vecE]
    exact h X

/-- A projection does not increase the norm. -/
theorem hsRe_proj_apply_le {E : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ} (hE : IsHSProjection E) (X : Matrix m m ℂ) :
    hsRe (E X) (E X) ≤ hsRe X X := (hsRe_proj_self hE X).trans_le (hsRe_proj_le hE X)

/-- The adjoint of a matrix has the same Hilbert–Schmidt norm. -/
theorem hsRe_conjTranspose_self (X : Matrix m m ℂ) : hsRe Xᴴ Xᴴ = hsRe X X := by
  rw [hsRe, hsRe, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

/-- **Three commuting projections**: `a b + b c - a b c ≤ b`. -/
theorem hsRe_three_proj_le {a b c : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ} (ha : IsHSProjection a) (hb : IsHSProjection b)
    (hc : IsHSProjection c) (hab : ∀ X, a (b X) = b (a X)) (hac : ∀ X, a (c X) = c (a X))
    (hbc : ∀ X, b (c X) = c (b X)) (X : Matrix m m ℂ) :
    hsRe X (a (b X)) + hsRe X (b (c X)) - hsRe X (a (b (c X))) ≤ hsRe X (b X) := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = b X := ⟨_, rfl⟩
  -- all terms are quadratic forms of `Y`
  have move : ∀ Z, hsRe X (b Z) = hsRe Y Z := fun Z => by rw [hY, hsRe_hsProjection_symm hb]
  have h1 : hsRe X (a (b X)) = hsRe Y (a Y) := by rw [← move, hY, ← hab, hb.idem]
  have h2 : hsRe X (b (c X)) = hsRe Y (c Y) := by rw [← move, hY, ← hbc, hb.idem]
  have h3 : hsRe X (a (b (c X))) = hsRe Y (a (c Y)) := by rw [← move, hY, ← hab, ← hbc, hb.idem]
  have h4 : hsRe X (b X) = hsRe Y Y := by rw [← move, hY, hb.idem]
  rw [h1, h2, h3, h4]
  -- the form of `(1 - a)` at `Y - c Y`
  have h5 := hsRe_proj_le ha (Y - c Y)
  have h6 : hsRe (Y - c Y) (Y - c Y) = hsRe Y Y - hsRe Y (c Y) := by
    rw [← hsRe_sub_proj hc, hsRe_sub_right]
  have h7 : hsRe (Y - c Y) (a (Y - c Y)) = hsRe Y (a Y) - hsRe Y (a (c Y)) := by
    have e1 : ∀ Z, hsRe (c Y) Z = hsRe Y (c Z) := fun Z => hsRe_hsProjection_symm hc Y Z
    rw [map_sub, hsRe_sub_left, hsRe_sub_right, hsRe_sub_right, e1, e1, ← hac, ← hac, hc.idem]
    ring
  rw [h6, h7] at h5
  linarith only [h5]

end Norms

/-! ## Contractions with a common column copy, and without common copies -/

section Pairs

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {t : ℕ}

omit [Fintype σ] in
/-- The adjoint exchanges row copies and column copies. -/
theorem conjTranspose_regionPairProj (e : ι ≃ κ × σ) (r s : Fin t) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    (regionPairProj e r s X)ᴴ = regionPairProj e s r Xᴴ := by
  have h1 : star ((Fintype.card κ : ℂ)⁻¹) = (Fintype.card κ : ℂ)⁻¹ := by simp
  rw [regionPairProj_eq_sum, regionPairProj_eq_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, h1]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, conjTranspose_regionUnit, conjTranspose_regionUnit,
    Matrix.mul_assoc]

/-- **Two contractions with the same column copy** and different row copies: the product has norm at most `1 / N`. -/
theorem hsRe_regionPairProj_comp_col_le (e : ι ≃ κ × σ) (s : Fin t) {r r' : Fin t} (hr : r ≠ r')
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    hsRe (regionPairProj e r s (regionPairProj e r' s X)) (regionPairProj e r s (regionPairProj e r' s X)) ≤
      (1 / (Fintype.card κ : ℝ)) ^ 2 * hsRe X X := by
  have h1 := hsRe_regionPairProj_comp_le e s hr Xᴴ
  rwa [← conjTranspose_regionPairProj, ← conjTranspose_regionPairProj, hsRe_conjTranspose_self,
    hsRe_conjTranspose_self] at h1

omit [Fintype σ] in
/-- **Contractions of any two regions commute if they have no copy in common.** -/
theorem regionPairProj_comm_of_ne {κ' σ' : Type*} [Fintype κ'] [DecidableEq κ'] [DecidableEq σ'] (e : ι ≃ κ × σ)
    (e' : ι ≃ κ' × σ') {r s r' s' : Fin t} (hr : r ≠ r') (hs : s ≠ s') (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    regionPairProj e r s (regionPairProj e' r' s' X) = regionPairProj e' r' s' (regionPairProj e r s X) := by
  have hterm : ∀ (p : κ × κ) (q : κ' × κ'),
      regionUnit e r p.1 p.2 * (regionUnit e' r' q.1 q.2 * X * regionUnit e' s' q.2 q.1) * regionUnit e s p.2 p.1 =
        regionUnit e' r' q.1 q.2 * (regionUnit e r p.1 p.2 * X * regionUnit e s p.2 p.1) *
          regionUnit e' s' q.2 q.1 := by
    intro p q
    have h1 : regionUnit e r p.1 p.2 * regionUnit e' r' q.1 q.2 = regionUnit e' r' q.1 q.2 * regionUnit e r p.1 p.2 :=
      copyOp_comm_of_ne hr _ _
    have h2 : regionUnit e' s' q.2 q.1 * regionUnit e s p.2 p.1 = regionUnit e s p.2 p.1 * regionUnit e' s' q.2 q.1 :=
      copyOp_comm_of_ne hs.symm _ _
    calc _ = (regionUnit e r p.1 p.2 * regionUnit e' r' q.1 q.2) * X *
          (regionUnit e' s' q.2 q.1 * regionUnit e s p.2 p.1) := by simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [h1, h2]
          simp only [Matrix.mul_assoc]
  simp only [regionPairProj_eq_sum, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.smul_sum,
    hterm]
  rw [smul_comm, Finset.sum_comm]

/-! ## The normalised Casimir operator -/

/-- The Casimir operator of a region, divided by the dimension, as an operator on a Hilbert space. -/
def normCas (t : ℕ) (e : ι ≃ κ × σ) :
    EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι)) →L[ℂ] EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι)) :=
  ((Fintype.card κ : ℂ)⁻¹) • hsCLM (regionCas e)

omit [Fintype σ] in
theorem normCas_vecE (e : ι ≃ κ × σ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    normCas t e (vecE X) = vecE ((Fintype.card κ : ℂ)⁻¹ • regionCas e X) := by
  rw [normCas, _root_.smul_apply, hsCLM_vecE, map_smul]

omit [Fintype σ] in
theorem isSelfAdjoint_normCas (e : ι ≃ κ × σ) : IsSelfAdjoint (normCas t e) := by
  have h1 : star ((Fintype.card κ : ℂ)⁻¹) = (Fintype.card κ : ℂ)⁻¹ := by simp
  rw [IsSelfAdjoint, normCas, star_smul, h1, (isSelfAdjoint_hsCLM (trace_regionCas e)).star_eq]

/-- The part of the Casimir operator with the exchanges of the region between two copies. -/
def swapPart (t : ℕ) (e : ι ≃ κ × σ) : Matrix (Fin t → ι) (Fin t → ι) ℂ →ₗ[ℂ] Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  ∑ r : Fin t, ∑ r' ∈ Finset.univ.erase r,
    (LinearMap.mulLeft ℂ (regionSwap e r r') + LinearMap.mulRight ℂ (regionSwap e r r'))

/-- The sum of the contractions over all pairs of a row copy and a column copy. -/
def pairSum (t : ℕ) (e : ι ≃ κ × σ) :
    EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι)) →L[ℂ] EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι)) :=
  ∑ p : Fin t × Fin t, hsCLM (regionPairProj e p.1 p.2)

omit [Fintype σ] in
theorem swapPart_apply (e : ι ≃ κ × σ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    swapPart t e X = ∑ r : Fin t, ∑ r' ∈ Finset.univ.erase r, (regionSwap e r r' * X + X * regionSwap e r r') := by
  simp only [swapPart, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]

/-- `V = 2 t + N⁻¹ (exchanges) - 2 (contractions)`. -/
theorem normCas_eq [Nonempty κ] (e : ι ≃ κ × σ) :
    normCas t e = (2 * t : ℂ) • 1 + (((Fintype.card κ : ℂ)⁻¹) • hsCLM (swapPart t e) - (pairSum t e + pairSum t e)) :=
  clm_ext_vecE fun X => by
    have hN : (Fintype.card κ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have h1 : pairSum t e (vecE X) = vecE (∑ r : Fin t, ∑ s : Fin t, regionPairProj e r s X) := by
      rw [pairSum, _root_.sum_apply, Fintype.sum_prod_type]
      simp only [hsCLM_vecE, map_sum]
    have h2 : ((2 * t : ℂ) • (1 : EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι)) →L[ℂ]
        EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι))) +
        (((Fintype.card κ : ℂ)⁻¹) • hsCLM (swapPart t e) - (pairSum t e + pairSum t e))) (vecE X) =
        (2 * t : ℂ) • vecE X + (((Fintype.card κ : ℂ)⁻¹) • hsCLM (swapPart t e) (vecE X) -
          (pairSum t e (vecE X) + pairSum t e (vecE X))) := rfl
    have h3 : (Fintype.card κ : ℂ)⁻¹ * (2 * t * Fintype.card κ) = 2 * t := by
      linear_combination (2 * t : ℂ) * inv_mul_cancel₀ hN
    have h4 : (Fintype.card κ : ℂ)⁻¹ * (2 * Fintype.card κ) = 2 := by
      linear_combination (2 : ℂ) * inv_mul_cancel₀ hN
    rw [h2, h1, hsCLM_vecE, swapPart_apply, normCas_vecE, regionCas_eq, smul_sub, smul_add, smul_smul, smul_smul, h3,
      h4, two_smul ℂ (∑ r : Fin t, ∑ s : Fin t, regionPairProj e r s X)]
    simp only [map_add, map_sub, map_smul]
    abel

theorem norm_swapPart_le (e : ι ≃ κ × σ) : ‖hsCLM (swapPart t e)‖ ≤ 2 * (t : ℝ) ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => by
    obtain ⟨X, rfl⟩ := vecE.surjective x
    have h1 : ∀ r : Fin t, ‖∑ r' ∈ Finset.univ.erase r, vecE (regionSwap e r r' * X + X * regionSwap e r r')‖ ≤
        t * (2 * ‖vecE X‖) := fun r => by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 * ‖vecE X‖) fun r' hr' => ?_).trans ?_)
      · have hF := regionSwap_mem_unitaryGroup e (Finset.ne_of_mem_erase hr').symm
        have h2 : ‖vecE (regionSwap e r r' * X)‖ = ‖vecE X‖ := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vecE, norm_sq_vecE, hsRe_unitary_mul hF]
        have h3 : ‖vecE (X * regionSwap e r r')‖ = ‖vecE X‖ := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vecE, norm_sq_vecE, hsRe_mul_unitary hF]
        rw [map_add]
        refine (norm_add_le _ _).trans_eq ?_
        rw [h2, h3, two_mul]
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h2 := Finset.card_erase_le (s := (Finset.univ : Finset (Fin t))) (a := r)
        rw [Finset.card_univ, Fintype.card_fin] at h2
        exact_mod_cast h2
    rw [hsCLM_vecE, swapPart_apply]
    simp only [map_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun r _ => h1 r).trans_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

theorem norm_regionPairProj_le (e : ι ≃ κ × σ) (r s : Fin t) : ‖hsCLM (regionPairProj e r s)‖ ≤ 1 :=
  opNorm_hsCLM_le zero_le_one fun X => by
    rw [one_pow, one_mul]
    exact hsRe_proj_apply_le (isHSProjection_regionPairProj e r s) X

theorem norm_pairSum_le (e : ι ≃ κ × σ) : ‖pairSum t e‖ ≤ (t : ℝ) ^ 2 := by
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ 1 fun p _ => norm_regionPairProj_le e p.1 p.2).trans_eq ?_)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- The quadratic form of the normalised Casimir operator of a region of dimension at least `N`, up to an error
`2 t² / N`. -/
theorem abs_re_inner_normCas_sub_le (e : ι ≃ κ × σ) {N : ℝ} (hN : 0 < N) (hκ : N ≤ Fintype.card κ)
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    |(⟪vecE X, normCas t e (vecE X)⟫_ℂ).re - (2 * t * hsRe X X - 2 * ∑ r : Fin t, ∑ s : Fin t,
      hsRe X (regionPairProj e r s X))| ≤ 2 * (t : ℝ) ^ 2 / N * hsRe X X := by
  obtain ⟨x, hx⟩ : ∃ x, x = hsRe X X := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact hsRe_self_nonneg X
  have hκ0 : (0 : ℝ) < Fintype.card κ := hN.trans_le hκ
  have h1 : (⟪vecE X, normCas t e (vecE X)⟫_ℂ).re = (Fintype.card κ : ℝ)⁻¹ * hsRe X (regionCas e X) := by
    have h2 : ((Fintype.card κ : ℂ)⁻¹) = (((Fintype.card κ : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [normCas_vecE, re_inner_vecE, h2, hsRe_smul_right]
  have h3 := abs_sum_hsRe_regionSwap_le e X
  rw [h1, hsRe_regionCas_eq, ← hx]
  rw [← hx] at h3
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ r : Fin t, ∑ s : Fin t, hsRe X (regionPairProj e r s X) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ r : Fin t, ∑ r' ∈ Finset.univ.erase r,
      (hsRe X (regionSwap e r r' * X) + hsRe X (X * regionSwap e r r')) := ⟨_, rfl⟩
  rw [← hP, ← hE]
  rw [← hE] at h3
  have h4 : (Fintype.card κ : ℝ)⁻¹ * (2 * t * Fintype.card κ * x + E - 2 * Fintype.card κ * P) -
      (2 * t * x - 2 * P) = (Fintype.card κ : ℝ)⁻¹ * E := by
    linear_combination (2 * t * x - 2 * P) * inv_mul_cancel₀ hκ0.ne'
  rw [h4, abs_mul, abs_of_nonneg (inv_nonneg.2 hκ0.le)]
  have h5 : |E| ≤ 2 * (t : ℝ) ^ 2 * x := h3.trans (by
    nlinarith only [hx0, mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hx0])
  calc (Fintype.card κ : ℝ)⁻¹ * |E| ≤ N⁻¹ * (2 * (t : ℝ) ^ 2 * x) :=
        mul_le_mul (inv_anti₀ hN hκ) h5 (abs_nonneg _) (inv_nonneg.2 hN.le)
    _ = _ := by ring

/-- The part with the exchanges is small if the region is large. -/
theorem norm_smul_swapPart_le (e : ι ≃ κ × σ) {N : ℝ} (hN : 0 < N) (hκ : N ≤ Fintype.card κ) :
    ‖((Fintype.card κ : ℂ)⁻¹) • hsCLM (swapPart t e)‖ ≤ 2 * (t : ℝ) ^ 2 / N := by
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul (inv_anti₀ hN hκ) (norm_swapPart_le e) (norm_nonneg _) (inv_nonneg.2 hN.le)).trans_eq ?_
  ring

end Pairs

/-! ## Three disjoint regions -/

section Three

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
  {α β γ σa σb σc σab σbc τ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  [Fintype σa] [DecidableEq σa] [Fintype σb] [DecidableEq σb] [Fintype σc] [DecidableEq σc]
  [Fintype σab] [DecidableEq σab] [Fintype σbc] [DecidableEq σbc] [Fintype τ] [DecidableEq τ]
  {eA : ι ≃ α × σa} {eB : ι ≃ β × σb} {eC : ι ≃ γ × σc} {eAB : ι ≃ (α × β) × σab} {eBC : ι ≃ (β × γ) × σbc}
  {eABC : ι ≃ (α × (β × γ)) × τ}

omit [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ] [DecidableEq γ] [Fintype σa] [Fintype σb] [Fintype σc]
    [Fintype σbc] [Fintype τ] in
/-- Matrices on the first and on the last of three regions commute. -/
theorem commute_embFst_outer (hBC : ∀ M N, embFst eBC (M ⊗ₖ N) = embFst eB M * embFst eC N)
    (hABC : ∀ M N, embFst eABC (M ⊗ₖ N) = embFst eA M * embFst eBC N) (M : Matrix α α ℂ) (N : Matrix γ γ ℂ) :
    Commute (embFst eA M) (embFst eC N) := by
  have h1 : embFst eC N = embFst eBC ((1 : Matrix β β ℂ) ⊗ₖ N) := by rw [hBC, embFst_one, Matrix.one_mul]
  rw [h1]
  exact commute_embFst_of_union hABC M _

/-- **The Casimir operator of the union is almost bounded by the sum.** The hypotheses say that `eAB`, `eBC` and `eABC`
are the unions of the regions `eA`, `eB`, `eC`. -/
theorem re_inner_normCas_union_le [Nonempty α] [Nonempty β] [Nonempty γ]
    (hAB : ∀ M N, embFst eAB (M ⊗ₖ N) = embFst eA M * embFst eB N)
    (hBC : ∀ M N, embFst eBC (M ⊗ₖ N) = embFst eB M * embFst eC N)
    (hABC : ∀ M N, embFst eABC (M ⊗ₖ N) = embFst eA M * embFst eBC N)
    (y : EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι))) :
    (⟪y, (normCas t eABC - (normCas t eAB + normCas t eBC)) y⟫_ℂ).re ≤
      8 * (t : ℝ) ^ 2 / Fintype.card β * ‖y‖ ^ 2 := by
  obtain ⟨X, rfl⟩ := vecE.surjective y
  obtain ⟨x, hx⟩ : ∃ x, x = hsRe X X := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact hsRe_self_nonneg X
  have hNb : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hNa : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hNc : (1 : ℝ) ≤ Fintype.card γ := by exact_mod_cast Fintype.card_pos
  have hNb0 : (0 : ℝ) < Fintype.card β := lt_of_lt_of_le one_pos hNb
  have hcAB : (Fintype.card β : ℝ) ≤ Fintype.card (α × β) := by
    rw [Fintype.card_prod, Nat.cast_mul]
    exact le_mul_of_one_le_left hNb0.le hNa
  have hcBC : (Fintype.card β : ℝ) ≤ Fintype.card (β × γ) := by
    rw [Fintype.card_prod, Nat.cast_mul]
    exact le_mul_of_one_le_right hNb0.le hNc
  have hcABC : (Fintype.card β : ℝ) ≤ Fintype.card (α × (β × γ)) := by
    rw [Fintype.card_prod, Nat.cast_mul]
    exact hcBC.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hNa)
  have h1 := (abs_le.1 (abs_re_inner_normCas_sub_le (t := t) eABC hNb0 hcABC X)).2
  have h2 := (abs_le.1 (abs_re_inner_normCas_sub_le (t := t) eAB hNb0 hcAB X)).1
  have h3 := (abs_le.1 (abs_re_inner_normCas_sub_le (t := t) eBC hNb0 hcBC X)).1
  rw [← hx] at h1 h2 h3
  -- the contractions for one pair of copies
  have h4 : ∀ r s : Fin t, hsRe X (regionPairProj eAB r s X) + hsRe X (regionPairProj eBC r s X) -
      hsRe X (regionPairProj eABC r s X) ≤ hsRe X (regionPairProj eB r s X) := fun r s => by
    have h5 := hsRe_three_proj_le (isHSProjection_regionPairProj eA r s) (isHSProjection_regionPairProj eB r s)
      (isHSProjection_regionPairProj eC r s)
      (regionPairProj_comm_of_commute (commute_embFst_of_union hAB) r s r s)
      (regionPairProj_comm_of_commute (commute_embFst_outer hBC hABC) r s r s)
      (regionPairProj_comm_of_commute (commute_embFst_of_union hBC) r s r s) X
    rwa [← regionPairProj_union hBC, ← regionPairProj_union hAB, ← regionPairProj_union hABC] at h5
  have h5 : ∑ r : Fin t, ∑ s : Fin t, hsRe X (regionPairProj eAB r s X) +
      ∑ r : Fin t, ∑ s : Fin t, hsRe X (regionPairProj eBC r s X) -
      ∑ r : Fin t, ∑ s : Fin t, hsRe X (regionPairProj eABC r s X) ≤ t * x + (t : ℝ) ^ 2 / Fintype.card β * x := by
    have h6 : ∀ r : Fin t, ∑ s : Fin t, hsRe X (regionPairProj eB r s X) ≤ (1 + (t : ℝ) / Fintype.card β) * x :=
      fun r => by
        have h7 := hsRe_rowOverlap_le eB Fintype.card_pos r X
        rw [hsRe_rowOverlap, ← hx] at h7
        refine h7.trans (mul_le_mul_of_nonneg_right ?_ hx0)
        have h8 : ((t : ℝ) - 1) / Fintype.card β ≤ (t : ℝ) / Fintype.card β :=
          div_le_div_of_nonneg_right (by linarith only []) hNb0.le
        linarith only [h8]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun r _ => (Finset.sum_le_sum fun s _ => h4 r s).trans (h6 r)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h6 : (⟪vecE X, (normCas t eABC - (normCas t eAB + normCas t eBC)) (vecE X)⟫_ℂ).re =
      (⟪vecE X, normCas t eABC (vecE X)⟫_ℂ).re - ((⟪vecE X, normCas t eAB (vecE X)⟫_ℂ).re +
        (⟪vecE X, normCas t eBC (vecE X)⟫_ℂ).re) := by
    rw [_root_.sub_apply, _root_.add_apply, inner_sub_right, inner_add_right, Complex.sub_re, Complex.add_re]
  have h7 : 8 * (t : ℝ) ^ 2 / Fintype.card β * x = 3 * (2 * (t : ℝ) ^ 2 / Fintype.card β * x) +
      2 * ((t : ℝ) ^ 2 / Fintype.card β * x) := by ring
  rw [h6, norm_sq_vecE, ← hx, h7]
  linarith only [h1, h2, h3, h5]

omit [Fintype σab] [Fintype σbc] in
/-- The product of a contraction of `AB` and one of `BC` that have exactly one copy in common. -/
theorem norm_pair_mul_pair_le (hAB : ∀ M N, embFst eAB (M ⊗ₖ N) = embFst eA M * embFst eB N)
    (hBC : ∀ M N, embFst eBC (M ⊗ₖ N) = embFst eB M * embFst eC N) {p q : Fin t × Fin t}
    (h : p.1 = q.1 ∧ p.2 ≠ q.2 ∨ p.1 ≠ q.1 ∧ p.2 = q.2) :
    ‖hsCLM (regionPairProj eAB p.1 p.2) * hsCLM (regionPairProj eBC q.1 q.2)‖ ≤ 1 / Fintype.card β := by
  rw [← hsCLM_comp]
  refine opNorm_hsCLM_le (by positivity) fun X => ?_
  rw [LinearMap.comp_apply, regionPairProj_union hAB, regionPairProj_union hBC]
  refine (hsRe_proj_apply_le (isHSProjection_regionPairProj eA _ _) _).trans ?_
  have h1 : ∀ Y, hsRe (regionPairProj eB p.1 p.2 (regionPairProj eB q.1 q.2 Y))
      (regionPairProj eB p.1 p.2 (regionPairProj eB q.1 q.2 Y)) ≤
        (1 / (Fintype.card β : ℝ)) ^ 2 * hsRe Y Y := fun Y => by
    rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [← h2]
      exact hsRe_regionPairProj_comp_le eB p.1 h3 Y
    · rw [← h3]
      exact hsRe_regionPairProj_comp_col_le eB p.2 h2 Y
  exact (h1 _).trans (mul_le_mul_of_nonneg_left (hsRe_proj_apply_le (isHSProjection_regionPairProj eC _ _) X)
    (by positivity))

omit [Fintype τ] in
/-- The commutator of two contractions vanishes unless they have exactly one copy in common. -/
theorem norm_commutator_pair_le (hAB : ∀ M N, embFst eAB (M ⊗ₖ N) = embFst eA M * embFst eB N)
    (hBC : ∀ M N, embFst eBC (M ⊗ₖ N) = embFst eB M * embFst eC N)
    (hABC : ∀ M N, embFst eABC (M ⊗ₖ N) = embFst eA M * embFst eBC N) (p q : Fin t × Fin t) :
    ‖hsCLM (regionPairProj eAB p.1 p.2) * hsCLM (regionPairProj eBC q.1 q.2) -
        hsCLM (regionPairProj eBC q.1 q.2) * hsCLM (regionPairProj eAB p.1 p.2)‖ ≤
      (if p.1 = q.1 then 2 / (Fintype.card β : ℝ) else 0) + (if p.2 = q.2 then 2 / (Fintype.card β : ℝ) else 0) := by
  have hδ : 0 ≤ 2 / (Fintype.card β : ℝ) := by positivity
  have hzero : (∀ X, regionPairProj eAB p.1 p.2 (regionPairProj eBC q.1 q.2 X) =
      regionPairProj eBC q.1 q.2 (regionPairProj eAB p.1 p.2 X)) →
      ‖hsCLM (regionPairProj eAB p.1 p.2) * hsCLM (regionPairProj eBC q.1 q.2) -
        hsCLM (regionPairProj eBC q.1 q.2) * hsCLM (regionPairProj eAB p.1 p.2)‖ = 0 := fun h => by
    have h1 : regionPairProj eAB p.1 p.2 ∘ₗ regionPairProj eBC q.1 q.2 =
        regionPairProj eBC q.1 q.2 ∘ₗ regionPairProj eAB p.1 p.2 := LinearMap.ext h
    rw [← hsCLM_comp, ← hsCLM_comp, h1, sub_self, norm_zero]
  have hone : p.1 = q.1 ∧ p.2 ≠ q.2 ∨ p.1 ≠ q.1 ∧ p.2 = q.2 →
      ‖hsCLM (regionPairProj eAB p.1 p.2) * hsCLM (regionPairProj eBC q.1 q.2) -
        hsCLM (regionPairProj eBC q.1 q.2) * hsCLM (regionPairProj eAB p.1 p.2)‖ ≤
        2 / (Fintype.card β : ℝ) := fun h => by
    have h1 := norm_pair_mul_pair_le hAB hBC h
    have h2 : hsCLM (regionPairProj eBC q.1 q.2) * hsCLM (regionPairProj eAB p.1 p.2) =
        star (hsCLM (regionPairProj eAB p.1 p.2) * hsCLM (regionPairProj eBC q.1 q.2)) := by
      rw [star_mul, (isHSProjection_regionPairProj eAB _ _).isStarProjection_hsCLM.isSelfAdjoint.star_eq,
        (isHSProjection_regionPairProj eBC _ _).isStarProjection_hsCLM.isSelfAdjoint.star_eq]
    rw [h2]
    refine (norm_sub_le _ _).trans ?_
    rw [show ‖star (hsCLM (regionPairProj eAB p.1 p.2) * hsCLM (regionPairProj eBC q.1 q.2))‖ =
      ‖hsCLM (regionPairProj eAB p.1 p.2) * hsCLM (regionPairProj eBC q.1 q.2)‖ from
      ContinuousLinearMap.adjoint.norm_map _]
    have h3 : 2 / (Fintype.card β : ℝ) = 1 / Fintype.card β + 1 / Fintype.card β := by ring
    rw [h3]
    exact add_le_add h1 h1
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
  · -- the same pair
    rw [ite_eq_left h1, ite_eq_left h2, hzero fun X => ?_]
    · exact add_nonneg hδ hδ
    · have cAB := regionPairProj_comm_of_commute (commute_embFst_of_union hAB) p.1 p.2 p.1 p.2
      have cBC := regionPairProj_comm_of_commute (commute_embFst_of_union hBC) p.1 p.2 p.1 p.2
      have cAC := regionPairProj_comm_of_commute (commute_embFst_outer hBC hABC) p.1 p.2 p.1 p.2
      have ib := (isHSProjection_regionPairProj eB p.1 p.2).idem
      rw [← h1, ← h2]
      simp only [regionPairProj_union hAB, regionPairProj_union hBC]
      rw [ib, ← cAC, ← cBC, ← cAB, ib]
  · rw [ite_eq_left h1, ite_eq_right h2, add_zero]
    exact hone (Or.inl ⟨h1, h2⟩)
  · rw [ite_eq_right h1, ite_eq_left h2, zero_add]
    exact hone (Or.inr ⟨h1, h2⟩)
  · rw [ite_eq_right h1, ite_eq_right h2, add_zero, hzero (regionPairProj_comm_of_ne eAB eBC h1 h2)]

omit [Fintype τ] in
/-- The commutator of the sums of all contractions is at most `4 t³ / N`. -/
theorem norm_commutator_pairSum_le (hAB : ∀ M N, embFst eAB (M ⊗ₖ N) = embFst eA M * embFst eB N)
    (hBC : ∀ M N, embFst eBC (M ⊗ₖ N) = embFst eB M * embFst eC N)
    (hABC : ∀ M N, embFst eABC (M ⊗ₖ N) = embFst eA M * embFst eBC N) :
    ‖pairSum t eAB * pairSum t eBC - pairSum t eBC * pairSum t eAB‖ ≤ 4 * (t : ℝ) ^ 3 / Fintype.card β := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 / (Fintype.card β : ℝ) := ⟨_, rfl⟩
  have h1 : pairSum t eBC * pairSum t eAB = ∑ p : Fin t × Fin t, ∑ q : Fin t × Fin t,
      hsCLM (regionPairProj eBC q.1 q.2) * hsCLM (regionPairProj eAB p.1 p.2) := by
    rw [pairSum, pairSum, Finset.sum_mul_sum]
    exact Finset.sum_comm
  have h2 : pairSum t eAB * pairSum t eBC = ∑ p : Fin t × Fin t, ∑ q : Fin t × Fin t,
      hsCLM (regionPairProj eAB p.1 p.2) * hsCLM (regionPairProj eBC q.1 q.2) := by
    rw [pairSum, pairSum, Finset.sum_mul_sum]
  have h3 : ∀ p : Fin t × Fin t, ∑ q : Fin t × Fin t, ((if p.1 = q.1 then δ else 0) + (if p.2 = q.2 then δ else 0)) =
      2 * t * δ := fun p => by
    have e1 : ∑ r : Fin t, ∑ _s : Fin t, (if p.1 = r then δ else 0) = t * δ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have e2 : ∑ _r : Fin t, ∑ s : Fin t, (if p.2 = s then δ else 0) = t * δ := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib]
    rw [e1, e2]
    ring
  rw [h1, h2]
  simp only [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 * t * δ) fun p _ => ?_).trans_eq ?_)
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q _ => norm_commutator_pair_le hAB hBC hABC p q).trans_eq ?_)
    rw [← hδ]
    exact h3 p
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, hδ]
    push_cast
    ring

/-- The commutator of two elements of the form `c + e - 2 n`, where `c` commutes with everything. -/
theorem norm_commutator_affine_le {A : Type*} [NormedRing A] {c e₁ n₁ e₂ n₂ : A} (hc : ∀ x, c * x = x * c) :
    ‖(c + (e₁ - (n₁ + n₁))) * (c + (e₂ - (n₂ + n₂))) - (c + (e₂ - (n₂ + n₂))) * (c + (e₁ - (n₁ + n₁)))‖ ≤
      2 * ‖e₁‖ * ‖e₂‖ + 4 * ‖e₁‖ * ‖n₂‖ + 4 * ‖n₁‖ * ‖e₂‖ + 4 * ‖n₁ * n₂ - n₂ * n₁‖ := by
  have hcomm : ∀ x y : A, ‖x * y - y * x‖ ≤ 2 * ‖x‖ * ‖y‖ := fun x y => by
    refine (norm_sub_le _ _).trans ?_
    have h1 := norm_mul_le x y
    have h2 := norm_mul_le y x
    linarith only [h1, h2]
  have h1 : (c + (e₁ - (n₁ + n₁))) * (c + (e₂ - (n₂ + n₂))) - (c + (e₂ - (n₂ + n₂))) * (c + (e₁ - (n₁ + n₁))) =
      (e₁ * e₂ - e₂ * e₁) - ((e₁ * n₂ - n₂ * e₁) + (e₁ * n₂ - n₂ * e₁)) -
        ((n₁ * e₂ - e₂ * n₁) + (n₁ * e₂ - e₂ * n₁)) +
        (((n₁ * n₂ - n₂ * n₁) + (n₁ * n₂ - n₂ * n₁)) + ((n₁ * n₂ - n₂ * n₁) + (n₁ * n₂ - n₂ * n₁))) := by
    obtain ⟨w₁, hw₁⟩ : ∃ w₁, w₁ = e₁ - (n₁ + n₁) := ⟨_, rfl⟩
    obtain ⟨w₂, hw₂⟩ : ∃ w₂, w₂ = e₂ - (n₂ + n₂) := ⟨_, rfl⟩
    have h2 : (c + w₁) * (c + w₂) - (c + w₂) * (c + w₁) = w₁ * w₂ - w₂ * w₁ := by
      have h3 : (c + w₁) * (c + w₂) - (c + w₂) * (c + w₁) =
          (c * w₂ - w₂ * c) - (c * w₁ - w₁ * c) + (w₁ * w₂ - w₂ * w₁) := by noncomm_ring
      rw [h3, hc w₂, hc w₁, sub_self, sub_self, sub_zero, zero_add]
    rw [← hw₁, ← hw₂, h2, hw₁, hw₂]
    noncomm_ring
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  have h2 := norm_sub_le ((e₁ * e₂ - e₂ * e₁) - ((e₁ * n₂ - n₂ * e₁) + (e₁ * n₂ - n₂ * e₁)))
    ((n₁ * e₂ - e₂ * n₁) + (n₁ * e₂ - e₂ * n₁))
  have h3 := norm_sub_le (e₁ * e₂ - e₂ * e₁) ((e₁ * n₂ - n₂ * e₁) + (e₁ * n₂ - n₂ * e₁))
  have h4 := norm_add_le (e₁ * n₂ - n₂ * e₁) (e₁ * n₂ - n₂ * e₁)
  have h5 := norm_add_le (n₁ * e₂ - e₂ * n₁) (n₁ * e₂ - e₂ * n₁)
  have h6 := norm_add_le (n₁ * n₂ - n₂ * n₁) (n₁ * n₂ - n₂ * n₁)
  have h7 := norm_add_le ((n₁ * n₂ - n₂ * n₁) + (n₁ * n₂ - n₂ * n₁)) ((n₁ * n₂ - n₂ * n₁) + (n₁ * n₂ - n₂ * n₁))
  linarith only [h2, h3, h4, h5, h6, h7, hcomm e₁ e₂, hcomm e₁ n₂, hcomm n₁ e₂]

omit [Fintype τ] in
/-- **The Casimir operators of two regions with a large common part almost commute.** -/
theorem norm_commutator_normCas_le [Nonempty α] [Nonempty β] [Nonempty γ]
    (hAB : ∀ M N, embFst eAB (M ⊗ₖ N) = embFst eA M * embFst eB N)
    (hBC : ∀ M N, embFst eBC (M ⊗ₖ N) = embFst eB M * embFst eC N)
    (hABC : ∀ M N, embFst eABC (M ⊗ₖ N) = embFst eA M * embFst eBC N) :
    ‖normCas t eAB * normCas t eBC - normCas t eBC * normCas t eAB‖ ≤ 40 * (t : ℝ) ^ 4 / Fintype.card β := by
  have hNb : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hNa : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hNc : (1 : ℝ) ≤ Fintype.card γ := by exact_mod_cast Fintype.card_pos
  have hNb0 : (0 : ℝ) < Fintype.card β := lt_of_lt_of_le one_pos hNb
  have hcAB : (Fintype.card β : ℝ) ≤ Fintype.card (α × β) := by
    rw [Fintype.card_prod, Nat.cast_mul]
    exact le_mul_of_one_le_left hNb0.le hNa
  have hcBC : (Fintype.card β : ℝ) ≤ Fintype.card (β × γ) := by
    rw [Fintype.card_prod, Nat.cast_mul]
    exact le_mul_of_one_le_right hNb0.le hNc
  have h1 := norm_commutator_affine_le (c := (2 * t : ℂ) •
      (1 : EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι)) →L[ℂ] EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι))))
    (e₁ := ((Fintype.card (α × β) : ℂ)⁻¹) • hsCLM (swapPart t eAB)) (n₁ := pairSum t eAB)
    (e₂ := ((Fintype.card (β × γ) : ℂ)⁻¹) • hsCLM (swapPart t eBC)) (n₂ := pairSum t eBC)
    fun x => by rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [← normCas_eq eAB, ← normCas_eq eBC] at h1
  refine h1.trans ?_
  have a1 := norm_smul_swapPart_le (t := t) eAB hNb0 hcAB
  have a2 := norm_smul_swapPart_le (t := t) eBC hNb0 hcBC
  have b1 := norm_pairSum_le (t := t) eAB
  have b2 := norm_pairSum_le (t := t) eBC
  have c1 := norm_commutator_pairSum_le (t := t) hAB hBC hABC
  obtain ⟨T, hT⟩ : ∃ T, T = (t : ℝ) ^ 2 := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [hT]
    positivity
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * (t : ℝ) ^ 2 / Fintype.card β := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]
    positivity
  have ha1 : a ≤ 2 * T := by
    rw [ha, hT]
    exact div_le_self (by positivity) hNb
  rw [← ha] at a1 a2
  rw [← hT] at b1 b2
  have p1 := mul_le_mul a1 a2 (norm_nonneg _) ha0
  have p2 := mul_le_mul a1 b2 (norm_nonneg _) ha0
  have p3 := mul_le_mul b1 a2 (norm_nonneg _) hT0
  have p4 := mul_le_mul_of_nonneg_left ha1 ha0
  have h3 : 4 * (t : ℝ) ^ 3 / Fintype.card β ≤ 4 * (t : ℝ) ^ 4 / Fintype.card β := by
    refine div_le_div_of_nonneg_right ?_ hNb0.le
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h]
      norm_num
    · exact pow_le_pow_right₀ (by exact_mod_cast h) (by norm_num)
  have h4 : 40 * (t : ℝ) ^ 4 / Fintype.card β = 12 * (a * T) + 4 * (4 * (t : ℝ) ^ 4 / Fintype.card β) := by
    rw [ha, hT]
    ring
  rw [h4]
  linarith only [p1, p2, p3, p4, c1, h3]

end Three

end Rqc.Weingarten

end
