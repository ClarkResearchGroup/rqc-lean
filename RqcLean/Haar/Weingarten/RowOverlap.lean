import RqcLean.Haar.Weingarten.LowDegreeCasimir

/-!
# The overlap of one row copy of a region with all column copies

Let `e : ι ≃ κ × σ` be a region of dimension `N = |κ|` and consider operators on `t` copies of `ℂ^ι`. For a row copy
`r`, `rowOverlap e r` is the sum over the column copies `s` of the contractions `regionPairProj e r s`. It is a
self-adjoint map between `0` and `1 + (t - 1) / N`. The sum over `r` is, up to a small error, `t` minus half of the
normalised Casimir operator of the region. So if the Casimir operator is small in the mean, then most row copies have
an overlap close to one.

## Main results

* `rowOverlap e r` and `regionLie e p`, the infinitesimal action of a matrix unit of the region on all copies;
* `rowOverlap_eq_sum`, `sum_rowOverlap_eq_sum`, **`regionCas_eq_kraus`**: these maps and the Casimir operator as sums
  of terms `A X Bᴴ`; here `regionCas e X = K X + X K - 2 ∑ S_p X S_pᴴ` with `S_p = regionLie e p`;
* **`hsRe_rowOverlap_le`**: `⟨X, rowOverlap e r X⟩ ≤ (1 + (t - 1) / N) ⟨X, X⟩`;
* **`le_sum_hsRe_rowOverlap`**:
  `(t - t (t - 1) / N) ⟨X, X⟩ ≤ ∑ r, ⟨X, rowOverlap e r X⟩ + ⟨X, regionCas e X⟩ / (2 N)`;
* `regionPairProj_submatrix`, `rowOverlap_submatrix`, `regionCas_submatrix`: relabelling the copies;
* `regionPairProj_regionCas_comm`, `rowOverlap_comm_of_commute`: these maps commute for equal and for disjoint regions.
-/

open Matrix

noncomputable section

namespace Rqc.Weingarten

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {t : ℕ}

/-! ## The infinitesimal action of the matrix units -/

/-- The infinitesimal action of the matrix unit `e_ab` of the region on all copies, for `p = (a, b)`. -/
def regionLie (e : ι ≃ κ × σ) (p : κ × κ) : Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  lieActι t (embFst e (Matrix.single p.1 p.2 1))

omit [Fintype κ] [Fintype σ] [Fintype ι] in
theorem regionLie_eq_sum (e : ι ≃ κ × σ) (p : κ × κ) :
    regionLie (t := t) e p = ∑ r, regionUnit e r p.1 p.2 := lieActι_embFst_single e p.1 p.2

omit [Fintype κ] [Fintype σ] [Fintype ι] in
theorem conjTranspose_regionLie (e : ι ≃ κ × σ) (p : κ × κ) :
    (regionLie (t := t) e p)ᴴ = regionLie e (p.2, p.1) := by
  rw [regionLie, conjTranspose_lieActι, ← embFst_conjTranspose, Matrix.conjTranspose_single, star_one, regionLie]

/-! ## The overlap of a row copy -/

/-- The sum over the column copies `s` of the contractions of the row copy `r` with `s`. -/
def rowOverlap (e : ι ≃ κ × σ) (r : Fin t) :
    Matrix (Fin t → ι) (Fin t → ι) ℂ →ₗ[ℂ] Matrix (Fin t → ι) (Fin t → ι) ℂ := ∑ s, regionPairProj e r s

omit [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] in
theorem rowOverlap_apply (e : ι ≃ κ × σ) (r : Fin t) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    rowOverlap e r X = ∑ s, regionPairProj e r s X := by
  rw [rowOverlap, LinearMap.sum_apply]

omit [Fintype σ] in
/-- `regionPairProj e r r X = N⁻¹ ∑ E_p X E_pᴴ` with the matrix units `E_p` on copy `r`. -/
theorem regionPairProj_self_eq_sum (e : ι ≃ κ × σ) (r : Fin t) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    regionPairProj e r r X =
      (Fintype.card κ : ℂ)⁻¹ • ∑ p : κ × κ, regionUnit e r p.1 p.2 * X * (regionUnit e r p.1 p.2)ᴴ := by
  rw [regionPairProj_eq_sum]
  simp only [conjTranspose_regionUnit]

omit [Fintype σ] in
/-- `rowOverlap e r X = N⁻¹ ∑ E_p X S_pᴴ` with the matrix units `E_p` on copy `r` and their action `S_p` on all
copies. -/
theorem rowOverlap_eq_sum (e : ι ≃ κ × σ) (r : Fin t) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    rowOverlap e r X = (Fintype.card κ : ℂ)⁻¹ • ∑ p : κ × κ, regionUnit e r p.1 p.2 * X * (regionLie e p)ᴴ := by
  simp only [rowOverlap_apply, regionPairProj_eq_sum]
  rw [← Finset.smul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [conjTranspose_regionLie, regionLie_eq_sum, Finset.mul_sum]

omit [Fintype σ] in
/-- The sum over all contractions is `N⁻¹ ∑ S_p X S_pᴴ`. -/
theorem sum_rowOverlap_eq_sum (e : ι ≃ κ × σ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    ∑ r, rowOverlap e r X = (Fintype.card κ : ℂ)⁻¹ • ∑ p : κ × κ, regionLie e p * X * (regionLie e p)ᴴ := by
  simp only [rowOverlap_eq_sum]
  rw [← Finset.smul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← regionLie_eq_sum]

omit [Fintype σ] in
/-- **The Casimir operator of the region** is `X ↦ K X + X K - 2 ∑ S_p X S_pᴴ` with `K = ∑ S_p S_pᴴ`. -/
theorem regionCas_eq_kraus (e : ι ≃ κ × σ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    regionCas e X = (∑ p : κ × κ, regionLie e p * (regionLie e p)ᴴ) * X +
      X * (∑ p : κ × κ, regionLie e p * (regionLie e p)ᴴ) -
        (2 : ℂ) • ∑ p : κ × κ, regionLie e p * X * (regionLie e p)ᴴ := by
  obtain ⟨A, hA⟩ : ∃ A : κ → κ → Matrix (Fin t → ι) (Fin t → ι) ℂ, ∀ a b,
      A a b = lieActι t (embFst e (Matrix.single a b 1)) := ⟨_, fun _ _ => rfl⟩
  have hS : ∀ p : κ × κ, regionLie (t := t) e p = A p.1 p.2 := fun p => (hA _ _).symm
  have hS' : ∀ p : κ × κ, (regionLie (t := t) e p)ᴴ = A p.2 p.1 := fun p => by rw [conjTranspose_regionLie, hS]
  have hQ : ∑ p : κ × κ, A p.2 p.1 * A p.1 p.2 = ∑ p : κ × κ, A p.1 p.2 * A p.2 p.1 :=
    (Equiv.prodComm κ κ).sum_comp fun p : κ × κ => A p.1 p.2 * A p.2 p.1
  have hW : ∑ p : κ × κ, A p.2 p.1 * X * A p.1 p.2 = ∑ p : κ × κ, A p.1 p.2 * X * A p.2 p.1 :=
    (Equiv.prodComm κ κ).sum_comp fun p : κ × κ => A p.1 p.2 * X * A p.2 p.1
  have hC : regionCas e X = (∑ p : κ × κ, A p.1 p.2 * A p.2 p.1) * X - ∑ p : κ × κ, A p.1 p.2 * X * A p.2 p.1 -
      (∑ p : κ × κ, A p.2 p.1 * X * A p.1 p.2 - X * ∑ p : κ × κ, A p.2 p.1 * A p.1 p.2) := by
    rw [regionCas_apply, ← Fintype.sum_prod_type' (f := fun a b : κ =>
      lieCommL t (embFst e (Matrix.single a b 1)) (lieCommL t (embFst e (Matrix.single b a 1)) X)),
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [lieCommL_apply, hA, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  simp only [hS']
  simp only [hS]
  rw [hC, hQ, hW, two_smul]
  abel

/-! ## The quadratic form -/

/-- `rowOverlap e r` is self-adjoint. -/
theorem trace_rowOverlap (e : ι ≃ κ × σ) (r : Fin t) (X Y : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    ((rowOverlap e r X)ᴴ * Y).trace = (Xᴴ * rowOverlap e r Y).trace := by
  simp only [rowOverlap_apply, Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum,
    (isHSProjection_regionPairProj e r _).trace_symm]

omit [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
theorem hsRe_rowOverlap (e : ι ≃ κ × σ) (r : Fin t) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    hsRe X (rowOverlap e r X) = ∑ s, hsRe X (regionPairProj e r s X) := by
  rw [rowOverlap_apply, ← hsReHom_apply, map_sum]
  rfl

/-- `rowOverlap e r` is nonnegative. -/
theorem hsRe_rowOverlap_nonneg (e : ι ≃ κ × σ) (r : Fin t) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    0 ≤ hsRe X (rowOverlap e r X) := by
  rw [hsRe_rowOverlap]
  exact Finset.sum_nonneg fun s _ => hsRe_proj_nonneg (isHSProjection_regionPairProj e r s) X

/-- **The overlap of one row copy is at most `1 + (t - 1) / N`**, because the contractions with different column copies
are almost orthogonal. -/
theorem hsRe_rowOverlap_le (e : ι ≃ κ × σ) (hN : 0 < Fintype.card κ) (r : Fin t)
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    hsRe X (rowOverlap e r X) ≤ (1 + ((t : ℝ) - 1) / Fintype.card κ) * hsRe X X := by
  have hN0 : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 hN
  have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.2 r.pos
  have h1 : ∑ s, hsRe X (regionPairProj e r s X) ≤
      hsRe X (rowProj e r X) + ((t : ℝ) - 1) / Fintype.card κ * hsRe X X := by
    refine hsRe_sum_proj_le (δ := 1 / (Fintype.card κ : ℝ)) (fun s => isHSProjection_regionPairProj e r s)
      (isHSProjection_rowProj e r) (rowProj_eq_zero_iff e r) (by positivity)
      (fun s s' hs X => hsRe_regionPairProj_comp_le e r hs X) (div_nonneg (sub_nonneg.2 ht1) hN0.le) ?_ X
    rw [Fintype.card_fin, mul_one_div]
  have h2 := hsRe_proj_le (isHSProjection_rowProj e r) X
  rw [hsRe_rowOverlap]
  linarith only [h1, h2]

/-- **The sum of the overlaps of all row copies** is at least `t - t (t - 1) / N` minus half of the normalised Casimir
operator of the region. -/
theorem le_sum_hsRe_rowOverlap (e : ι ≃ κ × σ) (hN : 0 < Fintype.card κ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    ((t : ℝ) - t * (t - 1) / Fintype.card κ) * hsRe X X ≤
      ∑ r, hsRe X (rowOverlap e r X) + 1 / (2 * (Fintype.card κ : ℝ)) * hsRe X (regionCas e X) := by
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = Fintype.card κ := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hNdef]; exact Nat.cast_pos.2 hN
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑ r : Fin t, ∑ r' ∈ Finset.univ.erase r,
    (hsRe X (regionSwap e r r' * X) + hsRe X (X * regionSwap e r r')) := ⟨_, rfl⟩
  have hC := hsRe_regionCas_eq e X
  have hS := (abs_le.1 (abs_sum_hsRe_regionSwap_le e X)).1
  simp only [hsRe_rowOverlap]
  rw [← hSdef, ← hNdef] at hC
  rw [← hSdef] at hS
  rw [← hNdef, hC]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∑ r : Fin t, ∑ s : Fin t, hsRe X (regionPairProj e r s X) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = hsRe X X := ⟨_, rfl⟩
  rw [← hP, ← hh]
  rw [← hh] at hS
  have h1 : 1 / (2 * N) * (2 * t * N * h + S - 2 * N * P) = t * h + 1 / (2 * N) * S - P := by
    field_simp
  have h2 : 1 / (2 * N) * -(2 * t * (t - 1) * h) ≤ 1 / (2 * N) * S := mul_le_mul_of_nonneg_left hS (by positivity)
  have h3 : 1 / (2 * N) * -(2 * t * (t - 1) * h) = -(t * (t - 1) / N * h) := by field_simp
  rw [h1]
  rw [h3] at h2
  linarith only [h2]

/-! ## Relabelling the copies -/

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] in
/-- Relabelling the copies and changing the region in one copy. -/
theorem setRegion_arrowCongr (e : ι ≃ κ × σ) (π : Equiv.Perm (Fin t)) (J : Fin t → ι) (r : Fin t) (c : κ) :
    Equiv.arrowCongr π (Equiv.refl ι) (setRegion e J r c) =
      setRegion e (Equiv.arrowCongr π (Equiv.refl ι) J) (π r) c := by
  funext m
  change setRegion e J r c (π.symm m) = _
  by_cases h : m = π r
  · subst h
    rw [Equiv.symm_apply_apply, setRegion_self, setRegion_self]
    change _ = e.symm (c, (e (J (π.symm (π r)))).2)
    rw [Equiv.symm_apply_apply]
  · rw [setRegion_of_ne e _ h, setRegion_of_ne e J fun h' => h ((Equiv.symm_apply_eq π).1 h')]
    rfl

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
/-- The contraction after the copies are relabelled by `π`. -/
theorem regionPairProj_submatrix (e : ι ≃ κ × σ) (π : Equiv.Perm (Fin t)) (r s : Fin t)
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    regionPairProj e r s (X.submatrix (Equiv.arrowCongr π (Equiv.refl ι)) (Equiv.arrowCongr π (Equiv.refl ι))) =
      (regionPairProj e (π r) (π s) X).submatrix (Equiv.arrowCongr π (Equiv.refl ι))
        (Equiv.arrowCongr π (Equiv.refl ι)) := by
  have hJ : ∀ (J : Fin t → ι) (r : Fin t), Equiv.arrowCongr π (Equiv.refl ι) J (π r) = J r := fun J r => by
    change J (π.symm (π r)) = J r
    rw [Equiv.symm_apply_apply]
  ext J K
  rw [Matrix.submatrix_apply, regionPairProj_apply, regionPairProj_apply, hJ, hJ]
  simp only [Matrix.submatrix_apply, setRegion_arrowCongr]

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
/-- The overlap of a row copy after the copies are relabelled by `π`. -/
theorem rowOverlap_submatrix (e : ι ≃ κ × σ) (π : Equiv.Perm (Fin t)) (r : Fin t)
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    rowOverlap e r (X.submatrix (Equiv.arrowCongr π (Equiv.refl ι)) (Equiv.arrowCongr π (Equiv.refl ι))) =
      (rowOverlap e (π r) X).submatrix (Equiv.arrowCongr π (Equiv.refl ι)) (Equiv.arrowCongr π (Equiv.refl ι)) := by
  simp only [rowOverlap_apply, regionPairProj_submatrix]
  rw [← Equiv.sum_comp π fun s => regionPairProj e (π r) s X]
  ext J K
  simp only [Matrix.submatrix_apply, Matrix.sum_apply]

omit [Fintype σ] in
/-- The Casimir operator commutes with relabelling the copies. -/
theorem regionCas_submatrix (e : ι ≃ κ × σ) (π : Equiv.Perm (Fin t)) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    regionCas e (X.submatrix (Equiv.arrowCongr π (Equiv.refl ι)) (Equiv.arrowCongr π (Equiv.refl ι))) =
      (regionCas e X).submatrix (Equiv.arrowCongr π (Equiv.refl ι)) (Equiv.arrowCongr π (Equiv.refl ι)) := by
  obtain ⟨P, hP⟩ : ∃ P : Equiv.Perm (Fin t → ι), P = Equiv.arrowCongr π (Equiv.refl ι) := ⟨_, rfl⟩
  have hu : ∀ M : Matrix ι ι ℂ, (tpowι t M).submatrix P P = tpowι t M := fun M => by
    ext J K
    rw [hP, Matrix.submatrix_apply, tpowι_apply, tpowι_apply]
    exact Equiv.prod_comp π.symm fun m => M (J m) (K m)
  let T : Matrix (Fin t → ι) (Fin t → ι) ℂ →ₗ[ℂ] Matrix (Fin t → ι) (Fin t → ι) ℂ :=
    { toFun := fun X => X.submatrix P P
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← hP]
  refine (regionCas_of_intertwine e e T (fun u Y => ?_) X).symm
  change (_ * Y * _).submatrix P P = _ * Y.submatrix P P * _
  rw [← Matrix.submatrix_mul_equiv _ _ P P P, ← Matrix.submatrix_mul_equiv _ _ P P P, ← Matrix.conjTranspose_submatrix,
    hu]

/-! ## Maps that commute -/

/-- The Casimir operator of a region commutes with the contractions of the region. -/
theorem regionPairProj_regionCas_comm (e : ι ≃ κ × σ) (r s : Fin t) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    regionPairProj e r s (regionCas e X) = regionCas e (regionPairProj e r s X) :=
  regionCas_of_intertwine e e (regionPairProj e r s) (fun u Y => regionPairProj_conj_embFst e u r s Y) X

/-- The Casimir operator of a region commutes with the contractions of a disjoint region. -/
theorem regionPairProj_regionCas_comm_of_commute {κ' σ' : Type*} [Fintype κ'] [DecidableEq κ'] [Fintype σ']
    [DecidableEq σ'] {e : ι ≃ κ × σ} {e' : ι ≃ κ' × σ'} (h : ∀ M N, Commute (embFst e M) (embFst e' N)) (r s : Fin t)
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    regionPairProj e' r s (regionCas e X) = regionCas e (regionPairProj e' r s X) :=
  regionCas_of_intertwine e e (regionPairProj e' r s)
    (fun u Y => regionPairProj_conj_of_commute (embFstU e u).2 (fun M => h _ M) r s Y) X

omit [Fintype σ] in
/-- The overlaps for two disjoint regions commute. -/
theorem rowOverlap_comm_of_commute {κ' σ' : Type*} [Fintype κ'] [DecidableEq κ'] [DecidableEq σ']
    {e : ι ≃ κ × σ} {e' : ι ≃ κ' × σ'} (h : ∀ M N, Commute (embFst e M) (embFst e' N)) (r r' : Fin t)
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    rowOverlap e r (rowOverlap e' r' X) = rowOverlap e' r' (rowOverlap e r X) := by
  simp only [rowOverlap_apply, map_sum, regionPairProj_comm_of_commute h]
  rw [Finset.sum_comm]

end Rqc.Weingarten

end
