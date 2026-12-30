import RqcLean.Haar.Weingarten.CasimirBound
import RqcLean.Haar.Weingarten.LowDegreeCasimir

/-!
# The degree of an eigenvector of the Casimir operator

The unitary group of a tensor factor `κ` of `ι ≃ κ × σ` acts on operators on `t` copies of `ℂ^ι`. Let `X ≠ 0` be an
eigenvector of the Casimir operator of this action with the eigenvalue `c |κ|`. The number `c` and the degree of `X`
bound each other, for every `t` and every `|κ| ≥ 1`.

## Main results

* **`lowDegree_eq_self_of_regionCas_eigenvalue`**: if `c < s + 1`, then `X` has degree at most `s`.
* `eigenvalue_le_two_mul_sq_of_lowDegree`: if `X` has degree at most `s`, then `c ≤ 2 s²`.

## Proof idea

Suppose that `X` does not have degree at most `s`. Take the part of `X` that is orthogonal to the operators of degree at
most `s`, and in it the part of the smallest degree `j ≥ s + 1`. Its coefficient operators on `j` copies are traceless
and not all zero, and they are eigenvectors of the Casimir operator on `j` copies with the same eigenvalue. This
eigenvalue is at least `j |κ|` (`casimir_ge_card_mul_of_isTraceless`).
-/

open Matrix

noncomputable section

namespace Rqc.Weingarten

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {s t : ℕ}

omit [Fintype σ] in
/-- Operators on `t` copies have degree at most `t`. -/
theorem repDegreeLE_embTpowRep (e : ι ≃ κ × σ) : RepDegreeLE (embTpowRep t e) t :=
  repDegreeLE_of_entries (embTpowRep t e) (fun x m => (e (x m)).1)
    (fun x y => ∏ m, (1 : Matrix σ σ ℂ) (e (x m)).2 (e (y m)).2) fun U x y => by
      rw [coe_embTpowRep, tpowι_apply, tpowι_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [embFst_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
      exact mul_comm _ _

omit [Fintype σ] in
/-- A coefficient operator of an eigenvector of the Casimir operator of a region is an eigenvector of the Casimir
operator on `s` copies with the same eigenvalue. -/
theorem casimir_coeffCoefL (e : ι ≃ κ × σ) {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} {c : ℝ}
    (hc : regionCas e X = (c : ℂ) • X) (p : (Fin s → κ) × (Fin s → κ)) (A : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    casimir (coeffCoefL (embTpowRep t e) p A X) = (c : ℂ) • coeffCoefL (embTpowRep t e) p A X := by
  let e' : κ ≃ κ × Unit := (Equiv.prodPUnit κ).symm
  have he' : ∀ M : Matrix κ κ ℂ, embFst e' M = M := fun M => by
    ext a b
    simp [embFst_apply, e']
  have h1 : regionCas e' (coeffCoefL (embTpowRep t e) p A X) = (c : ℂ) • coeffCoefL (embTpowRep t e) p A X := by
    rw [← regionCas_of_intertwine e e' (coeffCoefL (embTpowRep t e) p A) (fun u X => ?_), hc, map_smul]
    rw [he', ← coe_embTpowRep]
    exact coeffMat_coefL_conj (embTpowRep t e) p A u X
  rw [← h1, regionCas_apply]
  simp only [he', lieCommL_single]
  rfl

/-- **A small eigenvalue of the Casimir operator means low degree.** If `X` is an eigenvector of the Casimir operator of
the region with the eigenvalue `|κ| c` and `c < s + 1`, then `X` has degree at most `s`. -/
theorem lowDegree_eq_self_of_regionCas_eigenvalue [Nonempty κ] (e : ι ≃ κ × σ)
    {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} {c : ℝ} (hX : regionCas e X = ((Fintype.card κ * c : ℝ) : ℂ) • X)
    (hc : c < s + 1) : lowDegree s (embTpowRep t e) X = X := by
  obtain ⟨π, hπ⟩ : ∃ π, π = embTpowRep t e := ⟨_, rfl⟩
  rw [← hπ]
  have hdeg : RepDegreeLE π t := by
    rw [hπ]
    exact repDegreeLE_embTpowRep e
  have hcomm : ∀ (r : ℕ) Y, regionCas e (lowDegree r π Y) = lowDegree r π (regionCas e Y) := by
    rw [hπ]
    exact fun r Y => regionCas_lowDegree_comm e Y
  have hP : ∀ r, IsHSProjection (lowDegree r π) := fun r => isHSProjection_lowDegree π
  -- a smaller degree after a larger one
  have hle : ∀ {r r' : ℕ}, r ≤ r' → ∀ Y, lowDegree r π (lowDegree r' π Y) = lowDegree r π Y := fun h Y =>
    (hP _).comp_eq_of_comp_eq (hP _) (fun Z => lowDegree_lowDegree_of_le π h Z) Y
  by_contra hne
  -- the part orthogonal to degree `s`
  obtain ⟨Y, hY⟩ : ∃ Y, Y = X - lowDegree s π X := ⟨_, rfl⟩
  have hY0 : Y ≠ 0 := fun h => hne (by
    rw [hY, sub_eq_zero] at h
    exact h.symm)
  have hYs : lowDegree s π Y = 0 := by rw [hY, map_sub, (hP s).idem, sub_self]
  have hYe : regionCas e Y = ((Fintype.card κ * c : ℝ) : ℂ) • Y := by
    rw [hY, map_sub, hcomm, hX, map_smul, smul_sub]
  have hex : ∃ r, lowDegree r π Y ≠ 0 := ⟨t, by
    rw [lowDegree_eq_self_of_repDegreeLE hdeg le_rfl]
    exact hY0⟩
  classical
  obtain ⟨j, hj, hmin⟩ : ∃ j, lowDegree j π Y ≠ 0 ∧ ∀ r < j, lowDegree r π Y = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun r hr => not_not.1 (Nat.find_min hex hr)⟩
  have hsj : s < j := by
    by_contra h
    refine hj ?_
    rw [← hle (not_lt.1 h), hYs, map_zero]
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  -- the part of the smallest degree
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = lowDegree (m + 1) π Y := ⟨_, rfl⟩
  rw [← hZ] at hj
  have hZe : regionCas e Z = ((Fintype.card κ * c : ℝ) : ℂ) • Z := by rw [hZ, hcomm, hYe, map_smul]
  have hZm : lowDegree m π Z = 0 := by rw [hZ, hle (Nat.le_succ m), hmin m (Nat.lt_succ_self m)]
  obtain ⟨p, A, hW⟩ := exists_coeffCoefL_ne_zero (s := m + 1) π hj (by rw [hZ, (hP _).idem])
  have htr : IsTraceless (coeffCoefL π p A Z) := isTraceless_coeffMat ((lowDegree_eq_zero_iff π).1 hZm A) p
  have hcas : casimir (coeffCoefL π p A Z) = ((Fintype.card κ * c : ℝ) : ℂ) • coeffCoefL π p A Z := by
    rw [hπ]
    exact casimir_coeffCoefL e hZe p A
  have h1 := casimir_ge_card_mul_of_isTraceless hW htr hcas
  have hN : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have h2 : ((m + 1 : ℕ) : ℝ) ≤ c :=
    le_of_mul_le_mul_left ((mul_comm (Fintype.card κ : ℝ) ((m + 1 : ℕ) : ℝ)).trans_le h1) hN
  have h3 : (s : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hsj
  linarith only [h2, h3, hc]

/-- **Low degree means a small eigenvalue of the Casimir operator.** -/
theorem eigenvalue_le_two_mul_sq_of_lowDegree [Nonempty κ] (e : ι ≃ κ × σ) {X : Matrix (Fin t → ι) (Fin t → ι) ℂ}
    (hX : X ≠ 0) (hs : lowDegree s (embTpowRep t e) X = X) {c : ℝ}
    (hc : regionCas e X = ((Fintype.card κ * c : ℝ) : ℂ) • X) : c ≤ 2 * (s : ℝ) ^ 2 := by
  have h1 := regionCas_eigenvalue_le_of_lowDegree e hX hs hc
  have hN : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have h0 : (0 : ℝ) ≤ 2 * s * ((s : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h]
      norm_num
    · have h2 : (1 : ℝ) ≤ s := by exact_mod_cast h
      exact mul_nonneg (by linarith only [h2]) (by linarith only [h2])
  have h2 : (Fintype.card κ : ℝ) * c ≤ Fintype.card κ * (2 * (s : ℝ) ^ 2) := by
    refine h1.trans ?_
    have h3 := mul_le_mul_of_nonneg_right hN h0
    linarith only [h3]
  exact le_of_mul_le_mul_left h2 (by linarith only [hN])

end Rqc.Weingarten

end
