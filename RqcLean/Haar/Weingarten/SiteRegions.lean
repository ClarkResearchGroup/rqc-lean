import RqcLean.Circuit.Local
import RqcLean.Haar.Weingarten.CasimirRows

/-!
# Regions given by sets of sites

Operators on `t` copies of a register of `n` sites of dimension `q`. A set `S` of sites defines the splitting
`splitReg S q` of the configurations into those on `S` and those off `S`. This file rewrites the hypotheses of
`CasimirRows` on splittings as conditions on sets of sites.

## Main results

* `embFst_splitReg`: a matrix on `S`, extended by the identity, is `embedGate S M`;
* `embFst_splitReg_union`: products of matrices on disjoint sets of sites;
* `exists_embFst_splitReg_eq_of_subset`: a unitary on a set of sites is a unitary on every larger set;
* `rowProj_comp_subset`, `rowProj_sites_comm`, `rowProj_univ_eq_zero`: the projections `rowProj` of nested sets, of
  disjoint sets and of all sites;
* **`hsRe_rowProj_sites_sub_le`**: the estimate for three disjoint sets of sites.
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace Rqc.Weingarten

variable {n q t : ℕ}

/-- A matrix on the sites `S`, extended by the identity, in the two notations. -/
theorem embFst_splitReg (S : Finset (Fin n)) (M : Matrix (SiteReg S q) (SiteReg S q) ℂ) :
    embFst (splitReg S q) M = embedGate S M := rfl

/-- Configurations on the union of two disjoint sets of sites are pairs of configurations. -/
def unionReg {S T : Finset (Fin n)} (h : Disjoint S T) (q : ℕ) :
    SiteReg (S ∪ T) q ≃ SiteReg S q × SiteReg T q where
  toFun x := (fun i => x ⟨i.1, Finset.mem_union_left _ i.2⟩, fun i => x ⟨i.1, Finset.mem_union_right _ i.2⟩)
  invFun p i := if h : i.1 ∈ S then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1, (Finset.mem_union.1 i.2).resolve_left h⟩
  left_inv x := by
    funext i
    by_cases h : i.1 ∈ S <;> simp [h]
  right_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp [i.2]
    · have hi : i.1 ∉ S := fun hS => Finset.disjoint_left.1 h hS i.2
      simp [hi]

/-- The product of matrices on two disjoint sets of sites is the tensor product, as a matrix on the union. -/
theorem embFst_splitReg_union {S T : Finset (Fin n)} (h : Disjoint S T) (M : Matrix (SiteReg S q) (SiteReg S q) ℂ)
    (N : Matrix (SiteReg T q) (SiteReg T q) ℂ) :
    embFst (splitReg (S ∪ T) q) ((M ⊗ₖ N).submatrix (unionReg h q) (unionReg h q)) =
      embFst (splitReg S q) M * embFst (splitReg T q) N := by
  rw [embFst_splitReg, embFst_splitReg, embFst_splitReg]
  ext x y
  rw [embedGate_mul_embedGate_of_disjoint h, embedGate_apply']
  have hc : (∀ i, i ∉ S ∪ T → x i = y i) ↔ ∀ i, i ∉ S → i ∉ T → x i = y i := by
    simp only [Finset.mem_union, not_or, and_imp]
  by_cases hxy : ∀ i, i ∉ S → i ∉ T → x i = y i
  · rw [ite_eq_left hxy, ite_eq_left (hc.2 hxy)]
    rfl
  · rw [ite_eq_right hxy, ite_eq_right fun h' => hxy (hc.1 h'), mul_zero, mul_zero]

/-- A matrix on `S`, regarded as a matrix on the union of `S` and a disjoint set `T`. -/
theorem embFst_splitReg_embFst_unionReg {S T : Finset (Fin n)} (h : Disjoint S T)
    (M : Matrix (SiteReg S q) (SiteReg S q) ℂ) :
    embFst (splitReg (S ∪ T) q) (embFst (unionReg h q) M) = embFst (splitReg S q) M := by
  have h1 := embFst_splitReg_union h M 1
  rwa [embFst_one, Matrix.mul_one] at h1

/-- A unitary on a set of sites is a unitary on every larger set of sites. -/
theorem exists_embFst_splitReg_eq_of_subset {S T : Finset (Fin n)} (h : S ⊆ T) (u : UGι (SiteReg S q)) :
    ∃ v : UGι (SiteReg T q), embFst (splitReg T q) (v : Matrix (SiteReg T q) (SiteReg T q) ℂ) =
      embFst (splitReg S q) (u : Matrix (SiteReg S q) (SiteReg S q) ℂ) := by
  obtain ⟨U, hU, rfl⟩ : ∃ U, Disjoint S U ∧ T = S ∪ U :=
    ⟨T \ S, Finset.disjoint_sdiff, (Finset.union_sdiff_of_subset h).symm⟩
  exact ⟨embFstU (unionReg hU q) u, embFst_splitReg_embFst_unionReg hU _⟩

/-- Matrices on disjoint sets of sites commute. -/
theorem commute_embFst_splitReg {S T : Finset (Fin n)} (h : Disjoint S T) (M : Matrix (SiteReg S q) (SiteReg S q) ℂ)
    (N : Matrix (SiteReg T q) (SiteReg T q) ℂ) : Commute (embFst (splitReg S q) M) (embFst (splitReg T q) N) :=
  embedGate_comm_of_disjoint h M N

/-- The splitting that belongs to the union of two disjoint sets of sites, with the configurations on the union written
as pairs. -/
def unionSplit {S T : Finset (Fin n)} (h : Disjoint S T) (q : ℕ) :
    Reg n q ≃ (SiteReg S q × SiteReg T q) × CompReg (S ∪ T) q :=
  (splitReg (S ∪ T) q).trans ((unionReg h q).prodCongr (Equiv.refl _))

theorem embFst_unionSplit {S T : Finset (Fin n)} (h : Disjoint S T)
    (M : Matrix (SiteReg S q × SiteReg T q) (SiteReg S q × SiteReg T q) ℂ) :
    embFst (unionSplit h q) M = embFst (splitReg (S ∪ T) q) (M.submatrix (unionReg h q) (unionReg h q)) := rfl

theorem embFst_unionSplit_kronecker {S T : Finset (Fin n)} (h : Disjoint S T)
    (M : Matrix (SiteReg S q) (SiteReg S q) ℂ) (N : Matrix (SiteReg T q) (SiteReg T q) ℂ) :
    embFst (unionSplit h q) (M ⊗ₖ N) = embFst (splitReg S q) M * embFst (splitReg T q) N :=
  embFst_splitReg_union h M N

theorem rowProj_unionSplit {S T : Finset (Fin n)} (h : Disjoint S T) (r : Fin t) :
    rowProj (unionSplit h q) r = rowProj (splitReg (S ∪ T) q) r :=
  (rowProj_congr (unionReg h q) (fun M => (embFst_unionSplit h M).symm) r).symm

/-- The projection of a set of sites fixes the range of the projection of a larger set. -/
theorem rowProj_comp_subset {S T : Finset (Fin n)} (h : S ⊆ T) (r : Fin t)
    (X : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ) :
    rowProj (splitReg S q) r (rowProj (splitReg T q) r X) = rowProj (splitReg T q) r X := by
  obtain ⟨U, hU, rfl⟩ : ∃ U, Disjoint S U ∧ T = S ∪ U :=
    ⟨T \ S, Finset.disjoint_sdiff, (Finset.union_sdiff_of_subset h).symm⟩
  rw [← rowProj_unionSplit hU]
  exact rowProj_comp_union_left (embFst_unionSplit_kronecker hU) r X

/-- The projections of disjoint sets of sites commute. -/
theorem rowProj_sites_comm {S T : Finset (Fin n)} (h : Disjoint S T) (r : Fin t)
    (X : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ) :
    rowProj (splitReg S q) r (rowProj (splitReg T q) r X) = rowProj (splitReg T q) r (rowProj (splitReg S q) r X) :=
  rowProj_comm_of_commute (commute_embFst_splitReg h) r r X

/-- The projection of the set of all sites vanishes on traceless operators. -/
theorem rowProj_univ_eq_zero (r : Fin t) {X : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ} (hX : IsTraceless X) :
    rowProj (splitReg (Finset.univ : Finset (Fin n)) q) r X = 0 := by
  have : IsEmpty {i : Fin n // i ∉ (Finset.univ : Finset (Fin n))} := ⟨fun i => i.2 (Finset.mem_univ _)⟩
  exact rowProj_eq_zero_of_isTraceless _ r hX

/-- **Three disjoint sets of sites.** If the middle set `T` has at least `32` configurations, and `S ∪ T` and `T ∪ U`
have at least `32 t`, then the product of the projections of `S ∪ T` and `T ∪ U` is within `1 / 4` of the projection of
`S ∪ T ∪ U`. -/
theorem hsRe_rowProj_sites_sub_le {S T U : Finset (Fin n)} (hST : Disjoint S T) (hTU : Disjoint T U)
    (hSU : Disjoint S U) (h1 : 32 ≤ q ^ T.card) (h2 : 32 * t ≤ q ^ (S ∪ T).card) (h3 : 32 * t ≤ q ^ (T ∪ U).card)
    (r : Fin t) (X : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ) :
    hsRe (rowProj (splitReg (T ∪ U) q) r (rowProj (splitReg (S ∪ T) q) r X) - rowProj (splitReg (S ∪ T ∪ U) q) r X)
      (rowProj (splitReg (T ∪ U) q) r (rowProj (splitReg (S ∪ T) q) r X) - rowProj (splitReg (S ∪ T ∪ U) q) r X) ≤
      (1 / 4) ^ 2 * hsRe X X := by
  have hS : Disjoint S (T ∪ U) := Finset.disjoint_union_right.2 ⟨hST, hSU⟩
  -- the splitting of `S ∪ (T ∪ U)` with configurations written as triples
  let e : Reg n q ≃ (SiteReg S q × (SiteReg T q × SiteReg U q)) × CompReg (S ∪ (T ∪ U)) q :=
    (unionSplit hS q).trans (((Equiv.refl _).prodCongr (unionReg hTU q)).prodCongr (Equiv.refl _))
  have he : ∀ M N, embFst e (M ⊗ₖ N) = embFst (splitReg S q) M * embFst (unionSplit hTU q) N := fun M N =>
    embFst_unionSplit_kronecker hS M (N.submatrix (unionReg hTU q) (unionReg hTU q))
  have hrow : rowProj e r = rowProj (splitReg (S ∪ (T ∪ U)) q) r := by
    rw [← rowProj_unionSplit hS]
    exact (rowProj_congr ((Equiv.refl _).prodCongr (unionReg hTU q)) (fun M => rfl) r).symm
  rw [Finset.card_union_of_disjoint hST, pow_add] at h2
  rw [Finset.card_union_of_disjoint hTU, pow_add] at h3
  rw [Finset.union_assoc, ← hrow, ← rowProj_unionSplit hST, ← rowProj_unionSplit hTU]
  exact hsRe_rowProj_threeBlock_sub_le (embFst_unionSplit_kronecker hST) (embFst_unionSplit_kronecker hTU) he
    (by rwa [card_SiteReg]) (by rwa [card_SiteReg, card_SiteReg]) (by rwa [card_SiteReg, card_SiteReg]) r X

end Rqc.Weingarten

end
