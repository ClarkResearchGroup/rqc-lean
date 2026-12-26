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
* `rowProj_comp_subset`, `rowProj_sites_comm`, `rowProj_univ_eq_zero`: the projections `rowProj` of nested sets, of
  disjoint sets and of all sites;
* **`hsRe_rowProj_sites_sub_le`**: the estimate for three disjoint sets of sites.
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace Rqc.Weingarten

variable {n q t : ℕ}

theorem embFst_splitReg (S : Finset (Fin n)) (M : Matrix (SiteReg S q) (SiteReg S q) ℂ) :
    embFst (splitReg S q) M = embedGate S M := by
  sorry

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

theorem embFst_splitReg_union {S T : Finset (Fin n)} (h : Disjoint S T) (M : Matrix (SiteReg S q) (SiteReg S q) ℂ)
    (N : Matrix (SiteReg T q) (SiteReg T q) ℂ) :
    embFst (splitReg (S ∪ T) q) ((M ⊗ₖ N).submatrix (unionReg h q) (unionReg h q)) =
      embFst (splitReg S q) M * embFst (splitReg T q) N := by
  sorry

/-- Matrices on disjoint sets of sites commute. -/
theorem commute_embFst_splitReg {S T : Finset (Fin n)} (h : Disjoint S T) (M : Matrix (SiteReg S q) (SiteReg S q) ℂ)
    (N : Matrix (SiteReg T q) (SiteReg T q) ℂ) : Commute (embFst (splitReg S q) M) (embFst (splitReg T q) N) := by
  sorry

theorem rowProj_comp_subset {S T : Finset (Fin n)} (h : S ⊆ T) (r : Fin t)
    (X : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ) :
    rowProj (splitReg S q) r (rowProj (splitReg T q) r X) = rowProj (splitReg T q) r X := by
  sorry

theorem rowProj_sites_comm {S T : Finset (Fin n)} (h : Disjoint S T) (r : Fin t)
    (X : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ) :
    rowProj (splitReg S q) r (rowProj (splitReg T q) r X) = rowProj (splitReg T q) r (rowProj (splitReg S q) r X) := by
  sorry

theorem rowProj_univ_eq_zero (r : Fin t) {X : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ} (hX : IsTraceless X) :
    rowProj (splitReg (Finset.univ : Finset (Fin n)) q) r X = 0 := by
  sorry

/-- **Three disjoint sets of sites.** If the middle set `T` has at least `32` configurations, and `S ∪ T` and `T ∪ U`
have at least `32 t`, then the product of the projections of `S ∪ T` and `T ∪ U` is within `1 / 4` of the projection of
`S ∪ T ∪ U`. -/
theorem hsRe_rowProj_sites_sub_le {S T U : Finset (Fin n)} (hST : Disjoint S T) (hTU : Disjoint T U)
    (hSU : Disjoint S U) (h1 : 32 ≤ q ^ T.card) (h2 : 32 * t ≤ q ^ (S ∪ T).card) (h3 : 32 * t ≤ q ^ (T ∪ U).card)
    (r : Fin t) (X : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ) :
    hsRe (rowProj (splitReg (T ∪ U) q) r (rowProj (splitReg (S ∪ T) q) r X) - rowProj (splitReg (S ∪ T ∪ U) q) r X)
      (rowProj (splitReg (T ∪ U) q) r (rowProj (splitReg (S ∪ T) q) r X) - rowProj (splitReg (S ∪ T ∪ U) q) r X) ≤
      (1 / 4) ^ 2 * hsRe X X := by
  sorry

end Rqc.Weingarten

end
