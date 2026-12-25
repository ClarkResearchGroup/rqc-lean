import Misc.Designs.StrongKDesign.Middle.PathGapPos.Defs
import Designs.KCopies.Step2GatesToRegion.PathBlock
import Designs.KCopies.Step2GatesToRegion.BlockAsRegion

/-!
# The path inequality on an interval of a longer path

Part D2 of `Notes/plans/PATHGAP_POS_INTERFACE.md`.

* `rSliceEquiv s`: the entry bijection that splits `r` copies of the register of `n` sites into `r` copies of the
  block `s : Fin ℓ ↪ Fin n` and `r` copies of the outside sites; `sliceMap_rSliceEquiv_conj`: its slices turn the
  conjugation by `(U_s ⊗ 1)^{⊗r}` into the conjugation by `U^{⊗r}`.
* **`PathGapAt.interval`**: the path inequality for length `ℓ` holds, with the same constant, on every interval
  `[a, a + ℓ)` of the path on `b` sites.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (hsRe blk groupTwirl groupTwirl_apply)

variable {n ℓ q : ℕ}

section Slices

variable (s : Fin ℓ ↪ Fin n) (r : ℕ)

/-- `r` copies of the register as `r` copies of the block and `r` copies of the outside sites. -/
def rRegEquiv (q : ℕ) : (Fin r → Reg n q) ≃ (Fin r → Reg ℓ q) × (Fin r → OutSite s → Fin q) where
  toFun x := (fun c => (siteEquiv s (x c)).1, fun c => (siteEquiv s (x c)).2)
  invFun y := fun c => (siteEquiv s).symm (y.1 c, y.2 c)
  left_inv x := by simp
  right_inv y := by simp

/-- The entry bijection `((w₁, w₂), (x, y)) ↦ ((x, w₁), (y, w₂))` behind the slices. -/
def rSliceEquiv (q : ℕ) : ((Fin r → OutSite s → Fin q) × (Fin r → OutSite s → Fin q)) ×
    ((Fin r → Reg ℓ q) × (Fin r → Reg ℓ q)) ≃ (Fin r → Reg n q) × (Fin r → Reg n q) :=
  (((Equiv.prodComm _ _).trans (Equiv.prodProdProdComm _ _ _ _))).trans
    ((rRegEquiv s r q).symm.prodCongr (rRegEquiv s r q).symm)

theorem sliceMap_rSliceEquiv_eq (w : (Fin r → OutSite s → Fin q) × (Fin r → OutSite s → Fin q))
    (Z : Matrix (Fin r → Reg n q) (Fin r → Reg n q) ℂ) :
    sliceMap (rSliceEquiv s r q) w Z =
      blk (Z.submatrix (rRegEquiv s r q).symm (rRegEquiv s r q).symm) w.1 w.2 := rfl

/-- `(U_s ⊗ 1)^{⊗r}` is `U^{⊗r} ⊗ 1` after splitting off the outside sites of all copies. -/
theorem rCopy_embedBlock_submatrix (U : Matrix (Reg ℓ q) (Reg ℓ q) ℂ) :
    (rCopy r (embedBlock s U)).submatrix (rRegEquiv s r q).symm (rRegEquiv s r q).symm =
      rCopy r U ⊗ₖ (1 : Matrix (Fin r → OutSite s → Fin q) (Fin r → OutSite s → Fin q) ℂ) := by
  ext ⟨a, z⟩ ⟨a', z'⟩
  simp only [submatrix_apply, kroneckerMap_apply, rCopy, of_apply, rRegEquiv, Equiv.coe_fn_symm_mk,
    embedBlock_apply', siteEquiv_symm_apply_emb, siteEquiv_symm_apply_out, one_apply, Finset.prod_mul_distrib,
    Finset.prod_boole, Finset.mem_univ, true_implies]
  have hz : (∀ (c : Fin r) (o : OutSite s), z c o = z' c o) ↔ z = z' :=
    ⟨fun h => funext fun c => funext (h c), fun h => by simp [h]⟩
  simp only [hz]

/-- The slices intertwine the conjugation by `(U_s ⊗ 1)^{⊗r}` with the conjugation by `U^{⊗r}`. -/
theorem sliceMap_rSliceEquiv_conj (w : (Fin r → OutSite s → Fin q) × (Fin r → OutSite s → Fin q))
    (U : Matrix (Reg ℓ q) (Reg ℓ q) ℂ) (X : Matrix (Fin r → Reg n q) (Fin r → Reg n q) ℂ) :
    sliceMap (rSliceEquiv s r q) w (rCopy r (embedBlock s U) * X * (rCopy r (embedBlock s U))ᴴ) =
      rCopy r U * sliceMap (rSliceEquiv s r q) w X * (rCopy r U)ᴴ := by
  rw [sliceMap_rSliceEquiv_eq, sliceMap_rSliceEquiv_eq, submatrix_conj, rCopy_embedBlock_submatrix,
    blk_kron_one_conj]

/-- The slices turn the edge twirl of a block edge into the edge twirl of the short path. -/
theorem sliceMap_edgeTwirlR (w : (Fin r → OutSite s → Fin q) × (Fin r → OutSite s → Fin q)) (e : Edge ℓ)
    (X : Matrix (Fin r → Reg n q) (Fin r → Reg n q) ℂ) :
    sliceMap (rSliceEquiv s r q) w (edgeTwirlR q r (mapEdge s e) X) =
      edgeTwirlR q r e (sliceMap (rSliceEquiv s r q) w X) := by
  rw [edgeTwirlR_eq_groupTwirl, edgeTwirlR_eq_groupTwirl, groupTwirl_apply, groupTwirl_apply, sliceMap_mint]
  refine congrArg (Rqc.mint (haar (Fin q × Fin q))) (funext fun u => ?_)
  have h : (((rCopyRep r (Reg n q)).comp (gateRep (mapEdge s e)) u :
      Matrix (Fin r → Reg n q) (Fin r → Reg n q) ℂ)) =
      rCopy r (embedBlock s (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ))) := by
    rw [← embedGate_mapEdge_eq]
    rfl
  rw [h]
  exact sliceMap_rSliceEquiv_conj s r w _ X

/-- The slices turn the region twirl of the block into the global twirl of the short path. -/
theorem sliceMap_regTwirlR {B : Finset (Fin n)} (hB : ∀ k, k ∈ B ↔ ∃ j, s j = k)
    (w : (Fin r → OutSite s → Fin q) × (Fin r → OutSite s → Fin q))
    (X : Matrix (Fin r → Reg n q) (Fin r → Reg n q) ℂ) :
    sliceMap (rSliceEquiv s r q) w (regTwirlR q r B X) =
      globalTwirlR q r ℓ (sliceMap (rSliceEquiv s r q) w X) := by
  rw [regTwirlR, groupTwirl_apply, sliceMap_mint]
  ext x y
  refine (Rqc.integral_reindexUG (blockConfEquiv (q := q) s hB) (fun u : UG (↥B → Fin q) =>
    sliceMap (rSliceEquiv s r q) w (rCopy r (embedRegion B (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ)) * X *
      (rCopy r (embedRegion B (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ)))ᴴ) x y)).symm.trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  have h : embedRegion B ((Rqc.reindexUG (blockConfEquiv (q := q) s hB) U : UG (↥B → Fin q)) :
      Matrix (↥B → Fin q) (↥B → Fin q) ℂ) = embedBlock s (U : Matrix (Reg ℓ q) (Reg ℓ q) ℂ) :=
    (embedBlock_eq_embedRegion s hB _).symm
  beta_reduce
  rw [h, sliceMap_rSliceEquiv_conj]

end Slices

/-- **The path inequality on an interval.** The inequality for paths of length `ℓ` gives, with the same constant,
`Δ (id − E_{[a, a + ℓ)}) ≤ ∑ (id − E_{i,i+1})` over the edges inside the interval `[a, a + ℓ)` of a longer path. -/
theorem PathGapAt.interval {r ℓ b : ℕ} {Δ : ℝ} (h : PathGapAt q r ℓ Δ) {a : ℕ} (hab : a + ℓ ≤ b)
    (X : Matrix (Fin r → Reg b q) (Fin r → Reg b q) ℂ) :
    Δ * hsRe X (X - regTwirlR q r (pathIco b a (a + ℓ)) X) ≤
      ∑ i : Fin (b - 1) with a ≤ i.1 ∧ i.1 + 1 < a + ℓ, hsRe X (X - edgeTwirlR q r (pathEdge b i) X) := by
  let s : Fin ℓ ↪ Fin b :=
    ⟨fun j => ⟨a + j.1, by omega⟩, fun i j hij => by simpa [Fin.ext_iff] using hij⟩
  have hB : ∀ k, k ∈ pathIco b a (a + ℓ) ↔ ∃ j, s j = k := fun k => by
    rw [mem_pathIco]
    constructor
    · intro hk
      exact ⟨⟨k.1 - a, by omega⟩, Fin.ext (by change a + (k.1 - a) = k.1; omega)⟩
    · rintro ⟨j, rfl⟩
      change a ≤ a + j.1 ∧ a + j.1 < a + ℓ
      omega
  have key := hsGap_of_slices (fun w => sliceMap (rSliceEquiv s r q) w) (fun X Y => sum_trace_sliceMap _ X Y)
    (E := fun i X => edgeTwirlR q r (mapEdge s (pathEdge ℓ i)) X)
    (F := fun X => regTwirlR q r (pathIco b a (a + ℓ)) X)
    (E' := fun i Y => edgeTwirlR q r (pathEdge ℓ i) Y) (F' := fun Y => globalTwirlR q r ℓ Y)
    (fun w i X => sliceMap_edgeTwirlR s r w (pathEdge ℓ i) X) (fun w X => sliceMap_regTwirlR s r hB w X) h X
  refine key.trans (le_of_eq ?_)
  refine Finset.sum_bij (fun (i : Fin (ℓ - 1)) _ => (⟨a + i.1, by omega⟩ : Fin (b - 1))) (fun i _ => ?_)
    (fun i _ j _ hij => ?_) (fun j hj => ?_) (fun i _ => rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · simpa [Fin.ext_iff] using hij
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.1 - a, by omega⟩, Finset.mem_univ _, Fin.ext (by change a + (j.1 - a) = j.1; omega)⟩

end StrongKDesign

end
