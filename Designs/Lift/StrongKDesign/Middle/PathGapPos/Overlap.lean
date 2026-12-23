import RqcLean.Entropy.CPContraction
import StrongKDesign.BlockMiddle.GlueChain
import StrongKDesign.Middle.GluingLower
import StrongKDesign.Middle.PathFactor
import StrongKDesign.Middle.PathGapPos.Defs

/-!
# Overlapping region twirls

Three facts on the region twirls `E_S = regTwirlR q r S` of `r` copies of the register, for the proof that
`pathGap q k > 0` (plan: `Notes/plans/PATHGAP_POS_INTERFACE.md`, part B).

* `regTwirlR_comm_of_disjoint`: twirls on disjoint regions commute.
* `regTwirlR_of_subset`: `E_S ∘ E_T = E_T` for `S ⊆ T`.
* `regTwirlR_overlap`: if `12 r² ≤ q^{|S ∩ T|}`, then `‖(E_T E_S − E_{S ∪ T}) X‖ ≤ ‖X‖ / 4` in Hilbert–Schmidt norm.
  The input is the lower half of the gluing sandwich, `exp(−3 r² / q^{|S ∩ T|}) E_{S ∪ T} ≤_CP E_T ∘ E_S`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (hsRe IsCondExp)

variable {n q : ℕ}

/-- **Twirls on disjoint regions commute.** -/
theorem regTwirlR_comm_of_disjoint (r : ℕ) {S T : Finset (Fin n)} (hST : Disjoint S T)
    (X : Matrix (Fin r → Reg n q) (Fin r → Reg n q) ℂ) :
    regTwirlR q r S (regTwirlR q r T X) = regTwirlR q r T (regTwirlR q r S X) := by
  refine Rqc.groupTwirl_comm_of_commute _ _ (fun u v => ?_) X
  rw [coe_rCopyRep_comp_regionRep, coe_rCopyRep_comp_regionRep]
  refine (Rqc.Weingarten.tpowι_mul r _ _).symm.trans ?_
  rw [embedRegion_comm_of_disjoint hST]
  exact Rqc.Weingarten.tpowι_mul r _ _

/-- A unitary on `S ⊆ T` is a unitary on `T`. -/
theorem exists_regionRep_eq_of_subset {S T : Finset (Fin n)} (hST : S ⊆ T) (u : UG (↥S → Fin q)) :
    ∃ v : UG (↥T → Fin q), regionRep T v = regionRep S u := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rcases T.eq_empty_or_nonempty with rfl | ⟨i, _⟩
    · obtain rfl := Finset.subset_empty.1 hST
      exact ⟨u, rfl⟩
    · have : IsEmpty (Reg n 0) := ⟨fun x => (x i).elim0⟩
      exact ⟨1, Subtype.ext (Subsingleton.elim _ _)⟩
  · exact ⟨subLocalU hq hST u, regionRep_subLocalU hq hST u⟩

/-- **A twirl on a smaller region fixes the image of the twirl on a larger one**: `E_S ∘ E_T = E_T` for `S ⊆ T`. -/
theorem regTwirlR_of_subset (r : ℕ) {S T : Finset (Fin n)} (hST : S ⊆ T)
    (X : Matrix (Fin r → Reg n q) (Fin r → Reg n q) ℂ) :
    regTwirlR q r S (regTwirlR q r T X) = regTwirlR q r T X := by
  refine Rqc.groupTwirl_of_inRepCommutant _ fun u => ?_
  obtain ⟨v, hv⟩ := exists_regionRep_eq_of_subset hST u
  have h := Rqc.inRepCommutant_groupTwirl (haar (↥T → Fin q)) ((rCopyRep r (Reg n q)).comp (regionRep T)) X v
  have e : (rCopyRep r (Reg n q)).comp (regionRep T) v = (rCopyRep r (Reg n q)).comp (regionRep S) u :=
    congrArg (rCopyRep r (Reg n q)) hv
  rw [e] at h
  exact h

/-- The representation of `regTwirlR q r R` has the copy range of `R`, with trivial spectator. -/
theorem glueCopyRange_regTwirlR (r : ℕ) (R : Finset (Fin n)) :
    GlueCopyRange (Equiv.prodPUnit.{0} (Fin r → Reg n q)).symm R ((rCopyRep r (Reg n q)).comp (regionRep R)) := by
  have key : ∀ u : UG (↥R → Fin q),
      ((rCopyRep r (Reg n q)).comp (regionRep R) u : Matrix (Fin r → Reg n q) (Fin r → Reg n q) ℂ) =
        glueCopyMat (Equiv.prodPUnit.{0} (Fin r → Reg n q)).symm R (u : Matrix (↥R → Fin q) (↥R → Fin q) ℂ) := by
    intro u
    rw [coe_rCopyRep_comp_regionRep]
    ext x y
    simp [glueCopyMat, rCopy]
  exact ⟨fun u => ⟨u, key u⟩, fun v => ⟨v, key v⟩⟩

/-- Lower gluing for two arbitrary regions: `exp(−3 r² / q^{|S ∩ T|}) E_{S ∪ T} ≤_CP E_T ∘ E_S`. -/
theorem regTwirlR_glue_cpLe_lower (hq : 1 ≤ q) {r : ℕ} (S T : Finset (Fin n))
    (h : 2 * r ^ 2 ≤ q ^ (S ∩ T).card) :
    Rqc.CPLe (((Real.exp (-(3 * (r : ℝ) ^ 2 / (q : ℝ) ^ (S ∩ T).card)) : ℝ) : ℂ) • regTwirlR q r (S ∪ T))
      (regTwirlR q r T ∘ₗ regTwirlR q r S) := by
  have d1 : Disjoint (S \ T) (S ∩ T) :=
    Finset.disjoint_left.2 fun x hx hx' => (Finset.mem_sdiff.1 hx).2 (Finset.mem_inter.1 hx').2
  have d2 : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.2 fun x hx hx' => (Finset.mem_sdiff.1 hx').2 (Finset.mem_sdiff.1 hx).1
  have d3 : Disjoint (S ∩ T) (T \ S) :=
    Finset.disjoint_left.2 fun x hx hx' => (Finset.mem_sdiff.1 hx').2 (Finset.mem_inter.1 hx).1
  have key : Rqc.CPLe (((Real.exp (-(3 * (r : ℝ) ^ 2 / (q : ℝ) ^ (S ∩ T).card)) : ℝ) : ℂ) •
      regTwirlR q r (S \ T ∪ S ∩ T ∪ T \ S)) (regTwirlR q r (S ∩ T ∪ T \ S) ∘ₗ regTwirlR q r (S \ T ∪ S ∩ T)) :=
    (cpLe_glue_of_copyRange_lower hq (Equiv.prodPUnit.{0} (Fin r → Reg n q)).symm (S \ T) (S ∩ T) (T \ S) d1 d2 d3
      _ _ _ (glueCopyRange_regTwirlR r _) (glueCopyRange_regTwirlR r _) (glueCopyRange_regTwirlR r _) h).1
  have e1 : S \ T ∪ S ∩ T = S := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have e2 : S ∩ T ∪ T \ S = T := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have e3 : S ∪ T \ S = S ∪ T := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  rwa [e1, e2, e3] at key

/-- **Overlapping regions**: if `12 r² ≤ q^{|S ∩ T|}`, then `‖(E_T E_S − E_{S ∪ T}) X‖² ≤ (1/4)² ‖X‖²`. -/
theorem regTwirlR_overlap (hq : 1 ≤ q) {r : ℕ} (S T : Finset (Fin n)) (h : 12 * r ^ 2 ≤ q ^ (S ∩ T).card)
    (X : Matrix (Fin r → Reg n q) (Fin r → Reg n q) ℂ) :
    hsRe (regTwirlR q r T (regTwirlR q r S X) - regTwirlR q r (S ∪ T) X)
        (regTwirlR q r T (regTwirlR q r S X) - regTwirlR q r (S ∪ T) X) ≤ (1 / 4) ^ 2 * hsRe X X := by
  have hle := regTwirlR_glue_cpLe_lower hq S T (r := r) (by omega)
  refine (Rqc.hsRe_comp_sub_le_of_cpLe (isCondExp_regTwirlR q r S) (isCondExp_regTwirlR q r T)
    (isCondExp_regTwirlR q r (S ∪ T)) (regTwirlR_of_subset r Finset.subset_union_left)
    (regTwirlR_of_subset r Finset.subset_union_right) hle X).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Rqc.hsRe_self_nonneg X)
  have hpos : (0 : ℝ) < (q : ℝ) ^ (S ∩ T).card := pow_pos (by exact_mod_cast hq) _
  have hR : 12 * (r : ℝ) ^ 2 ≤ (q : ℝ) ^ (S ∩ T).card := by exact_mod_cast h
  have hx : 3 * (r : ℝ) ^ 2 / (q : ℝ) ^ (S ∩ T).card ≤ 1 / 4 := by
    rw [div_le_iff₀ hpos]
    linarith
  have hx0 : 0 ≤ 3 * (r : ℝ) ^ 2 / (q : ℝ) ^ (S ∩ T).card := by positivity
  have h1 := Real.add_one_le_exp (-(3 * (r : ℝ) ^ 2 / (q : ℝ) ^ (S ∩ T).card))
  have h2 : Real.exp (-(3 * (r : ℝ) ^ 2 / (q : ℝ) ^ (S ∩ T).card)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

end StrongKDesign

end
