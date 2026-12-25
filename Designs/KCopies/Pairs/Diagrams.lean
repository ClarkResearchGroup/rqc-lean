import Designs.KCopies.Averages.Support
import Designs.KCopies.Pairs.LocalPairs
import Designs.KCopies.Pairs.PairSupport

/-!
# The range of a region twirl as a sum over walled-Brauer diagrams

Used for the weak relative `k`-designs (`Designs/Weak/Relative/HigherMoments/Merging/CopyPermutations.lean`) and for the
witness lemma K1
(`Misc/Designs/StrongKDesign/Witness/K1.lean`). On the register `PReg n q p p' × α`, `E_S = regionCE S` is the mixed twirl of
the sites `S`, `Q_J = latQ J` the projector onto "no pair on `J`", and `locOp S A`, `specOp S Z` are an operator on the
copies of `S` and an operator on the spectator of `S` (`Designs/KCopies/Averages/Support.lean`). Every operator in the
range of `E_S` is a sum, over the permutations `σ` of the `p + p'` slots, of the walled-Brauer operator
`W_σ = mixedPermOp (q^{|S|}) σ` on `S` times an operator on the spectator of `S`. Each diagram `σ` either crosses the
wall, and then, for `S = L ∪ J` with `L`, `J` disjoint, it is killed by `Q_J`; or it preserves the wall, and then `W_σ`
commutes with the forward and the conjugate unitaries of every region `L ⊆ S`. No linear independence of the
walled-Brauer operators is used.

## Main results

* `exists_mixedCE_eq_sum_kron`: every operator in the range of the mixed twirl with a spectator is
  `∑ σ, mixedPermOp d σ ⊗ₖ C σ`.
* **`regionCE_eq_sum_locOp_mul_specOp`**: `E_S X = ∑ σ, locOp S (mixedPermOp (q^{|S|}) σ) * specOp S (C σ)` for
  some family `C` of operators on the spectator of `S`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## The range of the mixed twirl with a spectator -/

section Range

variable {d p p' : ℕ} {β : Type*} [Fintype β] [DecidableEq β]

/-- **The range of the mixed twirl with a spectator**: a sum over the walled-Brauer operators with coefficients
on the spectator. -/
theorem exists_mixedCE_eq_sum_kron (Y : Matrix (MReg d p p' β) (MReg d p p' β) ℂ) :
    ∃ C : Equiv.Perm (Fin p ⊕ Fin p') → Matrix β β ℂ,
      mixedCE d p p' β Y = ∑ σ, mixedPermOp d σ ⊗ₖ C σ := by
  have h := (inRepCommutant_mixedRepA_iff (mixedCE d p p' β Y)).1
    (inRepCommutant_of_mixedCE ((isCondExp_mixedCE d p p' β).idem Y))
  have hspan : ∀ a b : β, ∃ c : Equiv.Perm (Fin p ⊕ Fin p') → ℂ,
      ∑ σ, c σ • mixedPermOp d σ = blk (mixedCE d p p' β Y) a b := fun a b =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).1 ((inRepCommutant_mixedRep_iff_mem_span _).1 (h a b))
  choose c hc using hspan
  refine ⟨fun σ => Matrix.of fun a b => c a b σ, blk_ext fun a b => ?_⟩
  rw [← hc a b]
  ext i j
  simp only [blk, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun σ _ => mul_comm _ _

end Range

/-! ## The range of the region twirl; wall-preserving diagrams -/

section Region

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **The range of the region twirl**: `E_S X` is a sum over the walled-Brauer operators of the region `S` with
coefficients on the spectator of `S`. -/
theorem regionCE_eq_sum_locOp_mul_specOp (S : Finset (Fin n))
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    ∃ C : Equiv.Perm (Fin p ⊕ Fin p') → Matrix (RegionSpec q S p p' α) (RegionSpec q S p p' α) ℂ,
      regionCE p p' α S X = ∑ σ, locOp p p' α S (mixedPermOp (q ^ S.card) σ) * specOp p p' α S (C σ) := by
  have hbr : regionCE (q := q) p p' α S = pullMap (regionMixedEquiv S p p' α)
      (mixedCE (q ^ S.card) p p' (RegionSpec q S p p' α)) := regionMixedBridge S p p' α
  obtain ⟨C, hC⟩ := exists_mixedCE_eq_sum_kron (d := q ^ S.card) (p := p) (p' := p')
    (X.submatrix (regionMixedEquiv (q := q) S p p' α).symm (regionMixedEquiv (q := q) S p p' α).symm)
  refine ⟨C, ?_⟩
  rw [hbr, pullMap_apply, hC]
  ext z w
  rw [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact (congrFun (congrFun (locOp_mul_specOp p p' α S (mixedPermOp (q ^ S.card) σ) (C σ)) z) w).symm

end Region

/-! ## Crossing diagrams -/

section Cross

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- `Q_J Ω^{ij}_J = 0`. -/
theorem latQ_mul_latPair (hq : 1 ≤ q) (J : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    latQ (q := q) (r + 1) (r' + 1) α J * latPair α J i j = 0 := by
  rw [latPair_eq_locOp hq, latQ_eq_locOp, Matrix.mul_smul, ← locOp_mul, pairKerProj_mul_pairOp, locOp_zero,
    smul_zero]

end Cross

end StrongKDesign

end
