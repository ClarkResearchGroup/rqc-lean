import RqcLean.Entropy.Sector.MixedTwirl
import RqcLean.Haar.Weingarten.AllDegrees
import RqcLean.Haar.Weingarten.Polarization
import RqcLean.Haar.Mixed.SymmetrizedSlot
import Designs.KCopies.Pairs.PairWeightOperator

/-!
# The Bell defect commutes with the range of the independent twirl

Sector `(r + 1, r' + 1)`, register `PReg n q (r + 1) (r' + 1) × α`, Bell defect `K_A = P⁻¹ Σ_{ij} Ω_{ij,A}`
(`bellK`, `Designs/KCopies/Pairs/PairWeightOperator.lean`), independent twirl `F_A = latIndepCE A`. **Every operator
fixed by `F_A` commutes with `K_A`** (`commute_bellK_of_latIndepCE`; fact 3).

Proof. Through the region relabelling `regionMixedEquiv A`, `Σ_{ij} Ω_{ij,A} = h⁻¹ (S ⊗ 1)` with
`S = pairSum h p p' = Σ_{ij} pairOp h i j` (`h = q^{|A|}`), and `F_A` is the independent twirl `indepCE` of
`(Idx h p × Idx h p') × β`. An `indepCE`-fixed `Y` commutes with `(U^{⊗p} ⊗ 1) ⊗ 1` and `(1 ⊗ V̄^{⊗p'}) ⊗ 1`
for all unitaries `U`, `V`, so each of its blocks lies in the commutant of `U^{⊗p}` (resp. `V^{⊗p'}`), which is
spanned by the permutation operators (first fundamental theorem, `Rqc.Weingarten.mem_span_permOp`). The symmetric
slot sums `G_M = Σ_m (M on slot m)` (`symSlot`) commute with every permutation operator, hence `(G_M ⊗ 1) ⊗ 1` and
`(1 ⊗ G_M) ⊗ 1` commute with `Y`. Finally `S = Σ_{c,c'} (G_{cc'} ⊗ 1)(1 ⊗ G_{cc'})` with `G_{cc'} = G_{e_{cc'}}`
(`pairSum_eq_sum_symSlot`, from `pairOp_eq_sum_kron_slotOp`).

The operators `symSlot M`, the formula for `pairSum` and `commute_pairSum_of_indepCE` (`S ⊗ 1` commutes with every
`indepCE`-fixed operator) are in `RqcLean/Haar/Mixed/SymmetrizedSlot.lean`.

## Main results

* **`commute_bellK_of_latIndepCE`**, `commute_bellW_of_latIndepCE`: `K_A` and `W_A` commute with every operator
  fixed by `F_A` (`1 ≤ q`).
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

/-! ## The Bell defect -/

section Bell

variable {n q r r' : ℕ} (α : Type) [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- `Σ_{ij} Ω_{ij,A} = h⁻¹ (S ⊗ 1)` in the region relabelling, `h = q^{|A|}`. -/
theorem sum_latPair_eq_pairSum (hq : 1 ≤ q) (A : Finset (Fin n)) :
    ∑ i, ∑ j, latPair (q := q) (r := r) (r' := r') α A i j =
      ((q ^ A.card : ℕ) : ℂ)⁻¹ • (pairSum (q ^ A.card) (r + 1) (r' + 1) ⊗ₖ
        (1 : Matrix (RegionSpec q A (r + 1) (r' + 1) α) (RegionSpec q A (r + 1) (r' + 1) α) ℂ)).submatrix
        (regionMixedEquiv A (r + 1) (r' + 1) α) (regionMixedEquiv A (r + 1) (r' + 1) α) := by
  simp only [latPair_eq_locOp hq, ← Finset.smul_sum, ← locOp_sum]
  rfl

/-- **`K_A` commutes with every operator fixed by `F_A`** (fact 3). -/
theorem commute_bellK_of_latIndepCE (hq : 1 ≤ q) {A : Finset (Fin n)}
    {X : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hX : latIndepCE (r + 1) (r' + 1) α A X = X) : Commute (bellK α A) X := by
  set Ψ := regionMixedEquiv (q := q) A (r + 1) (r' + 1) α
  have hb : regionIndepCE Ψ = latIndepCE (r + 1) (r' + 1) α A := indepBridge_regionMixedEquiv A (r + 1) (r' + 1) α
  set Y := X.submatrix Ψ.symm Ψ.symm with hYdef
  have hXY : X = Y.submatrix Ψ Ψ := by
    rw [hYdef, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  have hY : indepCE (q ^ A.card) (r + 1) (r' + 1) (RegionSpec q A (r + 1) (r' + 1) α) Y = Y := by
    have h := hX
    rw [← hb, regionIndepCE, pullMap_apply, ← hYdef] at h
    have h' := congrArg (fun Z => Z.submatrix Ψ.symm Ψ.symm) h
    simp only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at h'
    rw [h', hYdef]
  have hc := commute_pairSum_of_indepCE hY
  rw [bellK, sum_latPair_eq_pairSum α hq A]
  refine Commute.smul_left (Commute.smul_left ?_ _) _
  rw [hXY]
  show _ * _ = _ * _
  rw [submatrix_mul_equiv, submatrix_mul_equiv, hc.eq]

/-- `W_A` commutes with every operator fixed by `F_A`. -/
theorem commute_bellW_of_latIndepCE (hq : 1 ≤ q) {A : Finset (Fin n)} (R : ℝ)
    {X : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hX : latIndepCE (r + 1) (r' + 1) α A X = X) : Commute (bellW α R A) X :=
  (commute_bellK_of_latIndepCE α hq hX).add_left ((Commute.one_left X).smul_left _)

end Bell

end StrongKDesign

end
