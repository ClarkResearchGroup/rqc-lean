import Designs.KCopies.Step3RegionsToAll.TwoRegions
import Designs.Weak.Relative.HigherMoments.Merging.InitialCost
import Designs.Weak.Relative.HigherMoments.Merging.SiteTwirls
import RqcLean.Channel.PullTwirl
import RqcLean.Haar.Weingarten.FirstCopyTwirl

/-!
# From `t + 1` copies to `t` copies

The twirl of the first of `t + 1` copies turns a matrix on `t + 1` copies with reference `α` into a matrix on `t` copies
with the reference `Reg n q × α`. This file compares the squared norms after the twirls of the blocks of a partition
before and after this step.

## Main results

* `dropCopy t α`: twirl the first copy, and count it as part of the reference.
* `dropCopy_groupTwirl`: `dropCopy` intertwines every twirl by `U^{⊗(t+1)} ⊗ 1` with the same twirl on `t` copies.
* **`hsN_partCE_succ_le`**: `‖E_P Z‖² ≤ (t+1)^(2 · blocks) ‖E_P (dropCopy Z)‖²` for `Z ⪰ 0`, with `t + 1` copies on the left
  and `t` copies on the right. The constant does not depend on `q` or on the sizes of the blocks.
* `hsN_haarCE_dropCopy_le`: the squared norm after the global twirl does not increase under `dropCopy`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ} (t : ℕ) (α : Type*)

/-- The first copy as the only copy, and the other `t` copies as part of the reference. -/
def firstCopyEquiv : PReg n q (t + 1) 0 × α ≃ PReg n q 1 0 × ((Fin t → Reg n q) × α) where
  toFun x := ((fun _ => x.1.1 0, Fin.elim0), (fun j => x.1.1 j.succ, x.2))
  invFun y := ((Fin.cons (y.1.1 0) y.2.1, Fin.elim0), y.2.2)
  left_inv x := by
    sorry
  right_inv y := by
    sorry

/-- The last `t` copies as the copies, and the first copy as part of the reference. -/
def restCopyEquiv : PReg n q (t + 1) 0 × α ≃ PReg n q t 0 × (Reg n q × α) where
  toFun x := ((fun j => x.1.1 j.succ, Fin.elim0), (x.1.1 0, x.2))
  invFun y := ((Fin.cons y.2.1 y.1.1, Fin.elim0), y.2.2)
  left_inv x := by
    sorry
  right_inv y := by
    sorry

variable [Fintype α] [DecidableEq α]

/-- Twirl the first of `t + 1` copies by a Haar unitary, and count it as part of the reference. -/
def dropCopy : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ →ₗ[ℂ]
    Matrix (PReg n q t 0 × (Reg n q × α)) (PReg n q t 0 × (Reg n q × α)) ℂ :=
  Rqc.reindexL (restCopyEquiv t α) ∘ₗ Rqc.pullMap (firstCopyEquiv t α) (haarCE 1 0 ((Fin t → Reg n q) × α))

/-- `dropCopy` maps positive semidefinite matrices to positive semidefinite matrices. -/
theorem posSemidef_dropCopy {X : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ} (hX : X.PosSemidef) :
    (dropCopy t α X).PosSemidef := by
  sorry

/-- **`dropCopy` intertwines the twirls on `t + 1` and on `t` copies**, for unitaries `φ g` on the register with any
law. -/
theorem dropCopy_groupTwirl {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] (φ : G →ₜ* UG (Reg n q))
    (X : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) :
    dropCopy t α (Rqc.groupTwirl μ ((parRepA (t + 1) 0 α).comp φ) X) =
      Rqc.groupTwirl μ ((parRepA t 0 (Reg n q × α)).comp φ) (dropCopy t α X) := by
  sorry

theorem dropCopy_gateCE (e : Edge n) (X : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) :
    dropCopy t α (gateCE (t + 1) 0 α e X) = gateCE t 0 (Reg n q × α) e (dropCopy t α X) :=
  dropCopy_groupTwirl t α _ (gateRep e) X

theorem dropCopy_haarCE (X : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) :
    dropCopy t α (haarCE (t + 1) 0 α X) = haarCE t 0 (Reg n q × α) (dropCopy t α X) := by
  sorry

/-- The squared norm after the global twirl does not increase under `dropCopy`. -/
theorem hsN_haarCE_dropCopy_le (X : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) :
    hsN (haarCE t 0 (Reg n q × α) (dropCopy t α X)) ≤ hsN (haarCE (t + 1) 0 α X) := by
  sorry

/-- **One copy less costs a factor `(t+1)²` per block.** For a partition `P` of the sites and `Z ⪰ 0` on `t + 1` copies,
the squared norm after the twirls of the blocks is at most `(t+1)^(2 · blocks)` times the same quantity for `dropCopy Z`
on `t` copies. -/
theorem hsN_partCE_succ_le {P : List (Finset (Fin n))} (hP : ValidP P)
    {Z : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ} (hZ : Z.PosSemidef) :
    hsN (partCE (t + 1) α P Z) ≤
      ((t + 1 : ℕ) : ℝ) ^ (2 * nBlocks P) * hsN (partCE t (Reg n q × α) P (dropCopy t α Z)) := by
  sorry

end StrongKDesign

end
