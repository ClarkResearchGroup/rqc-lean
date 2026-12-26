import RqcLean.Entropy.Pinching.Family
import Designs.KCopies.Pairs.NoPair
import Misc.Designs.StrongKDesign.PairLevels.SectorLemmas

/-!
# Witness blocks of an order

Fix an order `v : Fin n ≃ Fin n` of the sites, a number `N` of prefix positions and a block length `m1`. The witness
block `J_b = witBlock v N m1 b` is the set of the sites at the positions `[N + b m1, N + (b + 1) m1)`; the blocks are
pairwise disjoint. `witQ v N m1 M` is the family of the `M` projectors `Q_{J_b} = latQ J_b` ("no pair on `J_b`").

## Main results

* `witBlock`, `disjoint_witBlock`, `witQ`, `isProjFamily_witQ`: the blocks and the family of their projectors, which
  commute.
* `Drel_pinch_latQ_le_regionCE`: the relative-entropy cost of pinching with one `Q_J`, against the regional twirl on
  `J`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## The witness blocks and their projectors -/

section Blocks

/-- The hi-family of an order: block `b` is the set of the sites at the positions
`[N + b m1, N + (b + 1) m1)`. -/
def witBlock (v : Fin n ≃ Fin n) (N m1 b : ℕ) : Finset (Fin n) :=
  pathSitesV v (N + b * m1) (N + (b + 1) * m1)

/-- Distinct witness blocks are disjoint. -/
theorem disjoint_witBlock (v : Fin n ≃ Fin n) (N m1 : ℕ) {b c : ℕ} (h : b ≠ c) :
    Disjoint (witBlock v N m1 b) (witBlock v N m1 c) := by
  unfold witBlock
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · exact disjoint_pathSitesV_pathSitesV v
      (Nat.add_le_add_left (Nat.mul_le_mul_right m1 (Nat.succ_le_of_lt h')) N)
  · exact (disjoint_pathSitesV_pathSitesV v
      (Nat.add_le_add_left (Nat.mul_le_mul_right m1 (Nat.succ_le_of_lt h')) N)).symm

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The projectors `Q_{J_b}`, `b < M`, of the witness blocks. -/
def witQ (v : Fin n ≃ Fin n) (N m1 M : ℕ) : Fin M → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  fun b => latQ p p' α (witBlock v N m1 b)

/-- The projectors of the witness blocks are a family of commuting orthogonal projections. -/
theorem isProjFamily_witQ (v : Fin n ≃ Fin n) (N m1 M : ℕ) :
    IsProjFamily (witQ (q := q) p p' α v N m1 M) where
  herm b := conjTranspose_latQ p p' α (witBlock v N m1 b)
  idem b := latQ_mul_self p p' α (witBlock v N m1 b)
  comm b c := by
    show Commute (latQ (q := q) p p' α (witBlock v N m1 b)) (latQ p p' α (witBlock v N m1 c))
    by_cases hbc : b = c
    · subst hbc
      exact Commute.refl _
    · exact commute_latQ_of_disjoint (disjoint_witBlock v N m1 fun h => hbc (Fin.ext h))
        (actsOn_latQ p p' α (witBlock v N m1 b))

end Blocks

/-! ## The pinching cost (steps S3, S4) -/

section PinchCost

variable {k : ℕ} {Δ : ℝ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The pinching by `Q_J` costs at most the mixed twirl of a region `S ⊇ J`:
`D(ρ‖pinch Q_J ρ) ≤ D(ρ‖E_S ρ)`. -/
theorem Drel_pinch_latQ_le_regionCE (hq : 1 ≤ q) {J S : Finset (Fin n)} (h : J ⊆ S)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (pinch (latQ p p' α J) ρ) ≤ Rqc.Drel ρ (regionCE p p' α S ρ) := by
  have hP := isCondExp_pinch (conjTranspose_latQ (q := q) p p' α J) (latQ_mul_self p p' α J)
  have hE := isCondExp_regionCE (q := q) p p' α S
  have hc := hP.Drel_chain' ρ (regionCE p p' α S ρ)
  rw [pinch_latQ_regionCE p p' α hq h ρ] at hc
  have hnn : 0 ≤ Rqc.Drel (pinch (latQ p p' α J) ρ) (regionCE p p' α S ρ) :=
    Rqc.Drel_nonneg (hP.posDef hρ).posSemidef (hE.posDef hρ) (by rw [hP.trace]; exact htr)
      (by rw [hE.trace]; exact htr)
  linarith

end PinchCost

end StrongKDesign

end
