import Designs.Weak.Relative.HigherMoments.Merging.LowerCopy
import Designs.Weak.Relative.HigherMoments.OneCopy.GroupStates

/-!
# One copy can be removed at a price that does not contain the degree

Part B of the plan. Consider a partition into blocks and groups and an operator `Y ⪰ 0` on `t + 1` copies. Either the
projection to degree at most `s` on the groups makes the squared norm smaller by a factor `exp (-Λ)`, or there is one
copy such that averaging this copy costs a factor `(2(t+1))^(20 · groups)` and a constant for each block. The number
of groups occurs with a logarithm and the number of blocks without. In `hsN_partCE_succ_le` the price is
`(t+1)^(2 · blocks)`.

## Main definitions and results

* `dropCopyAt t α c Y`: average the copy `c` of `t + 1` copies and count it as part of the reference. This is
  `dropCopy` after the copies `0` and `c` are exchanged.
* **`hsN_groupCE_le_or_exists_dropCopyAt`**: the alternative above (Lemma R).

**Proof idea.** For a group `g` and a copy `c` let `R c`, `0 ≤ R c ≤ 1 + t / q^|g|`, measure how strongly the row
index of the copy `c` on `g` is linked to the column indices of all copies. The normalised Casimir operator of `g` is
`2 (t + 1) - 2 ∑ R c` up to a small error, and it is of order `s` on operators of degree at most `s`. If the first
alternative fails, then `∑_g ∑_c (1 - R c)` has mean at most of order `s Λ` in a suitable state, because the logarithm
of the squared norm is convex along the heat flow of the Casimir operators. So for one copy `c` the mean of
`∑_g 1[R c < 1/2]` is of order `s Λ / (t + 1)`. On the part with `R c ≥ 1/2` the average over the copy `c` costs a
constant per group, on the other part a power of `t + 1`; Jensen's inequality for the logarithm gives the stated
price. The overlap `∑_c R c` is `contractCopy` in `Brickwork/ContractCopy.lean`.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The relabelling of the basis that exchanges the copies `c` and `c'`. -/
def swapCopies (t : ℕ) (α : Type*) (c c' : Fin t) : PReg n q t 0 × α ≃ PReg n q t 0 × α :=
  Equiv.prodCongr (Equiv.prodCongr (Equiv.arrowCongr (Equiv.swap c c') (Equiv.refl _)) (Equiv.refl _)) (Equiv.refl _)

section

variable (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- Average the copy `c` of `t + 1` copies, and count it as part of the reference. -/
def dropCopyAt (c : Fin (t + 1)) (Y : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) :
    Matrix (PReg n q t 0 × (Reg n q × α)) (PReg n q t 0 × (Reg n q × α)) ℂ :=
  dropCopy t α (Y.submatrix (swapCopies (t + 1) α 0 c) (swapCopies (t + 1) α 0 c))

variable {t α} {Y : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ}

theorem posSemidef_dropCopyAt (c : Fin (t + 1)) (hY : Y.PosSemidef) : (dropCopyAt t α c Y).PosSemidef :=
  posSemidef_dropCopy t α (hY.submatrix _)

/-- The average over a region acts on all copies in the same way, so it commutes with exchanging copies. -/
theorem regionCE_submatrix_swapCopies (t : ℕ) (c c' : Fin t) (A : Finset (Fin n))
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    regionCE t 0 α A (X.submatrix (swapCopies t α c c') (swapCopies t α c c')) =
      (regionCE t 0 α A X).submatrix (swapCopies t α c c') (swapCopies t α c c') := by
  sorry

theorem dropCopyAt_regionCE (c : Fin (t + 1)) (A : Finset (Fin n)) :
    dropCopyAt t α c (regionCE (t + 1) 0 α A Y) = regionCE t 0 (Reg n q × α) A (dropCopyAt t α c Y) := by
  unfold dropCopyAt
  rw [← regionCE_submatrix_swapCopies, dropCopy_regionCE]

theorem dropCopyAt_chanList (c : Fin (t + 1)) (l : List (Edge n)) :
    dropCopyAt t α c (chanList (t + 1) 0 α l Y) = chanList t 0 (Reg n q × α) l (dropCopyAt t α c Y) := by
  induction l generalizing Y with
  | nil => rfl
  | cons e l ih => rw [chanList_cons, chanList_cons, ih, gateCE_eq_regionCE_pair, gateCE_eq_regionCE_pair,
      dropCopyAt_regionCE]

/-- The squared norm of the Haar average does not increase when a copy is averaged. -/
theorem hsN_haarCE_dropCopyAt_le (c : Fin (t + 1)) :
    hsN (haarCE t 0 (Reg n q × α) (dropCopyAt t α c Y)) ≤ hsN (haarCE (t + 1) 0 α Y) := by
  refine (hsN_haarCE_dropCopy_le t α _).trans (le_of_eq ?_)
  rw [haarCE_eq_regionCE_univ, regionCE_submatrix_swapCopies]
  exact hsN_submatrix_relabel _ _

end

theorem SiteInvariant.map_dropCopyAt {t : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    {Y : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ} (h : SiteInvariant (t + 1) α Y)
    (c : Fin (t + 1)) : SiteInvariant t (Reg n q × α) (dropCopyAt t α c Y) := fun x => by
  rw [← dropCopyAt_regionCE, h x]

/-- **Lemma R: remove one copy.** Let `Y ⪰ 0` be an operator on `t + 1` copies, `S` a state with `N` blocks and `G`
groups, `1 ≤ s ≤ t + 1` a degree and `Λ ≥ 0`. Then the squared norm of the projection of `Y` to the state `S` is at most
`exp (N - Λ)` times that of the averages over the blocks, or there is a copy `c` such that it is at most
`exp (N + 20 G log (2 (t+1)) + (24 s Λ + N) log (t+1) / (t+1))` times the squared norm of the averages over the blocks
after the copy `c` has been averaged. There is no condition on the sizes of the groups. -/
theorem hsN_groupCE_le_or_exists_dropCopyAt (hq : 2 ≤ q) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t + 1) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (S : GroupState n) {α : Type} [Fintype α] [DecidableEq α]
    {Y : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ} (hY : Y.PosSemidef) :
    hsN (groupCE s (t + 1) α S Y) ≤
        Real.exp (nBlocks S.blocks - Λ) * hsN (partCE (t + 1) α S.blocks Y) ∨
      ∃ c : Fin (t + 1), hsN (groupCE s (t + 1) α S Y) ≤
        Real.exp (nBlocks S.blocks + 20 * nBlocks S.groups * Real.log (2 * ((t : ℝ) + 1)) +
            (24 * s * Λ + nBlocks S.blocks) * Real.log ((t : ℝ) + 1) / ((t : ℝ) + 1)) *
          hsN (partCE t (Reg n q × α) S.blocks (dropCopyAt t α c Y)) := by
  sorry

end StrongKDesign

end
