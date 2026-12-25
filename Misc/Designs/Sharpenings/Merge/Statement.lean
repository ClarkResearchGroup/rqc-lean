import Designs.Weak.Relative.HigherMoments.Merging.Partitions

/-!
# A gate between two blocks merges them with weight at least `1 - f`, `f < 1/2`: statements

A Haar random gate joins two blocks of sites on which the circuit is already Haar random. In the recursion for the
squared norm after the gate and the block twirls, the merged partition gets the weight `1 - f`. The weight `f` goes to
the partition in which the two ends of the gate are taken out of their blocks and form a block of their own. So the
number of blocks decreases by one or increases by at most one. Here `f = mergeLoss q` is `2 / (q² + 1)` for `q ≥ 3`
and `9/20` for qubits. It depends neither on the sizes of the blocks, nor on the number of copies, nor on a graph.

## Main statements

* `MergingBound`: the twirl of the gate contracts the squared Hilbert-Schmidt norm by `f` on matrices that are fixed by
  the twirls of both blocks and killed by the twirl of their union.
* `keepGateP`: the partition after a failed merge.
* `MergeRecC c K`: the merge recursion with the constant weight `c` of the merged partition.
* `MergeRecursionBound`: `procK Y` satisfies the merge recursion with the weight `1 - f`.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The weight `f` of a failed merge: `9/20` for qubits and `2 / (q² + 1)` for `q ≥ 3`. It is less than `1/2` for all
`q ≥ 2`. -/
def mergeLoss (q : ℕ) : ℝ := if q = 2 then 9 / 20 else 2 / ((q : ℝ) ^ 2 + 1)

/-- **The merging bound.** Let the gate `e` join the disjoint blocks `A` and `B`. On matrices that are fixed by the
twirls of `A` and of `B` and killed by the twirl of `A ∪ B`, the twirl of `e` contracts the squared norm by
`mergeLoss q`, for all block sizes, every number of copies `t` and every reference system `α`. -/
def MergingBound : Prop :=
  ∀ (n q t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (A B : Finset (Fin n)) (e : Edge n), 2 ≤ q → Disjoint A B →
    e.1.1 ∈ A → e.1.2 ∈ B → PairGapAt t α q A B e (1 - mergeLoss q)

/-- The partition `A :: B :: R` after a failed merge at the gate `e`: the two ends of `e` are taken out of `A` and `B`
and form one block. The remainders of `A` and `B` may be empty. -/
def keepGateP {n : ℕ} (e : Edge n) (A B : Finset (Fin n)) (R : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  A.erase e.1.1 :: {e.1.1, e.1.2} :: B.erase e.1.2 :: R

/-- The recursion in the last gate for a real function `K` of gate words and partitions, with the constant weight `c` of
the merged partition and `keepGateP` for a failed merge. -/
structure MergeRecC {n : ℕ} (c : ℝ) (K : List (Edge n) → List (Finset (Fin n)) → ℝ) : Prop where
  perm : ∀ l P P', ValidP P → P.Perm P' → K l P = K l P'
  inside : ∀ l P (e : Edge n) A, ValidP P → A ∈ P → e.1.1 ∈ A → e.1.2 ∈ A → K (l ++ [e]) P ≤ K l P
  merge : ∀ l (e : Edge n) A B R, ValidP (A :: B :: R) → e.1.1 ∈ A → e.1.2 ∈ B →
    K (l ++ [e]) (A :: B :: R) ≤ c * K l ((A ∪ B) :: R) + (1 - c) * K l (keepGateP e A B R)

/-- **The merge recursion for the squared norm** `procK`, with the weight `1 - mergeLoss q` of the merged partition. -/
def MergeRecursionBound : Prop :=
  ∀ (n q t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ), 2 ≤ q →
    MergeRecC (1 - mergeLoss q) (procK t α Y)

end StrongKDesign

end
