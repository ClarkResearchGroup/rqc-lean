import Designs.Weak.Relative.HigherMoments.EveryCircuit.Reading
import Designs.Weak.Relative.HigherMoments.EveryCircuit.ReadingFactors
import Designs.Weak.Relative.HigherMoments.OneCopy.PartitionOperators

/-!
# The weight of a reading

In the proof that the instructions of `Instructions.lean` are sound, a state of the reading and a partition into
averaged blocks have a weight: a product of powers of `L + V`, one for each factor in `readFactors`
(`ReadingFactors.lean`). This file contains the definitions and the invariants of a partition.

## Main definitions

* `blockOf P x`: the block of `x` in the partition `P`.
* `regionOps`: the product of `(L + V_S)^r` over a list of sets and exponents.
* `regionsAt P F`: the sets and exponents for a list `F` of pairs, where each site is replaced by its block.
* **`stateOp q t α L P G`**: the averages over the blocks of `P` times the product for `G`.
* **`readValue`**: the mean value of `stateOp` for a reading and a partition.
* **`ReadInv P s`**: the invariants of the partition `P` in the state `s`.
-/

open Matrix
open scoped InnerProductSpace

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (shiftRpow vecE)

variable {n : ℕ}

/-- The block of the site `x` in the partition `P`. -/
def blockOf (P : List (Finset (Fin n))) (x : Fin n) : Finset (Fin n) := (P.find? fun A => decide (x ∈ A)).getD ∅

/-- Each site is replaced by its block. -/
def regionsAt (P : List (Finset (Fin n))) (F : List (Factor n)) : List (Finset (Fin n) × ℝ) :=
  F.map fun f => (blockOf P f.1 ∪ blockOf P f.2.1, f.2.2)

/-- The product of `(L + V_S)^r` over the pairs `(S, r)` of a list. The factors commute for disjoint sets. -/
def regionOps (q t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (L : ℝ) (G : List (Finset (Fin n) × ℝ)) :
    OpSpace n q t α →L[ℂ] OpSpace n q t α :=
  (G.map fun g => shiftRpow L (regionV q t α g.1) g.2).prod

/-- The averages over the blocks of `P`, times the product of the powers of `G`. -/
def stateOp (q t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (L : ℝ) (P : List (Finset (Fin n)))
    (G : List (Finset (Fin n) × ℝ)) : OpSpace n q t α →L[ℂ] OpSpace n q t α := partOp q t α P * regionOps q t α L G

/-- **The weight of a reading**: the mean value of the product of all factors in the vector `X`, after the averages over
the blocks of `P`. -/
def readValue (q t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (L τ σ c : ℝ) (P : List (Finset (Fin n)))
    (T : List (Thread n)) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : ℝ :=
  (⟪vecE X, stateOp q t α L P (regionsAt P (readFactors τ σ c T)) (vecE X)⟫_ℂ).re

/-- **The invariants** of the partition `P` in the state `s` of a reading. -/
structure ReadInv (P : List (Finset (Fin n))) (s : Reading n) : Prop where
  valid : ValidP P
  /-- all sites of the threads are different -/
  nodup : (threadSites s.threads).Nodup
  /-- each thread has an even number of sites -/
  even : EvenThreads s.threads
  /-- a thread has at most three meetings -/
  level : ∀ θ ∈ s.threads, θ.level ≤ 3
  /-- the moving site is on a thread -/
  moving : ∀ x, s.moving = some x → x ∈ threadSites s.threads
  /-- a site that rests is a block -/
  rest : ∀ x ∈ threadSites s.threads, s.moving ≠ some x → {x} ∈ P
  /-- the two sites of the last gate are in one block -/
  joined : ∀ e, s.joined = some e → ∃ B ∈ P, e.1.1 ∈ B ∧ e.1.2 ∈ B

end StrongKDesign

end
