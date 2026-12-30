import Designs.Weak.Relative.HigherMoments.EveryCircuit.Reading
import Designs.Weak.Relative.HigherMoments.OneCopy.PartitionOperators

/-!
# The weight of a reading

In the proof that the instructions of `Instructions.lean` are sound, a state of the reading and a partition into
averaged blocks have a weight: a product of powers of `L + V`, one for the first and the last site of each thread, and
one for each pair of sites between which the path of the thread is already read. This file contains the definitions and
the invariants of a partition.

## Main definitions

* `blockOf P x`: the block of `x` in the partition `P`.
* `Thread.factors`: the pairs of sites of a thread with their exponents: `τ` for the first and the last site,
  `-(σ c^l)` for the pairs between them, where `l` is the level.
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

/-- The consecutive pairs of a list. A last element without a partner is left out. -/
def pairsOf {β : Type*} : List β → List (β × β)
  | x :: y :: w => (x, y) :: pairsOf w
  | _ => []

/-- The pairs of sites of a thread with their exponents: `τ` for the first and the last site, and `-(σ c ^ level)` for
the second and the third site, the fourth and the fifth one, and so on. -/
def Thread.factors (σ τ c : ℝ) (θ : Thread n) : List ((Fin n × Fin n) × ℝ) :=
  match θ.sites with
  | [] => []
  | x :: w => ((x, w.getLastD x), τ) :: (pairsOf w).map fun p => (p, -(σ * c ^ θ.level))

/-- The pairs of all threads with their exponents. -/
def readFactors (σ τ c : ℝ) (T : List (Thread n)) : List ((Fin n × Fin n) × ℝ) := T.flatMap (Thread.factors σ τ c)

/-- Each site is replaced by its block. -/
def regionsAt (P : List (Finset (Fin n))) (F : List ((Fin n × Fin n) × ℝ)) : List (Finset (Fin n) × ℝ) :=
  F.map fun p => (blockOf P p.1.1 ∪ blockOf P p.1.2, p.2)

/-- The product of `(L + V_S)^r` over the pairs `(S, r)` of a list. The factors commute for disjoint sets. -/
def regionOps (q t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (L : ℝ) (G : List (Finset (Fin n) × ℝ)) :
    OpSpace n q t α →L[ℂ] OpSpace n q t α :=
  (G.map fun g => shiftRpow L (regionV q t α g.1) g.2).prod

/-- The averages over the blocks of `P`, times the product of the powers of `G`. -/
def stateOp (q t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (L : ℝ) (P : List (Finset (Fin n)))
    (G : List (Finset (Fin n) × ℝ)) : OpSpace n q t α →L[ℂ] OpSpace n q t α := partOp q t α P * regionOps q t α L G

/-- **The weight of a reading**: the mean value of the product of all factors in the vector `X`, after the averages over
the blocks of `P`. -/
def readValue (q t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (L σ τ c : ℝ) (P : List (Finset (Fin n)))
    (T : List (Thread n)) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : ℝ :=
  (⟪vecE X, stateOp q t α L P (regionsAt P (readFactors σ τ c T)) (vecE X)⟫_ℂ).re

/-- **The invariants** of the partition `P` in the state `s` of a reading. -/
structure ReadInv (P : List (Finset (Fin n))) (s : Reading n) : Prop where
  valid : ValidP P
  /-- all sites of the threads are different -/
  nodup : (threadSites s.threads).Nodup
  /-- each thread has an even number of sites -/
  even : ∀ θ ∈ s.threads, Even θ.sites.length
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
