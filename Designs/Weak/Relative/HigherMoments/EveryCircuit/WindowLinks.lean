import Designs.Weak.Relative.HigherMoments.EveryCircuit.Meetings
import Designs.Weak.Relative.HigherMoments.EveryCircuit.Transport
import Designs.Weak.Relative.HigherMoments.Merging.Potential

/-!
# One window: the averaged state agrees along a tree of pairs of sites

Let `W` be a window, that is, a gate list that connects all sites, and `P` a partition of the sites into averaged
blocks. There are pairs of sites in different blocks, called links, that connect all blocks and can be divided into a
bounded number of classes, such that after the window the two blocks of each link agree on average: the product over the
links `{x, y}` of a class of `(L + V_{x,y})^τ` costs a constant factor for each block. Links of one class have no common
block. The links depend on the window and on the partition only, and all constants depend on `q` only. There is no
condition on the window besides connectedness: gates can be repeated, and their order and number are arbitrary.

## Main definitions and results

* `LinkFamily P Λ`: the list `Λ` of classes of links connects the nonempty blocks of `P`.
* `linkWeight q t α L τ c`: the product over the links of the class `c`.
* `OneWindowBound q L a τ C m`: the statement for all windows and partitions, with at most `m` classes.
* **`oneWindowBound`** (Proposition B), with the constants `windowL q`, `windowA q`, `windowTau q`, `windowC q` and
  `windowClasses q`. The values of the constants are still open.

The hypothesis `FineBound potPhi t a b Y` says that the squared norm of `Y` after the averages over the blocks of a
partition `P'` is at most `exp (b + a potPhi P')`, for every partition `P'`. So the conclusion replaces the operator
inequality `W* E_P (linkWeight) E_P W ≤ ∑ᵢ wᵢ E_(Pᵢ)` with `∑ᵢ wᵢ exp (a potPhi Pᵢ) ≤ exp (C N)`, and this is the only
form in which it is used.

The links are pairs of single sites and not pairs of blocks. On a state that is averaged over the blocks a site sees
what its block sees (`OneSite.lean`), and the growth of a union of blocks along a link needs only the two sites
(`exists_mean_regionLog_le`).
-/

open Matrix
open scoped InnerProductSpace

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (shiftRpow vecE)

variable {n : ℕ}

/-- **Links.** `Λ` is a list of classes, each of which is a list of pairs of sites. The two sites of a link are in
different blocks of `P`, links of one class have no common block, and all links together connect the nonempty blocks. -/
structure LinkFamily (P : List (Finset (Fin n))) (Λ : List (List (Edge n))) : Prop where
  separated : ∀ c ∈ Λ, ∀ l ∈ c, ∀ B ∈ P, ¬(l.1.1 ∈ B ∧ l.1.2 ∈ B)
  disjoint : ∀ c ∈ Λ, c.Pairwise fun l l' => ∀ B ∈ P, ¬((l.1.1 ∈ B ∨ l.1.2 ∈ B) ∧ (l'.1.1 ∈ B ∨ l'.1.2 ∈ B))
  connected : ∀ A ∈ P, ∀ B ∈ P, A.Nonempty → B.Nonempty →
    Relation.ReflTransGen (fun A' B' => A' ∈ P ∧ B' ∈ P ∧
      ∃ c ∈ Λ, ∃ l ∈ c, l.1.1 ∈ A' ∧ l.1.2 ∈ B' ∨ l.1.2 ∈ A' ∧ l.1.1 ∈ B') A B

/-- The product over the links `{x, y}` of a class of `(L + V_{x,y})^τ`. The factors commute for disjoint links. -/
def linkWeight (q t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (L τ : ℝ) (c : List (Edge n)) :
    OpSpace n q t α →L[ℂ] OpSpace n q t α :=
  (c.map fun l => shiftRpow L (regionV q t α {l.1.1, l.1.2}) τ).prod

/-- **The bound for one window.** For every window `W` and every partition `P` there are links in at most `m` classes
such that the mean value of the product of each class in the state after the window and the averages over the blocks
costs at most `exp (C N)`, where `N` is the number of blocks. -/
def OneWindowBound (q : ℕ) (L a τ C : ℝ) (m : ℕ) : Prop :=
  ∀ {n : ℕ} (W : List (Edge n)), IsWindow W → ∀ P : List (Finset (Fin n)), ValidP P →
    ∃ Λ : List (List (Edge n)), Λ.length ≤ m ∧ LinkFamily P Λ ∧
      ∀ c ∈ Λ, ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α]
        (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (b : ℝ), FineBound potPhi t a b Y →
          (⟪vecE (partCE t α P (chanList t 0 α W Y)),
            linkWeight q t α L τ c (vecE (partCE t α P (chanList t 0 α W Y)))⟫_ℂ).re ≤ Real.exp (b + C * nBlocks P)

/-! ### The constants

They are to be replaced by closed formulas in `q` when Proposition B is proved. Everything that follows from Proposition
B uses only the properties in `oneWindowBound`. -/

/-- The number that is added to the Casimir operators: the constant of the bound for the average over one gate. -/
def windowL (q : ℕ) : ℝ := sorry

/-- The weight of the potential in the hypothesis on the state before the window. -/
def windowA (q : ℕ) : ℝ := sorry

/-- The exponent of the links. -/
def windowTau (q : ℕ) : ℝ := sorry

/-- The price of one block. -/
def windowC (q : ℕ) : ℝ := sorry

/-- The number of classes of links. -/
def windowClasses (q : ℕ) : ℕ := sorry

/-- **Proposition B: the bound holds for every window**, with constants that depend on `q` only. -/
theorem oneWindowBound {q : ℕ} (hq : 2 ≤ q) : 1 ≤ windowL q ∧ GateAverageBound q (1 / 10) (windowL q) 0 1 ∧
    0 < windowA q ∧ windowA q ≤ 1 ∧ 0 < windowTau q ∧ windowTau q ≤ 1 ∧ 0 ≤ windowC q ∧
      OneWindowBound q (windowL q) (windowA q) (windowTau q) (windowC q) (windowClasses q) := by
  sorry

end StrongKDesign

end
