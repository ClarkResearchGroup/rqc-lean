import Designs.Graphs.CutClassDefs

/-!
# Weighted families of blocks

A block is a connected set of edges of a graph together with its set of endpoints. `Blocks` (`CutClassDefs.lean`) has
one block for every edge. `WBlocks G a ℓ` is a finite family of blocks of at most `a` sites with nonnegative weights,
such that the blocks that contain a given pair have total weight at most `ℓ` (the load).

## Main definitions

* `WBlocks`; `Blocks.toW`: the blocks of all edges, with weight one.
* `WBlocks.mono`, `WBlocks.scale`, `WBlocks.sum`: a larger load, weights multiplied by a number, two families together.
* `treeSum W l`: half of `treeSum W (l - 1)` together with `W l`. If every `W l` has load `8`, all of them have load
  `16`.
* `levFam B W l`: the blocks of `B` together with `treeSum W l`.

The operations contain the proofs of their loads; there are no other theorems here.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset SetChain

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A finite family of blocks of sites and edges of `G` with nonnegative weights. Every pair of sites lies in blocks of
total weight at most `ℓ`. -/
structure WBlocks (a : ℕ) (ℓ : ℝ) where
  /-- The index set of the family. -/
  ι : Type
  /-- The family is finite. -/
  [fin : Fintype ι]
  /-- The weight of a block. -/
  w : ι → ℝ
  /-- The sites of a block. -/
  A : ι → Finset V
  /-- The edges of a block. -/
  Γ : ι → Finset (Sym2 V)
  w_nonneg : ∀ i, 0 ≤ w i
  /-- `Γ i` is connected and `A i` is its set of endpoints. -/
  conn : ∀ i, ConnOn (Γ i) (A i)
  /-- Blocks consist of edges of `G`. -/
  sub : ∀ i, (↑(Γ i) : Set (Sym2 V)) ⊆ G.edgeSet
  /-- Every block has an edge. -/
  ne : ∀ i, (Γ i).Nonempty
  /-- Blocks have at most `a` sites. -/
  card_le : ∀ i, (A i).card ≤ a
  /-- The blocks that contain a given pair have total weight at most `ℓ`. -/
  load : ∀ e : Sym2 V, ∑ i, (if e ∈ Γ i then w i else 0) ≤ ℓ

attribute [instance] WBlocks.fin

variable {G} {a mult : ℕ} {ℓ ℓ' ℓ₁ ℓ₂ : ℝ}

/-- The blocks of all edges, each with weight one. -/
def Blocks.toW (B : Blocks G a mult) : WBlocks G a mult where
  ι := {f : Sym2 V // f ∈ G.edgeFinset}
  w _ := 1
  A f := B.A f.1
  Γ f := B.Γ f.1
  w_nonneg _ := zero_le_one
  conn f := B.conn f.1 f.2
  sub f := B.sub f.1 f.2
  ne f := ⟨f.1, B.self f.1 f.2⟩
  card_le f := B.card_le f.1 f.2
  load e := by
    refine le_of_eq_of_le (Finset.sum_coe_sort G.edgeFinset fun f => if e ∈ B.Γ f then (1 : ℝ) else 0) ?_
    rw [Finset.sum_boole]
    exact_mod_cast B.mult_le e

/-- The same family with a larger bound on the load. -/
def WBlocks.mono (W : WBlocks G a ℓ) (h : ℓ ≤ ℓ') : WBlocks G a ℓ' where
  ι := W.ι
  w := W.w
  A := W.A
  Γ := W.Γ
  w_nonneg := W.w_nonneg
  conn := W.conn
  sub := W.sub
  ne := W.ne
  card_le := W.card_le
  load e := (W.load e).trans h

/-- All weights multiplied by `x ≥ 0`. -/
def WBlocks.scale (W : WBlocks G a ℓ) {x : ℝ} (hx : 0 ≤ x) : WBlocks G a (x * ℓ) where
  ι := W.ι
  w i := x * W.w i
  A := W.A
  Γ := W.Γ
  w_nonneg i := mul_nonneg hx (W.w_nonneg i)
  conn := W.conn
  sub := W.sub
  ne := W.ne
  card_le := W.card_le
  load e := by
    have h : ∑ i, (if e ∈ W.Γ i then x * W.w i else 0) = x * ∑ i, (if e ∈ W.Γ i then W.w i else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    exact h.le.trans (mul_le_mul_of_nonneg_left (W.load e) hx)

/-- Two families together. -/
def WBlocks.sum (W₁ : WBlocks G a ℓ₁) (W₂ : WBlocks G a ℓ₂) : WBlocks G a (ℓ₁ + ℓ₂) where
  ι := W₁.ι ⊕ W₂.ι
  w := Sum.elim W₁.w W₂.w
  A := Sum.elim W₁.A W₂.A
  Γ := Sum.elim W₁.Γ W₂.Γ
  w_nonneg := by rintro (i | i); exacts [W₁.w_nonneg i, W₂.w_nonneg i]
  conn := by rintro (i | i); exacts [W₁.conn i, W₂.conn i]
  sub := by rintro (i | i); exacts [W₁.sub i, W₂.sub i]
  ne := by rintro (i | i); exacts [W₁.ne i, W₂.ne i]
  card_le := by rintro (i | i); exacts [W₁.card_le i, W₂.card_le i]
  load e := by
    rw [Fintype.sum_sum_type]
    exact add_le_add (W₁.load e) (W₂.load e)

/-- Half of the family of the previous levels together with the blocks of level `l`. -/
def treeSum (W : ℕ → WBlocks G a 8) : ℕ → WBlocks G a 16
  | 0 => (W 0).mono (by norm_num)
  | l + 1 => (((treeSum W l).scale (x := 1 / 2) (by norm_num)).sum (W (l + 1))).mono (by norm_num)

/-- The family of level `l`: the blocks of all edges together with `treeSum W l`. -/
def levFam (B : Blocks G a mult) (W : ℕ → WBlocks G a 8) (l : ℕ) : WBlocks G a ((mult : ℝ) + 16) :=
  B.toW.sum (treeSum W l)

end StrongKDesign.ScaleChain

end
