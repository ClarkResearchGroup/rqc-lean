import StrongKDesign.Middle.LawCERegion
import RqcLean.Entropy.Basic
import StrongKDesign.Hyp

/-!
# Block middles: shared definitions

Plan: `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`. A *block middle* is a middle segment made of two layers of block
circuits: the sites are cut into tiles arranged in a rooted tree, the block of a tile is the tile together with the
tiles of its children, and the blocks of one depth parity form one layer (they are disjoint). Each block runs a
circuit that approximates the Haar twirl on the block. The error of the segment is measured in total variation
over POVM tests on states, not in relative entropy.

## Main definitions

* `TvLe X Y δ`: every POVM test distinguishes `X` from `Y` with total variation at most `δ`.
* `ChanTvLe Φ Ψ δ`: `TvLe (Φ ρ) (Ψ ρ) δ` for every state `ρ`.
* `LocalApprox k B l δ`: in every sector `(p, p')` with `p + p' ≤ k` and for every reference, the gate list `l` is
  `δ`-close to the region twirl `regionCE B` on states.
* `TileTree n`: tiles with a parent map (`par i < i`), two alternating layers, `TileTree.block`.
* `TileTree.layerList C circ b`: the gate lists `circ i` of the blocks of layer `b`, concatenated in index order.
* `bmV n k θ = θ² / (128 k⁴ n)`: the seed accuracy and tile scale `q^{−ℓ} ≤ bmV`.
-/

open Matrix ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- Every POVM test distinguishes `X` from `Y` with total variation at most `δ`. -/
def TvLe {ι : Type*} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℂ) (δ : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (M : Ω → Matrix ι ι ℂ), (∀ o, (M o).PosSemidef) → ∑ o, M o = 1 →
    (1 / 2 : ℝ) * ∑ o, |(M o * X).trace.re - (M o * Y).trace.re| ≤ δ

/-- Two superoperators are `δ`-close on states. -/
def ChanTvLe {ι : Type*} [Fintype ι] [DecidableEq ι] (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (δ : ℝ) : Prop :=
  ∀ ρ ∈ Rqc.stateSet ι, TvLe (Φ ρ) (Ψ ρ) δ

variable {n q : ℕ}

/-- The gate list `l` approximates the region twirl on `B` to within `δ` on states, in every sector of order at
most `k` and for every reference. -/
def LocalApprox (q k : ℕ) (B : Finset (Fin n)) (l : List (Edge n)) (δ : ℝ) : Prop :=
  ∀ p p', p + p' ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α],
    ChanTvLe (chanList (q := q) p p' α l) (regionCE (q := q) p p' α B) δ

/-- A sweep of the block `B`: every gate of `T` lies in `B`, the gates connect all sites of `B`, and every gate shares
a site with at most `g` later and at most `g` earlier gates of `T` (repeats counted separately). -/
def IsBlockSweep (g : ℕ) (B : Finset (Fin n)) (T : List (Edge n)) : Prop :=
  (∀ e ∈ T, e.1.1 ∈ B ∧ e.1.2 ∈ B) ∧ (∀ x ∈ B, ∀ y ∈ B, (gateGraph T).Reachable x y) ∧
    ∀ i : Fin T.length,
      (Finset.univ.filter fun j : Fin T.length => i < j ∧ Touches (T.get i) (T.get j)).card ≤ g ∧
      (Finset.univ.filter fun j : Fin T.length => j < i ∧ Touches (T.get i) (T.get j)).card ≤ g

/-- Tiles in a rooted tree. Tile `0` is the root; every other tile has a parent of smaller index. Tiles are
pairwise disjoint and cover the sites. `layer` alternates along the tree. -/
structure TileTree (n : ℕ) where
  t : ℕ
  t_pos : 0 < t
  tile : Fin t → Finset (Fin n)
  par : Fin t → Fin t
  par_lt : ∀ i : Fin t, 0 < i.val → par i < i
  disj : ∀ i j : Fin t, i ≠ j → Disjoint (tile i) (tile j)
  cover : ∀ x : Fin n, ∃ i, x ∈ tile i
  layer : Fin t → Bool
  layer_par : ∀ i : Fin t, 0 < i.val → layer i ≠ layer (par i)

namespace TileTree

variable (C : TileTree n)

/-- The children of tile `i`. -/
def children (i : Fin C.t) : Finset (Fin C.t) :=
  Finset.univ.filter fun c => 0 < c.val ∧ C.par c = i

/-- The block of tile `i`: the tile and the tiles of its children. -/
def block (i : Fin C.t) : Finset (Fin n) :=
  C.tile i ∪ (C.children i).biUnion C.tile

/-- The gate lists of the blocks of layer `b`, concatenated in index order. -/
def layerList (circ : Fin C.t → List (Edge n)) (b : Bool) : List (Edge n) :=
  ((List.finRange C.t).filter fun i => C.layer i = b).flatMap circ

end TileTree

/-- Seed accuracy of a block middle with target `θ`: `θ² / (128 k⁴ n)`. The tile scale satisfies `q^{−ℓ} ≤ bmV`. -/
def bmV (n k : ℕ) (θ : ℝ) : ℝ := θ ^ 2 / (128 * (k : ℝ) ^ 4 * n)

end StrongKDesign
