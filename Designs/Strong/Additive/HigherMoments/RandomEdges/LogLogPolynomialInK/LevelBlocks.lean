import Designs.Graphs.PackingFamily
import Designs.Graphs.VirtualPathExists
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.Data

/-!
# Blocks cut out of trees at one cut level

At cut level `κ` the graph has a weighted packing of spanning connected lists of edges, in which an edge inside a class
has weight at most of order `1/κ`. Each list gives an order of the sites, and the order is cut into interval blocks of
between `2 M` and `9 M + 1` sites. The blocks that are not active meet an edge between two classes or fill a class,
so their total weight is at most of order `κ` times the number of classes.

## Main results

* `exists_levelBlocks`: the family of the active blocks, with weights at most `8` per pair.
* `levFam_ge`, `WLS_levFam_le_two_mul`: the combined family contains the blocks of its level, and passing to the next
  level loses at most a factor two.
* `static_c`: `κ y` is bounded by the gate entropies, the Bell defects of the blocks of the level, and an error of order
  `κ` times the number of classes.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset StrongDesign SetChain

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {a mult : ℕ}

/-- **Active blocks from a packing of trees.** -/
theorem exists_levelBlocks (hn : 2 ≤ n) (hconn : G.Connected) {c κ M K : ℕ} (hc : 1 ≤ c) (hκ : c ≤ κ)
    (hcut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card) (hM : 1 ≤ M) (ha : a = 9 * M + 1)
    (haK : a < K) (hKn : K < n) : ∃ W : WBlocks G a 8, IsLevelFamily c κ K M W := by
  sorry

open Classical in
/-- The active blocks of the family of level `l` contain the active blocks of the edges and the blocks of `W l`. -/
theorem levFam_ge (B : Blocks G a mult) (W : ℕ → WBlocks G a 8) (l : ℕ) {κ K : ℕ} {F : Finset (Fin n) → ℝ}
    (hF : ∀ A, 0 ≤ F A) (hact : ∀ i, (W l).w i ≠ 0 → Act G κ K ((W l).A i)) :
    ∑ f ∈ G.edgeFinset.filter (fun f => Act G κ K (B.A f)), F (B.A f) + ∑ i, (W l).w i * F ((W l).A i) ≤
      ∑ i ∈ univ.filter (fun i => Act G κ K ((levFam B W l).A i)), (levFam B W l).w i * F ((levFam B W l).A i) := by
  sorry

/-- Passing from the family of level `l` to that of level `l + 1`, at one cut level. -/
theorem WLS_levFam_le_two_mul {d : DC} (hd : d.Valid) (hE : (0 : ℝ) < G.edgeFinset.card) (B : Blocks G a mult)
    (W : ℕ → WBlocks G a 8) (l : ℕ) {κ K : ℕ} {mu : ℝ} (hmu : 0 ≤ mu) {σ : State (Fin n) → ℝ}
    (hσ : ∀ s, Act G κ K s.1 → 0 ≤ σ s) (m : ℕ) :
    WLS d (levFam B W l) κ K mu σ m ≤ 2 * WLS d (levFam B W (l + 1)) κ K mu σ m := by
  sorry

/-- **The global entropy at one cut level.** The coefficient of the gate entropies is `16 a'`. -/
theorem static_c {d : DC} {M : ℕ} (hd : TreeValid d M) (Y : TreeData d M G) {c K κ : ℕ} {W : WBlocks G d.a 8}
    (hW : IsLevelFamily c κ K M W) (t : ℕ) :
    κ * Y.y t ≤ 16 * d.a' * ∑ z ∈ G.edgeFinset, Y.dd t z + 2 * d.h * ∑ i, W.w i * Y.H t (W.A i) +
      2 * d.cI * d.a * (16 + 8 * (d.a : ℝ) ^ 2) * (κ * phi0 G c κ) := by
  sorry

end StrongKDesign.ScaleChain

end
