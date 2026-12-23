import StrongKDesign.Tools.ScaleChain.ClassDefs
import StrongKDesign.Tools.BellDefect.BlockFamily
import StrongKDesign.Middle.VPathExists
import StrongKDesign.Graph.Cells.GraphWindow

/-!
# One block for each edge of a connected graph

The edge blocks `blkEz`, `blkAz` of `StrongKDesign/Tools/BellDefect/BlockFamily.lean`, packed as the structure
`ScaleChain.Blocks`. They are used by all sectors in the proof of `RandomEdgeMatchedLogLog`.

## Main results

* `edgeBlocks`: for a virtual path `VP` of `G` and `1 ≤ M`, `2 M ≤ n`, blocks of at most `9 M + 1` sites such that
  each pair lies in at most `33 M²` of them.
* `exists_edgeBlocks`: on a connected graph such blocks exist, each with at least `2 M` sites.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign ScaleChain

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- An edge lies in its own block. -/
theorem self_mem_blkEz (VP : VPath (gEdges G).toList) {M : ℕ} {z : Sym2 (Fin n)} (hz : z ∈ G.edgeFinset) :
    z ∈ blkEz VP M z := by
  by_cases h : IsStar G M z
  · obtain ⟨c, y, hzy, _, hE, _⟩ := star_data (VP := VP) h
    rw [hE]
    exact Finset.mem_image.2 ⟨y, mem_chunk.2 ⟨adj_of_mem_edgeFinset (hzy ▸ hz), rfl⟩, hzy.symm⟩
  · rw [(low_data (VP := VP) h).1]
    exact Finset.mem_insert_self _ _

/-- The edge blocks of a graph with a virtual path. -/
def edgeBlocks (VP : VPath (gEdges G).toList) {M : ℕ} (hM : 1 ≤ M) (hn : 2 * M ≤ n) :
    Blocks G (9 * M + 1) (33 * M ^ 2) where
  A := blkAz VP M
  Γ := blkEz VP M
  conn g hg := connOn_blk (VP := VP) hM hn (Sum.inr ⟨g, hg⟩)
  sub g hg := blkE_subset (VP := VP) (M := M) (Sum.inr ⟨g, hg⟩)
  self _ hg := self_mem_blkEz VP hg
  card_le g hg := card_blkA_le (VP := VP) hM hn (Sum.inr ⟨g, hg⟩)
  mult_le e := by
    induction e using Sym2.ind with
    | _ a b => convert card_edgeBlocks_le (VP := VP) hM hn a b

/-- On a connected graph there are blocks of `2 M` to `9 M + 1` sites, one for each edge, such that each pair of sites
lies in at most `33 M²` of them. -/
theorem exists_edgeBlocks (hG : G.Connected) (hn2 : 2 ≤ n) {M : ℕ} (hM : 1 ≤ M) (hn : 2 * M ≤ n) :
    ∃ B : Blocks G (9 * M + 1) (33 * M ^ 2), ∀ g ∈ G.edgeFinset, 2 * M ≤ (B.A g).card := by
  obtain ⟨VP⟩ := vPath_exists hn2 (isWindow_gEdges hG)
  exact ⟨edgeBlocks VP hM hn, fun g hg => two_mul_le_card_blkA (VP := VP) hM hn (Sum.inr ⟨g, hg⟩)⟩

end StrongKDesign

end
