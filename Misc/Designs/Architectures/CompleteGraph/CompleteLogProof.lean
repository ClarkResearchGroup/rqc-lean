import Misc.Designs.Architectures.Expander.ExpanderLogProof
import Misc.Designs.Architectures.CompleteGraph.CompleteLogStatement
import Misc.Designs.Architectures.CompleteGraph.Seed
import Misc.Designs.Architectures.CompleteGraph.PathCover
import Misc.Designs.StrongKDesign.Middle.PathGapPos
import Misc.Designs.Architectures.Expander.BlockMiddle.Assembly
import Misc.Designs.Architectures.Expander.ExpanderLogStatement
import Misc.Designs.StrongKDesign.LadderStatement

/-!
# Strong `k`-designs in single-logarithmic depth on the complete graph: proof

Proof of `CompleteKDesignLogGap` (`Misc/Designs/Architectures/CompleteGraph/CompleteLogStatement.lean`). With
`θ = kTheta 136 ε k` and `v = elV n k θ`: the seed `exists_completeSeed` has `s₂ ≤ v` and `m ≤ v`, and `v ≤ ε₂`
since `θ² = 34 ε₂` (`kTheta_facts`, `Misc/Designs/Architectures/Expander/ExpanderLogProof.lean`). The middle is the
block middle of the path tile tree `pathTileTree` with tiles of `ℓ = elEll n q k θ` sites and `elSweeps` sweeps per
block
(`tileMiddle`), or a single block of all sites if `n < ℓ` (`singleMiddle`). `ladder_layers` assembles `k − 1` seeds
and `k − 2` middles.

## Main results

* `isMatchingLayer_top`, `mem_pathPair`: the two halves of a path sweep are matching layers of `K_n`.
* **`completeKDesignLogGap : CompleteKDesignLogGap`**.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-! ## The complete graph -/

theorem isMatchingLayer_top {l : List (Edge n)} (h : l.Pairwise fun e f => ¬ Touches e f) :
    IsMatchingLayer ⊤ l :=
  ⟨fun e _ => (SimpleGraph.top_adj _ _).2 e.2, h⟩

theorem flatten_pathPair (n a b : ℕ) : [pathEven n a b, pathOdd n a b].flatten = pathSweep n a b := by
  simp [pathSweep]

theorem mem_pathPair {a b : ℕ} {L : List (Edge n)} (hL : L ∈ [pathEven n a b, pathOdd n a b]) :
    IsMatchingLayer ⊤ L := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl
  · exact isMatchingLayer_top (pathEven_pairwise a b)
  · exact isMatchingLayer_top (pathOdd_pairwise a b)

/-- **Theorem 1.1 on the complete graph, `k ≥ 3`.** -/
theorem completeKDesignLogGap : CompleteKDesignLogGap := by
  intro n q k ε hn hq hk hε0 hε1
  have hΔ : 0 < pathGap q k := pathGap_pos hq (by omega)
  have : NeZero q := ⟨by omega⟩
  obtain ⟨hθ0, hθ2, hvE⟩ := kTheta_facts hk hε0 hε1
  have hv0 : 0 < elV n k (kTheta 136 ε k) := elV_pos (by omega) (by omega) hθ0
  have hv1 : elV n k (kTheta 136 ε k) ≤ 1 := elV_le_one (by omega) (by omega) hθ0 hθ2
  obtain ⟨S, hSlen, hSpw, hS2, hSm⟩ := exists_completeSeed (q := q) hq hn hv0 hv1
  have hSmatch : ∀ L ∈ S, IsMatchingLayer ⊤ L := fun L hL => isMatchingLayer_top (hSpw L hL)
  have hSlen' : S.length ≤ knSeedDepth n q (elV n k (kTheta 136 ε k)) := hSlen
  have hℓ2 : 2 ≤ elEll n q k (kTheta 136 ε k) := le_max_left _ _
  have hδ : kTheta 136 ε k / (4 * (k + 1) * n) ≤ kTheta 136 ε k := by
    refine div_le_self hθ0.le ?_
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have : (0 : ℝ) ≤ k := by positivity
    nlinarith
  set s := elSweeps n q k (3 * elEll n q k (kTheta 136 ε k)) 2 (pathGap q k) (kTheta 136 ε k) with hsdef
  have hmid : ∃ M : List (List (Edge n)), M.length ≤ 2 * (s * 2) ∧ (∀ L ∈ M, IsMatchingLayer ⊤ L) ∧
      (∀ {a : ℕ} (W : Fin a → Edge n), MErrLe (q := q) W (bmV n k (kTheta 136 ε k)) →
        AFwdLe (lawAvg (q := q) (cat W M.flatten.get)) k (kTheta 136 ε k)) ∧
      (∀ {a : ℕ} (W : Fin a → Edge n), MErrLe (q := q) W (bmV n k (kTheta 136 ε k)) →
        AFwdLe (lawInvAvg (q := q) (cat M.flatten.get W)) k (kTheta 136 ε k)) := by
    by_cases hℓn : elEll n q k (kTheta 136 ε k) ≤ n
    · have hiv := fun i => pathTileTree_block_interval (n := n) hℓ2 i
      choose a b hb hblk hab3 hab2 using hiv
      have hcard : ∀ i, 2 ≤ (ivl n (a i) (b i)).card ∧ (ivl n (a i) (b i)).card ≤ 3 * elEll n q k (kTheta 136 ε k) :=
        fun i => by rw [card_ivl (hb i)]; exact ⟨hab2 i hn, hab3 i⟩
      refine tileMiddle hq (by omega) hn hθ0 hθ2 ⊤ (pathTileTree n (elEll n q k (kTheta 136 ε k))) _
        (pathTileTree_tile_card_ge (by omega) hℓn) (inv_qpow_elEll_le hq hv0) 2 s
        (fun i => [pathEven n (a i) (b i), pathOdd n (a i) (b i)]) (fun i => rfl) ?_ ?_ ?_ ?_
      · intro i L hL
        exact mem_pathPair hL
      · intro i e he
        rw [flatten_pathPair] at he
        rw [hblk i]
        exact (pathSweep_isBlockSweep (hb i)).1 e he
      · intro i
        rw [flatten_pathPair, hblk i]
        exact localApprox_elSweeps hq (by omega) hΔ (pathGapGe_pathGap q k) (by norm_num) hθ0 _ (hcard i).1
          (hcard i).2 _ (pathSweep_isBlockSweep (hb i))
      · intro i
        rw [flatten_pathPair, hblk i]
        exact localApprox_elSweeps hq (by omega) hΔ (pathGapGe_pathGap q k) (by norm_num) hθ0 _ (hcard i).1
          (hcard i).2 _ (pathSweep_reverse_isBlockSweep (hb i))
    · have hu : (Finset.univ : Finset (Fin n)) = ivl n 0 n := by
        ext x; simp [mem_ivl]
      have hcard : 2 ≤ (ivl n 0 n).card ∧ (ivl n 0 n).card ≤ 3 * elEll n q k (kTheta 136 ε k) := by
        rw [card_ivl le_rfl]; omega
      refine singleMiddle ⊤ hδ 2 s [pathEven n 0 n, pathOdd n 0 n] rfl (fun L hL => mem_pathPair hL) ?_ ?_
      · rw [flatten_pathPair, hu]
        exact localApprox_elSweeps hq (by omega) hΔ (pathGapGe_pathGap q k) (by norm_num) hθ0 _ hcard.1 hcard.2 _
          (pathSweep_isBlockSweep le_rfl)
      · rw [flatten_pathPair, hu]
        exact localApprox_elSweeps hq (by omega) hΔ (pathGapGe_pathGap q k) (by norm_num) hθ0 _ hcard.1 hcard.2 _
          (pathSweep_reverse_isBlockSweep le_rfl)
  obtain ⟨M, hMlen, hMmatch, hfwd, hinv⟩ := hmid
  obtain ⟨layers, h1, h2, h3⟩ := ladder_layers ⊤ hk hε0 hε1 S M hSmatch hMmatch
    (sErrLe_mono hS2 (hvE n (by omega))) (hfwd _ hSm) (hinv _ hSm) hSlen' hMlen
  refine ⟨layers, h1, h2.trans (le_of_eq ?_), h3⟩
  unfold knDepth
  ring

end StrongKDesign
