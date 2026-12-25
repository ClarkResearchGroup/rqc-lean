import Misc.Designs.Architectures.Expander.BlockSweep
import Architectures.Expander.Quotient
import Architectures.Expander.Tiles
import Misc.Designs.Architectures.Expander.ExpanderLogStatement
import Misc.Designs.Architectures.Expander.Quotient
import Misc.Designs.Architectures.Expander.WinStatement
import Misc.Designs.StrongKDesign.Graph.Expander.Sweep

/-!
# A bounded-degree expander as a tree of tiles with block sweeps

Plan: `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`, Lemma 2.1 of the expander note. A connected graph `G` of maximum degree
`≤ D` with edge expansion `h` is cut into connected tiles of size between `ℓ` and `(D + 1) ℓ` (`exists_tiles`). The
quotient graph satisfies Win's component condition (`quotGraph_compCount`), so, given Win's theorem as the hypothesis
`WinSpanningTree`, it has a spanning tree of maximum degree `≤ expR D h`. The tiles are relabelled by increasing depth
in that tree to form a `TileTree`. Each block (a tile and the tiles of its children) is connected in `G` and carries a
sweep made of at most `2D − 1` matching layers of edges of `G` (`exists_blockSweep_layers`).

## Main results

* `exists_expanderTileTree`: a `TileTree n` whose tiles have at least `ℓ` sites, whose blocks have at most
  `(expR D h + 1) (D + 1) ℓ` sites, and whose every block has matching layers whose concatenation, and its reversal,
  is an `IsBlockSweep (2D − 2)`.
* `TileTree.block_eq_univ_of_t_one`: in a tree with one tile the block is all of `Fin n`.
* `connIn_union`: a connected set together with connected sets adjacent to it is connected.
-/

noncomputable section

namespace StrongKDesign

open Classical StrongDesign

variable {n : ℕ}

/-- In a one-tile tree the block of the tile is all sites. -/
theorem TileTree.block_eq_univ_of_t_one (C : TileTree n) (h1 : C.t = 1) (i : Fin C.t) :
    C.block i = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true]
  have hch : C.children i = ∅ := by
    ext c
    simp only [TileTree.children, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hc
    have := c.isLt
    omega
  obtain ⟨j, hj⟩ := C.cover x
  have hji : j = i := by
    apply Fin.ext
    have := j.isLt; have := i.isLt; omega
  rw [TileTree.block, hch]
  simpa [hji] using hj

/-- A connected set together with connected sets each adjacent to it is connected. -/
theorem connIn_union {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {ι : Type*} (cs : Finset ι)
    (B : ι → Finset (Fin n)) {a0 : Fin n} (ha0 : a0 ∈ A) (hA : ConnIn G A) (hB : ∀ c ∈ cs, ConnIn G (B c))
    (hadj : ∀ c ∈ cs, ∃ x ∈ A, ∃ y ∈ B c, G.Adj x y) : ConnIn G (A ∪ cs.biUnion B) := by
  have hmono : ∀ A' ⊆ A ∪ cs.biUnion B, restrG G A' ≤ restrG G (A ∪ cs.biUnion B) :=
    fun A' hsub x y hxy => ⟨hsub hxy.1, hsub hxy.2.1, hxy.2.2⟩
  have hAU : A ⊆ A ∪ cs.biUnion B := Finset.subset_union_left
  have hBU : ∀ c ∈ cs, B c ⊆ A ∪ cs.biUnion B := fun c hc =>
    (Finset.subset_biUnion_of_mem B hc).trans Finset.subset_union_right
  have toA : ∀ z ∈ A ∪ cs.biUnion B, (restrG G (A ∪ cs.biUnion B)).Reachable z a0 := by
    intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · exact ((hA z hz a0 ha0).mono (hmono A hAU))
    · obtain ⟨c, hc, hzc⟩ := Finset.mem_biUnion.1 hz
      obtain ⟨x, hx, y, hy, hxy⟩ := hadj c hc
      have h1 := ((hB c hc z hzc y hy).mono (hmono _ (hBU c hc)))
      have h2 : (restrG G (A ∪ cs.biUnion B)).Reachable y x :=
        SimpleGraph.Adj.reachable (show (restrG G (A ∪ cs.biUnion B)).Adj y x from
          ⟨hBU c hc hy, hAU hx, hxy.symm⟩)
      exact h1.trans (h2.trans ((hA x hx a0 ha0).mono (hmono A hAU)))
  intro x hx y hy
  exact (toA x hx).trans (toA y hy).symm

/-- **Lemma 2.1 (tile tree of a bounded-degree expander).** -/
theorem exists_expanderTileTree (hWin : WinSpanningTree) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) {D : ℕ} (hD2 : 2 ≤ D) (hD : DegLe G D) {h : ℝ} (hh : 0 < h)
    (hexp : EdgeExpansion G h) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) :
    ∃ C : TileTree n, (∀ i, ℓ ≤ (C.tile i).card) ∧
      (∀ i, (C.block i).card ≤ (expR D h + 1) * (D + 1) * ℓ) ∧
      ∀ i, ∃ layers : List (List (Edge n)), layers.length ≤ 2 * D - 1 ∧
        (∀ L ∈ layers, L.Pairwise fun e f => ¬ Touches e f) ∧ (∀ L ∈ layers, ∀ e ∈ L, G.Adj e.1.1 e.1.2) ∧
        IsBlockSweep (2 * D - 2) (C.block i) layers.flatten ∧
        IsBlockSweep (2 * D - 2) (C.block i) layers.flatten.reverse := by
  obtain ⟨t, V, hVc, hlo, hhi, hdisj, hcov⟩ := exists_tiles hconn hD hℓ1 hℓn
  have hne : ∀ i, (V i).Nonempty := fun i => Finset.card_pos.1 (by have := hlo i; omega)
  have hH := quotGraph_connected hconn hdisj hne hcov
  have hR2 : 2 ≤ expR D h := by unfold expR; omega
  obtain ⟨T, hTH, hTtree, hTdeg⟩ := hWin t (expR D h) (quotGraph G V) hR2 hH
    (fun S => quotGraph_compCount hD hh hexp hℓ1 hdisj hcov hlo hhi S)
  obtain ⟨r0⟩ := hTtree.connected.nonempty
  have hpos : 0 < t := Fin.pos r0
  obtain ⟨par, dep, ht, hadj⟩ := Rqc.exists_rootedTree hTtree.connected r0
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin t), Monotone (dep ∘ σ) := ⟨Tuple.sort dep, Tuple.monotone_sort dep⟩
  have hmin : ∀ x, dep r0 ≤ dep x := fun x => ht.dep_le_of_isDesc (exists_iter_root ht x)
  let i0 : Fin t := ⟨0, hpos⟩
  have hσ0 : σ i0 = r0 := by
    by_contra hne0
    have h1 := ht.dep_par _ hne0
    have h2 := hmin (par (σ i0))
    have h3 : dep (σ i0) ≤ dep r0 := by
      have := hσ (show i0 ≤ σ.symm r0 from Fin.le_def.2 (Nat.zero_le _))
      simpa using this
    omega
  have hnr : ∀ i : Fin t, 0 < i.val → σ i ≠ r0 := by
    intro i hi hr
    have : i = i0 := σ.injective (hr.trans hσ0.symm)
    rw [this] at hi
    exact absurd hi (by simp [i0])
  have hpar' : ∀ i, σ (σ.symm (par (σ i))) = par (σ i) := fun i => σ.apply_symm_apply _
  have hparlt : ∀ i : Fin t, 0 < i.val → σ.symm (par (σ i)) < i := by
    intro i hi
    by_contra hnl
    have hle : i ≤ σ.symm (par (σ i)) := not_lt.1 hnl
    have h1 := hσ hle
    simp only [Function.comp, hpar'] at h1
    have := ht.dep_par _ (hnr i hi)
    omega
  have hlayer : ∀ i : Fin t, 0 < i.val →
      decide (dep (σ i) % 2 = 1) ≠ decide (dep (σ (σ.symm (par (σ i)))) % 2 = 1) := by
    intro i hi
    rw [hpar']
    have := ht.dep_par _ (hnr i hi)
    simp only [ne_eq, decide_eq_decide]
    omega
  let C : TileTree n :=
    { t := t
      t_pos := hpos
      tile := fun i => V (σ i)
      par := fun i => σ.symm (par (σ i))
      par_lt := hparlt
      disj := fun i j hij => hdisj _ _ (σ.injective.ne hij)
      cover := fun x => by
        obtain ⟨i, hi⟩ := hcov x
        exact ⟨σ.symm i, by simpa using hi⟩
      layer := fun i => decide (dep (σ i) % 2 = 1)
      layer_par := hlayer }
  have hchildAdj : ∀ (i c : Fin t), c ∈ C.children i → T.Adj (σ i) (σ c) := by
    intro i c hc
    simp only [TileTree.children, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨hc0, hci⟩ := hc
    have h1 := hadj _ (hnr c hc0)
    have h2 : par (σ c) = σ i := by
      rw [← hpar' c]; exact congrArg σ hci
    rw [h2] at h1
    exact h1.symm
  have hchild : ∀ i : Fin t, (C.children i).card ≤ expR D h := by
    intro i
    refine le_trans (Finset.card_le_card_of_injOn (fun c => σ c) ?_ σ.injective.injOn) (hTdeg (σ i))
    intro c hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hchildAdj i c hc
  have hblockConn : ∀ i : Fin t, ConnIn G (C.block i) := by
    intro i
    obtain ⟨a0, ha0⟩ := hne (σ i)
    exact connIn_union (A := C.tile i) (C.children i) C.tile (a0 := a0) ha0 (hVc (σ i))
      (fun c _ => hVc (σ c)) (fun c hc => by
        have := hTH (hchildAdj i c hc)
        exact this.2)
  refine ⟨C, fun i => hlo (σ i), ?_, fun i => ?_⟩
  · intro i
    have e : (expR D h + 1) * (D + 1) * ℓ = (D + 1) * ℓ + expR D h * ((D + 1) * ℓ) := by ring
    rw [e]
    calc (C.block i).card ≤ (C.tile i).card + ((C.children i).biUnion C.tile).card :=
          Finset.card_union_le _ _
      _ ≤ (D + 1) * ℓ + (C.children i).card * ((D + 1) * ℓ) := by
          refine add_le_add (hhi _) (Finset.card_biUnion_le.trans ?_)
          refine (Finset.sum_le_card_nsmul _ _ ((D + 1) * ℓ) (fun c _ => hhi _)).trans ?_
          rw [smul_eq_mul]
      _ ≤ (D + 1) * ℓ + expR D h * ((D + 1) * ℓ) := by
          have := Nat.mul_le_mul_right ((D + 1) * ℓ) (hchild i)
          omega
  · exact exists_blockSweep_layers hD2 hD (hblockConn i)

end StrongKDesign
