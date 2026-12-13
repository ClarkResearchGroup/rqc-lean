import StrongKDesign.Graph.ExpanderSingleLogStatement
import StrongKDesign.Graph.Expander.Sweep
import StrongKDesign.Graph.Expander.WallMatching
import StrongKDesign.Graph.Rows.Expander
import StrongKDesign.Middle.ArbReverse
import StrongKDesign.Middle.ArbRoute

/-!
# Graph windows of a bounded-degree expander

A graph window `GraphWin G g B` (`StrongKDesign/ExpanderSingleLogStatement.lean`) is a `g`-sweep `B` in which every
edge of `G` is a gate, in either orientation. This file bridges the Statement-file graph conditions `MaxDegLe`,
`EdgeExpansionGe` to `DegLe`, `EdgeExpansion` of `StrongKDesign/Expander/`, and proves the facts about graph windows
used by the single-log expander theorem: they are closed under reversal, their gate sum dominates the edge sum, and
(Lemma 16) every graph window is an `ExpanderSweep` with wall-cost expansion `h / (2 (2d − 1))`. The proof of
Lemma 16 is that of `expanderSweep_layers`: the conflicts of `G` at `A` split into `2d − 1` matching layers; the
largest share, oriented as gates of `B`, is a matching of conflicts among the gates of `B`, which costs at least half
its size (`card_le_two_wallCost`).

## Main results

* `degLe_of_maxDegLe`, `edgeExpansion_of_ge`: the Statement-file graph conditions in the form of `Expander/`.
* `GraphWin.isGSweep`, `GraphWin.reverse`, `isWindow_gEdges`.
* `sum_gEdges_qjs_le_gates`: `Σ_{e ∈ gEdges G} JS(ρ, E_e ρ) ≤ Σ_{i < |B|} JS(ρ, E_{B_i} ρ)` for a graph window `B`.
* **`graphWin_expanderSweep`** (Lemma 16): `GraphWin G g B → ExpanderSweep n g (sleWallH d h) B`.
* `k2Windows_graphWin`: `K2Windows n q (GraphWin G g) (expanderR₂ n q (sleWallH d h))`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-! ## Bridges to the graph conditions of `Expander/` -/

theorem degLe_of_maxDegLe {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {d : ℕ} (h : MaxDegLe G d) :
    DegLe G d := h

/-- The edge boundary of `A` is the set of adjacent pairs of `A ×ˢ Aᶜ`. -/
theorem edgeBoundary_eq_filter (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) :
    edgeBoundary G A = (A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2 := by
  ext p
  simp [edgeBoundary, Finset.mem_product, and_assoc]

theorem edgeExpansion_of_ge {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {h : ℝ} (hh : EdgeExpansionGe G h) :
    EdgeExpansion G h := fun A hA h2 => by
  rw [edgeBoundary_eq_filter]
  exact hh A hA h2

/-! ## Gates with the same pair of sites -/

/-- Being a conflict depends only on the pair of sites of a gate. -/
theorem isConflict_iff_of_edgeSym_eq {A : Finset (Fin n)} {e f : Edge n} (h : edgeSym e = edgeSym f) :
    IsConflict A e ↔ IsConflict A f := by
  unfold edgeSym at h
  unfold IsConflict
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; tauto

/-- Touching depends only on the pairs of sites of the two gates. -/
theorem touches_iff_of_edgeSym_eq {e e' f f' : Edge n} (he : edgeSym e = edgeSym e')
    (hf : edgeSym f = edgeSym f') : Touches e f ↔ Touches e' f' := by
  unfold edgeSym at he hf
  unfold Touches
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases Sym2.eq_iff.1 hf with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1, h2, h3, h4] <;> tauto

/-- Two edges of `gEdges G` with the same pair of sites are equal (`gEdges` orients `min < max`). -/
theorem eq_of_edgeSym_eq_of_mem_gEdges {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {e e' : Edge n}
    (he : e ∈ gEdges G) (he' : e' ∈ gEdges G) (h : edgeSym e = edgeSym e') : e = e' := by
  have h1 := (mem_gEdges.1 he).1
  have h2 := (mem_gEdges.1 he').1
  unfold edgeSym at h
  rcases Sym2.eq_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Subtype.ext (Prod.ext ha hb)
  · rw [ha, hb] at h1
    exact absurd h1 (lt_asymm h2)

/-! ## Graph windows -/

theorem GraphWin.isGSweep {G : SimpleGraph (Fin n)} {g : ℕ} {B : List (Edge n)} (hB : GraphWin G g B) :
    IsGSweep g B := hB.1

theorem GraphWin.reverse {G : SimpleGraph (Fin n)} {g : ℕ} {B : List (Edge n)} (hB : GraphWin G g B) :
    GraphWin G g B.reverse :=
  ⟨isGSweep_reverse hB.1, fun u v huv => by
    obtain ⟨e, he, hs⟩ := hB.2 u v huv
    exact ⟨e, List.mem_reverse.2 he, hs⟩⟩

/-- The edges of a connected graph, listed once each, form a window. -/
theorem isWindow_gEdges {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) :
    IsWindow (gEdges G).toList := by
  unfold IsWindow
  rw [gateGraph_eq_of_mem fun e => Finset.mem_toList]
  exact hconn

section Gates

variable {q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- Every edge of `G` is a distinct gate of the window: the gate sum dominates the edge sum. -/
theorem sum_gEdges_qjs_le_gates {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {g : ℕ} {B : List (Edge n)}
    (hB : GraphWin G g B) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    (hnn : ∀ i, 0 ≤ Rqc.qjs ρ (gateSeq p p' α B i ρ)) :
    ∑ e ∈ gEdges G, Rqc.qjs ρ (gateCE p p' α e ρ) ≤
      ∑ i ∈ Finset.range B.length, Rqc.qjs ρ (gateSeq p p' α B i ρ) := by
  classical
  have hex : ∀ e ∈ gEdges G, ∃ i, i < B.length ∧ ∀ hi : i < B.length, edgeSym (B[i]'hi) = edgeSym e := by
    intro e he
    obtain ⟨f, hf, hfe⟩ := hB.2 _ _ (mem_gEdges.1 he).2
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    exact ⟨i, hi, fun _ => hfe⟩
  choose! idx hlt hsym using hex
  have hinj : ∀ e ∈ gEdges G, ∀ e' ∈ gEdges G, idx e = idx e' → e = e' := by
    intro e he e' he' hee
    have h1 := hsym e he (hlt e he)
    have h2 := hsym e' he' (hlt e' he')
    have h3 : B[idx e]'(hlt e he) = B[idx e']'(hlt e' he') := by simp only [hee]
    rw [h3] at h1
    exact eq_of_edgeSym_eq_of_mem_gEdges he he' (h1.symm.trans h2)
  calc ∑ e ∈ gEdges G, Rqc.qjs ρ (gateCE p p' α e ρ)
      = ∑ e ∈ gEdges G, Rqc.qjs ρ (gateSeq p p' α B (idx e) ρ) := by
        refine Finset.sum_congr rfl fun e he => ?_
        rw [gateSeq_of_lt p p' α (hlt e he), gateCE_eq_of_edgeSym_eq p p' α (hsym e he (hlt e he))]
    _ = ∑ i ∈ (gEdges G).image idx, Rqc.qjs ρ (gateSeq p p' α B i ρ) := by
        rw [Finset.sum_image (fun e he e' he' hee => hinj e he e' he' hee)]
    _ ≤ ∑ i ∈ Finset.range B.length, Rqc.qjs ρ (gateSeq p p' α B i ρ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun i _ _ => hnn i)
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hi
        exact Finset.mem_range.2 (hlt e he)

end Gates

/-! ## Lemma 16 -/

/-- **Lemma 16.** A graph window of a connected graph of maximum degree `≤ d` with edge expansion `h` is a `g`-sweep
with wall-cost expansion `sleWallH d h = h / (2 (2d − 1))`. -/
theorem graphWin_expanderSweep {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {g : ℕ} {B : List (Edge n)}
    (hn : 2 ≤ n) {d : ℕ} (hd : 1 ≤ d) (hdeg : MaxDegLe G d) {h : ℝ} (hexp : EdgeExpansionGe G h)
    (hB : GraphWin G g B) : ExpanderSweep n g (sleWallH d h) B := by
  classical
  have _hn := hn
  refine ⟨hB.1, fun A hA => ?_⟩
  obtain ⟨layers, hlen, hmatch, -, hmem⟩ := exists_matching_layers (degLe_of_maxDegLe hdeg) hd
  obtain ⟨M, hMC, hCM, hMP⟩ := exists_layer_share layers (2 * d - 1) hlen.le hmatch (conflictEdges G A)
    (fun e he => (hmem e).2 (Finset.mem_filter.1 he).1)
  have hMg : ∀ e ∈ M, e ∈ gEdges G := fun e he => (Finset.mem_filter.1 (hMC he)).1
  have hex : ∀ e ∈ gEdges G, ∃ f, f ∈ B ∧ edgeSym f = edgeSym e := fun e he =>
    hB.2 _ _ (mem_gEdges.1 he).2
  -- the orientation map: each edge of `G` to a gate of `B` with the same pair of sites
  let φ : Edge n → Edge n := fun e => if he : e ∈ gEdges G then Classical.choose (hex e he) else e
  have hφ : ∀ e, e ∈ gEdges G → φ e ∈ B ∧ edgeSym (φ e) = edgeSym e := by
    intro e he
    have : φ e = Classical.choose (hex e he) := by simp only [φ, he, ↓reduceDIte]
    rw [this]
    exact Classical.choose_spec (hex e he)
  have hinj : Set.InjOn φ M := by
    intro e he e' he' hee
    have h1 := (hφ e (hMg e he)).2
    have h2 := (hφ e' (hMg e' he')).2
    rw [hee] at h1
    exact eq_of_edgeSym_eq_of_mem_gEdges (hMg e he) (hMg e' he') (h1.symm.trans h2)
  have hcard : (M.image φ).card = M.card := Finset.card_image_of_injOn hinj
  have hw := card_le_two_wallCost B A (M.image φ)
    (by
      intro f hf
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hf
      exact (hφ e (hMg e he)).1)
    (by
      intro f hf
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hf
      exact (isConflict_iff_of_edgeSym_eq (hφ e (hMg e he)).2).2 (Finset.mem_filter.1 (hMC he)).2)
    (by
      intro f hf f' hf' hne
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hf
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hf'
      have hne' : e ≠ e' := fun hee => hne (congrArg φ hee)
      rw [touches_iff_of_edgeSym_eq (hφ e (hMg e he)).2 (hφ e' (hMg e' he')).2]
      exact hMP e he e' he' hne')
  have h1 := le_card_conflictEdges (edgeExpansion_of_ge hexp) hA
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hKpos : (0 : ℝ) < 2 * (d : ℝ) - 1 := by linarith
  have hK : ((2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h2 : ((conflictEdges G A).card : ℝ) ≤ (2 * (d : ℝ) - 1) * M.card := by
    rw [← hK]; exact_mod_cast hCM
  have h3 : (M.card : ℝ) ≤ 2 * (wallCost B A : ℝ) := by
    rw [← hcard]; exact_mod_cast hw
  have h4 := mul_le_mul_of_nonneg_left h3 hKpos.le
  unfold sleWallH
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith [h1, h2, h4]

/-- The `k = 2` input for graph windows: `K2Windows n q (GraphWin G g) (expanderR₂ n q (sleWallH d h))`. -/
theorem k2Windows_graphWin {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {q g d : ℕ} {h : ℝ} (hn : 2 ≤ n)
    (hq : 2 ≤ q) (hd : 1 ≤ d) (hdeg : MaxDegLe G d) (h0 : 0 < h) (hexp : EdgeExpansionGe G h) :
    K2Windows n q (GraphWin G g) (expanderR₂ n q (sleWallH d h)) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h0' : 0 < sleWallH d h := div_pos h0 (by linarith)
  have h1 : sleWallH d h ≤ 1 :=
    wallExpansion_le_one (degLe_of_maxDegLe hdeg) hd (edgeExpansion_of_ge hexp) hn
  intro ε' hε0 hε1 R M S hS hR
  exact k2Windows_expander (g := g) hn hq h0' h1 ε' hε0 hε1 R M S
    (hasWindows_mono hS fun _ hB => graphWin_expanderSweep hn hd hdeg hexp hB) hR

end StrongKDesign

end
