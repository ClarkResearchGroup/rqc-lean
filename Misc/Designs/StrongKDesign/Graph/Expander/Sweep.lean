import StrongKDesign.Graph.Expander.Coloring
import Misc.Designs.StrongKDesign.Graph.Expander.WallMatching
import StrongKDesign.Rows.Statement
import Misc.Designs.StrongKDesign.Graph.Expander.Coloring
import Misc.Designs.StrongKDesign.Rows.Statement

/-!
# One sweep of a bounded-degree expander is an `ExpanderSweep`

Plan: `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`, seed of the expander row. Let `G` be a connected graph on `Fin n` of
maximum degree `≤ D` with edge expansion `h` (`EdgeExpansion G h`: `h |A| ≤ |∂A|` whenever `0 < |A|`, `2|A| ≤ n`).
The edges of `G` are cut into at most `2D − 1` matching layers (`Coloring.lean`). The concatenation `W` of the layers
lists every edge once. It is a `(2D − 2)`-sweep, and its wall cost at every non-absorbed `A` is at least
`h/(2(2D − 1)) · min(|A|, n − |A|)`: the boundary edges split into `2D − 1` colour classes, the largest one is a
matching of at least `|∂A|/(2D − 1)` conflicts at `A`, and a matching of `r` conflicts costs at least `r/2`
(`WallMatching.lean`).

## Main results

* `expanderSweep_layers`: there are at most `2D − 1` matching layers (lists of pairwise non-touching edges of `G`)
  whose concatenation `W` satisfies `ExpanderSweep n (2D − 2) (h / (2 (2D − 1))) W`.
* `expanderSweep_layers_three`: the same with `h / (3 (2D − 1))`.
* `EdgeExpansion.le_deg`: `h ≤ D` when `n ≥ 2`, so `h / (2 (2D − 1)) ≤ 1`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- The edge boundary of `A` in `G`, as ordered pairs `(a, b)` with `a ∈ A`, `b ∉ A`. -/
def edgeBoundary (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2

/-- Edge expansion `h`: `h |A| ≤ |∂A|` for every `A` with `0 < |A|` and `2 |A| ≤ n`. -/
def EdgeExpansion (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h : ℝ) : Prop :=
  ∀ A : Finset (Fin n), 0 < A.card → 2 * A.card ≤ n → h * A.card ≤ (edgeBoundary G A).card

/-- The gates of `G` that are conflicts at `A`. -/
def conflictEdges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) : Finset (Edge n) :=
  (gEdges G).filter fun e => IsConflict A e

theorem card_edgeBoundary_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (A : Finset (Fin n)) :
    (edgeBoundary G A).card ≤ (conflictEdges G A).card := by
  classical
  refine Finset.card_le_card_of_surjOn (fun e : Edge n => if e.1.1 ∈ A then e.1 else (e.1.2, e.1.1)) ?_
  intro p hp
  simp only [Finset.coe_filter, edgeBoundary, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
  obtain ⟨ha, hb, hadj⟩ := hp
  have hne : p.1 ≠ p.2 := hadj.ne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨⟨(p.1, p.2), hne⟩, ?_, ?_⟩
    · simp only [conflictEdges, Finset.coe_filter, Set.mem_ofPred_eq]
      exact ⟨mem_gEdges.2 ⟨hlt, hadj⟩, Or.inl ⟨ha, hb⟩⟩
    · simp [ha]
  · refine ⟨⟨(p.2, p.1), hne.symm⟩, ?_, ?_⟩
    · simp only [conflictEdges, Finset.coe_filter, Set.mem_ofPred_eq]
      exact ⟨mem_gEdges.2 ⟨hlt, hadj.symm⟩, Or.inr ⟨hb, ha⟩⟩
    · have : p.2 ∉ A := hb
      simp [this]

theorem conflictEdges_compl {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (A : Finset (Fin n)) :
    conflictEdges G Aᶜ = conflictEdges G A := by
  unfold conflictEdges
  refine Finset.filter_congr (fun e _ => ?_)
  simp only [IsConflict, Finset.mem_compl]
  tauto

/-- The number of conflicts at a non-absorbed `A` is at least `h · min(|A|, n − |A|)`. -/
theorem le_card_conflictEdges {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {h : ℝ} (hexp : EdgeExpansion G h)
    {A : Finset (Fin n)} (hA : ¬ Absorbed A) :
    h * (min A.card (n - A.card) : ℕ) ≤ (conflictEdges G A).card := by
  have hA0 : 0 < A.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun h => hA (Or.inl h))
  have hAn : A.card < n := by
    have := Finset.card_le_univ A
    simp only [Fintype.card_fin] at this
    refine lt_of_le_of_ne this ?_
    intro h1
    exact hA (Or.inr (Finset.eq_univ_of_card A (by simpa using h1)))
  by_cases h2 : 2 * A.card ≤ n
  · have : min A.card (n - A.card) = A.card := by omega
    rw [this]
    exact (hexp A hA0 h2).trans (by exact_mod_cast card_edgeBoundary_le A)
  · have hc : (Aᶜ).card = n - A.card := by simp [Finset.card_compl]
    have : min A.card (n - A.card) = (Aᶜ).card := by omega
    rw [this, ← conflictEdges_compl A]
    exact (hexp Aᶜ (by omega) (by omega)).trans (by exact_mod_cast card_edgeBoundary_le Aᶜ)

/-- Pigeonhole: some layer contains a share `1/K` of any set of gates of the layers; the share is a matching. -/
theorem exists_layer_share (layers : List (List (Edge n))) (K : ℕ) (hK : layers.length ≤ K)
    (hmatch : ∀ L ∈ layers, L.Pairwise fun e f => ¬ Touches e f)
    (C : Finset (Edge n)) (hC : ∀ e ∈ C, e ∈ layers.flatten) :
    ∃ M : Finset (Edge n), M ⊆ C ∧ C.card ≤ K * M.card ∧ ∀ f ∈ M, ∀ f' ∈ M, f ≠ f' → ¬ Touches f f' := by
  classical
  by_cases hCe : C = ∅
  · exact ⟨∅, by simp, by simp [hCe], by simp⟩
  obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.2 hCe
  set T := layers.toFinset with hT
  have hTK : T.card ≤ K := (List.toFinset_card_le _).trans hK
  have hTne : T.Nonempty := by
    obtain ⟨L, hL, -⟩ := List.mem_flatten.1 (hC e0 he0)
    exact ⟨L, List.mem_toFinset.2 hL⟩
  have hcov : C.card ≤ ∑ L ∈ T, (C.filter fun e => e ∈ L).card := by
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro e he
    obtain ⟨L, hL, heL⟩ := List.mem_flatten.1 (hC e he)
    exact Finset.mem_biUnion.2 ⟨L, List.mem_toFinset.2 hL, Finset.mem_filter.2 ⟨he, heL⟩⟩
  have hex : ∃ L ∈ T, C.card ≤ K * (C.filter fun e => e ∈ L).card := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ L ∈ T, K * (C.filter fun e => e ∈ L).card < ∑ L ∈ T, C.card :=
      Finset.sum_lt_sum_of_nonempty hTne hcon
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at h1
    have h2 : K * C.card ≤ K * ∑ L ∈ T, (C.filter fun e => e ∈ L).card := Nat.mul_le_mul_left _ hcov
    have h3 : T.card * C.card ≤ K * C.card := Nat.mul_le_mul_right _ hTK
    omega
  obtain ⟨L, hL, hLC⟩ := hex
  refine ⟨C.filter fun e => e ∈ L, Finset.filter_subset _ _, hLC, ?_⟩
  intro f hf f' hf' hne
  have hl := hmatch L (List.mem_toFinset.1 hL)
  have : Std.Symm (fun e f : Edge n => ¬ Touches e f) := ⟨fun a b h hba => h hba.symm'⟩
  exact hl.forall (Finset.mem_filter.1 hf).2 (Finset.mem_filter.1 hf').2 hne

/-- A duplicate-free list of the edges of `G` is a `(2D − 2)`-sweep when `G` is connected. -/
theorem isGSweep_of_mem {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D : ℕ} (hD : DegLe G D)
    (hconn : G.Connected) {W : List (Edge n)} (hnd : W.Nodup) (hmem : ∀ e, e ∈ W ↔ e ∈ gEdges G) :
    IsGSweep (2 * D - 2) W := by
  have hcount : ∀ i : Fin W.length,
      (Finset.univ.filter fun j : Fin W.length => j ≠ i ∧ Touches (W.get i) (W.get j)).card ≤ 2 * D - 2 := by
    intro i
    refine le_trans (Finset.card_le_card_of_injOn (fun j => W.get j) ?_ ?_)
      (card_touching_le hD (e := W.get i) ((hmem _).1 (List.get_mem _ _)))
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
      simp only [Finset.coe_filter, Set.mem_ofPred_eq]
      refine ⟨(hmem _).1 (List.get_mem _ _), fun h => hj.1 ?_, hj.2⟩
      exact (hnd.get_inj_iff).1 h
    · intro j _ j' _ h
      exact (hnd.get_inj_iff).1 h
  refine ⟨?_, fun i => ⟨le_trans (Finset.card_le_card ?_) (hcount i), le_trans (Finset.card_le_card ?_) (hcount i)⟩⟩
  · unfold IsWindow; rw [gateGraph_eq_of_mem hmem]; exact hconn
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.1.ne', hj.2⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.1.ne, hj.2⟩

theorem ExpanderSweep.mono {g : ℕ} {h h' : ℝ} {B : List (Edge n)} (hB : ExpanderSweep n g h B) (hh : h' ≤ h) :
    ExpanderSweep n g h' B :=
  ⟨hB.1, fun A hA => le_trans (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)) (hB.2 A hA)⟩

/-- One sweep of a connected graph of maximum degree `≤ D` with edge expansion `h`: at most `2D − 1` matching layers of
edges of `G`, whose concatenation is a `(2D − 2)`-sweep with wall-cost expansion `h / (2 (2D − 1))`. -/
theorem expanderSweep_layers {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D : ℕ} (hD : DegLe G D)
    (hD1 : 1 ≤ D) (hconn : G.Connected) {h : ℝ} (hexp : EdgeExpansion G h) :
    ∃ layers : List (List (Edge n)), layers.length ≤ 2 * D - 1 ∧
      (∀ L ∈ layers, L.Pairwise fun e f => ¬ Touches e f) ∧
      (∀ L ∈ layers, ∀ e ∈ L, G.Adj e.1.1 e.1.2) ∧
      ExpanderSweep n (2 * D - 2) (h / (2 * (2 * (D : ℝ) - 1))) layers.flatten := by
  obtain ⟨layers, hlen, hmatch, hnd, hmem⟩ := exists_matching_layers hD hD1
  refine ⟨layers, hlen.le, hmatch, ?_, isGSweep_of_mem hD hconn hnd hmem, ?_⟩
  · intro L hL e he
    exact (mem_gEdges.1 ((hmem e).1 (List.mem_flatten.2 ⟨L, hL, he⟩))).2
  · intro A hA
    have hK : ((2 * D - 1 : ℕ) : ℝ) = 2 * (D : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hKpos : (0 : ℝ) < 2 * (D : ℝ) - 1 := by
      have : (1 : ℝ) ≤ D := by exact_mod_cast hD1
      linarith
    obtain ⟨M, hMC, hCM, hMP⟩ := exists_layer_share layers (2 * D - 1) hlen.le hmatch (conflictEdges G A)
      (fun e he => (hmem e).2 (Finset.mem_filter.1 he).1)
    have hw := card_le_two_wallCost layers.flatten A M
      (fun f hf => (hmem f).2 (Finset.mem_filter.1 (hMC hf)).1)
      (fun f hf => (Finset.mem_filter.1 (hMC hf)).2) hMP
    have h1 := le_card_conflictEdges hexp hA
    have h2 : ((conflictEdges G A).card : ℝ) ≤ (2 * (D : ℝ) - 1) * M.card := by
      rw [← hK]; exact_mod_cast hCM
    have h3 : (M.card : ℝ) ≤ 2 * (wallCost layers.flatten A : ℝ) := by exact_mod_cast hw
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

/-- The same with the weaker constant `h / (3 (2D − 1))`. -/
theorem expanderSweep_layers_three {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D : ℕ} (hD : DegLe G D)
    (hD1 : 1 ≤ D) (hconn : G.Connected) {h : ℝ} (hh : 0 ≤ h) (hexp : EdgeExpansion G h) :
    ∃ layers : List (List (Edge n)), layers.length ≤ 2 * D - 1 ∧
      (∀ L ∈ layers, L.Pairwise fun e f => ¬ Touches e f) ∧
      (∀ L ∈ layers, ∀ e ∈ L, G.Adj e.1.1 e.1.2) ∧
      ExpanderSweep n (2 * D - 2) (h / (3 * (2 * (D : ℝ) - 1))) layers.flatten := by
  obtain ⟨layers, h1, h2, h3, h4⟩ := expanderSweep_layers hD hD1 hconn hexp
  refine ⟨layers, h1, h2, h3, h4.mono ?_⟩
  have : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hpos : (0 : ℝ) < 2 * (D : ℝ) - 1 := by linarith
  exact div_le_div_of_nonneg_left hh (by positivity) (by linarith)

/-- `h ≤ D` for a graph on at least two sites with edge expansion `h` and maximum degree `≤ D`; so the wall-cost
expansion `h / (2 (2D − 1))` of `expanderSweep_layers` is at most `1`. -/
theorem EdgeExpansion.le_deg {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D : ℕ} (hD : DegLe G D)
    {h : ℝ} (hexp : EdgeExpansion G h) (hn : 2 ≤ n) : h ≤ D := by
  have v : Fin n := ⟨0, by omega⟩
  have h1 := hexp {v} (by simp) (by simpa using hn)
  have h2 : (edgeBoundary G {v}).card ≤ D := by
    refine le_trans (Finset.card_le_card_of_injOn (fun p => p.2) (t := Finset.univ.filter fun w => G.Adj v w) ?_ ?_)
      (hD v)
    · intro p hp
      simp only [Finset.coe_filter, edgeBoundary, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Finset.mem_singleton] at hp ⊢
      rw [← hp.1]; exact hp.2.2
    · intro p hp q hq hpq
      simp only [Finset.coe_filter, edgeBoundary, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Finset.mem_singleton] at hp hq
      exact Prod.ext (hp.1.trans hq.1.symm) hpq
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at h1
  exact h1.trans (by exact_mod_cast h2)

theorem wallExpansion_le_one {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D : ℕ} (hD : DegLe G D)
    (hD1 : 1 ≤ D) {h : ℝ} (hexp : EdgeExpansion G h) (hn : 2 ≤ n) : h / (2 * (2 * (D : ℝ) - 1)) ≤ 1 := by
  have h1 := hexp.le_deg hD hn
  have : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  rw [div_le_one (by nlinarith)]
  nlinarith

end StrongKDesign
