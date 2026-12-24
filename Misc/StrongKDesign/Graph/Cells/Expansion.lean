import StrongKDesign.Graph.Cells.Defs
import RqcLean.Graph.ClusterCongestion
import Misc.StrongKDesign.Graph.Cells.Defs

/-!
# Expansion of the cell graph

For the single-log strong `k`-design theorem on bounded-degree expanders. Let `G` have maximum degree `d ≥ 1` and edge
expansion `h ≥ 0`, and cut an order `v` of the sites into the `n / m` cells of `StrongKDesign.Cells.Defs` (cells of
`m` or `m + 1` sites). A nonempty set `K` of fewer than `S` cells, with `2 (m + 1) S ≤ n`, covers a set `A` of
`m |K| ≤ |A| ≤ n / 2` sites, so at least `h |A|` edges of `G` leave `A`. Each of them gives an exit pair
(cell of its inner end, cell of its outer end) of `K` in the cell graph, and an exit pair `(u, w)` comes from at most
`(m + 1) d` edges (an inner end in the cell `u`, then one of its at most `d` neighbours). Hence `K` has at least
`h m |K| / ((m + 1) d)` exit pairs. Connectivity of `K` is not used.

## Main definitions

* `cellIdx`: the cell of a site, as an element of `Fin (n / m)`.

## Main results

* `mem_cellSites_iff_cellIdx`: a site lies in the cell `i` iff its cell is `i`.
* `clusterExpGe_cellGraph`: `Rqc.ClusterExpGe (cellGraph G v m) S (h m / ((m + 1) d))`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ} {m : ℕ}

/-- The cell of the site `x`, as an element of `Fin (n / m)`. -/
def cellIdx (hm : 2 ≤ m) (hr : n % m ≤ n / m) (v : Fin n ≃ Fin n) (x : Fin n) : Fin (n / m) :=
  ⟨cellOf n m (v.symm x), (cellOf_spec hm hr (v.symm x).2).1⟩

theorem mem_cellSites_iff_cellIdx (hm : 2 ≤ m) (hr : n % m ≤ n / m) (v : Fin n ≃ Fin n) (x : Fin n)
    (i : Fin (n / m)) : x ∈ cellSites v m i ↔ cellIdx hm hr v x = i :=
  (mem_cellSites_iff hm hr v x i).trans ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩

theorem mem_cellSites_cellIdx (hm : 2 ≤ m) (hr : n % m ≤ n / m) (v : Fin n ≃ Fin n) (x : Fin n) :
    x ∈ cellSites v m (cellIdx hm hr v x) :=
  (mem_cellSites_iff_cellIdx hm hr v x _).2 rfl

/-- **Expansion of the cell graph (M14).** For `G` of maximum degree `d ≥ 1` and edge expansion `h ≥ 0`, every
nonempty set of fewer than `S` cells, `2 (m + 1) S ≤ n`, has at least `h m / ((m + 1) d)` times as many exit pairs in
the cell graph as it has cells. -/
theorem clusterExpGe_cellGraph {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hdeg : MaxDegLe G d) {h : ℝ} (hh : 0 ≤ h) (hexp : EdgeExpansionGe G h) (v : Fin n ≃ Fin n)
    (hm : 2 ≤ m) (hr : n % m ≤ n / m) {S : ℕ} (hS : 2 * (m + 1) * S ≤ n) :
    Rqc.ClusterExpGe (cellGraph G v m) S (h * m / ((m + 1) * d)) := by
  intro K hK hKS
  set A : Finset (Fin n) := K.biUnion fun i => cellSites v m (i : ℕ)
  have hAle : A.card ≤ (m + 1) * K.card := by
    calc A.card ≤ ∑ i ∈ K, (cellSites v m (i : ℕ)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ K, (m + 1) := Finset.sum_le_sum fun i _ => card_cellSites_le v m i
      _ = (m + 1) * K.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hAge : m * K.card ≤ A.card := by
    have hdisj : (K : Set (Fin (n / m))).PairwiseDisjoint fun i => cellSites v m (i : ℕ) :=
      fun i _ j _ hij => disjoint_cellSites v fun h => hij (Fin.ext h)
    calc m * K.card = ∑ _i ∈ K, m := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ K, (cellSites v m (i : ℕ)).card :=
          Finset.sum_le_sum fun i _ => (card_cellSites hm hr v i.2).1
      _ = A.card := (Finset.card_biUnion hdisj).symm
  have hpos : 0 < A.card := lt_of_lt_of_le (Nat.mul_pos (by omega) hK.card_pos) hAge
  have h2A : 2 * A.card ≤ n := by
    have h1 : (m + 1) * K.card ≤ (m + 1) * S := Nat.mul_le_mul_left _ hKS.le
    calc 2 * A.card ≤ 2 * ((m + 1) * S) := Nat.mul_le_mul_left 2 (hAle.trans h1)
      _ = 2 * (m + 1) * S := (Nat.mul_assoc _ _ _).symm
      _ ≤ n := hS
  have hbd := hexp A hpos h2A
  have hcount : ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card ≤
      ((m + 1) * d) * (Rqc.exitPairs (cellGraph G v m) K).card := by
    refine Finset.card_le_mul_card_image_of_maps_to
      (f := fun e : Fin n × Fin n => (cellIdx hm hr v e.1, cellIdx hm hr v e.2)) ?_ _ ?_
    · intro e he
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at he
      obtain ⟨⟨h1, h2⟩, h3⟩ := he
      have hc1 : cellIdx hm hr v e.1 ∈ K := by
        obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.1 h1
        rwa [(mem_cellSites_iff_cellIdx hm hr v e.1 i).1 hx]
      have hc2 : cellIdx hm hr v e.2 ∉ K := fun hc =>
        h2 (Finset.mem_biUnion.2 ⟨_, hc, mem_cellSites_cellIdx hm hr v e.2⟩)
      have hne : cellIdx hm hr v e.1 ≠ cellIdx hm hr v e.2 := fun heq => hc2 (heq ▸ hc1)
      simp only [Rqc.exitPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hc1, hc2, cellGraph_adj.2 ⟨hne, e.1, mem_cellSites_cellIdx hm hr v e.1, e.2,
        mem_cellSites_cellIdx hm hr v e.2, h3⟩⟩
    · intro b _
      have hb1 : ∀ e ∈ ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).filter
          (fun e : Fin n × Fin n => (cellIdx hm hr v e.1, cellIdx hm hr v e.2) = b),
          e.1 ∈ cellSites v m (b.1 : ℕ) := by
        intro e he
        rw [Finset.mem_filter] at he
        exact (mem_cellSites_iff_cellIdx hm hr v e.1 b.1).2 (congrArg Prod.fst he.2)
      calc _ ≤ d * (cellSites v m (b.1 : ℕ)).card := by
            refine Finset.card_le_mul_card_image_of_maps_to (f := Prod.fst) hb1 d ?_
            intro x _
            calc _ ≤ (Finset.univ.filter fun y => G.Adj x y).card := by
                  refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
                  · intro e he
                    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at he
                    obtain ⟨⟨⟨-, hadj⟩, -⟩, hex⟩ := he
                    rw [Finset.mem_coe, Finset.mem_filter]
                    exact ⟨Finset.mem_univ _, hex ▸ hadj⟩
                  · intro e he e' he' hee
                    rw [Finset.mem_coe, Finset.mem_filter] at he he'
                    exact Prod.ext (he.2.trans he'.2.symm) hee
              _ ≤ d := hdeg x
        _ ≤ d * (m + 1) := Nat.mul_le_mul_left d (card_cellSites_le v m _)
        _ = (m + 1) * d := mul_comm _ _
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hden : (0 : ℝ) < ((m : ℝ) + 1) * d := mul_pos (by positivity) hdR
  have hAgeR : (m : ℝ) * K.card ≤ A.card := by exact_mod_cast hAge
  have hcountR : ((((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card : ℕ) : ℝ) ≤
      ((m : ℝ) + 1) * d * (Rqc.exitPairs (cellGraph G v m) K).card := by exact_mod_cast hcount
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  calc h * m * K.card = h * (m * K.card) := by ring
    _ ≤ h * A.card := mul_le_mul_of_nonneg_left hAgeR hh
    _ ≤ _ := hbd
    _ ≤ _ := hcountR
    _ = _ := by ring

end StrongKDesign
