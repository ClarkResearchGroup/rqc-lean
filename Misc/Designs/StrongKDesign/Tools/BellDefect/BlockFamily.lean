import StrongKDesign.Tools.BellDefect.BlockFamily

/-!
# The block family on a graph with a virtual path

This file holds the part of `StrongKDesign/Tools/BellDefect/BlockFamily.lean` that only superseded results use.

For a graph `G` on `n` sites, a virtual path `VP : VPath (gEdges G).toList` and a block length `M`
(`1 ≤ M`, `2 M ≤ n`), the index type `BlockIdx G n M` has one interval block for each `s < ivN n M` and one
edge block for each edge `z` of `G`. Every block is a connected set of edges `blkE i` of `G` with vertex set
`blkA i`, of `2 M` to `9 M + 1` sites.

* interval block `s`: the edges and sites of the segments of `VP` at the positions `[ivLo s, ivHi s)`, weight `1`;
* edge block of `z`, weight `1 / (25 M²)`: if an endpoint `c` of `z` has degree at least `2 M`, the edges from `c` to
  the group of `2 M` to `4 M - 1` neighbours of `c` that contains the other endpoint of `z` (the neighbours of `c`
  are cut by rank into consecutive groups of `2 M`, the last group absorbs the remainder); otherwise the edges of
  the interval block that contains an endpoint of `z`, together with `z`.

## Main results

* `connOn_blk`, `blkE_subset`, `two_mul_le_card_blkA`, `card_blkA_le`, `pathSitesV_subset_blkA`,
  `mem_blkA_of_mem_edge`;
* `blk_mult_le`: every edge `g` lies in blocks of total weight at most `6`;
* `sum_blkW_le`: the total weight is at most `n + |E|`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-! ## The blocks -/

section Blocks

variable (VP : VPath (gEdges G).toList) (M : ℕ)

/-- The weight of a block. -/
def blkW {M : ℕ} : BlockIdx G n M → ℝ :=
  Sum.elim (fun _ => 1) (fun _ => 1 / (25 * (M : ℝ) ^ 2))

variable {VP M}

@[simp] theorem blkW_inl (s : Fin (ivN n M)) : blkW (G := G) (Sum.inl s) = 1 := rfl

@[simp] theorem blkW_inr (z : {z : Sym2 (Fin n) // z ∈ G.edgeFinset}) :
    blkW (G := G) (M := M) (Sum.inr z) = 1 / (25 * (M : ℝ) ^ 2) := rfl

theorem blkW_nonneg (i : BlockIdx G n M) : 0 ≤ blkW i := by
  rcases i with s | z
  · simp
  · simp only [blkW_inr]; positivity

theorem pathSitesV_subset_blkA (hM : 1 ≤ M) (hn : 2 * M ≤ n) (s : Fin (ivN n M)) :
    pathSitesV VP.v (ivLo M s) (ivHi n M s) ⊆ blkA VP (G := G) (Sum.inl s) := by
  have h1 := two_mul_le_ivHi_sub_ivLo hM hn s.2
  have h2 := ivHi_le hM hn s.2
  rw [blkA_inl]
  exact pathSitesV_subset_ivVerts VP (by omega) h2

/-! ## Multiplicity -/

theorem blk_mult_le (hM : 1 ≤ M) (hn : 2 * M ≤ n) (g : Sym2 (Fin n)) :
    ∑ i : BlockIdx G n M, (if g ∈ blkE VP i then blkW i else 0) ≤ 6 := by
  induction g using Sym2.ind with
  | _ a b =>
  have h1 : ∑ s : Fin (ivN n M),
      (if s(a, b) ∈ blkE VP (G := G) (Sum.inl s) then blkW (G := G) (Sum.inl s) else (0 : ℝ)) ≤ 4 := by
    have e1 := Fin.sum_univ_eq_sum_range
      (fun s => if s(a, b) ∈ ivEdges VP (ivLo M s) (ivHi n M s) then (1 : ℝ) else 0) (ivN n M)
    have e2 : ∑ s : Fin (ivN n M),
        (if s(a, b) ∈ blkE VP (G := G) (Sum.inl s) then blkW (G := G) (Sum.inl s) else (0 : ℝ)) =
        ∑ s : Fin (ivN n M), (if s(a, b) ∈ ivEdges VP (ivLo M s) (ivHi n M s) then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      simp
      congr
    rw [e2, e1, Finset.sum_boole]
    exact_mod_cast card_blocks_mem_le_four (VP := VP) hM hn s(a, b)
  have h2 : ∑ z : {z : Sym2 (Fin n) // z ∈ G.edgeFinset},
      (if s(a, b) ∈ blkE VP (M := M) (Sum.inr z) then blkW (M := M) (Sum.inr z) else (0 : ℝ)) ≤ 33 / 25 := by
    have e : ∑ z : {z : Sym2 (Fin n) // z ∈ G.edgeFinset},
        (if s(a, b) ∈ blkE VP (M := M) (Sum.inr z) then blkW (M := M) (Sum.inr z) else (0 : ℝ)) =
        ∑ z : {z : Sym2 (Fin n) // z ∈ G.edgeFinset},
          (if s(a, b) ∈ blkEz VP M z.1 then 1 / (25 * (M : ℝ) ^ 2) else (0 : ℝ)) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      simp
    rw [e, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h3 : (Finset.univ.filter fun z : {z : Sym2 (Fin n) // z ∈ G.edgeFinset} =>
        s(a, b) ∈ blkEz VP M z.1).card ≤ 33 * M ^ 2 := by
      refine le_trans ?_ (card_edgeBlocks_le (VP := VP) hM hn a b)
      refine Finset.card_le_card_of_injOn (fun z => z.1) ?_ Subtype.val_injective.injOn
      intro z hz
      rw [Finset.mem_coe, Finset.mem_filter] at hz ⊢
      exact ⟨z.2, hz.2⟩
    have h3' : ((Finset.univ.filter fun z : {z : Sym2 (Fin n) // z ∈ G.edgeFinset} =>
        s(a, b) ∈ blkEz VP M z.1).card : ℝ) ≤ 33 * (M : ℝ) ^ 2 := by exact_mod_cast h3
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have h4 : (33 * (M : ℝ) ^ 2) * (1 / (25 * (M : ℝ) ^ 2)) = 33 / 25 := by field_simp
    rw [← h4]
    exact mul_le_mul_of_nonneg_right h3' (by positivity)
  rw [Fintype.sum_sum_type]
  linarith

theorem sum_blkW_le (hM : 1 ≤ M) : ∑ i : BlockIdx G n M, blkW i ≤ n + G.edgeFinset.card := by
  rw [Fintype.sum_sum_type]
  simp only [blkW_inl, blkW_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Fintype.card_coe]
  have h1 : ivN n M ≤ n := (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
  have hMpos : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h2 : 1 / (25 * (M : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have h3 : ((G.edgeFinset.card : ℕ) : ℝ) * (1 / (25 * (M : ℝ) ^ 2)) ≤ G.edgeFinset.card := by
    calc _ ≤ ((G.edgeFinset.card : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := mul_one _
  have h4 : (ivN n M : ℝ) ≤ n := by exact_mod_cast h1
  linarith

end Blocks

end StrongKDesign
