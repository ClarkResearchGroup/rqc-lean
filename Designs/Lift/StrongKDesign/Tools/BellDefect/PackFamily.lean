import StrongKDesign.Tools.BellDefect.BlockFamily
import StrongDesign.RandomEdge.Statement

/-!
# The block family of a fractional tree packing

For a graph `G` on `n` sites, a packing `(π i, T i)` of `m` duplicate-free edge lists of `G` with weights `π i`
(`∑ π i = 1`) and congestion `∑ i, π i * (count e + count (edgeSwap e)) ≤ 1 / σ` for every edge `e`, virtual paths
`VP i : VPath (T i)` and one virtual path `VP0 : VPath (gEdges G).toList` of the whole graph, the index type
`PackIdx G m n M` has one interval block of `VP i` for each `i < m` and `s < ivN n M` (weight `π i`), and one edge
block for each edge `z` of `G` (the blocks `blkEz VP0 M z` of `BlockFamily`, weight `1 / (σ * (25 M²))`).

## Main results

* `ivEdges_subset_of_adj`, `card_seg_mem_le_count`, `card_blocks_mem_le_count`: generic forms of the
  `IvBlocks` and `BlockFamily` counts for a virtual path of a duplicate-free list `B`.
* `pblk_conn`, `pE_subset`, `two_mul_le_card_pA`, `card_pA_le`, `pathSitesV_subset_pA`, `mem_pA_of_mem_edge`.
* `pblk_mult_le`: every edge `g` lies in blocks of total weight at most `6 / σ`.
* `sum_pW_le`: the total weight is at most `n + |E|`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-! ## Generic counts for a virtual path of a list `B` -/

section Generic

variable {B : List (Edge n)}

theorem ivEdges_subset_of_adj {G : SimpleGraph (Fin n)} (VP : VPath B) (hB : ∀ e ∈ B, G.Adj e.1.1 e.1.2)
    {lo hi : ℕ} : ↑(ivEdges VP lo hi) ⊆ G.edgeSet := by
  intro z hz
  rw [Finset.mem_coe] at hz
  obtain ⟨j, _, hzj⟩ := Finset.mem_biUnion.1 hz
  obtain ⟨i, rfl⟩ := exists_gate_of_mem_segEdges VP hzj
  exact hB _ (List.get_mem _ _)

theorem edge_eq_or_swap {a b : Edge n} (h : edgeSym a = edgeSym b) : a = b ∨ a = edgeSwap b := by
  unfold edgeSym at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (Subtype.ext (Prod.ext h1 h2))
  · exact Or.inr (Subtype.ext (Prod.ext h1 h2))

theorem card_get_eq_le_count (hB : B.Nodup) (f : Edge n) :
    (Finset.univ.filter fun k : Fin B.length => B.get k = f).card ≤ B.count f := by
  by_cases hf : f ∈ B
  · rw [List.count_eq_one_of_mem hB hf]
    refine Finset.card_le_one.2 ?_
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact (List.nodup_iff_injective_get.1 hB) (ha.2.trans hb.2.symm)
  · have : (Finset.univ.filter fun k : Fin B.length => B.get k = f) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun k _ hk => hf (by rw [← hk]; exact List.get_mem _ _)
    rw [this]; simp

theorem card_seg_mem_le_count (VP : VPath B) (hB : B.Nodup) (e : Edge n) :
    (Finset.univ.filter fun j : Fin (n - 1) => edgeSym e ∈ segEdges VP j).card ≤
      2 * (B.count e + B.count (edgeSwap e)) := by
  classical
  set I : Finset (Fin B.length) := Finset.univ.filter fun k => B.get k = e ∨ B.get k = edgeSwap e with hIdef
  have hI : I.card ≤ B.count e + B.count (edgeSwap e) := by
    have hsub : I ⊆ (Finset.univ.filter fun k : Fin B.length => B.get k = e) ∪
        (Finset.univ.filter fun k : Fin B.length => B.get k = edgeSwap e) := by
      intro k hk
      simp only [hIdef, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hk ⊢
      exact hk
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (add_le_add (card_get_eq_le_count hB e) (card_get_eq_le_count hB _)))
  have hsub : (Finset.univ.filter fun j : Fin (n - 1) => edgeSym e ∈ segEdges VP j) ⊆
      I.biUnion fun k => (Finset.univ.filter fun x : (Σ j : Fin (n - 1), Fin (VP.len j - 1)) =>
        VP.gate x.1 x.2 = k).image Sigma.fst := by
    intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨i, hi⟩ := exists_gate_of_mem_segEdges VP hj.2
    refine Finset.mem_biUnion.2 ⟨VP.gate j i, ?_, Finset.mem_image.2 ⟨⟨j, i⟩, ?_, rfl⟩⟩
    · rw [hIdef, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, edge_eq_or_swap hi.symm⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have h2 := Finset.sum_le_card_nsmul I
    (fun k => ((Finset.univ.filter fun x : (Σ j : Fin (n - 1), Fin (VP.len j - 1)) =>
        VP.gate x.1 x.2 = k).image Sigma.fst).card) 2
    (fun k _ => Finset.card_image_le.trans (VP.cong k))
  refine h2.trans ?_
  simp only [smul_eq_mul]
  omega

theorem card_blocks_mem_le_count (VP : VPath B) (hB : B.Nodup) {M : ℕ} (hM : 1 ≤ M) (hn : 2 * M ≤ n)
    (e : Edge n) :
    ((Finset.range (ivN n M)).filter fun s => edgeSym e ∈ ivEdges VP (ivLo M s) (ivHi n M s)).card ≤
      4 * (B.count e + B.count (edgeSwap e)) := by
  have hsub : ((Finset.range (ivN n M)).filter fun s => edgeSym e ∈ ivEdges VP (ivLo M s) (ivHi n M s)) ⊆
      (Finset.univ.filter fun j : Fin (n - 1) => edgeSym e ∈ segEdges VP j).biUnion fun j =>
        (Finset.range (ivN n M)).filter fun s => ivLo M s ≤ j.1 ∧ j.1 + 1 < ivHi n M s := by
    intro s hs
    rw [Finset.mem_filter] at hs
    obtain ⟨j, hj, hgj⟩ := Finset.mem_biUnion.1 hs.2
    rw [mem_ivJ] at hj
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hgj⟩,
      Finset.mem_filter.2 ⟨hs.1, hj⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have := Finset.sum_le_card_nsmul (Finset.univ.filter fun j : Fin (n - 1) => edgeSym e ∈ segEdges VP j)
    (fun j => ((Finset.range (ivN n M)).filter fun s => ivLo M s ≤ j.1 ∧ j.1 + 1 < ivHi n M s).card) 2
    (fun j _ => card_blocks_pair_le_two hM hn j.1)
  refine this.trans ?_
  have h2 := card_seg_mem_le_count VP hB e
  simp only [smul_eq_mul]
  omega

end Generic

/-! ## The index type and the blocks -/

/-- The index type of the packing blocks: interval blocks of each tree, and edges. -/
abbrev PackIdx {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] (m n M : ℕ) : Type :=
  (Fin m × Fin (ivN n M)) ⊕ {z : Sym2 (Fin k) // z ∈ G.edgeFinset}

section Blocks

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {m : ℕ} {T : Fin m → List (Edge n)}
  {M : ℕ}

/-- The weight of a block. -/
def pW (π : Fin m → ℝ) (σ : ℝ) {M : ℕ} : PackIdx G m n M → ℝ :=
  Sum.elim (fun p => π p.1) (fun _ => 1 / (σ * (25 * (M : ℝ) ^ 2)))

/-- The set of edges of a block. -/
def pE (VP : ∀ i, VPath (T i)) (VP0 : VPath (gEdges G).toList) {M : ℕ} : PackIdx G m n M →
    Finset (Sym2 (Fin n)) :=
  Sum.elim (fun p => ivEdges (VP p.1) (ivLo M p.2) (ivHi n M p.2)) (fun z => blkEz VP0 M z.1)

/-- The set of sites of a block. -/
def pA (VP : ∀ i, VPath (T i)) (VP0 : VPath (gEdges G).toList) {M : ℕ} : PackIdx G m n M →
    Finset (Fin n) :=
  Sum.elim (fun p => ivVerts (VP p.1) (ivLo M p.2) (ivHi n M p.2)) (fun z => blkAz VP0 M z.1)

variable (π : Fin m → ℝ) (σ : ℝ) (VP : ∀ i, VPath (T i)) (VP0 : VPath (gEdges G).toList)

@[simp] theorem pW_inl (p : Fin m × Fin (ivN n M)) : pW (G := G) π σ (Sum.inl p) = π p.1 := rfl

@[simp] theorem pW_inr (z : {z : Sym2 (Fin n) // z ∈ G.edgeFinset}) :
    pW (G := G) (M := M) (m := m) π σ (Sum.inr z) = 1 / (σ * (25 * (M : ℝ) ^ 2)) := rfl

@[simp] theorem pE_inl (p : Fin m × Fin (ivN n M)) :
    pE (G := G) VP VP0 (M := M) (Sum.inl p) = ivEdges (VP p.1) (ivLo M p.2) (ivHi n M p.2) := rfl

@[simp] theorem pE_inr (z : {z : Sym2 (Fin n) // z ∈ G.edgeFinset}) :
    pE (G := G) VP VP0 (M := M) (Sum.inr z) = blkEz VP0 M z.1 := rfl

@[simp] theorem pA_inl (p : Fin m × Fin (ivN n M)) :
    pA (G := G) VP VP0 (M := M) (Sum.inl p) = ivVerts (VP p.1) (ivLo M p.2) (ivHi n M p.2) := rfl

@[simp] theorem pA_inr (z : {z : Sym2 (Fin n) // z ∈ G.edgeFinset}) :
    pA (G := G) VP VP0 (M := M) (Sum.inr z) = blkAz VP0 M z.1 := rfl

variable {π σ VP VP0}

theorem pW_nonneg (hπ0 : ∀ i, 0 ≤ π i) (hσ : 0 ≤ σ) (i : PackIdx G m n M) : 0 ≤ pW π σ i := by
  rcases i with p | z
  · exact hπ0 _
  · simp only [pW_inr]; positivity

theorem connOn_pblk (hM : 1 ≤ M) (hn : 2 * M ≤ n) (i : PackIdx G m n M) :
    ConnOn (pE VP VP0 i) (pA VP VP0 i) := by
  rcases i with ⟨i, s⟩ | z
  · have h1 := two_mul_le_ivHi_sub_ivLo hM hn s.2
    have h2 := ivHi_le hM hn s.2
    exact connOn_ivEdges (VP i) (lo := ivLo M s) (hi := ivHi n M s) (by omega) h2
  · exact connOn_blk (G := G) (VP := VP0) (M := M) hM hn (Sum.inr z)

theorem pE_subset (hTG : ∀ i, ∀ e ∈ T i, G.Adj e.1.1 e.1.2) (i : PackIdx G m n M) :
    ↑(pE VP VP0 i) ⊆ G.edgeSet := by
  rcases i with ⟨i, s⟩ | z
  · exact ivEdges_subset_of_adj (VP i) (hTG i)
  · exact blkE_subset (G := G) (VP := VP0) (M := M) (Sum.inr z)

theorem two_mul_le_card_pA (hM : 1 ≤ M) (hn : 2 * M ≤ n) (i : PackIdx G m n M) :
    2 * M ≤ (pA VP VP0 i).card := by
  rcases i with ⟨i, s⟩ | z
  · have h1 := two_mul_le_ivHi_sub_ivLo hM hn s.2
    have h2 := ivHi_le hM hn s.2
    have := le_card_ivVerts (VP i) (lo := ivLo M s) (hi := ivHi n M s) (by omega) h2
    rw [pA_inl]; dsimp only; omega
  · exact two_mul_le_card_blkA (G := G) (VP := VP0) (M := M) hM hn (Sum.inr z)

theorem card_pA_le (hM : 1 ≤ M) (hn : 2 * M ≤ n) (i : PackIdx G m n M) :
    (pA VP VP0 i).card ≤ 9 * M + 1 := by
  rcases i with ⟨i, s⟩ | z
  · have h1 := ivHi_sub_ivLo_lt hM hn s.2
    have h2 := ivHi_le hM hn s.2
    have h3 := two_mul_le_ivHi_sub_ivLo hM hn s.2
    have := card_ivVerts_le (VP i) (lo := ivLo M s) (hi := ivHi n M s) (by omega) h2
    rw [pA_inl]; dsimp only; omega
  · exact card_blkA_le (G := G) (VP := VP0) (M := M) hM hn (Sum.inr z)

theorem pathSitesV_subset_pA (hM : 1 ≤ M) (hn : 2 * M ≤ n) (i : Fin m) (s : Fin (ivN n M)) :
    pathSitesV (VP i).v (ivLo M s) (ivHi n M s) ⊆ pA (G := G) VP VP0 (Sum.inl (i, s)) := by
  have h1 := two_mul_le_ivHi_sub_ivLo hM hn s.2
  have h2 := ivHi_le hM hn s.2
  rw [pA_inl]
  exact pathSitesV_subset_ivVerts (VP i) (by omega) h2

theorem mem_pA_of_mem_edge (z : {z : Sym2 (Fin n) // z ∈ G.edgeFinset}) {x : Fin n} (hx : x ∈ z.1) :
    x ∈ pA (G := G) (m := m) (M := M) VP VP0 (Sum.inr z) :=
  mem_blkA_of_mem_edge (VP := VP0) (M := M) z hx

/-! ## Multiplicity and total weight -/

theorem pblk_mult_le (hM : 1 ≤ M) (hn : 2 * M ≤ n) (hπ0 : ∀ i, 0 ≤ π i)
    (hnd : ∀ i, (T i).Nodup) (hσ : 1 ≤ σ)
    (hcount : ∀ e : Edge n,
      ∑ i, π i * (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ) ≤ 1 / σ)
    (g : Sym2 (Fin n)) :
    ∑ i : PackIdx G m n M, (if g ∈ pE VP VP0 i then pW π σ i else 0) ≤ 6 / σ := by
  have hσ0 : 0 < σ := lt_of_lt_of_le one_pos hσ
  induction g using Sym2.ind with
  | _ a b =>
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [pE_inl, pE_inr, pW_inl, pW_inr]
  have h1 : ∑ i : Fin m, ∑ s : Fin (ivN n M),
      (if s(a, b) ∈ ivEdges (VP i) (ivLo M s) (ivHi n M s) then π i else (0 : ℝ)) ≤ 4 / σ := by
    by_cases hab : a = b
    · subst hab
      have hnot : ∀ i (s : Fin (ivN n M)), s(a, a) ∉ ivEdges (VP i) (ivLo M s) (ivHi n M s) := by
        intro i s h
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 h
        exact segEdges_not_diag (VP i) j _ hj (Sym2.mk_isDiag_iff.2 rfl)
      simp only [hnot, ↓reduceIte, Finset.sum_const_zero]
      positivity
    · set e : Edge n := ⟨(a, b), hab⟩ with he
      have hin : ∀ i, ∑ s : Fin (ivN n M),
          (if s(a, b) ∈ ivEdges (VP i) (ivLo M s) (ivHi n M s) then π i else (0 : ℝ)) ≤
          π i * (4 * (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ)) := by
        intro i
        rw [Fin.sum_univ_eq_sum_range
          (fun s => if s(a, b) ∈ ivEdges (VP i) (ivLo M s) (ivHi n M s) then π i else (0 : ℝ)) (ivN n M),
          ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have h4 : ((Finset.range (ivN n M)).filter fun s => s(a, b) ∈ ivEdges (VP i) (ivLo M s)
            (ivHi n M s)).card ≤ 4 * ((T i).count e + (T i).count (edgeSwap e)) :=
          card_blocks_mem_le_count (VP i) (hnd i) hM hn e
        have h5 : (((Finset.range (ivN n M)).filter fun s => s(a, b) ∈ ivEdges (VP i) (ivLo M s)
            (ivHi n M s)).card : ℝ) ≤ 4 * (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ) := by
          exact_mod_cast h4
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left h5 (hπ0 i)
      calc _ ≤ ∑ i, π i * (4 * (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun i _ => hin i
        _ = 4 * ∑ i, π i * (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ 4 * (1 / σ) := mul_le_mul_of_nonneg_left (hcount e) (by norm_num)
        _ = 4 / σ := by ring
  have h2 : ∑ z : {z : Sym2 (Fin n) // z ∈ G.edgeFinset},
      (if s(a, b) ∈ blkEz VP0 M z.1 then 1 / (σ * (25 * (M : ℝ) ^ 2)) else (0 : ℝ)) ≤ 33 / 25 / σ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h3 : (Finset.univ.filter fun z : {z : Sym2 (Fin n) // z ∈ G.edgeFinset} =>
        s(a, b) ∈ blkEz VP0 M z.1).card ≤ 33 * M ^ 2 := by
      refine le_trans ?_ (card_edgeBlocks_le (VP := VP0) hM hn a b)
      refine Finset.card_le_card_of_injOn (fun z => z.1) ?_ Subtype.val_injective.injOn
      intro z hz
      rw [Finset.mem_coe, Finset.mem_filter] at hz ⊢
      exact ⟨z.2, hz.2⟩
    have h3' : ((Finset.univ.filter fun z : {z : Sym2 (Fin n) // z ∈ G.edgeFinset} =>
        s(a, b) ∈ blkEz VP0 M z.1).card : ℝ) ≤ 33 * (M : ℝ) ^ 2 := by exact_mod_cast h3
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have h4 : (33 * (M : ℝ) ^ 2) * (1 / (σ * (25 * (M : ℝ) ^ 2))) = 33 / 25 / σ := by
      field_simp
    rw [← h4]
    exact mul_le_mul_of_nonneg_right h3' (by positivity)
  have h6 : 4 / σ + 33 / 25 / σ ≤ 6 / σ := by
    rw [← add_div]
    gcongr
    norm_num
  exact le_trans (add_le_add h1 h2) h6

theorem sum_pW_le (hM : 1 ≤ M) (hπ1 : ∑ i, π i = 1) (hσ : 1 ≤ σ) :
    ∑ i : PackIdx G m n M, pW π σ i ≤ n + G.edgeFinset.card := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [pW_inl, pW_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fintype.card_coe]
  have h1 : ivN n M ≤ n := (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
  have hMpos : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h2 : 1 / (σ * (25 * (M : ℝ) ^ 2)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have h3 : ((G.edgeFinset.card : ℕ) : ℝ) * (1 / (σ * (25 * (M : ℝ) ^ 2))) ≤ G.edgeFinset.card := by
    calc _ ≤ ((G.edgeFinset.card : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := mul_one _
  have h4 : (ivN n M : ℝ) ≤ n := by exact_mod_cast h1
  have h5 : ∑ i : Fin m, (ivN n M : ℝ) * π i = ivN n M := by
    rw [← Finset.mul_sum, hπ1, mul_one]
  linarith

end Blocks

end StrongKDesign
