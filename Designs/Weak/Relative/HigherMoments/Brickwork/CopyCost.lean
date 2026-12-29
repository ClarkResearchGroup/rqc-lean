import Designs.Weak.Relative.HigherMoments.Brickwork.Evolution
import RqcLean.Entropy.Factorization.JensenShannon

/-!
# The cost of removing copies

`pairNorm` for `d + h` copies is compared with `pairNorm` for `d` copies. The cost is a power of `2 k + 1`. Its exponent
is linear in the numbers of groups of cuts: of order `s` for every group in `Af`, and of order `h` for every group in
`Ac`. There is no cost without cuts.

## Main results

* `PosDominated.listComp`: bounds in PSD order multiply over a list of maps;
* **`hsN_pair_le`**: the Haar averages between the cuts `Sf` and the projections to degree at most `s` between the cuts
  `Sc ⊆ Sf` cost at most `(2 k + 1)^((2 N_f + 8 N_c) s)` against the Haar averages between the cuts `Sc`. Here `N_f`
  and `N_c` are the numbers of blocks;
* `exists_dropCopies`: `h` copies are removed under the averages between the cuts `S` at the cost `(2 k + 1)^(2 N h)`;
* **`pairNorm_dropCopies_le`**, **`pairNorm_le_exp`**: the two together, for the removal of `h` copies and of all
  copies.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign ChainCuts

/-! ## Domination over a list -/

theorem PosDominated.listComp {ι κ : Type*} [Fintype ι] [DecidableEq ι] {Λ : κ → ℝ}
    {P A : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {L : List κ} (h : ∀ i ∈ L, PosDominated (Λ i) (P i) (A i)) :
    PosDominated (L.map Λ).prod (Rqc.listComp P L) (Rqc.listComp A L) := by
  induction L with
  | nil =>
    rw [List.map_nil, List.prod_nil]
    exact PosDominated.id
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons]
    exact (h i List.mem_cons_self).comp (ih fun j hj => h j (List.mem_cons_of_mem i hj))

variable {n q s t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

local notation "MatA" => Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ

/-! ## Averages over blocks as compositions -/

theorem partCE_eq_listComp {L : List (Finset (Fin n))} (hL : L.Pairwise Disjoint) (X : MatA) :
    partCE t α L X = Rqc.listComp (fun B => regionLow 0 t B α) L X := by
  induction L generalizing X with
  | nil => rfl
  | cons A L ih =>
    rw [List.pairwise_cons] at hL
    rw [siteTw_partCE_cons, ih hL.2, Rqc.listComp_cons, ← regionLow_zero]
    exact (Rqc.comm_listComp (F := regionLow 0 t A α)
      (fun B hB Y => regionLow_regionLow_comm (Or.inr (hL.1 B hB).symm) Y) X).symm

theorem partCE_blocksOf (S : Set ℕ) : partCE (q := q) t α (blocksOf n S) = cutProj 0 t α S :=
  LinearMap.ext fun X => partCE_eq_listComp (pairwise_disjoint_blocksOf n S) X

theorem isCondExp_cutProj (S : Set ℕ) : Rqc.IsCondExp (cutProj (n := n) (q := q) 0 t α S) := by
  rw [← partCE_blocksOf]
  exact isCondExp_partCE t α (pairwise_disjoint_blocksOf n S)

theorem validP_blocksOf (S : Set ℕ) : ValidP (blocksOf n S) :=
  ⟨pairwise_disjoint_blocksOf n S, fun x => ⟨_, blockAt_mem_blocksOf S x, self_mem_blockAt S x⟩⟩

/-- The average over the region of all sites is the global Haar average. -/
theorem regionCE_univ (X : MatA) : regionCE t 0 α Finset.univ X = haarCE t 0 α X := by
  have hσ : ∀ k : Fin n, k ∈ Finset.univ ↔ ∃ j, (Function.Embedding.refl (Fin n)) j = k := fun k =>
    ⟨fun _ => ⟨k, rfl⟩, fun _ => Finset.mem_univ k⟩
  have h1 : haarCE t 0 α (regionCE t 0 α Finset.univ X) = regionCE t 0 α Finset.univ X := by
    refine Rqc.groupTwirl_of_inRepCommutant _ fun U => ?_
    have h2 := Rqc.inRepCommutant_groupTwirl (haar (↥(Finset.univ : Finset (Fin n)) → Fin q))
      ((parRepA t 0 α).comp (regionRep Finset.univ)) X
      (Rqc.reindexHom (blockConfEquiv (Function.Embedding.refl (Fin n)) hσ) U)
    have h3 : (parRepA t 0 α).comp (regionRep Finset.univ)
        (Rqc.reindexHom (blockConfEquiv (Function.Embedding.refl (Fin n)) hσ) U) = parRepA t 0 α U := by
      refine congrArg (parRepA t 0 α) (Subtype.ext ?_)
      change embedRegion Finset.univ (Matrix.reindex _ _ (U : Matrix (Reg n q) (Reg n q) ℂ)) =
        (U : Matrix (Reg n q) (Reg n q) ℂ)
      rw [← embedBlock_eq_embedRegion]
      ext x y
      rw [embedBlock_apply', ite_eq_left fun o => absurd rfl (o.2 o.1), mul_one]
      rfl
    rwa [h3] at h2
  rw [← h1, haarCE_regionCE]

theorem cutProj_empty (hn : 1 ≤ n) (X : MatA) : cutProj 0 t α (∅ : Set ℕ) X = haarCE t 0 α X := by
  rw [cutProj_zero_empty X hn, regionCE_univ]

/-! ## The blocks of a finer cut set inside a block -/

section Sub

variable {Sc Sf : Set ℕ}

/-- The blocks of the cut set `S` inside `B`. -/
def subBlocks (S : Set ℕ) (B : Finset (Fin n)) : List (Finset (Fin n)) :=
  ((Finset.univ.image (blockAt S)).filter (· ⊆ B)).toList

theorem mem_subBlocks {S : Set ℕ} {A B : Finset (Fin n)} : A ∈ subBlocks S B ↔ (∃ x, blockAt S x = A) ∧ A ⊆ B := by
  simp [subBlocks]

theorem pairwise_disjoint_subBlocks (S : Set ℕ) (B : Finset (Fin n)) : (subBlocks S B).Pairwise Disjoint := by
  refine List.Pairwise.imp_of_mem (fun {A A'} hA hA' hne => ?_) (Finset.nodup_toList _ : (subBlocks S B).Nodup)
  obtain ⟨⟨x, rfl⟩, -⟩ := mem_subBlocks.1 hA
  obtain ⟨⟨y, rfl⟩, -⟩ := mem_subBlocks.1 hA'
  exact (blockAt_eq_or_disjoint S x y).resolve_left hne

theorem blockCover_subBlocks (h : ∀ c ∈ Sc, c < n → c ∈ Sf) (x : Fin n) :
    BlockCover (blockAt Sc x) (subBlocks Sf (blockAt Sc x)) where
  disjoint := pairwise_disjoint_subBlocks _ _
  mem_iff y := by
    refine ⟨fun hy => ⟨blockAt Sf y, mem_subBlocks.2 ⟨⟨y, rfl⟩, ?_⟩, self_mem_blockAt _ y⟩, ?_⟩
    · rw [← blockAt_eq_of_mem hy]
      exact blockAt_mono h y
    · rintro ⟨A, hA, hy⟩
      exact (mem_subBlocks.1 hA).2 hy

variable (s t α) in
/-- The part of the projection for the pair `Sc ⊆ Sf` in the block `B` of `Sc`. -/
def blockPart (Sf : Set ℕ) (B : Finset (Fin n)) : MatA →ₗ[ℂ] MatA :=
  regionLow s t B α ∘ₗ partCE t α (subBlocks Sf B)

theorem partCE_comm_of_disjoint {L L' : List (Finset (Fin n))} (hL : L.Pairwise Disjoint) (hL' : L'.Pairwise Disjoint)
    (h : ∀ A ∈ L, ∀ B ∈ L', Disjoint A B) (X : MatA) :
    partCE t α L (partCE t α L' X) = partCE t α L' (partCE t α L X) := by
  simp only [partCE_eq_listComp hL, partCE_eq_listComp hL']
  exact Rqc.comm_listComp (F := Rqc.listComp (fun B => regionLow 0 t B α) L) (fun B hB Y =>
    (Rqc.comm_listComp (F := regionLow 0 t B α)
      (fun A hA Z => regionLow_regionLow_comm (Or.inr (h A hA B hB)) Z) Y).symm) X

theorem regionLow_partCE_comm_of_disjoint {L : List (Finset (Fin n))} (hL : L.Pairwise Disjoint) {B : Finset (Fin n)}
    (h : ∀ A ∈ L, Disjoint A B) (X : MatA) :
    regionLow s t B α (partCE t α L X) = partCE t α L (regionLow s t B α X) := by
  simp only [partCE_eq_listComp hL]
  exact Rqc.comm_listComp (F := regionLow s t B α)
    (fun A hA Z => regionLow_regionLow_comm (Or.inr (h A hA)) Z) X

theorem blockPart_comm {B B' : Finset (Fin n)} (h : Disjoint B B') (X : MatA) :
    blockPart s t α Sf B (blockPart s t α Sf B' X) = blockPart s t α Sf B' (blockPart s t α Sf B X) := by
  have hsub : ∀ {B : Finset (Fin n)}, ∀ A ∈ subBlocks Sf B, A ⊆ B := fun A hA => (mem_subBlocks.1 hA).2
  have a : ∀ Y : MatA, regionLow s t B α (partCE t α (subBlocks Sf B') Y) =
      partCE t α (subBlocks Sf B') (regionLow s t B α Y) :=
    regionLow_partCE_comm_of_disjoint (pairwise_disjoint_subBlocks _ _) fun A hA =>
      Finset.disjoint_of_subset_left (hsub A hA) h.symm
  have a' : ∀ Y : MatA, regionLow s t B' α (partCE t α (subBlocks Sf B) Y) =
      partCE t α (subBlocks Sf B) (regionLow s t B' α Y) :=
    regionLow_partCE_comm_of_disjoint (pairwise_disjoint_subBlocks _ _) fun A hA =>
      Finset.disjoint_of_subset_left (hsub A hA) h
  have b : ∀ Y : MatA, partCE t α (subBlocks Sf B) (partCE t α (subBlocks Sf B') Y) =
      partCE t α (subBlocks Sf B') (partCE t α (subBlocks Sf B) Y) :=
    partCE_comm_of_disjoint (pairwise_disjoint_subBlocks _ _) (pairwise_disjoint_subBlocks _ _) fun A hA A' hA' =>
      Finset.disjoint_of_subset_left (hsub A hA) (Finset.disjoint_of_subset_right (hsub A' hA') h)
  have c : ∀ Y : MatA, regionLow s t B α (regionLow s t B' α Y) = regionLow s t B' α (regionLow s t B α Y) :=
    regionLow_regionLow_comm (Or.inr h.symm)
  simp only [blockPart, LinearMap.comp_apply]
  rw [← a', c, b, a]

theorem partCE_subBlocks_eq (S : Set ℕ) (B : Finset (Fin n)) :
    partCE (q := q) t α (subBlocks S B) = Rqc.listComp (fun A => regionLow 0 t A α) (subBlocks S B) :=
  LinearMap.ext (partCE_eq_listComp (pairwise_disjoint_subBlocks S B))

theorem subBlocks_comm (S : Set ℕ) (B : Finset (Fin n)) :
    ∀ A ∈ subBlocks S B, ∀ A' ∈ subBlocks S B, ∀ X : MatA,
      regionLow 0 t A α (regionLow 0 t A' α X) = regionLow 0 t A' α (regionLow 0 t A α X) :=
  fun A hA A' hA' => regionLow_blocksOf_comm S A (mem_blocksOf.2 (mem_subBlocks.1 hA).1) A'
    (mem_blocksOf.2 (mem_subBlocks.1 hA').1)

theorem isHSProjection_partCE_subBlocks (S : Set ℕ) (B : Finset (Fin n)) :
    Rqc.IsHSProjection (partCE (q := q) t α (subBlocks S B)) := by
  rw [partCE_subBlocks_eq]
  exact Rqc.isHSProjection_listComp (fun _ _ => isHSProjection_regionLow) (subBlocks_comm S B)

theorem partCE_subBlocks_eq_self_iff {S : Set ℕ} {B : Finset (Fin n)} {X : MatA} :
    partCE t α (subBlocks S B) X = X ↔ ∀ A ∈ subBlocks S B, regionLow 0 t A α X = X := by
  rw [partCE_subBlocks_eq]
  exact Rqc.listComp_eq_self_iff (fun _ _ => isHSProjection_regionLow) (subBlocks_comm S B) X

theorem blockPart_eq_self_iff {B : Finset (Fin n)} {X : MatA} : blockPart s t α Sf B X = X ↔
    regionLow s t B α X = X ∧ ∀ A ∈ subBlocks Sf B, regionLow 0 t A α X = X := by
  have hc : ∀ Y : MatA, regionLow s t B α (partCE t α (subBlocks Sf B) Y) =
      partCE t α (subBlocks Sf B) (regionLow s t B α Y) :=
    regionLow_partCE_comm fun A hA => (mem_subBlocks.1 hA).2
  have h1 := Rqc.comp_eq_self_iff_of_comm (E := regionLow s t B α) (F := partCE t α (subBlocks Sf B))
    isHSProjection_regionLow (isHSProjection_partCE_subBlocks Sf B) hc X
  rw [partCE_subBlocks_eq_self_iff] at h1
  exact h1

theorem isHSProjection_blockPart (h : ∀ c ∈ Sc, c < n → c ∈ Sf) :
    ∀ B ∈ blocksOf n Sc, Rqc.IsHSProjection (blockPart (q := q) s t α Sf B) := by
  intro B hB
  obtain ⟨x, rfl⟩ := mem_blocksOf.1 hB
  exact isHSProjection_regionLow_partCE (blockCover_subBlocks h x)

theorem blockPart_blocksOf_comm (Sc Sf : Set ℕ) : ∀ B ∈ blocksOf n Sc, ∀ B' ∈ blocksOf n Sc, ∀ X : MatA,
    blockPart s t α Sf B (blockPart s t α Sf B' X) = blockPart s t α Sf B' (blockPart s t α Sf B X) := by
  intro B hB B' hB' X
  obtain ⟨x, rfl⟩ := mem_blocksOf.1 hB
  obtain ⟨y, rfl⟩ := mem_blocksOf.1 hB'
  rcases blockAt_eq_or_disjoint Sc x y with e | e
  · rw [e]
  · exact blockPart_comm e X

/-- The projection for the pair and the composition of its parts have the same fixed points. -/
theorem listComp_blockPart_eq_self_iff (h : ∀ c ∈ Sc, c < n → c ∈ Sf) {X : MatA} :
    Rqc.listComp (blockPart s t α Sf) (blocksOf n Sc) X = X ↔
      (∀ y, regionLow 0 t (blockAt Sf y) α X = X) ∧ ∀ x, regionLow s t (blockAt Sc x) α X = X := by
  rw [Rqc.listComp_eq_self_iff (isHSProjection_blockPart h) (blockPart_blocksOf_comm Sc Sf)]
  constructor
  · intro h1
    refine ⟨fun y => ?_, fun x => (blockPart_eq_self_iff.1 (h1 _ (blockAt_mem_blocksOf Sc x))).1⟩
    exact (blockPart_eq_self_iff.1 (h1 _ (blockAt_mem_blocksOf Sc y))).2 _
      (mem_subBlocks.2 ⟨⟨y, rfl⟩, blockAt_mono h y⟩)
  · rintro ⟨h1, h2⟩ B hB
    obtain ⟨x, rfl⟩ := mem_blocksOf.1 hB
    refine blockPart_eq_self_iff.2 ⟨h2 x, fun A hA => ?_⟩
    obtain ⟨⟨y, rfl⟩, -⟩ := mem_subBlocks.1 hA
    exact h1 y

theorem isHSProjection_pair (h : ∀ c ∈ Sc, c < n → c ∈ Sf) :
    Rqc.IsHSProjection (cutProj (n := n) (q := q) 0 t α Sf ∘ₗ cutProj s t α Sc) :=
  Rqc.isHSProjection_comp_of_comm (isHSProjection_cutProj Sf) (isHSProjection_cutProj Sc)
    fun X => (cutProj_comm h X).symm

theorem pair_eq_self_iff (h : ∀ c ∈ Sc, c < n → c ∈ Sf) {X : MatA} :
    cutProj 0 t α Sf (cutProj s t α Sc X) = X ↔
      (∀ y, regionLow 0 t (blockAt Sf y) α X = X) ∧ ∀ x, regionLow s t (blockAt Sc x) α X = X := by
  have h1 := Rqc.comp_eq_self_iff_of_comm (isHSProjection_cutProj (q := q) (s := 0) (t := t) (α := α) Sf)
    (isHSProjection_cutProj (s := s) Sc) (fun X => (cutProj_comm h X).symm) X
  rwa [cutProj_eq_self_iff, cutProj_eq_self_iff] at h1

/-- The projection for the pair `Sc ⊆ Sf` is the composition of its parts in the blocks of `Sc`. -/
theorem pair_eq_listComp (h : ∀ c ∈ Sc, c < n → c ∈ Sf) (X : MatA) :
    cutProj 0 t α Sf (cutProj s t α Sc X) = Rqc.listComp (blockPart s t α Sf) (blocksOf n Sc) X := by
  have hE := isHSProjection_pair (q := q) (s := s) (t := t) (α := α) h
  have hF := Rqc.isHSProjection_listComp (isHSProjection_blockPart (q := q) (s := s) (t := t) (α := α) h)
    (blockPart_blocksOf_comm Sc Sf)
  exact hE.ext_range hF (fun X => (pair_eq_self_iff h).2 ((listComp_blockPart_eq_self_iff h).1 (hF.idem X)))
    (fun X => (listComp_blockPart_eq_self_iff h).2 ((pair_eq_self_iff h).1 (hE.idem X))) X

/-- Every block of `Sf` is inside at most one block of `Sc`. -/
theorem sum_nBlocks_subBlocks_le (Sc Sf : Set ℕ) :
    ∑ B ∈ Finset.univ.image (blockAt (n := n) Sc), nBlocks (subBlocks Sf B) ≤ (blocksOf n Sf).length := by
  have h1 : ∀ B : Finset (Fin n), nBlocks (subBlocks Sf B) ≤
      ((Finset.univ.image (blockAt (n := n) Sf)).filter (· ⊆ B)).card := fun B =>
    List.countP_le_length.trans (Finset.length_toList _).le
  refine (Finset.sum_le_sum fun B _ => h1 B).trans ?_
  rw [← Finset.card_biUnion, blocksOf, Finset.length_toList]
  · exact Finset.card_le_card (Finset.biUnion_subset.2 fun B _ => Finset.filter_subset _ _)
  · intro B hB B' hB' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro A hA hA'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hB
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hB'
    obtain ⟨hA1, hA2⟩ := Finset.mem_filter.1 hA
    have hA3 := (Finset.mem_filter.1 hA').2
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hA1
    have hd := (blockAt_eq_or_disjoint Sc x y).resolve_left hne
    exact Finset.disjoint_left.1 hd (hA2 (self_mem_blockAt Sf z)) (hA3 (self_mem_blockAt Sf z))

/-- **The cost of the finer cuts.** -/
theorem hsN_pair_le (hq : 1 ≤ q) (hs : 1 ≤ s) {k : ℕ} (htk : t ≤ k) (h : ∀ c ∈ Sc, c < n → c ∈ Sf) {Y : MatA}
    (hY : Y.PosSemidef) : hsN (cutProj 0 t α Sf (cutProj s t α Sc Y)) ≤
      ((2 * k + 1 : ℕ) : ℝ) ^ ((2 * (blocksOf n Sf).length + 8 * (blocksOf n Sc).length) * s) *
        hsN (cutProj 0 t α Sc Y) := by
  have hM : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (2 * k)
  have h1 : PosDominated ((blocksOf n Sc).map fun B =>
      ((2 * k + 1 : ℕ) : ℝ) ^ ((2 * nBlocks (subBlocks Sf B) + 8) * s)).prod
      (cutProj (q := q) 0 t α Sc) (Rqc.listComp (blockPart s t α Sf) (blocksOf n Sc)) :=
    PosDominated.listComp fun B hB => by
      obtain ⟨x, rfl⟩ := mem_blocksOf.1 hB
      have h2 := posDominated_lowDegree_partCE (α := α) hq hs (blockCover_subBlocks h x) htk
      rwa [← (LinearMap.ext (regionLow_zero (blockAt Sc x)) : regionLow (q := q) 0 t (blockAt Sc x) α = _)] at h2
  have h3 : Rqc.IsHSProjection (Rqc.listComp (blockPart (q := q) s t α Sf) (blocksOf n Sc)) := by
    have e : Rqc.listComp (blockPart (q := q) s t α Sf) (blocksOf n Sc) =
        cutProj 0 t α Sf ∘ₗ cutProj s t α Sc := LinearMap.ext fun X => (pair_eq_listComp h X).symm
    rw [e]
    exact isHSProjection_pair h
  rw [pair_eq_listComp h]
  refine (h1.hsN_le h3 (isCondExp_cutProj Sc) hY).trans (mul_le_mul_of_nonneg_right ?_ (hsN_nonneg _))
  rw [blocksOf, Finset.prod_map_toList, Finset.prod_pow_eq_pow_sum]
  refine pow_le_pow_right₀ hM ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right s (add_le_add (Nat.mul_le_mul_left 2 (sum_nBlocks_subBlocks_le Sc Sf)) ?_)
  rw [Finset.length_toList, mul_comm]

end Sub

/-! ## The number of blocks -/

/-- A cut set inside the groups `A` has at most `ℓ |A| + 1` blocks. -/
theorem length_blocksOf_zone_le (ℓ p : ℕ) (A : Finset ℕ) :
    (blocksOf n (zone ℓ 0 A ∩ cellCuts p)).length ≤ ℓ * A.card + 1 := by
  set S := zone ℓ 0 A ∩ cellCuts p with hS
  -- the first site of a block is `0` or a cut
  have hne : ∀ x : Fin n, (blockAt S x).Nonempty := fun x => ⟨x, self_mem_blockAt S x⟩
  let f : Finset (Fin n) → ℕ := fun B => if h : B.Nonempty then (B.min' h).1 else 0
  have hf : ∀ x : Fin n, ∃ y ∈ blockAt S x, f (blockAt S x) = y.1 ∧ ∀ z ∈ blockAt S x, y.1 ≤ z.1 := fun x =>
    ⟨(blockAt S x).min' (hne x), Finset.min'_mem _ _, dite_eq_left (hne x), fun z hz => Finset.min'_le _ z hz⟩
  have hcuts : ∀ B ∈ Finset.univ.image (blockAt (n := n) S),
      f B ∈ insert 0 (A.biUnion fun g => Finset.Ico (ℓ * g) (ℓ * (g + 1))) := by
    intro B hB
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hB
    obtain ⟨y, hy, hfy, hmin⟩ := hf x
    rw [hfy, Finset.mem_insert]
    by_cases hy0 : y.1 = 0
    · exact Or.inl hy0
    · right
      have h1 : (⟨y.1 - 1, by omega⟩ : Fin n) ∉ blockAt S x := fun h => by
        have h2 : y.1 ≤ y.1 - 1 := hmin _ h
        omega
      rw [← blockAt_eq_of_mem hy, mem_blockAt] at h1
      push Not at h1
      obtain ⟨c, hc, hsep⟩ := h1
      obtain ⟨⟨g, hg, h3, h4⟩, -⟩ := hc
      have h5 : c = y.1 := by
        change (y.1 < c ∧ c ≤ y.1 - 1) ∨ (c ≤ y.1 ∧ y.1 - 1 < c) at hsep
        omega
      exact Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩
  have hinj : Set.InjOn f (Finset.univ.image (blockAt (n := n) S) : Finset (Finset (Fin n))) := by
    intro B hB B' hB' he
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB)
    obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB')
    obtain ⟨y, hy, hfy, -⟩ := hf x
    obtain ⟨y', hy', hfy', -⟩ := hf x'
    have h1 : y = y' := Fin.ext (by rw [← hfy, ← hfy', he])
    rw [← blockAt_eq_of_mem hy, ← blockAt_eq_of_mem hy', h1]
  rw [blocksOf, Finset.length_toList]
  refine (Finset.card_le_card_of_injOn f hcuts hinj).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_))
  refine Finset.card_biUnion_le.trans (le_of_eq ?_)
  have h2 : ∀ g ∈ A, (Finset.Ico (ℓ * g) (ℓ * (g + 1))).card = ℓ := fun g _ => by
    rw [Nat.card_Ico, Nat.mul_succ, Nat.add_sub_cancel_left]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

/-! ## Periods of the circuit -/

section Periods

variable {p p' : ℕ}

theorem iterate_twoLayers_smul (c : ℂ) (j : ℕ) (Y : MatA) :
    (twoLayers n q t α p p')^[j] (c • Y) = c • (twoLayers n q t α p p')^[j] Y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', twoLayers, map_smul, map_smul]
    rfl

theorem posSemidef_iterate_twoLayers (j : ℕ) {Y : MatA} (hY : Y.PosSemidef) :
    ((twoLayers n q t α p p')^[j] Y).PosSemidef := by
  induction j with
  | zero => exact hY
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (isCondExp_cutProj _).posSemidef _ ((isCondExp_cutProj _).posSemidef _ ih)

theorem haarCE_cutProj (S : Set ℕ) (X : MatA) : haarCE t 0 α (cutProj 0 t α S X) = haarCE t 0 α X := by
  rw [← partCE_blocksOf, haarCE_partCE]

theorem haarCE_iterate_twoLayers (j : ℕ) (Y : MatA) :
    haarCE t 0 α ((twoLayers n q t α p p')^[j] Y) = haarCE t 0 α Y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', twoLayers, layerCE, layerCE, haarCE_cutProj, haarCE_cutProj, ih]

theorem dropCopy_cutProj (S : Set ℕ) (X : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) :
    dropCopy t α (cutProj 0 (t + 1) α S X) = cutProj 0 t (Reg n q × α) S (dropCopy t α X) := by
  rw [← partCE_blocksOf, ← partCE_blocksOf, dropCopy_partCE]

theorem dropCopy_iterate_twoLayers (j : ℕ) (X : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) :
    dropCopy t α ((twoLayers n q (t + 1) α p p')^[j] X) =
      (twoLayers n q t (Reg n q × α) p p')^[j] (dropCopy t α X) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', twoLayers, layerCE, layerCE, dropCopy_cutProj, dropCopy_cutProj, ih,
      Function.iterate_succ_apply', twoLayers, layerCE, layerCE]

theorem hsN_csmul {ι : Type*} [Fintype ι] (c : ℝ) (X : Matrix ι ι ℂ) : hsN ((c : ℂ) • X) = c ^ 2 * hsN X := by
  have e : (c : ℂ) • X = c • X := Matrix.ext fun i j => by
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  rw [e, hsN_smul]

theorem cutProj_zero_copies (S : Set ℕ) (X : Matrix (PReg n q 0 0 × α) (PReg n q 0 0 × α) ℂ) :
    cutProj 0 0 α S X = X :=
  cutProj_eq_self_iff.2 fun x => by rw [regionLow_zero, regionCE_zero_copies]

end Periods

/-! ## Removing copies -/

/-- **`h` copies are removed** under the averages between the cuts `S`, at the same time for all `S` and all numbers of
periods. The new operator is normalised in the same way. -/
theorem exists_dropCopies (hn : 1 ≤ n) {k p p' : ℕ} (d : ℕ) : ∀ (h : ℕ), d + h ≤ k → ∀ (α : Type) [Fintype α]
    [DecidableEq α] (Y : Matrix (PReg n q (d + h) 0 × α) (PReg n q (d + h) 0 × α) ℂ), Y.PosSemidef →
    hsN (haarCE (d + h) 0 α Y) = 1 →
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (Y' : Matrix (PReg n q d 0 × β) (PReg n q d 0 × β) ℂ),
      Y'.PosSemidef ∧ hsN (haarCE d 0 β Y') = 1 ∧ ∀ (S : Set ℕ) (j : ℕ),
        hsN (cutProj 0 (d + h) α S ((twoLayers n q (d + h) α p p')^[j] Y)) ≤
          ((2 * k + 1 : ℕ) : ℝ) ^ (2 * (blocksOf n S).length * h) *
            hsN (cutProj 0 d β S ((twoLayers n q d β p p')^[j] Y')) := by
  intro h
  induction h with
  | zero =>
    intro _ α _ _ Y hY hY1
    refine ⟨α, inferInstance, inferInstance, Y, hY, hY1, fun S j => ?_⟩
    rw [Nat.mul_zero, pow_zero, one_mul]
    exact le_rfl
  | succ h ih =>
    intro hk α _ _ Y hY hY1
    set t := d + h with ht
    change Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ at Y
    set N := hsN (haarCE t 0 (Reg n q × α) (dropCopy t α Y)) with hN
    have hstep : ∀ (S : Set ℕ) (Z : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ), Z.PosSemidef →
        hsN (cutProj 0 (t + 1) α S Z) ≤ ((2 * k + 1 : ℕ) : ℝ) ^ (2 * (blocksOf n S).length) *
          hsN (cutProj 0 t (Reg n q × α) S (dropCopy t α Z)) := by
      intro S Z hZ
      have h1 := hsN_partCE_succ_le t α (validP_blocksOf S) hZ
      rw [partCE_blocksOf, partCE_blocksOf] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hsN_nonneg _))
      have h2 : ((t + 1 : ℕ) : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : t + 1 ≤ 2 * k + 1)
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _).trans (pow_le_pow_right₀ ?_
        (Nat.mul_le_mul_left 2 List.countP_le_length))
      exact_mod_cast Nat.le_add_left 1 (2 * k)
    have hN1 : N ≤ 1 := (hsN_haarCE_dropCopy_le t α Y).trans hY1.le
    have hN0 : 0 < N := by
      have h1 := hstep ∅ Y hY
      rw [cutProj_empty hn, cutProj_empty hn] at h1
      have h2 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) ^ (2 * (blocksOf n ∅).length) * N := hY1.symm.le.trans h1
      by_contra h3
      have h4 : N = 0 := le_antisymm (not_lt.1 h3) (hsN_nonneg _)
      rw [h4, mul_zero] at h2
      exact absurd h2 (by norm_num)
    set c : ℝ := (Real.sqrt N)⁻¹
    have hc : c ^ 2 * N = 1 := by rw [inv_pow, Real.sq_sqrt hN0.le, inv_mul_cancel₀ hN0.ne']
    have hc1 : 1 ≤ c ^ 2 := by
      rw [inv_pow, Real.sq_sqrt hN0.le]
      exact (one_le_inv₀ hN0).2 hN1
    have hY' : ((c : ℂ) • dropCopy t α Y).PosSemidef := by
      have h1 : (0 : ℂ) ≤ (c : ℂ) := by exact_mod_cast inv_nonneg.2 (Real.sqrt_nonneg N)
      exact (posSemidef_dropCopy t α hY).smul h1
    obtain ⟨β, _, _, Y'', hY'', hY1'', hb⟩ := ih (by omega) (Reg n q × α) ((c : ℂ) • dropCopy t α Y) hY' (by
      rw [map_smul, hsN_csmul, ← hN, hc])
    refine ⟨β, inferInstance, inferInstance, Y'', hY'', hY1'', fun S j => ?_⟩
    refine (hstep S _ (posSemidef_iterate_twoLayers j hY)).trans ?_
    rw [dropCopy_iterate_twoLayers]
    have h1 := hb S j
    rw [iterate_twoLayers_smul, map_smul, hsN_csmul] at h1
    have h2 := (le_mul_of_one_le_left (hsN_nonneg _) hc1).trans h1
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    rw [← mul_assoc, ← pow_add]
    congr 2
    ring

section PairCost

variable {ℓ p p' k h : ℕ} {Ac Af : Finset ℕ}

theorem pairNorm_empty (hq : 1 ≤ q) (hn : 1 ≤ n) (Y : MatA) : pairNorm s p ℓ 0 ∅ ∅ Y = hsN (haarCE t 0 α Y) := by
  have e : zone ℓ 0 ∅ ∩ cellCuts p = ∅ := by rw [zone_empty, Set.empty_inter]
  rw [pairNorm_comm (Finset.Subset.refl _), e, cutProj_empty hn]
  have h1 : cutProj s t α (∅ : Set ℕ) (haarCE t 0 α Y) = haarCE t 0 α Y := by
    refine cutProj_eq_self_of_le hq (Nat.zero_le s) ?_
    rw [← cutProj_empty hn, (isHSProjection_cutProj _).idem]
  rw [h1]

theorem hsN_haarCE_le_pairNorm (hq : 1 ≤ q) (hn : 1 ≤ n) (hA : Ac ⊆ Af) (Y : MatA) :
    hsN (haarCE t 0 α Y) ≤ pairNorm s p ℓ 0 Ac Af Y := by
  rw [← pairNorm_empty (s := s) (p := p) (ℓ := ℓ) hq hn]
  exact pairNorm_mono hq (Finset.Subset.refl _) (zone_cuts_subset (Finset.empty_subset _) le_rfl)
    (zone_cuts_subset (Finset.empty_subset _) le_rfl) hA

/-- The averages between the coarse cuts only give a smaller norm. -/
theorem hsN_cutProj_le_pairNorm (hq : 1 ≤ q) (hA : Ac ⊆ Af) (Y : MatA) :
    hsN (cutProj 0 t α (zone ℓ 0 Ac ∩ cellCuts p) Y) ≤ pairNorm s p ℓ 0 Ac Af Y := by
  have h1 := zone_cuts_subset (n := n) (ℓ := ℓ) (p := p) hA (le_refl 0)
  have hE := isHSProjection_cutProj (n := n) (q := q) (s := 0) (t := t) (α := α) (zone ℓ 0 Ac ∩ cellCuts p)
  have hF : Rqc.IsHSProjection (cutProj (n := n) (q := q) 0 t α (zone ℓ 0 Af ∩ cellCuts p) ∘ₗ
      cutProj s t α (zone ℓ 0 Ac ∩ cellCuts p)) :=
    Rqc.isHSProjection_comp_of_comm (isHSProjection_cutProj _) (isHSProjection_cutProj _)
      fun X => (cutProj_comm h1 X).symm
  refine hE.hsN_le_of_range hF (fun X => ?_) Y
  rw [LinearMap.comp_apply, cutProj_eq_self_of_le hq (Nat.zero_le s) (hE.idem X),
    cutProj_eq_self_of_subset hq h1 (hE.idem X)]

/-- The arithmetic of the exponents. -/
theorem exponent_le {a f N₁ N₂ : ℕ} (hℓ : 1 ≤ ℓ) (hf : 1 ≤ f) (h1 : N₁ ≤ ℓ * f + 1) (h2 : N₂ ≤ ℓ * a + 1)
    (haf : a ≤ f) : (2 * N₁ + 8 * N₂) * s ≤ 20 * ℓ * s * f := by
  have h3 : 1 ≤ ℓ * f := Nat.mul_le_mul hℓ hf
  have h4 : ℓ * a ≤ ℓ * f := Nat.mul_le_mul_left ℓ haf
  calc (2 * N₁ + 8 * N₂) * s ≤ 20 * (ℓ * f) * s := Nat.mul_le_mul_right s (by omega)
    _ = 20 * ℓ * s * f := by ring

/-- **The cost of removing `h` copies**, with an exponent linear in the numbers of groups of cuts. -/
theorem pairNorm_dropCopies_le (hq : 1 ≤ q) (hn : 1 ≤ n) (hs : 1 ≤ s) (hℓ : 1 ≤ ℓ) (d : ℕ) (hk : d + h ≤ k) (α : Type)
    [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q (d + h) 0 × α) (PReg n q (d + h) 0 × α) ℂ)
    (hY : Y.PosSemidef) (hY1 : hsN (haarCE (d + h) 0 α Y) = 1) :
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (Y' : Matrix (PReg n q d 0 × β) (PReg n q d 0 × β) ℂ),
      Y'.PosSemidef ∧ hsN (haarCE d 0 β Y') = 1 ∧ ∀ (Ac Af : Finset ℕ) (j : ℕ), Ac ⊆ Af →
        pairNorm s p ℓ 0 Ac Af ((twoLayers n q (d + h) α p p')^[j] Y) ≤
          Real.exp (Real.log (2 * k + 1) * (20 * ℓ * s * Af.card + 4 * ℓ * h * Ac.card)) *
            pairNorm s p ℓ 0 Ac Af ((twoLayers n q d β p p')^[j] Y') := by
  obtain ⟨β, _, _, Y', hY', hY1', hb⟩ := exists_dropCopies (p := p) (p' := p') hn d h hk α Y hY hY1
  refine ⟨β, inferInstance, inferInstance, Y', hY', hY1', fun Ac Af j hA => ?_⟩
  have hM : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (2 * k)
  have hexp : ∀ a : ℕ, ((2 * k + 1 : ℕ) : ℝ) ^ a = Real.exp (Real.log (2 * k + 1) * a) := fun a => by
    rw [mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log (by positivity)]
    push_cast
    rfl
  set X := (twoLayers n q (d + h) α p p')^[j] Y
  set X' := (twoLayers n q d β p p')^[j] Y'
  have hX : hsN (haarCE (d + h) 0 α X) = 1 := by rw [haarCE_iterate_twoLayers, hY1]
  have hX' : hsN (haarCE d 0 β X') = 1 := by rw [haarCE_iterate_twoLayers, hY1']
  have hXp : X.PosSemidef := posSemidef_iterate_twoLayers j hY
  have h1 : 1 ≤ pairNorm s p ℓ 0 Ac Af X' := hX'.symm.le.trans (hsN_haarCE_le_pairNorm hq hn hA X')
  have h0 := hsN_nonneg (cutProj 0 d β (zone ℓ 0 Ac ∩ cellCuts p) X')
  rcases Af.eq_empty_or_nonempty with rfl | hf
  · obtain rfl := Finset.subset_empty.1 hA
    rw [pairNorm_empty hq hn, pairNorm_empty hq hn, hX, hX', mul_one]
    simp
  · have hf1 : 1 ≤ Af.card := hf.card_pos
    have hcost := hsN_pair_le hq hs hk (zone_cuts_subset (ℓ := ℓ) (p := p) hA (le_refl 0)) hXp
    have hexpo := exponent_le (s := s) hℓ hf1 (length_blocksOf_zone_le (n := n) ℓ p Af)
      (length_blocksOf_zone_le (n := n) ℓ p Ac) (Finset.card_le_card hA)
    have hcost' := hcost.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM hexpo) (hsN_nonneg _))
    rcases Ac.eq_empty_or_nonempty with rfl | hc
    · have e : zone ℓ 0 ∅ ∩ cellCuts p = ∅ := by rw [zone_empty, Set.empty_inter]
      have h2 : pairNorm s p ℓ 0 ∅ Af X ≤ ((2 * k + 1 : ℕ) : ℝ) ^ (20 * ℓ * s * Af.card) := by
        refine hcost'.trans (le_of_eq ?_)
        rw [e, cutProj_empty hn, hX, mul_one]
      refine h2.trans ?_
      rw [hexp, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
      push_cast
      exact le_mul_of_one_le_right (Real.exp_pos _).le h1
    · have hc1 : 1 ≤ Ac.card := hc.card_pos
      have hdrop := hb (zone ℓ 0 Ac ∩ cellCuts p) j
      have hexpo2 : 2 * (blocksOf n (zone ℓ 0 Ac ∩ cellCuts p)).length * h ≤ 4 * ℓ * h * Ac.card := by
        have h3 := length_blocksOf_zone_le (n := n) ℓ p Ac
        have h4 : 1 ≤ ℓ * Ac.card := Nat.mul_le_mul hℓ hc1
        calc _ ≤ 4 * (ℓ * Ac.card) * h := Nat.mul_le_mul_right h (by omega)
          _ = 4 * ℓ * h * Ac.card := by ring
      have hdrop' := hdrop.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM hexpo2) h0)
      refine hcost'.trans ((mul_le_mul_of_nonneg_left (hdrop'.trans (mul_le_mul_of_nonneg_left
        (hsN_cutProj_le_pairNorm (s := s) hq hA X') (by positivity))) (by positivity)).trans (le_of_eq ?_))
      rw [← mul_assoc, ← pow_add, hexp]
      push_cast
      rfl

/-- **The cost of removing all copies.** -/
theorem pairNorm_le_exp (hq : 1 ≤ q) (hn : 1 ≤ n) (hs : 1 ≤ s) (hℓ : 1 ≤ ℓ) {d : ℕ} (hk : d ≤ k) (α : Type)
    [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q d 0 × α) (PReg n q d 0 × α) ℂ) (hY : Y.PosSemidef)
    (hY1 : hsN (haarCE d 0 α Y) = 1) (hA : Ac ⊆ Af) (j : ℕ) :
    pairNorm s p ℓ 0 Ac Af ((twoLayers n q d α p p')^[j] Y) ≤
      Real.exp (Real.log (2 * k + 1) * (20 * ℓ * s * Af.card + 4 * ℓ * d * Ac.card)) := by
  have key : ∀ d₀ (e : d = d₀), ∃ Y₀ : Matrix (PReg n q d₀ 0 × α) (PReg n q d₀ 0 × α) ℂ, Y₀.PosSemidef ∧
      hsN (haarCE d₀ 0 α Y₀) = 1 ∧ pairNorm s p ℓ 0 Ac Af ((twoLayers n q d α p p')^[j] Y) =
        pairNorm s p ℓ 0 Ac Af ((twoLayers n q d₀ α p p')^[j] Y₀) := by
    rintro _ rfl
    exact ⟨Y, hY, hY1, rfl⟩
  obtain ⟨Y₀, hY₀, hY₀1, e⟩ := key (0 + d) (Nat.zero_add d).symm
  obtain ⟨β, _, _, Y', -, hY1', hb⟩ := pairNorm_dropCopies_le (p := p) (p' := p') hq hn hs hℓ 0
    ((Nat.zero_add d).trans_le hk) α Y₀ hY₀ hY₀1
  rw [e]
  refine (hb Ac Af j hA).trans (mul_le_of_le_one_right (Real.exp_pos _).le ?_)
  -- on zero copies all projections are the identity
  have h1 : hsN ((twoLayers n q 0 β p p')^[j] Y') = 1 := by
    have h2 : hsN (cutProj 0 0 β ∅ ((twoLayers n q 0 β p p')^[j] Y')) = 1 := by
      rw [cutProj_empty hn, haarCE_iterate_twoLayers, hY1']
    rwa [cutProj_zero_copies] at h2
  rw [← h1]
  exact ((isHSProjection_cutProj _).hsN_le_self _).trans ((isHSProjection_cutProj _).hsN_le_self _)

end PairCost

end StrongKDesign

end
