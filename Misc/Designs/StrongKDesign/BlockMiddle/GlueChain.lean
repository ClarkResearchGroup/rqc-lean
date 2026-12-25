import Designs.KCopies.Step3RegionsToAll.GlueFamilies
import Designs.KCopies.Averages.TotalVariation
import Designs.KCopies.Averages.Independent
import Misc.Designs.StrongKDesign.BlockMiddle.Tv

/-!
# The gluing chain of a block middle: superseded part

Companion of `Designs/KCopies/Step3RegionsToAll/GlueFamilies.lean`,
which holds the declarations that the main line uses.

For a tile tree `C` (`Misc/Designs/StrongKDesign/BlockMiddle/TileTree.lean`) the blocks of one layer are pairwise
disjoint, so their twirls commute, and the block `j` meets the union of the blocks `i < j` in at least its own tile
(which also lies in the block of its parent). Gluing the blocks one by one in index order (a block of the late layer
on the left, one of the early layer on the right) gives, for every glue family `F` with constant `c` and tiles of size
`≥ ℓ`,

  `F_{late blocks} ∘ F_{early blocks} ≤_CP c^{t−1} F_univ`   (`cpLe_ceComp_chain`).

## Main declarations

* `TileTree.disjoint_block_of_layer`, `TileTree.tile_subset_block`, `TileTree.tile_subset_block_par`,
  `TileTree.t_le`: the blocks of one layer are disjoint; tiles and blocks; there are at most `n` tiles;
* **`cpLe_ceComp_chain`**: the chain for an abstract glue family;
* `GlueFamily.pull`, `glueFamily_latFwdCE`, `glueFamily_latConjCE`: glue families pulled back along a relabelling; the
  forward and the conjugate region twirls;
* `cpLe_ceComp_regionCE` (ordinary sectors, target `haarCE`) and **`cpLe_ceComp_latIndepCE`** (every sector, target
  `latIndepCE univ`, constant `c²` per overlap).
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Tile trees -/

namespace TileTree

variable (C : TileTree n)

theorem tile_subset_block (i : Fin C.t) : C.tile i ⊆ C.block i := Finset.subset_union_left

theorem tile_subset_block_par {i : Fin C.t} (hi : 0 < i.val) : C.tile i ⊆ C.block (C.par i) := by
  intro x hx
  refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, ?_, hx⟩)
  simp [children, hi]

/-- **The blocks of one layer are pairwise disjoint.** -/
theorem disjoint_block_of_layer {i j : Fin C.t} (hij : i ≠ j) (hl : C.layer i = C.layer j) :
    Disjoint (C.block i) (C.block j) := by
  have hch : ∀ {a c : Fin C.t}, c ∈ C.children a → 0 < c.val ∧ C.par c = a := fun h => by
    simpa [children] using h
  rw [block, block, Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
  refine ⟨⟨C.disj i j hij, ?_⟩, ?_, ?_⟩
  · rw [Finset.disjoint_biUnion_right]
    intro c hc
    obtain ⟨hc0, hcp⟩ := hch hc
    refine C.disj i c fun h => ?_
    have := C.layer_par c hc0
    rw [hcp, ← h, hl] at this
    exact this rfl
  · rw [Finset.disjoint_biUnion_left]
    intro c hc
    obtain ⟨hc0, hcp⟩ := hch hc
    refine C.disj c j fun h => ?_
    have := C.layer_par c hc0
    rw [hcp, h, hl] at this
    exact this rfl
  · rw [Finset.disjoint_biUnion_left]
    intro c hc
    rw [Finset.disjoint_biUnion_right]
    intro c' hc'
    obtain ⟨-, hcp⟩ := hch hc
    obtain ⟨-, hcp'⟩ := hch hc'
    refine C.disj c c' fun h => hij ?_
    rw [← hcp, ← hcp', h]

/-- If every tile has at least one site, there are at most `n` tiles. -/
theorem t_le (hne : ∀ i, 1 ≤ (C.tile i).card) : C.t ≤ n := by
  have h1 : (Finset.univ.biUnion C.tile).card = ∑ i, (C.tile i).card :=
    Finset.card_biUnion fun i _ j _ hij => C.disj i j hij
  have h2 : (Finset.univ.biUnion C.tile).card ≤ n := by
    simpa using Finset.card_le_univ (Finset.univ.biUnion C.tile)
  have h3 : ∑ _i : Fin C.t, 1 ≤ ∑ i, (C.tile i).card := Finset.sum_le_sum fun i _ => hne i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h3
  omega

end TileTree

/-! ## The abstract chain -/

section Chain

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sites of the blocks `i ≤ j`. -/
def TileTree.upTo (C : TileTree n) (j : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin C.t => i.val ≤ j).biUnion C.block

omit [Fintype ι] [DecidableEq ι] in
theorem GlueFamily.cpLe_smul {ℓ : ℕ} {c : ℝ} {F : Finset (Fin n) → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)}
    (hF : GlueFamily ℓ c F) (hc : 0 ≤ c) {S T : Finset (Fin n)} (h : ℓ ≤ (S ∩ T).card) (j : ℕ) :
    Rqc.CPLe (((c ^ j : ℝ) : ℂ) • (F S ∘ₗ F T)) (((c ^ (j + 1) : ℝ) : ℂ) • F (S ∪ T)) := by
  have h0 : (0 : ℂ) ≤ ((c ^ j : ℝ) : ℂ) := Complex.zero_le_real.2 (pow_nonneg hc j)
  have := (hF.glue S T h).smul h0
  rwa [smul_smul, ← Complex.ofReal_mul, ← pow_succ] at this

omit [Fintype ι] [DecidableEq ι] in
/-- **The gluing chain.** For a glue family `F` with `c ≥ 1`, tiles of size `≥ ℓ`, and the blocks of layer `b` (in
any order) followed by those of layer `!b` (in any order): `F_{L₂} ∘ F_{L₁} ≤_CP c^{t−1} F_univ`. -/
theorem cpLe_ceComp_chain (C : TileTree n) {ℓ : ℕ} {c : ℝ} (hc : 1 ≤ c)
    {F : Finset (Fin n) → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)} (hF : GlueFamily ℓ c F)
    (hℓ : ∀ i, ℓ ≤ (C.tile i).card) (b : Bool) (L₁ L₂ : List (Fin C.t))
    (h₁ : L₁.Perm ((List.finRange C.t).filter fun i => C.layer i = b))
    (h₂ : L₂.Perm ((List.finRange C.t).filter fun i => C.layer i = !b)) :
    Rqc.CPLe (ceComp (fun i => F (C.block i)) (L₁ ++ L₂)) (((c ^ (C.t - 1) : ℝ) : ℂ) • F Finset.univ) := by
  set G : Fin C.t → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) := fun i => F (C.block i) with hG
  have hc0 : 0 ≤ c := by linarith
  have hcomm : ∀ i j : Fin C.t, C.layer i = C.layer j → G i ∘ₗ G j = G j ∘ₗ G i := fun i j hl => by
    by_cases hij : i = j
    · rw [hij]
    · exact hF.comm _ _ (C.disjoint_block_of_layer hij hl)
  have hbb : ∀ x : Bool, x ≠ !x := fun x => by cases x <;> decide
  have key : ∀ j, j < C.t → ∀ E L : List (Fin C.t), E.Nodup → L.Nodup →
      (∀ i, i ∈ E ↔ i.val ≤ j ∧ C.layer i = b) → (∀ i, i ∈ L ↔ i.val ≤ j ∧ C.layer i = !b) →
      Rqc.CPLe (ceComp G (E ++ L)) (((c ^ j : ℝ) : ℂ) • F (C.upTo j)) := by
    intro j
    induction j with
    | zero =>
      intro ht E L hE hL hEm hLm
      set i₀ : Fin C.t := ⟨0, ht⟩ with hi₀
      have hup : C.upTo 0 = C.block i₀ := by
        ext x
        simp only [TileTree.upTo, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Nat.le_zero]
        constructor
        · rintro ⟨i, hi, hx⟩
          rwa [show i = i₀ from Fin.ext hi] at hx
        · intro hx; exact ⟨i₀, rfl, hx⟩
      have hdisj : List.Disjoint E L := by
        intro a ha hb
        exact hbb b (((hEm a).1 ha).2.symm.trans ((hLm a).1 hb).2)
      have hperm : (E ++ L).Perm [i₀] := by
        rw [List.perm_ext_iff_of_nodup (hE.append hL hdisj) (List.nodup_singleton _)]
        intro i
        rw [List.mem_append, hEm, hLm, List.mem_singleton]
        constructor
        · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact Fin.ext (by simp [hi₀]; omega)
        · rintro rfl
          cases h : C.layer i₀ <;> cases b <;> simp [hi₀]
      rw [List.perm_singleton.1 hperm, hup, pow_zero, Complex.ofReal_one, one_smul]
      exact Rqc.CPLe.refl _
    | succ j ih =>
      intro ht E L hE hL hEm hLm
      set i₀ : Fin C.t := ⟨j + 1, ht⟩ with hi₀
      have hjt : j < C.t := by omega
      have hpar : (C.par i₀).val ≤ j := by
        have h1 := C.par_lt i₀ (by simp [hi₀])
        have h2 : i₀.val = j + 1 := rfl
        rw [Fin.lt_def] at h1
        omega
      have hup : C.upTo (j + 1) = C.upTo j ∪ C.block i₀ := by
        ext x
        simp only [TileTree.upTo, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union]
        constructor
        · rintro ⟨i, hi, hx⟩
          rcases Nat.lt_or_ge i.val (j + 1) with h | h
          · exact Or.inl ⟨i, by omega, hx⟩
          · exact Or.inr (by rwa [show i = i₀ from Fin.ext (by simp [hi₀]; omega)] at hx)
        · rintro (⟨i, hi, hx⟩ | hx)
          · exact ⟨i, by omega, hx⟩
          · exact ⟨i₀, by simp [hi₀], hx⟩
      have hov : ℓ ≤ (C.upTo j ∩ C.block i₀).card := by
        refine (hℓ i₀).trans (Finset.card_le_card fun x hx => Finset.mem_inter.2 ⟨?_, C.tile_subset_block i₀ hx⟩)
        exact Finset.mem_biUnion.2 ⟨C.par i₀, by simp [hpar],
          C.tile_subset_block_par (by simp [hi₀]) hx⟩
      have hne : ∀ i : Fin C.t, i.val ≤ j → i ≠ i₀ := fun i hi h => by
        rw [h] at hi; simp [hi₀] at hi
      have hle : ∀ i : Fin C.t, i.val ≤ j + 1 → i ≠ i₀ → i.val ≤ j := fun i hi h => by
        by_contra h'
        exact h (Fin.ext (by simp [hi₀]; omega))
      by_cases hb : C.layer i₀ = b
      · have hmem : i₀ ∈ E := (hEm i₀).2 ⟨le_rfl, hb⟩
        have hE'm : ∀ i, i ∈ E.erase i₀ ↔ i.val ≤ j ∧ C.layer i = b := fun i => by
          rw [hE.mem_erase_iff, hEm]
          constructor
          · rintro ⟨hn, hi, hl⟩; exact ⟨hle i hi hn, hl⟩
          · rintro ⟨hi, hl⟩; exact ⟨hne i hi, by omega, hl⟩
        have hLm' : ∀ i, i ∈ L ↔ i.val ≤ j ∧ C.layer i = !b := fun i => by
          rw [hLm]
          constructor
          · rintro ⟨hi, hl⟩
            refine ⟨hle i hi fun h => ?_, hl⟩
            rw [h, hb] at hl; exact hbb b hl
          · rintro ⟨hi, hl⟩; exact ⟨by omega, hl⟩
        have ih' := ih hjt (E.erase i₀) L (hE.erase i₀) hL hE'm hLm'
        have hEc : ceComp G E = ceComp G (E.erase i₀) ∘ₗ G i₀ := by
          rw [ceComp_perm (List.perm_cons_erase hmem) fun a ha a' ha' =>
            hcomm a a' (((hEm a).1 ha).2.trans ((hEm a').1 ha').2.symm), ceComp_cons]
        have heq : ceComp G (E ++ L) = ceComp G (E.erase i₀ ++ L) ∘ₗ G i₀ := by
          rw [ceComp_append, ceComp_append, hEc, LinearMap.comp_assoc]
        rw [heq, hup]
        refine (ih'.comp_right (hF.cp _)).trans ?_
        rw [LinearMap.smul_comp]
        exact hF.cpLe_smul hc0 hov j
      · have hb' : C.layer i₀ = !b := by
          cases h : C.layer i₀ <;> cases b <;> simp_all
        have hmem : i₀ ∈ L := (hLm i₀).2 ⟨le_rfl, hb'⟩
        have hL'm : ∀ i, i ∈ L.erase i₀ ↔ i.val ≤ j ∧ C.layer i = !b := fun i => by
          rw [hL.mem_erase_iff, hLm]
          constructor
          · rintro ⟨hn, hi, hl⟩; exact ⟨hle i hi hn, hl⟩
          · rintro ⟨hi, hl⟩; exact ⟨hne i hi, by omega, hl⟩
        have hEm' : ∀ i, i ∈ E ↔ i.val ≤ j ∧ C.layer i = b := fun i => by
          rw [hEm]
          constructor
          · rintro ⟨hi, hl⟩
            refine ⟨hle i hi fun h => ?_, hl⟩
            rw [h] at hl; exact hb hl
          · rintro ⟨hi, hl⟩; exact ⟨by omega, hl⟩
        have ih' := ih hjt E (L.erase i₀) hE (hL.erase i₀) hEm' hL'm
        have hLc : ceComp G L = G i₀ ∘ₗ ceComp G (L.erase i₀) := by
          rw [ceComp_perm ((List.perm_cons_erase hmem).trans (List.perm_append_singleton _ _).symm)
            fun a ha a' ha' => hcomm a a' (((hLm a).1 ha).2.trans ((hLm a').1 ha').2.symm), ceComp_append]
          rfl
        have heq : ceComp G (E ++ L) = G i₀ ∘ₗ ceComp G (E ++ L.erase i₀) := by
          rw [ceComp_append, ceComp_append, hLc, LinearMap.comp_assoc]
        rw [heq, hup]
        refine (ih'.comp_left (hF.cp _)).trans ?_
        rw [LinearMap.comp_smul]
        have := hF.cpLe_smul hc0 (S := C.block i₀) (T := C.upTo j) (by rw [Finset.inter_comm]; exact hov) j
        rwa [Finset.union_comm] at this
  have ht : C.t - 1 < C.t := Nat.sub_lt C.t_pos one_pos
  have hmem : ∀ (L : List (Fin C.t)) (b' : Bool), L.Perm ((List.finRange C.t).filter fun i => C.layer i = b') →
      ∀ i, i ∈ L ↔ i.val ≤ C.t - 1 ∧ C.layer i = b' := fun L b' h i => by
    rw [h.mem_iff]
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  have hnd : ∀ (L : List (Fin C.t)) (b' : Bool), L.Perm ((List.finRange C.t).filter fun i => C.layer i = b') →
      L.Nodup := fun L b' h => h.nodup_iff.2 ((List.nodup_finRange _).filter _)
  have huniv : C.upTo (C.t - 1) = Finset.univ := by
    refine Finset.eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := C.cover x
    exact Finset.mem_biUnion.2 ⟨i, by simp; omega, C.tile_subset_block i hi⟩
  have := key (C.t - 1) ht L₁ L₂ (hnd L₁ b h₁) (hnd L₂ (!b) h₂) (hmem L₁ b h₁) (hmem L₂ (!b) h₂)
  rwa [huniv] at this

end Chain

/-! ## Pull-backs -/

section Pull

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem pullMap_eq_comp (e : κ ≃ ι) (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    Rqc.pullMap e E = Rqc.reindexL e.symm ∘ₗ E ∘ₗ Rqc.reindexL e := by
  refine LinearMap.ext fun Y => ?_
  rw [Rqc.pullMap_apply, LinearMap.comp_apply, LinearMap.comp_apply, Rqc.reindexL_apply, Rqc.reindexL_apply]
  rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem isCP_pullMap (e : κ ≃ ι) {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (h : Rqc.IsCP E) :
    Rqc.IsCP (Rqc.pullMap e E) := by
  rw [pullMap_eq_comp]
  exact (Rqc.isCP_reindexL _).comp (h.comp (Rqc.isCP_reindexL _))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem cpLe_pullMap (e : κ ≃ ι) {A B : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (h : Rqc.CPLe A B) :
    Rqc.CPLe (Rqc.pullMap e A) (Rqc.pullMap e B) := by
  rw [pullMap_eq_comp, pullMap_eq_comp]
  have h1 := h.comp_right (Rqc.isCP_reindexL e)
  have h2 := h1.comp_left (Rqc.isCP_reindexL e.symm)
  simpa only [LinearMap.comp_assoc] using h2

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem pullMap_smul (e : κ ≃ ι) (c : ℂ) (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    Rqc.pullMap e (c • E) = c • Rqc.pullMap e E :=
  LinearMap.ext fun Y => by
    rw [Rqc.pullMap_apply, LinearMap.smul_apply, LinearMap.smul_apply, Rqc.pullMap_apply]
    rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- A glue family pulled back along a relabelling. -/
theorem GlueFamily.pull (e : κ ≃ ι) {ℓ : ℕ} {c : ℝ} {F : Finset (Fin n) → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)}
    (hF : GlueFamily ℓ c F) : GlueFamily ℓ c fun S => Rqc.pullMap e (F S) where
  cp S := isCP_pullMap e (hF.cp S)
  comm S T h := by rw [← Rqc.pullMap_comp, ← Rqc.pullMap_comp, hF.comm S T h]
  glue S T h := by
    rw [← Rqc.pullMap_comp, ← pullMap_smul]
    exact cpLe_pullMap e (hF.glue S T h)

end Pull

/-! ## Instances -/

section Inst

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The forward region twirls form a glue family (pulled back from the sector `(p, 0)`). -/
theorem glueFamily_latFwdCE (hq : 1 ≤ q) {k ℓ : ℕ} (hpk : p ≤ k) (h2r : 2 * k ^ 2 ≤ q ^ ℓ) :
    GlueFamily ℓ (glueC q k ℓ) (latFwdCE (n := n) (q := q) p p' α) :=
  (glueFamily_regionCE p 0 ((Fin p' → StrongDesign.Reg n q) × α) hq (Or.inr rfl) (by omega) h2r).pull
    (fwdSplit p p' α)

/-- The conjugate region twirls form a glue family (pulled back from the sector `(0, p')`). -/
theorem glueFamily_latConjCE (hq : 1 ≤ q) {k ℓ : ℕ} (hpk : p' ≤ k) (h2r : 2 * k ^ 2 ≤ q ^ ℓ) :
    GlueFamily ℓ (glueC q k ℓ) (latConjCE (n := n) (q := q) p p' α) :=
  (glueFamily_regionCE 0 p' ((Fin p → StrongDesign.Reg n q) × α) hq (Or.inl rfl) (by omega) h2r).pull
    (conjSplit p p' α)

end Inst

/-! ## The chains used by the block middle -/

section Chains

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem ceComp_comm_of_comm {F : κ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)} {A : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (h : ∀ i, F i ∘ₗ A = A ∘ₗ F i) : ∀ L : List κ, ceComp F L ∘ₗ A = A ∘ₗ ceComp F L
  | [] => rfl
  | i :: L => by
    rw [ceComp_cons, LinearMap.comp_assoc, h i, ← LinearMap.comp_assoc, ceComp_comm_of_comm h L,
      LinearMap.comp_assoc]

omit [Fintype ι] [DecidableEq ι] in
/-- The composition of products `G i ∘ F i` with `F i` commuting with every `G j`. -/
theorem ceComp_comp_of_comm {F G : κ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)}
    (h : ∀ i j, F i ∘ₗ G j = G j ∘ₗ F i) :
    ∀ L : List κ, ceComp (fun i => G i ∘ₗ F i) L = ceComp G L ∘ₗ ceComp F L
  | [] => rfl
  | i :: L => by
    rw [ceComp_cons, ceComp_comp_of_comm h L, ceComp_cons, ceComp_cons]
    have hc := ceComp_comm_of_comm (F := F) (A := G i) (fun j => h j i) L
    simp only [LinearMap.comp_assoc]
    congr 1
    rw [← LinearMap.comp_assoc, hc, LinearMap.comp_assoc]

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **The chain in an ordinary sector**: the exact block twirls of the two layers are `≤_CP c^{t−1} E`,
`c = glueC q k ℓ`. -/
theorem cpLe_ceComp_regionCE (hq : 1 ≤ q) {k ℓ : ℕ} (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k)
    (h2r : 2 * k ^ 2 ≤ q ^ ℓ) (C : TileTree n) (hℓ : ∀ i, ℓ ≤ (C.tile i).card) (b : Bool)
    (L₁ L₂ : List (Fin C.t)) (h₁ : L₁.Perm ((List.finRange C.t).filter fun i => C.layer i = b))
    (h₂ : L₂.Perm ((List.finRange C.t).filter fun i => C.layer i = !b)) :
    Rqc.CPLe (ceComp (fun i => regionCE (q := q) p p' α (C.block i)) (L₁ ++ L₂))
      (((glueC q k ℓ ^ (C.t - 1) : ℝ) : ℂ) • haarCE p p' α) := by
  rw [haarCE_eq_regionCE_univ]
  exact cpLe_ceComp_chain C (one_le_glueC q k ℓ) (glueFamily_regionCE p p' α hq hs hpk h2r) hℓ b L₁ L₂ h₁ h₂

/-- **The chain of independent twirls** in any sector with `p, p' ≤ k`: the independent block twirls of the two
layers are `≤_CP c^{2(t−1)} F_univ`, `c = glueC q k ℓ`. -/
theorem cpLe_ceComp_latIndepCE (hq : 1 ≤ q) {k ℓ : ℕ} (hpk : p ≤ k) (hpk' : p' ≤ k)
    (h2r : 2 * k ^ 2 ≤ q ^ ℓ) (C : TileTree n) (hℓ : ∀ i, ℓ ≤ (C.tile i).card) (b : Bool)
    (L₁ L₂ : List (Fin C.t)) (h₁ : L₁.Perm ((List.finRange C.t).filter fun i => C.layer i = b))
    (h₂ : L₂.Perm ((List.finRange C.t).filter fun i => C.layer i = !b)) :
    Rqc.CPLe (ceComp (fun i => latIndepCE (q := q) p p' α (C.block i)) (L₁ ++ L₂))
      ((((glueC q k ℓ ^ (C.t - 1)) ^ 2 : ℝ) : ℂ) • latIndepCE p p' α Finset.univ) := by
  have hF := cpLe_ceComp_chain C (one_le_glueC q k ℓ) (glueFamily_latFwdCE p p' α hq hpk h2r) hℓ b L₁ L₂ h₁ h₂
  have hG := cpLe_ceComp_chain C (one_le_glueC q k ℓ) (glueFamily_latConjCE p p' α hq hpk' h2r) hℓ b L₁ L₂ h₁ h₂
  have hcomm : ∀ i j : Fin C.t, latFwdCE (q := q) p p' α (C.block i) ∘ₗ latConjCE p p' α (C.block j) =
      latConjCE p p' α (C.block j) ∘ₗ latFwdCE p p' α (C.block i) :=
    fun i j => LinearMap.ext fun X => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      exact latFwdCE_latConjCE_comm p p' α (C.block i) (C.block j) X
  have e : ceComp (fun i => latIndepCE (q := q) p p' α (C.block i)) (L₁ ++ L₂) =
      ceComp (fun i => latConjCE (q := q) p p' α (C.block i)) (L₁ ++ L₂) ∘ₗ
        ceComp (fun i => latFwdCE (q := q) p p' α (C.block i)) (L₁ ++ L₂) :=
    ceComp_comp_of_comm (F := fun i => latFwdCE (q := q) p p' α (C.block i))
      (G := fun i => latConjCE (q := q) p p' α (C.block i)) hcomm _
  rw [e]
  have hc0 : (0 : ℂ) ≤ ((glueC q k ℓ ^ (C.t - 1) : ℝ) : ℂ) :=
    Complex.zero_le_real.2 (pow_nonneg (by linarith [one_le_glueC q k ℓ]) _)
  have hcp : Rqc.IsCP (((glueC q k ℓ ^ (C.t - 1) : ℝ) : ℂ) • latConjCE (n := n) (q := q) p p' α Finset.univ) :=
    ((glueFamily_latConjCE p p' α hq hpk' h2r).cp Finset.univ).smul hc0
  have h := Rqc.CPLe.comp hcp (isCP_ceComp (fun i => (glueFamily_latFwdCE p p' α hq hpk h2r).cp _) _) hG hF
  have e2 : (((glueC q k ℓ ^ (C.t - 1) : ℝ) : ℂ) • latConjCE (n := n) (q := q) p p' α Finset.univ) ∘ₗ
      (((glueC q k ℓ ^ (C.t - 1) : ℝ) : ℂ) • latFwdCE (n := n) (q := q) p p' α Finset.univ) =
      ((((glueC q k ℓ ^ (C.t - 1)) ^ 2 : ℝ) : ℂ) • latIndepCE p p' α Finset.univ) := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, ← Complex.ofReal_mul, ← sq, latIndepCE]
  rwa [e2] at h

end Chains

end StrongKDesign
