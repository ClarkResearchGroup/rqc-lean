import Misc.Designs.Sharpenings.GridWeakThird.Islands
import Misc.Designs.Sharpenings.GridWeakThird.JumpWeight
import Misc.Designs.Sharpenings.GridWeakThird.Regions

/-!
# The jump: all islands disappear at once

`s = 2 D (P₀ + 1)` layers are read at a partition that is flat off `J`. Every island is joined to the block around it, except
with weight `siteLoss`. If this fails, the sites near the island are bad. The islands are independent, because their light
cones are disjoint. The leading term of the depth comes from this step.

* `IslandState`: the partition while some islands are not yet treated. `IslandState.glue`, `IslandState.iso`: this state
  survives the two results at one island.
* `jump_le`: the jump.
-/

open Finset Matrix

noncomputable section

namespace StrongKDesign.GridK

open StrongDesign
open BlockEquilibration (eta zero_lt_eta eta_le_one)
open StrongDesign.GridWeak (box dg cone cuts slab wt)

variable {q L D : ℕ}

/-! ## Distances -/

private theorem mem_box_swap {x z : Fin (L ^ D)} {ρ : ℕ} (h : x ∈ box z ρ) : z ∈ box x ρ :=
  GridWeak.mem_box.2 fun i => (GridWeak.mem_box.1 h i).symm

private theorem mem_box_add {x y z : Fin (L ^ D)} {a b : ℕ} (hx : x ∈ box z a) (hy : y ∈ box x b) :
    y ∈ box z (a + b) :=
  GridWeak.mem_box.2 fun i => by
    have h1 := GridWeak.mem_box.1 hx i
    have h2 := GridWeak.mem_box.1 hy i
    omega

private theorem mem_thick_of_adj {S : Finset (Fin (L ^ D))} {ρ : ℕ} {y y' : Fin (L ^ D)} (ha : gridDAdj L D y y')
    (hy : y ∈ thick S ρ) : y' ∈ thick S (ρ + 1) := by
  obtain ⟨z, hz, hyz⟩ := mem_thick.1 hy
  exact mem_thick.2 ⟨z, hz, GridWeak.mem_box_of_adj ha hyz⟩

/-- If one end of an edge is near `S`, then both ends are. -/
private theorem ends_mem_thick {S : Finset (Fin (L ^ D))} {ρ : ℕ} {y y' : Fin (L ^ D)} (ha : gridDAdj L D y y')
    (h : y ∈ thick S ρ ∨ y' ∈ thick S ρ) : y ∈ thick S (ρ + 1) ∧ y' ∈ thick S (ρ + 1) := by
  rcases h with h | h
  · exact ⟨thick_mono subset_rfl (Nat.le_succ ρ) h, mem_thick_of_adj ha h⟩
  · exact ⟨mem_thick_of_adj (GridD.gridDAdj_symm ha) h, thick_mono subset_rfl (Nat.le_succ ρ) h⟩

/-- Islands at a distance of more than `4 s` have disjoint neighbourhoods up to the distance `2 s`. -/
private theorem disjoint_thick {S S' : Finset (Fin (L ^ D))} {s : ℕ} (h : Disjoint (thick S (4 * s)) S') :
    Disjoint (thick S (2 * s)) (thick S' (2 * s)) := by
  refine Finset.disjoint_left.2 fun u hu hu' => ?_
  obtain ⟨z, hz, huz⟩ := mem_thick.1 hu
  obtain ⟨z', hz', huz'⟩ := mem_thick.1 hu'
  have h1 : z' ∈ box z (2 * s + 2 * s) := mem_box_add huz (mem_box_swap huz')
  have h2 : z' ∈ box z (4 * s) := GridWeak.box_mono z (by omega) h1
  exact Finset.disjoint_left.1 h (mem_thick.2 ⟨z, hz, h2⟩) hz'

/-! ## Blocks of the new partitions -/

private theorem jump_single_mem_isoP {n : ℕ} (P : List (Finset (Fin n))) {S : Finset (Fin n)} {z : Fin n} (hz : z ∈ S) :
    {z} ∈ isoP P S := by
  unfold isoP singlesOn
  refine List.mem_append_left _ (List.mem_map.2 ⟨z, List.mem_filter.2 ⟨List.mem_finRange z, ?_⟩, rfl⟩)
  simpa using hz

private theorem jump_sdiff_mem_isoP {n : ℕ} {P : List (Finset (Fin n))} (S : Finset (Fin n)) {A : Finset (Fin n)}
    (hA : A ∈ P) : A \ S ∈ isoP P S := by
  unfold isoP
  exact List.mem_append_right _ (List.mem_map.2 ⟨A, hA, rfl⟩)

private theorem jump_self_mem_glueP {n : ℕ} (P : List (Finset (Fin n))) (S : Finset (Fin n)) : S ∈ glueP P S := by
  unfold glueP
  exact List.mem_cons_self

private theorem jump_sdiff_mem_glueP {n : ℕ} {P : List (Finset (Fin n))} (S : Finset (Fin n)) {A : Finset (Fin n)}
    (hA : A ∈ P) : A \ S ∈ glueP P S := by
  unfold glueP
  exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨A, hA, rfl⟩)

private theorem jump_singleton_sdiff_eq {n : ℕ} {S : Finset (Fin n)} {z : Fin n} (hz : z ∉ S) :
    ({z} : Finset (Fin n)) \ S = {z} :=
  Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_left.2 hz)

/-- A single site is not in a block with another site. -/
private theorem jump_notMem_block {n : ℕ} {P : List (Finset (Fin n))} (hP : ValidP P) {z v : Fin n} {G : Finset (Fin n)}
    (hz : {z} ∈ P) (hG : G ∈ P) (hv : v ∈ G) (hne : v ≠ z) : z ∉ G := fun h => by
  have h1 : G = {z} := validP_block_unique hP hG hz h (Finset.mem_singleton_self z)
  rw [h1] at hv
  exact hne (Finset.mem_singleton.1 hv)

/-! ## The state while the islands are treated -/

/-- The partition `Q` when the islands `S x`, `x ∈ F`, are not yet treated: their sites are single, each of them has a block
around it, and every edge of the grid is in one block, inside `J`, or at one of these islands. -/
structure IslandState (S : Fin (L ^ D) → Finset (Fin (L ^ D))) (s : ℕ) (F J : Finset (Fin (L ^ D)))
    (Q : List (Finset (Fin (L ^ D)))) : Prop where
  valid : ValidP Q
  single : ∀ x ∈ F, ∀ z ∈ S x, {z} ∈ Q
  block : ∀ x ∈ F, ∃ G ∈ Q, thick (S x) (2 * s) ⊆ S x ∪ G
  edge : ∀ y y', gridDAdj L D y y' → Together Q y y' ∨ (y ∈ J ∧ y' ∈ J) ∨ ∃ x ∈ F, y ∈ S x ∨ y' ∈ S x

/-- The island `S x` is joined to the block `G` around it. -/
theorem IslandState.glue {S : Fin (L ^ D) → Finset (Fin (L ^ D))} {s : ℕ} (hs : 1 ≤ s)
    (hsep : ∀ x x', x ≠ x' → Disjoint (thick (S x) (4 * s)) (S x')) {F J : Finset (Fin (L ^ D))}
    {Q : List (Finset (Fin (L ^ D)))} {x : Fin (L ^ D)} (hx : x ∉ F) (h : IslandState S s (insert x F) J Q)
    {G : Finset (Fin (L ^ D))} (hG : G ∈ Q) (hGx : thick (S x) (2 * s) ⊆ S x ∪ G) {v : Fin (L ^ D)}
    (hv : v ∈ thick (S x) (2 * s)) (hvG : v ∈ G) : IslandState S s F J (glueP Q (S x ∪ G)) := by
  have hne : ∀ x' ∈ F, x ≠ x' := fun x' hx' e => hx (by rw [e]; exact hx')
  have hNN : ∀ x' ∈ F, Disjoint (thick (S x) (2 * s)) (thick (S x') (2 * s)) := fun x' hx' =>
    disjoint_thick (hsep x x' (hne x' hx'))
  have hout : ∀ x' ∈ F, ∀ z ∈ S x', z ∉ S x ∪ G := by
    intro x' hx' z hz hzK
    have hzN : z ∉ thick (S x) (2 * s) := fun hc =>
      Finset.disjoint_left.1 (hNN x' hx') hc (subset_thick (S x') (2 * s) hz)
    rcases mem_union.1 hzK with h1 | h1
    · exact hzN (subset_thick (S x) (2 * s) h1)
    · have hvz : v ≠ z := fun e => hzN (by rw [← e]; exact hv)
      exact jump_notMem_block h.valid (h.single x' (mem_insert_of_mem hx') z hz) hG hvG hvz h1
  refine ⟨validP_glueP h.valid _, fun x' hx' z hz => ?_, fun x' hx' => ?_, fun y y' ha => ?_⟩
  · have h1 := jump_sdiff_mem_glueP (S x ∪ G) (h.single x' (mem_insert_of_mem hx') z hz)
    rw [jump_singleton_sdiff_eq (hout x' hx' z hz)] at h1
    exact h1
  · obtain ⟨G', hG', hGx'⟩ := h.block x' (mem_insert_of_mem hx')
    by_cases hGG : G' = G
    · refine ⟨S x ∪ G, jump_self_mem_glueP Q _, fun u hu => ?_⟩
      rcases mem_union.1 (hGx' hu) with h1 | h1
      · exact mem_union_left _ h1
      · rw [hGG] at h1
        exact mem_union_right _ (mem_union_right _ h1)
    · refine ⟨G' \ (S x ∪ G), jump_sdiff_mem_glueP _ hG', fun u hu => ?_⟩
      rcases mem_union.1 (hGx' hu) with h1 | h1
      · exact mem_union_left _ h1
      · refine mem_union_right _ (mem_sdiff.2 ⟨h1, fun hK => ?_⟩)
        rcases mem_union.1 hK with h2 | h2
        · exact Finset.disjoint_left.1 (hNN x' hx') (subset_thick (S x) (2 * s) h2) hu
        · exact hGG (validP_block_unique h.valid hG' hG h1 h2)
  · rcases h.edge y y' ha with ⟨A, hA, hy, hy'⟩ | h1 | ⟨x', hx', h1⟩
    · refine Or.inl ?_
      by_cases hc : Disjoint A (S x ∪ G)
      · have h2 := jump_sdiff_mem_glueP (S x ∪ G) hA
        rw [Finset.sdiff_eq_self_of_disjoint hc] at h2
        exact ⟨A, h2, hy, hy'⟩
      · obtain ⟨z, hzA, hzK⟩ := Finset.not_disjoint_iff.1 hc
        have hAK : A ⊆ S x ∪ G := by
          rcases mem_union.1 hzK with h2 | h2
          · have h3 : A = {z} := validP_block_unique h.valid hA (h.single x (mem_insert_self x F) z h2) hzA
              (Finset.mem_singleton_self z)
            rw [h3]
            exact Finset.singleton_subset_iff.2 hzK
          · have h3 : A = G := validP_block_unique h.valid hA hG hzA h2
            rw [h3]
            exact fun u hu => mem_union_right _ hu
        exact ⟨S x ∪ G, jump_self_mem_glueP Q _, hAK hy, hAK hy'⟩
    · exact Or.inr (Or.inl h1)
    · rcases mem_insert.1 hx' with he | hxF
      · rw [he] at h1
        have h2 := ends_mem_thick (ρ := 0) ha (h1.imp (fun h => subset_thick (S x) 0 h) fun h => subset_thick (S x) 0 h)
        have h3 : thick (S x) (0 + 1) ⊆ S x ∪ G := fun u hu => hGx (thick_mono subset_rfl (by omega) hu)
        exact Or.inl ⟨S x ∪ G, jump_self_mem_glueP Q _, h3 h2.1, h3 h2.2⟩
      · exact Or.inr (Or.inr ⟨x', hxF, h1⟩)

/-- The jump fails at the island `S x`: the sites up to the distance `2 s` become single sites. -/
theorem IslandState.iso {S : Fin (L ^ D) → Finset (Fin (L ^ D))} {s : ℕ}
    (hsep : ∀ x x', x ≠ x' → Disjoint (thick (S x) (4 * s)) (S x')) {F J : Finset (Fin (L ^ D))}
    {Q : List (Finset (Fin (L ^ D)))} {x : Fin (L ^ D)} (hx : x ∉ F) (h : IslandState S s (insert x F) J Q) :
    IslandState S s F (J ∪ thick (S x) (2 * s + 1)) (isoP Q (thick (S x) (2 * s))) := by
  have hne : ∀ x' ∈ F, x ≠ x' := fun x' hx' e => hx (by rw [e]; exact hx')
  have hNN : ∀ x' ∈ F, Disjoint (thick (S x) (2 * s)) (thick (S x') (2 * s)) := fun x' hx' =>
    disjoint_thick (hsep x x' (hne x' hx'))
  refine ⟨validP_isoP h.valid _, fun x' hx' z hz => ?_, fun x' hx' => ?_, fun y y' ha => ?_⟩
  · have hzN : z ∉ thick (S x) (2 * s) := fun hc =>
      Finset.disjoint_left.1 (hNN x' hx') hc (subset_thick (S x') (2 * s) hz)
    have h1 := jump_sdiff_mem_isoP (thick (S x) (2 * s)) (h.single x' (mem_insert_of_mem hx') z hz)
    rw [jump_singleton_sdiff_eq hzN] at h1
    exact h1
  · obtain ⟨G', hG', hGx'⟩ := h.block x' (mem_insert_of_mem hx')
    refine ⟨G' \ thick (S x) (2 * s), jump_sdiff_mem_isoP _ hG', fun u hu => ?_⟩
    rcases mem_union.1 (hGx' hu) with h1 | h1
    · exact mem_union_left _ h1
    · exact mem_union_right _ (mem_sdiff.2 ⟨h1, fun hc => Finset.disjoint_left.1 (hNN x' hx') hc hu⟩)
  · have hnear : y ∈ thick (S x) (2 * s) ∨ y' ∈ thick (S x) (2 * s) →
        y ∈ J ∪ thick (S x) (2 * s + 1) ∧ y' ∈ J ∪ thick (S x) (2 * s + 1) := fun hc => by
      have h2 := ends_mem_thick ha hc
      exact ⟨mem_union_right _ h2.1, mem_union_right _ h2.2⟩
    rcases h.edge y y' ha with ⟨A, hA, hy, hy'⟩ | h1 | ⟨x', hx', h1⟩
    · by_cases hc : y ∈ thick (S x) (2 * s) ∨ y' ∈ thick (S x) (2 * s)
      · exact Or.inr (Or.inl (hnear hc))
      · obtain ⟨hc1, hc2⟩ := not_or.1 hc
        exact Or.inl ⟨A \ thick (S x) (2 * s), jump_sdiff_mem_isoP _ hA, mem_sdiff.2 ⟨hy, hc1⟩, mem_sdiff.2 ⟨hy', hc2⟩⟩
    · exact Or.inr (Or.inl ⟨mem_union_left _ h1.1, mem_union_left _ h1.2⟩)
    · rcases mem_insert.1 hx' with he | hxF
      · rw [he] at h1
        exact Or.inr (Or.inl (hnear (h1.imp (fun h => subset_thick (S x) (2 * s) h)
          fun h => subset_thick (S x) (2 * s) h)))
      · exact Or.inr (Or.inr ⟨x', hxF, h1⟩)

/-! ## One island after the other -/

private theorem exp_half_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(1 / 2 : ℝ))) (Real.exp_pos (1 / 2 : ℝ)).le
  rw [h1] at h2
  linarith only [h2]

/-- A failure with weight `δ` that costs a factor `2` costs `exp δ` in the mean. -/
private theorem mix_le {H E δ A B T : ℝ} (hH : 0 ≤ H) (hE : 0 ≤ E) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : T ≤ (1 - δ) * A + δ * B) (hA : A ≤ H * E) (hB : B ≤ H * (E * 2)) : T ≤ H * (E * Real.exp δ) := by
  have h1 := mul_le_mul_of_nonneg_left hA (sub_nonneg.2 hδ1)
  have h2 := mul_le_mul_of_nonneg_left hB hδ0
  have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp δ) (mul_nonneg hH hE)
  calc T ≤ (1 - δ) * (H * E) + δ * (H * (E * 2)) := by linarith only [h, h1, h2]
    _ = H * E * (δ + 1) := by ring
    _ ≤ H * E * Real.exp δ := h3
    _ = H * (E * Real.exp δ) := by ring

/-- **Induction over the islands.** The word `c` is read at every island `S x`, `x ∈ F`. There it joins the island to its
block except with weight `δ x`. -/
private theorem islands_le (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]
    (Y : Matrix (PReg (L ^ D) q t 0 × α) (PReg (L ^ D) q t 0 × α) ℂ) (l c : List (Edge (L ^ D)))
    {S : Fin (L ^ D) → Finset (Fin (L ^ D))} {s : ℕ} (hs : 1 ≤ s)
    (hsep : ∀ x x', x ≠ x' → Disjoint (thick (S x) (4 * s)) (S x')) {δ : Fin (L ^ D) → ℝ} (hδ0 : ∀ x, 0 ≤ δ x)
    (hδ1 : ∀ x, δ x ≤ 1) {H y : ℝ} (hH : 0 ≤ H) (hy : 0 ≤ y)
    (hcard : ∀ x, y * ((thick (S x) (2 * s + 1)).card : ℝ) ≤ 1 / 2)
    (hgap : ∀ (x : Fin (L ^ D)) (G : Finset (Fin (L ^ D))), G.Nonempty → Disjoint (S x) G →
      (∀ e ∈ coneIn c (thick (S x) s), e.1.1 ∈ S x ∪ G ∧ e.1.2 ∈ S x ∪ G) →
      ∀ V : Matrix (PReg (L ^ D) q t 0 × α) (PReg (L ^ D) q t 0 × α) ℂ, regionCE t 0 α G V = V →
        regionCE t 0 α (S x ∪ G) V = 0 →
          hsN (chanList t 0 α (coneIn c (thick (S x) s)).reverse V) ≤ δ x * hsN V)
    (hrest : ∀ Cs : List (List (Edge (L ^ D))), (∀ c' ∈ Cs, IsLayer c') → Cs.length = s →
      ∀ (P : List (Finset (Fin (L ^ D)))) (J : Finset (Fin (L ^ D))), ValidP P → FlatOff P J →
        procK t α Y (l ++ Cs.flatten) P ≤ H * Real.exp (y * J.card)) (F : Finset (Fin (L ^ D))) :
    (∀ x ∈ F, ∃ v ∈ thick (S x) (2 * s), v ∉ S x) → ∀ Cs : List (List (Edge (L ^ D))), (∀ c' ∈ Cs, IsLayer c') →
      Cs.length = s → (∀ x ∈ F, coneIn Cs.flatten (thick (S x) s) = coneIn c (thick (S x) s)) →
        ∀ (J : Finset (Fin (L ^ D))) (Q : List (Finset (Fin (L ^ D)))), IslandState S s F J Q →
          procK t α Y (l ++ Cs.flatten) Q ≤ H * Real.exp (y * J.card + ∑ x ∈ F, δ x) := by
  induction F using Finset.induction_on with
  | empty =>
    intro _ Cs hC hlen _ J Q h
    rw [Finset.sum_empty, add_zero]
    refine hrest Cs hC hlen Q J h.valid fun y₁ y₂ ha => ?_
    rcases h.edge y₁ y₂ ha with h1 | h1 | ⟨x, hx, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
    · exact absurd hx (Finset.notMem_empty x)
  | insert x F hx ih =>
    intro hbd Cs hC hlen hcI J Q h
    have hxI : x ∈ insert x F := mem_insert_self x F
    obtain ⟨G, hG, hGx⟩ := h.block x hxI
    obtain ⟨v, hv, hvS⟩ := hbd x hxI
    have hvG : v ∈ G := (mem_union.1 (hGx hv)).resolve_left hvS
    have hdis : Disjoint (S x) G := Finset.disjoint_left.2 fun z hz =>
      jump_notMem_block h.valid (h.single x hxI z hz) hG hvG fun e => hvS (by rw [e]; exact hz)
    have hcone : ∀ x', cone Cs.flatten (thick (S x') s) ⊆ thick (S x') (2 * s) := fun x' => by
      have h1 := cone_flatten_subset hC (S x') s
      rw [hlen, ← two_mul s] at h1
      exact h1
    have hA : ∀ e ∈ coneIn Cs.flatten (thick (S x) s), e.1.1 ∈ thick (S x) (2 * s) ∧ e.1.2 ∈ thick (S x) (2 * s) :=
      fun e he => ⟨hcone x (coneIn_subset_cone he).1, hcone x (coneIn_subset_cone he).2⟩
    have hcx := hcI x hxI
    have hgx : ∀ V : Matrix (PReg (L ^ D) q t 0 × α) (PReg (L ^ D) q t 0 × α) ℂ, regionCE t 0 α G V = V →
        regionCE t 0 α (S x ∪ G) V = 0 →
          hsN (chanList t 0 α (coneIn Cs.flatten (thick (S x) s)).reverse V) ≤ δ x * hsN V := by
      intro V hV hV0
      rw [hcx]
      refine hgap x G ⟨v, hvG⟩ hdis (fun e he => ?_) V hV hV0
      rw [← hcx] at he
      exact ⟨hGx (hA e he).1, hGx (hA e he).2⟩
    have h1 := procK_jump_le t α h.valid Y (l ++ coneOut Cs.flatten (thick (S x) s)) hG (h.single x hxI) hdis
      (subset_thick (S x) (2 * s)) hGx hA (hδ0 x) hgx
    rw [← procK_cone_split t α Y l Cs.flatten (thick (S x) s) Q] at h1
    obtain ⟨Cs', hCs', hlen', hC'⟩ := exists_layers_coneOut hC (thick (S x) s)
    have hcI' : ∀ x' ∈ F, coneIn Cs'.flatten (thick (S x') s) = coneIn c (thick (S x') s) := by
      intro x' hx'
      have hne : x ≠ x' := fun e => hx (by rw [e]; exact hx')
      have h2 : Disjoint (cone Cs.flatten (thick (S x) s)) (cone Cs.flatten (thick (S x') s)) :=
        (disjoint_thick (hsep x x' hne)).mono (hcone x) (hcone x')
      rw [← hCs', (coneIn_coneOut h2).1]
      exact hcI x' (mem_insert_of_mem hx')
    have hbd' : ∀ x' ∈ F, ∃ v ∈ thick (S x') (2 * s), v ∉ S x' := fun x' hx' => hbd x' (mem_insert_of_mem hx')
    rw [hCs'] at h1
    have h2 := ih hbd' Cs' hC' (hlen'.trans hlen) hcI' J _ (IslandState.glue hs hsep hx h hG hGx hv hvG)
    have h3 := ih hbd' Cs' hC' (hlen'.trans hlen) hcI' _ _ (IslandState.iso hsep hx h)
    have h4 : ((J ∪ thick (S x) (2 * s + 1)).card : ℝ) ≤ J.card + (thick (S x) (2 * s + 1)).card := by
      exact_mod_cast card_union_le J (thick (S x) (2 * s + 1))
    have h5 := mul_le_mul_of_nonneg_left h4 hy
    rw [mul_add] at h5
    have h6 := hcard x
    have h7 : Real.exp (y * ((J ∪ thick (S x) (2 * s + 1)).card : ℝ) + ∑ x' ∈ F, δ x') ≤
        Real.exp (y * J.card + ∑ x' ∈ F, δ x') * 2 := by
      refine (Real.exp_le_exp.2 (?_ : _ ≤ (y * J.card + ∑ x' ∈ F, δ x') + 1 / 2)).trans ?_
      · linarith only [h5, h6]
      · rw [Real.exp_add (y * (J.card : ℝ) + ∑ x' ∈ F, δ x') (1 / 2)]
        exact mul_le_mul_of_nonneg_left exp_half_le (Real.exp_pos _).le
    have h8 := mix_le hH (Real.exp_pos (y * J.card + ∑ x' ∈ F, δ x')).le (hδ0 x) (hδ1 x) h1 h2
      (h3.trans (mul_le_mul_of_nonneg_left h7 hH))
    rw [Finset.sum_insert hx, show y * (J.card : ℝ) + (δ x + ∑ x' ∈ F, δ x') = (y * J.card + ∑ x' ∈ F, δ x') + δ x by
      ring, Real.exp_add]
    exact h8

/-! ## The jump -/

/-- **The jump.** Let `H exp (y |J'|)` bound the squared norm at every partition that is flat off `J'`, for the word `l`
followed by any `s` layers. Then after the `s` layers of the jump the exponent contains only the sites that are not tame,
and the sum of `siteLoss` over all sites. -/
theorem jump_le (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q) (hqt : 3 ≤ q ∨ q = 2 ∧ t ≤ 3)
    (hD : 2 ≤ D) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    (hpair : ∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1)
    (Y : Matrix (PReg (L ^ D) q t 0 × α) (PReg (L ^ D) q t 0 × α) ℂ) (l : List (Edge (L ^ D))) (a : ℕ)
    {m w P₀ : ℕ} (hw : 4 * (2 * D * (P₀ + 1)) ≤ w) (hL : 2 * (m * w + 2 * (2 * D * (P₀ + 1))) + 2 ≤ L) {H y : ℝ}
    (hH : 0 ≤ H) (hy : 0 ≤ y) (hy1 : y * (2 * (m * w + 2 * (2 * D * (P₀ + 1)) + 1) + 1) ^ D ≤ 1 / 2)
    (hrest : ∀ Cs : List (List (Edge (L ^ D))), (∀ c ∈ Cs, IsLayer c) → Cs.length = 2 * D * (P₀ + 1) →
      ∀ (P : List (Finset (Fin (L ^ D)))) (J : Finset (Fin (L ^ D))), ValidP P → FlatOff P J →
        procK t α Y (l ++ Cs.flatten) P ≤ H * Real.exp (y * J.card))
    {P : List (Finset (Fin (L ^ D)))} (hP : ValidP P) {J : Finset (Fin (L ^ D))} (hJ : FlatOff P J) :
    procK t α Y (l ++ slab L D σ (2 * D * a) (2 * D * (P₀ + 1))) P ≤
      H * Real.exp (y * (wild J m w).card +
        ∑ x : Fin (L ^ D), siteLoss q D P₀ (m * w + 2 * (2 * D * (P₀ + 1))) x) := by
  have hD0 : 0 < 2 * D := by omega
  have hs0 : 0 < 2 * D * (P₀ + 1) := Nat.mul_pos hD0 (Nat.succ_pos P₀)
  have hs : 1 ≤ 2 * D * (P₀ + 1) := hs0
  obtain ⟨S, G, hSb, hSG, hsep, hedge⟩ := exists_islands hD (m := m) (w := w) (h := 4 * (2 * D * (P₀ + 1)))
    (by omega) hw (by omega) hP hJ
  obtain ⟨Cs, hCs, hlen, hC⟩ := exists_layers_slab (L := L) σ (2 * D * a) (2 * D * (P₀ + 1))
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin (L ^ D)), ∀ x, x ∈ F ↔ (S x).Nonempty :=
    ⟨univ.filter fun x => (S x).Nonempty, fun x => by simp only [mem_filter, mem_univ, true_and]⟩
  have hbd : ∀ x ∈ F, ∃ v ∈ thick (S x) (2 * (2 * D * (P₀ + 1))), v ∉ S x := by
    intro x hx
    obtain ⟨v, v', h1, h2, h3⟩ := exists_edge_of_subset_box hD (ρ := m * w)
      (b := m * w + 2 * (2 * D * (P₀ + 1))) (by omega) hL (hSb x) ((hF x).1 hx)
    have h4 : v ∈ thick (S x) (0 + 1) := mem_thick_of_adj (GridD.gridDAdj_symm h3) (subset_thick (S x) 0 h2)
    exact ⟨v, thick_mono subset_rfl (by omega) h4, h1⟩
  -- the state before the first island
  have hst : IslandState S (2 * D * (P₀ + 1)) F (wild J m w) (isoP P (univ.biUnion S)) := by
    refine ⟨validP_isoP hP _, fun x _ z hz => jump_single_mem_isoP P (mem_biUnion.2 ⟨x, mem_univ x, hz⟩), fun x hx => ?_,
      fun y₁ y₂ ha => ?_⟩
    · obtain ⟨h1, -, -, h2⟩ := hSG x ((hF x).1 hx)
      refine ⟨G x \ univ.biUnion S, jump_sdiff_mem_isoP _ h1, fun u hu => ?_⟩
      have h4 : u ∈ thick (S x) (4 * (2 * D * (P₀ + 1))) := thick_mono subset_rfl (by omega) hu
      by_cases hux : u ∈ S x
      · exact mem_union_left _ hux
      · refine mem_union_right _ (mem_sdiff.2 ⟨(mem_union.1 (h2 h4)).resolve_left hux, fun hU => ?_⟩)
        obtain ⟨x', -, hx'⟩ := mem_biUnion.1 hU
        by_cases he : x = x'
        · exact hux (by rw [he]; exact hx')
        · exact Finset.disjoint_left.1 (hsep x x' he) h4 hx'
    · rcases hedge y₁ y₂ ha with ⟨A, hA, h1, h2⟩ | h1 | ⟨x, hx⟩
      · by_cases hU₁ : y₁ ∈ univ.biUnion S
        · obtain ⟨x, -, hx⟩ := mem_biUnion.1 hU₁
          exact Or.inr (Or.inr ⟨x, (hF x).2 ⟨y₁, hx⟩, Or.inl hx⟩)
        by_cases hU₂ : y₂ ∈ univ.biUnion S
        · obtain ⟨x, -, hx⟩ := mem_biUnion.1 hU₂
          exact Or.inr (Or.inr ⟨x, (hF x).2 ⟨y₂, hx⟩, Or.inr hx⟩)
        · exact Or.inl ⟨A \ univ.biUnion S, jump_sdiff_mem_isoP _ hA, mem_sdiff.2 ⟨h1, hU₁⟩, mem_sdiff.2 ⟨h2, hU₂⟩⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨x, (hF x).2 (hx.elim (fun h => ⟨y₁, h⟩) fun h => ⟨y₂, h⟩), hx⟩)
  have hcard : ∀ x, y * ((thick (S x) (2 * (2 * D * (P₀ + 1)) + 1)).card : ℝ) ≤ 1 / 2 := by
    intro x
    have h1 : thick (S x) (2 * (2 * D * (P₀ + 1)) + 1) ⊆ box x (m * w + 2 * (2 * D * (P₀ + 1)) + 1) := fun u hu => by
      obtain ⟨z, hz, huz⟩ := mem_thick.1 hu
      exact GridWeak.box_mono x (by omega) (mem_box_add (hSb x hz) huz)
    have h2 : ((thick (S x) (2 * (2 * D * (P₀ + 1)) + 1)).card : ℝ) ≤
        (2 * (m * w + 2 * (2 * D * (P₀ + 1)) + 1) + 1) ^ D := by
      exact_mod_cast (card_le_card h1).trans (GridWeak.card_box_le x _)
    exact (mul_le_mul_of_nonneg_left h2 hy).trans hy1
  have hgap : ∀ (x : Fin (L ^ D)) (G' : Finset (Fin (L ^ D))), G'.Nonempty → Disjoint (S x) G' →
      (∀ e ∈ coneIn Cs.flatten (thick (S x) (2 * D * (P₀ + 1))), e.1.1 ∈ S x ∪ G' ∧ e.1.2 ∈ S x ∪ G') →
      ∀ V : Matrix (PReg (L ^ D) q t 0 × α) (PReg (L ^ D) q t 0 × α) ℂ, regionCE t 0 α G' V = V →
        regionCE t 0 α (S x ∪ G') V = 0 →
          hsN (chanList t 0 α (coneIn Cs.flatten (thick (S x) (2 * D * (P₀ + 1)))).reverse V) ≤
            siteLoss q D P₀ (m * w + 2 * (2 * D * (P₀ + 1))) x * hsN V := by
    intro x G' hG' hdis hW V hV hV0
    refine hsN_region_jump t α hq hqt hG' hdis hW (siteLoss_nonneg hq D P₀ _ x) (fun A hA _ => ?_) hV hV0
    have h1 := wt_cone_double_le hq hD hσ hpair x (R := m * w) (P := P₀) (a := a) (hSb x) hL hA
    rw [hCs] at h1
    exact h1
  have hmain : procK t α Y (l ++ Cs.flatten) (isoP P (univ.biUnion S)) ≤
      H * Real.exp (y * (wild J m w).card + ∑ x ∈ F, siteLoss q D P₀ (m * w + 2 * (2 * D * (P₀ + 1))) x) :=
    islands_le t α Y l Cs.flatten hs hsep
      (δ := fun x => siteLoss q D P₀ (m * w + 2 * (2 * D * (P₀ + 1))) x) (fun x => siteLoss_nonneg hq D P₀ _ x)
      (fun x => siteLoss_le_one hq D P₀ _ x) hH hy hcard hgap hrest F hbd Cs hC hlen (fun _ _ => rfl) (wild J m w)
      (isoP P (univ.biUnion S)) hst
  have hsum : ∑ x ∈ F, siteLoss q D P₀ (m * w + 2 * (2 * D * (P₀ + 1))) x ≤
      ∑ x : Fin (L ^ D), siteLoss q D P₀ (m * w + 2 * (2 * D * (P₀ + 1))) x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) fun x _ _ => siteLoss_nonneg hq D P₀ _ x
  rw [hCs]
  refine (procK_le_isoP t α hP Y (l ++ Cs.flatten) (univ.biUnion S)).trans (hmain.trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hH
  linarith only [hsum]

end StrongKDesign.GridK

end
