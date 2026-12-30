import Misc.Designs.Sharpenings.GridWeakThird.Regions

/-!
# The first phase: independent bad cells

The word consists of `4 ^ D` groups of `v` periods, one for each colour of the centres `z` modulo `4 ℓ`. In the group of its
colour, the box around a centre becomes one block, except with weight `r^v`, `r = 2q/(q² + 1)`. The light cones of two
centres of one colour are disjoint (`colour_le`). A box that is in one block, for example the box of a centre of an earlier
colour, loses at most `2 D v` sites at its boundary in each group, whether the centres of this group succeed or fail. So the box
of radius `ℓ + 1` stays in one block.
-/

open Finset Matrix

noncomputable section

namespace StrongKDesign.GridK

open StrongDesign
open BlockEquilibration (eta zero_lt_eta eta_le_one)
open StrongDesign.GridWeak (box dg cone cuts slab wt)

variable {q L D : ℕ}

/-! ## Sums over random sets -/

section Weights

variable {ι : Type*} [DecidableEq ι]

private theorem cellWeight_empty (p : ℝ) : cellWeight p (∅ : Finset ι) ∅ = 1 := by simp [cellWeight]

private theorem cellWeight_insert_good (p : ℝ) {Z B : Finset ι} {a : ι} (ha : a ∉ Z) (hB : B ⊆ Z) :
    cellWeight p (insert a Z) B = (1 - p) * cellWeight p Z B := by
  have h1 : insert a Z \ B = insert a (Z \ B) := by
    ext x
    simp only [mem_sdiff, mem_insert]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, h'⟩
    · rintro (h | ⟨h, h'⟩)
      · refine ⟨Or.inl h, fun hx => ha ?_⟩
        rw [← h]
        exact hB hx
      · exact ⟨Or.inr h, h'⟩
  have h2 : a ∉ Z \ B := fun h => ha (mem_sdiff.1 h).1
  unfold cellWeight
  rw [h1, card_insert_of_notMem h2, pow_succ]
  ring

private theorem cellWeight_insert_bad (p : ℝ) {Z B : Finset ι} {a : ι} (ha : a ∉ Z) (hB : B ⊆ Z) :
    cellWeight p (insert a Z) (insert a B) = p * cellWeight p Z B := by
  have h1 : insert a Z \ insert a B = Z \ B := by
    ext x
    simp only [mem_sdiff, mem_insert]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd (Or.inl h) h'
      · exact ⟨h, fun hx => h' (Or.inr hx)⟩
    · rintro ⟨h, h'⟩
      refine ⟨Or.inr h, ?_⟩
      rintro (hx | hx)
      · rw [hx] at h
        exact ha h
      · exact h' hx
  have h2 : a ∉ B := fun h => ha (hB h)
  unfold cellWeight
  rw [h1, card_insert_of_notMem h2, pow_succ]
  ring

private theorem sum_cellWeight_insert (p : ℝ) {Z : Finset ι} {a : ι} (ha : a ∉ Z) (F : Finset ι → ℝ) :
    ∑ B ∈ (insert a Z).powerset, cellWeight p (insert a Z) B * F B =
      (1 - p) * ∑ B ∈ Z.powerset, cellWeight p Z B * F B +
        p * ∑ B ∈ Z.powerset, cellWeight p Z B * F (insert a B) := by
  have h1 : ∑ B ∈ Z.powerset, cellWeight p (insert a Z) B * F B =
      (1 - p) * ∑ B ∈ Z.powerset, cellWeight p Z B * F B := by
    rw [mul_sum]
    refine sum_congr rfl fun B hB => ?_
    rw [cellWeight_insert_good p ha (mem_powerset.1 hB), mul_assoc]
  have h2 : ∑ B ∈ Z.powerset, cellWeight p (insert a Z) (insert a B) * F (insert a B) =
      p * ∑ B ∈ Z.powerset, cellWeight p Z B * F (insert a B) := by
    rw [mul_sum]
    refine sum_congr rfl fun B hB => ?_
    rw [cellWeight_insert_bad p ha (mem_powerset.1 hB), mul_assoc]
  rw [sum_powerset_insert ha, h1, h2]

/-- Disjoint sets of cells are independent. -/
private theorem sum_cellWeight_union (p : ℝ) (Z₂ : Finset ι) (Z₁ : Finset ι) : Disjoint Z₁ Z₂ → ∀ F : Finset ι → ℝ,
    ∑ B ∈ (Z₁ ∪ Z₂).powerset, cellWeight p (Z₁ ∪ Z₂) B * F B =
      ∑ B₁ ∈ Z₁.powerset, cellWeight p Z₁ B₁ * ∑ B₂ ∈ Z₂.powerset, cellWeight p Z₂ B₂ * F (B₁ ∪ B₂) := by
  induction Z₁ using Finset.induction_on with
  | empty =>
    intro _ F
    rw [empty_union, powerset_empty, sum_singleton, cellWeight_empty, one_mul]
    exact sum_congr rfl fun B _ => by rw [empty_union]
  | insert a Z₁ ha ih =>
    intro hdis F
    obtain ⟨ha₂, hd⟩ := disjoint_insert_left.1 hdis
    have hna : a ∉ Z₁ ∪ Z₂ := fun h => (mem_union.1 h).elim ha ha₂
    have e2 : ∑ B₁ ∈ (insert a Z₁).powerset, cellWeight p (insert a Z₁) B₁ *
          ∑ B₂ ∈ Z₂.powerset, cellWeight p Z₂ B₂ * F (B₁ ∪ B₂) =
        (1 - p) * ∑ B₁ ∈ Z₁.powerset, cellWeight p Z₁ B₁ * ∑ B₂ ∈ Z₂.powerset, cellWeight p Z₂ B₂ * F (B₁ ∪ B₂) +
          p * ∑ B₁ ∈ Z₁.powerset, cellWeight p Z₁ B₁ *
            ∑ B₂ ∈ Z₂.powerset, cellWeight p Z₂ B₂ * F (insert a B₁ ∪ B₂) :=
      sum_cellWeight_insert p ha fun B₁ => ∑ B₂ ∈ Z₂.powerset, cellWeight p Z₂ B₂ * F (B₁ ∪ B₂)
    have e4 : ∑ B ∈ (Z₁ ∪ Z₂).powerset, cellWeight p (Z₁ ∪ Z₂) B * F (insert a B) =
        ∑ B₁ ∈ Z₁.powerset, cellWeight p Z₁ B₁ *
          ∑ B₂ ∈ Z₂.powerset, cellWeight p Z₂ B₂ * F (insert a B₁ ∪ B₂) := by
      refine (ih hd fun B => F (insert a B)).trans (sum_congr rfl fun B₁ _ => ?_)
      refine congrArg (fun x => cellWeight p Z₁ B₁ * x) (sum_congr rfl fun B₂ _ => ?_)
      rw [insert_union]
    rw [e2, ← ih hd F, ← e4, insert_union]
    exact sum_cellWeight_insert p hna F

end Weights

/-! ## The cells -/

/-- The boxes of radius `ℓ` around the centres cover the grid. -/
theorem exists_centre {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : Fin (L ^ D)) : ∃ z ∈ centres L D ℓ, x ∈ box z ℓ := by
  have hlt : ∀ i : Fin D, ℓ * (dg x i / ℓ) < L := fun i => (Nat.mul_div_le _ _).trans_lt (GridWeak.dg_lt x i)
  obtain ⟨z, hd⟩ : ∃ z : Fin (L ^ D), ∀ i, dg z i = ℓ * (dg x i / ℓ) :=
    ⟨finFunctionFinEquiv fun i : Fin D => (⟨ℓ * (dg x i / ℓ), hlt i⟩ : Fin L), fun i => GridWeak.dg_equiv _ i⟩
  refine ⟨z, mem_filter.2 ⟨mem_univ _, fun i => ?_⟩,
    GridWeak.mem_box.2 fun i => ?_⟩
  · rw [hd i]
    exact Nat.mul_mod_right _ _
  · rw [hd i]
    have h1 := Nat.div_add_mod (dg x i) ℓ
    have h2 := Nat.mod_lt (dg x i) (by omega : 0 < ℓ)
    generalize ℓ * (dg x i / ℓ) = u at *
    generalize dg x i % ℓ = r at *
    constructor <;> omega

/-- If the boxes of all centres outside `B` are inside blocks, then the partition is flat off the boxes of `B`. -/
theorem flatOff_thick_of_centres {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {P : List (Finset (Fin (L ^ D)))}
    {B : Finset (Fin (L ^ D))} (h : ∀ z ∈ centres L D ℓ, z ∉ B → ∃ A ∈ P, box z (ℓ + 1) ⊆ A) :
    FlatOff P (thick B ℓ) := by
  intro x y hxy
  obtain ⟨z, hz, hxz⟩ := exists_centre hℓ x
  obtain ⟨z', hz', hyz⟩ := exists_centre hℓ y
  by_cases hB : z ∈ B
  · by_cases hB' : z' ∈ B
    · exact Or.inr ⟨mem_thick.2 ⟨z, hB, hxz⟩, mem_thick.2 ⟨z', hB', hyz⟩⟩
    · obtain ⟨A, hA, hsub⟩ := h z' hz' hB'
      exact Or.inl ⟨A, hA, hsub (GridWeak.mem_box_of_adj (GridD.gridDAdj_symm hxy) hyz),
        hsub (GridWeak.box_mono z' (Nat.le_succ ℓ) hyz)⟩
  · obtain ⟨A, hA, hsub⟩ := h z hz hB
    exact Or.inl ⟨A, hA, hsub (GridWeak.box_mono z (Nat.le_succ ℓ) hxz), hsub (GridWeak.mem_box_of_adj hxy hxz)⟩

/-- The colour of a centre: its coordinates divided by `ℓ`, modulo `4`. -/
def cellColour (ℓ : ℕ) (z : Fin (L ^ D)) : Fin (4 ^ D) :=
  finFunctionFinEquiv fun i => (⟨dg z i / ℓ % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4)

/-- Two multiples of `ℓ` with quotients that agree modulo `4`. -/
private theorem four_mul_le {ℓ a b : ℕ} (ha : a % ℓ = 0) (hb : b % ℓ = 0) (hc : a / ℓ % 4 = b / ℓ % 4) (hne : a ≠ b) :
    a + 4 * ℓ ≤ b ∨ b + 4 * ℓ ≤ a := by
  have h1 := Nat.div_add_mod a ℓ
  have h2 := Nat.div_add_mod b ℓ
  rw [ha, Nat.add_zero] at h1
  rw [hb, Nat.add_zero] at h2
  generalize a / ℓ = u at *
  generalize b / ℓ = v at *
  have huv : u ≠ v := by
    intro h
    rw [h] at h1
    exact hne (h1.symm.trans h2)
  have h3 : u + 4 ≤ v ∨ v + 4 ≤ u := by omega
  rcases h3 with h3 | h3
  · have h4 := Nat.mul_le_mul_left ℓ h3
    rw [Nat.mul_add, h1, h2] at h4
    omega
  · have h4 := Nat.mul_le_mul_left ℓ h3
    rw [Nat.mul_add, h1, h2] at h4
    omega

/-- Boxes of radius less than `2 ℓ` around two centres of one colour are disjoint. -/
theorem disjoint_box_of_colour {ℓ ρ : ℕ} (hρ : ρ + 1 ≤ 2 * ℓ) {z z' : Fin (L ^ D)} (hz : z ∈ centres L D ℓ)
    (hz' : z' ∈ centres L D ℓ) (hc : cellColour ℓ z = cellColour ℓ z') (hne : z ≠ z') :
    Disjoint (box z ρ) (box z' ρ) := by
  obtain ⟨i, hi⟩ : ∃ i, dg z i ≠ dg z' i := by
    by_contra hno
    push Not at hno
    exact hne (GridWeak.dg_ext hno)
  have hci : dg z i / ℓ % 4 = dg z' i / ℓ % 4 := by
    have h0 : finFunctionFinEquiv (fun j : Fin D => (⟨dg z j / ℓ % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4)) =
        finFunctionFinEquiv (fun j : Fin D => (⟨dg z' j / ℓ % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4)) := hc
    have h1 := congrFun (finFunctionFinEquiv.injective h0) i
    exact congrArg Fin.val h1
  have h4 := four_mul_le ((mem_filter.1 hz).2 i) ((mem_filter.1 hz').2 i) hci hi
  refine Finset.disjoint_left.2 fun x hx hx' => ?_
  have h1 := GridWeak.mem_box.1 hx i
  have h2 := GridWeak.mem_box.1 hx' i
  omega

/-- The cone of a box along `s` layers. -/
theorem cone_slab_box (σ : ℕ → Fin D × Fin 2) (a s : ℕ) (z : Fin (L ^ D)) (ρ : ℕ) :
    cone (slab L D σ a s) (box z ρ) ⊆ box z (ρ + s) := by
  obtain ⟨Cs, h1, h2, h3⟩ := exists_layers_slab (L := L) σ a s
  have ht : ∀ ρ', thick {z} ρ' = box z ρ' := fun ρ' => by
    unfold thick
    exact Finset.singleton_biUnion
  have h4 := cone_flatten_subset h3 {z} ρ
  rw [ht, ht, h2, ← h1] at h4
  exact h4

/-! ## One group -/

/-- `colour_le` for any word `R` that contains, for every `z ∈ Z`, the same gates in the cone of `U z` as the periods. -/
private theorem colour_aux (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q) {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ) (Y : Matrix (PReg (L ^ D) q t 0 × α) (PReg (L ^ D) q t 0 × α) ℂ) (l : List (Edge (L ^ D)))
    (a v : ℕ) {U Q : Fin (L ^ D) → Finset (Fin (L ^ D))} (Z : Finset (Fin (L ^ D))) :
    (∀ z ∈ Z, Conn (U z)) → (∀ z ∈ Z, (U z).Nonempty) → ∀ R : List (Edge (L ^ D)),
      (∀ z ∈ Z, coneIn R (U z) = coneIn (slab L D σ (2 * D * a) (2 * D * v)) (U z)) →
      (∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → Disjoint (cone R (U z)) (cone R (U z'))) → (∀ z ∈ Z, cone R (Q z) ⊆ U z) →
      ∀ (g : Finset (Fin (L ^ D)) → ℝ) (P : List (Finset (Fin (L ^ D)))), ValidP P →
        (∀ B ⊆ Z, ∀ P', ValidP P' → Erodes R P P' → (∀ z ∈ Z, z ∉ B → ∃ A ∈ P', Q z ⊆ A) → procK t α Y l P' ≤ g B) →
        procK t α Y (l ++ R) P ≤ ∑ B ∈ Z.powerset, cellWeight (eta q ^ v) Z B * g B := by
  induction Z using Finset.induction_on with
  | empty =>
    intro _ _ R _ _ _ g P hP hg
    rw [powerset_empty, sum_singleton, cellWeight_empty, one_mul]
    exact (procK_erode_le t α hP Y l R).trans (hg ∅ (subset_refl _) _ (validP_isoP hP _) (erodes_looseSet R P)
      fun z hz _ => absurd hz (notMem_empty z))
  | insert z₀ Z hz₀ ih =>
    intro hU hU0 R hR hdis hQ g P hP hg
    have h0 : z₀ ∈ insert z₀ Z := mem_insert_self _ _
    have hin : ∀ z ∈ Z, z ∈ insert z₀ Z := fun z hz => mem_insert_of_mem hz
    have hne : ∀ z ∈ Z, z₀ ≠ z := fun z hz h => hz₀ (by rw [h]; exact hz)
    -- the word that is left keeps the cones of the other centres
    have hcone : ∀ z ∈ Z, coneIn (coneOut R (U z₀)) (U z) = coneIn R (U z) ∧
        cone (coneOut R (U z₀)) (U z) = cone R (U z) := fun z hz =>
      coneIn_coneOut (hdis z₀ h0 z (hin z hz) (hne z hz))
    have ih' := ih (fun z hz => hU z (hin z hz)) (fun z hz => hU0 z (hin z hz)) (coneOut R (U z₀))
      (fun z hz => (hcone z hz).1.trans (hR z (hin z hz)))
      (fun z hz z' hz' hzz => by
        rw [(hcone z hz).2, (hcone z' hz').2]
        exact hdis z (hin z hz) z' (hin z' hz') hzz)
      (fun z hz => (cone_coneOut_subset _ _ _).trans (hQ z (hin z hz)))
    have hE : ∀ P₁ P', Erodes (coneIn (slab L D σ (2 * D * a) (2 * D * v)) (U z₀)) P P₁ →
        Erodes (coneOut R (U z₀)) P₁ P' → Erodes R P P' := by
      intro P₁ P' h1 h2 A hA
      rw [← hR z₀ h0] at h1
      have h3 : Erodes (coneOut R (U z₀) ++ coneIn R (U z₀)) P P' := Erodes.append h1 h2
      refine h3 A ?_
      rw [cone_cone_split]
      exact hA
    rw [procK_cone_split t α Y l R (U z₀) P, hR z₀ h0, sum_cellWeight_insert _ hz₀]
    refine procK_periods_le t α hq hσ Y (l ++ coneOut R (U z₀)) a v (hU z₀ h0) (hU0 z₀ h0) hP
      (fun P₁ hP₁ hE₁ hA => ?_) (fun P₁ hP₁ hE₁ => ?_)
    · refine ih' g P₁ hP₁ fun B hB P' hP' hE' hgood =>
        hg B (hB.trans (subset_insert _ _)) P' hP' (hE P₁ P' hE₁ hE') fun z hz hzB => ?_
      rcases mem_insert.1 hz with h | hz
      · obtain ⟨A, hA, hUA⟩ := hA
        rw [h]
        exact hE' (Q z₀) ⟨A, hA, (cone_coneOut_subset _ _ _).trans ((hQ z₀ h0).trans hUA)⟩
      · exact hgood z hz hzB
    · refine ih' (fun B => g (insert z₀ B)) P₁ hP₁ fun B hB P' hP' hE' hgood =>
        hg (insert z₀ B) (insert_subset_insert _ hB) P' hP' (hE P₁ P' hE₁ hE') fun z hz hzB => ?_
      rcases mem_insert.1 hz with h | hz
      · refine absurd ?_ hzB
        rw [h]
        exact mem_insert_self _ _
      · exact hgood z hz fun h => hzB (mem_insert_of_mem h)

/-- **One group.** The cones of the sets `U z`, `z ∈ Z`, along `v` periods are disjoint. Each `U z` is put into one block,
except with weight `r^v`, independently. `Q z` is a smaller set, which the gates outside the cone of `U z` do not break. -/
theorem colour_le (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q) {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ) (Y : Matrix (PReg (L ^ D) q t 0 × α) (PReg (L ^ D) q t 0 × α) ℂ) (l : List (Edge (L ^ D)))
    (a v : ℕ) {Z : Finset (Fin (L ^ D))} {U Q : Fin (L ^ D) → Finset (Fin (L ^ D))} (hU : ∀ z ∈ Z, Conn (U z))
    (hU0 : ∀ z ∈ Z, (U z).Nonempty)
    (hdis : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → Disjoint (cone (slab L D σ (2 * D * a) (2 * D * v)) (U z))
      (cone (slab L D σ (2 * D * a) (2 * D * v)) (U z')))
    (hQ : ∀ z ∈ Z, cone (slab L D σ (2 * D * a) (2 * D * v)) (Q z) ⊆ U z) {g : Finset (Fin (L ^ D)) → ℝ}
    {P : List (Finset (Fin (L ^ D)))} (hP : ValidP P)
    (hg : ∀ B ⊆ Z, ∀ P', ValidP P' → Erodes (slab L D σ (2 * D * a) (2 * D * v)) P P' →
      (∀ z ∈ Z, z ∉ B → ∃ A ∈ P', Q z ⊆ A) → procK t α Y l P' ≤ g B) :
    procK t α Y (l ++ slab L D σ (2 * D * a) (2 * D * v)) P ≤ ∑ B ∈ Z.powerset, cellWeight (eta q ^ v) Z B * g B :=
  colour_aux t α hq hσ Y l a v Z hU hU0 (slab L D σ (2 * D * a) (2 * D * v)) (fun _ _ => rfl) hdis hQ g P hP hg

/-! ## All groups -/

private theorem slab_append_period (σ : ℕ → Fin D × Fin 2) (a m v : ℕ) :
    slab L D σ (2 * D * a) (2 * D * ((m + 1) * v)) =
      slab L D σ (2 * D * a) (2 * D * (m * v)) ++ slab L D σ (2 * D * (a + m * v)) (2 * D * v) := by
  rw [show 2 * D * ((m + 1) * v) = 2 * D * (m * v) + 2 * D * v by ring,
    show 2 * D * (a + m * v) = 2 * D * a + 2 * D * (m * v) by ring]
  unfold slab
  rw [← List.range'_append, List.flatMap_append, one_mul]

/-- `m` groups are left. The set `B'` contains the bad centres of the groups that have been read. The box around every other
centre of these groups is inside a block. -/
private theorem dilution_aux (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q)
    {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    (Y : Matrix (PReg (L ^ D) q t 0 × α) (PReg (L ^ D) q t 0 × α) ℂ) (l : List (Edge (L ^ D))) (a : ℕ) {v ℓ : ℕ}
    (hℓ : (4 ^ D + 1) * (2 * D * v) + 2 ≤ ℓ) {f : Finset (Fin (L ^ D)) → ℝ}
    (hf : ∀ B ⊆ centres L D ℓ, ∀ P, ValidP P → FlatOff P (thick B ℓ) → procK t α Y l P ≤ f B) (m : ℕ) :
    m ≤ 4 ^ D → ∀ B' ⊆ centres L D ℓ, ∀ P : List (Finset (Fin (L ^ D))), ValidP P →
      (∀ z ∈ centres L D ℓ, m ≤ (cellColour ℓ z).1 → z ∉ B' → ∃ A ∈ P, box z (ℓ + 1 + 2 * D * v * m) ⊆ A) →
      procK t α Y (l ++ slab L D σ (2 * D * a) (2 * D * (m * v))) P ≤
        ∑ B ∈ ((centres L D ℓ).filter fun z => (cellColour ℓ z).1 < m).powerset,
          cellWeight (eta q ^ v) ((centres L D ℓ).filter fun z => (cellColour ℓ z).1 < m) B * f (B ∪ B') := by
  induction m with
  | zero =>
    intro _ B' hB' P hP hgood
    have hword : l ++ slab L D σ (2 * D * a) (2 * D * (0 * v)) = l := by
      rw [Nat.zero_mul, Nat.mul_zero]
      simp [slab]
    have hlow : ((centres L D ℓ).filter fun z => (cellColour ℓ z).1 < 0) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun z hz => Nat.not_lt_zero _ (mem_filter.1 hz).2
    rw [hword, hlow, powerset_empty, sum_singleton, cellWeight_empty, one_mul, empty_union]
    refine hf B' hB' P hP (flatOff_thick_of_centres (by omega) fun z hz hzB => ?_)
    have h := hgood z hz (Nat.zero_le _) hzB
    rw [Nat.mul_zero, Nat.add_zero] at h
    exact h
  | succ m ih =>
    intro hm B' hB' P hP hgood
    have hself : ∀ (z : Fin (L ^ D)) (ρ : ℕ), z ∈ box z ρ := fun z ρ =>
      GridWeak.mem_box.2 fun _ => ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    -- the centres of the colour `m`
    obtain ⟨Zm, hZm⟩ : ∃ Zm, Zm = (centres L D ℓ).filter fun z => (cellColour ℓ z).1 = m := ⟨_, rfl⟩
    have hmem : ∀ z, z ∈ Zm ↔ z ∈ centres L D ℓ ∧ (cellColour ℓ z).1 = m := fun z => by rw [hZm, mem_filter]
    have hlow : ((centres L D ℓ).filter fun z => (cellColour ℓ z).1 < m + 1) =
        Zm ∪ (centres L D ℓ).filter fun z => (cellColour ℓ z).1 < m := by
      ext z
      rw [mem_union, hmem, mem_filter, mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h : (cellColour ℓ z).1 = m
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h1, by omega⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, by omega⟩
        · exact ⟨h1, by omega⟩
    have hdisj : Disjoint Zm ((centres L D ℓ).filter fun z => (cellColour ℓ z).1 < m) :=
      Finset.disjoint_left.2 fun z h1 h2 => by
        have h3 := ((hmem z).1 h1).2
        have h4 := (mem_filter.1 h2).2
        omega
    -- the radii
    have hR : ℓ + 1 + 2 * D * v * m + 2 * D * v = ℓ + 1 + 2 * D * v * (m + 1) := by ring
    have hρ : ℓ + 1 + 2 * D * v * (m + 1) + 2 * D * v + 1 ≤ 2 * ℓ := by
      have h1 : (m + 1 + 1) * (2 * D * v) ≤ (4 ^ D + 1) * (2 * D * v) := Nat.mul_le_mul_right _ (Nat.succ_le_succ hm)
      have h2 : ℓ + 1 + 2 * D * v * (m + 1) + 2 * D * v + 1 = ℓ + 2 + (m + 1 + 1) * (2 * D * v) := by ring
      rw [h2]
      generalize (m + 1 + 1) * (2 * D * v) = x at *
      generalize (4 ^ D + 1) * (2 * D * v) = y at *
      omega
    have hcone := fun (z : Fin (L ^ D)) (ρ : ℕ) => cone_slab_box σ (2 * D * (a + m * v)) (2 * D * v) z ρ
    have hsum := sum_cellWeight_union (eta q ^ v) ((centres L D ℓ).filter fun z => (cellColour ℓ z).1 < m) Zm hdisj
      fun B => f (B ∪ B')
    rw [slab_append_period, ← List.append_assoc, hlow]
    refine le_of_le_of_eq ?_ hsum.symm
    refine colour_le t α hq hσ Y (l ++ slab L D σ (2 * D * a) (2 * D * (m * v))) (a + m * v) v (Z := Zm)
      (U := fun z => box z (ℓ + 1 + 2 * D * v * (m + 1))) (Q := fun z => box z (ℓ + 1 + 2 * D * v * m))
      (fun z _ => conn_box z _) (fun z _ => ⟨z, hself z _⟩) (fun z hz z' hz' hzz => ?_) (fun z _ => ?_)
      (g := fun B₁ => ∑ B₂ ∈ ((centres L D ℓ).filter fun z => (cellColour ℓ z).1 < m).powerset,
        cellWeight (eta q ^ v) ((centres L D ℓ).filter fun z => (cellColour ℓ z).1 < m) B₂ * f (B₁ ∪ B₂ ∪ B'))
      hP (fun B₁ hB₁ P' hP' hE hgood' => ?_)
    · obtain ⟨h1, h2⟩ := (hmem z).1 hz
      obtain ⟨h1', h2'⟩ := (hmem z').1 hz'
      exact Finset.disjoint_of_subset_left (hcone z _) (Finset.disjoint_of_subset_right (hcone z' _)
        (disjoint_box_of_colour hρ h1 h1' (Fin.ext (h2.trans h2'.symm)) hzz))
    · have h := hcone z (ℓ + 1 + 2 * D * v * m)
      rw [hR] at h
      exact h
    · have hB₁' : B₁ ∪ B' ⊆ centres L D ℓ := Finset.union_subset (fun z hz => ((hmem z).1 (hB₁ hz)).1) hB'
      refine (ih (Nat.le_of_succ_le hm) (B₁ ∪ B') hB₁' P' hP' fun z hz hzm hzB => ?_).trans_eq
        (sum_congr rfl fun B₂ _ => ?_)
      · rw [mem_union, not_or] at hzB
        by_cases h : (cellColour ℓ z).1 = m
        · exact hgood' z ((hmem z).2 ⟨hz, h⟩) hzB.1
        · -- a box of an earlier group
          obtain ⟨A, hA, hsub⟩ := hgood z hz (by omega) hzB.2
          have h1 := hcone z (ℓ + 1 + 2 * D * v * m)
          rw [hR] at h1
          exact hE (box z (ℓ + 1 + 2 * D * v * m)) ⟨A, hA, h1.trans hsub⟩
      · rw [Finset.union_comm B₁ B₂, Finset.union_assoc]

/-- **The first phase.** If `f B` bounds the squared norm at every partition that is flat off the cells of `B`, then after
`4 ^ D v` periods it is at most the mean of `f` over random sets `B`, for every partition. -/
theorem dilution_le (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q)
    {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    (Y : Matrix (PReg (L ^ D) q t 0 × α) (PReg (L ^ D) q t 0 × α) ℂ) (l : List (Edge (L ^ D))) (a : ℕ) {v ℓ : ℕ}
    (hℓ : (4 ^ D + 1) * (2 * D * v) + 2 ≤ ℓ) {f : Finset (Fin (L ^ D)) → ℝ}
    (hf : ∀ B ⊆ centres L D ℓ, ∀ P, ValidP P → FlatOff P (thick B ℓ) → procK t α Y l P ≤ f B)
    {P : List (Finset (Fin (L ^ D)))} (hP : ValidP P) :
    procK t α Y (l ++ slab L D σ (2 * D * a) (2 * D * (4 ^ D * v))) P ≤
      ∑ B ∈ (centres L D ℓ).powerset, cellWeight (eta q ^ v) (centres L D ℓ) B * f B := by
  have hall : ((centres L D ℓ).filter fun z => (cellColour ℓ z).1 < 4 ^ D) = centres L D ℓ :=
    Finset.filter_true_of_mem fun z _ => (cellColour ℓ z).2
  have h := dilution_aux t α hq hσ Y l a hℓ hf (4 ^ D) le_rfl ∅ (empty_subset _) P hP fun z _ hz _ =>
    absurd (cellColour ℓ z).2 (not_lt.2 hz)
  rw [hall] at h
  refine h.trans_eq (sum_congr rfl fun B _ => ?_)
  rw [union_empty]

end StrongKDesign.GridK

end
