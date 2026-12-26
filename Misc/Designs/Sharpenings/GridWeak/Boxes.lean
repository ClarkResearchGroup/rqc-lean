import Misc.Designs.Sharpenings.GridWeak.Defs

/-!
# Boxes of the grid
-/

open Finset Matrix

noncomputable section

namespace StrongDesign.GridWeak

open BlockEquilibration
open StrongDesign (brickLayer IsBrickOrder GateDisjoint)
open private tilt from Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks

variable {n L D : ℕ}

theorem mem_box {z x : Fin (L ^ D)} {ρ : ℕ} : x ∈ box z ρ ↔ ∀ i, dg x i ≤ dg z i + ρ ∧ dg z i ≤ dg x i + ρ := by
  simp [box]

theorem dg_equiv (u : Fin D → Fin L) (i : Fin D) : dg (finFunctionFinEquiv u) i = (u i).1 := by
  rw [dg, ← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply]

theorem dg_lt (z : Fin (L ^ D)) (i : Fin D) : dg z i < L := by
  rw [dg, ← finFunctionFinEquiv_symm_apply_val]
  exact Fin.isLt _

theorem box_mono (z : Fin (L ^ D)) {ρ ρ' : ℕ} (h : ρ ≤ ρ') : box z ρ ⊆ box z ρ' := fun x hx =>
  mem_box.2 fun i => by have := mem_box.1 hx i; omega

theorem mem_box_of_adj {z x y : Fin (L ^ D)} {ρ : ℕ} (h : gridDAdj L D x y) (hx : x ∈ box z ρ) :
    y ∈ box z (ρ + 1) := by
  obtain ⟨i, h1, h2⟩ := h
  refine mem_box.2 fun j => ?_
  have hj := mem_box.1 hx j
  by_cases hji : j = i
  · subst hji
    simp only [dg] at hj ⊢
    omega
  · have := h1 j hji
    simp only [dg] at hj ⊢
    omega

theorem card_box_le (z : Fin (L ^ D)) (ρ : ℕ) : (box z ρ).card ≤ (2 * ρ + 1) ^ D := by
  have h1 : (box z ρ).card ≤
      (Fintype.piFinset fun i => univ.filter fun t : Fin L => t.1 ≤ dg z i + ρ ∧ dg z i ≤ t.1 + ρ).card := by
    refine card_le_card_of_injOn finFunctionFinEquiv.symm (fun x hx => ?_) (Equiv.injective _).injOn
    rw [mem_coe, Fintype.mem_piFinset]
    intro i
    rw [mem_filter, finFunctionFinEquiv_symm_apply_val]
    exact ⟨mem_univ _, mem_box.1 hx i⟩
  refine h1.trans ?_
  rw [Fintype.card_piFinset]
  refine (prod_le_pow_card _ _ (2 * ρ + 1) fun i _ => ?_).trans (by rw [card_univ, Fintype.card_fin])
  refine (card_le_card_of_injOn Fin.val (t := Icc (dg z i - ρ) (dg z i + ρ)) (fun t ht => ?_)
    Fin.val_injective.injOn).trans (by rw [Nat.card_Icc]; omega)
  have := (mem_filter.1 (mem_coe.1 ht)).2
  rw [mem_coe, mem_Icc]
  omega

theorem exists_notMem_box (hD : 1 ≤ D) (z : Fin (L ^ D)) {ρ : ℕ} (h : 2 * ρ + 2 ≤ L) : ∃ x, x ∉ box z ρ := by
  refine ⟨finFunctionFinEquiv fun _ => ⟨if ρ < dg z ⟨0, hD⟩ then 0 else L - 1, by split <;> omega⟩, fun hx => ?_⟩
  have := mem_box.1 hx ⟨0, hD⟩
  rw [dg_equiv] at this
  simp only at this
  split at this <;> omega

/-! ## Cones -/

theorem cone_append (A : Finset (Fin n)) (V W : List (Edge n)) : cone A (V ++ W) = cone (cone A V) W := by
  induction V generalizing A with
  | nil => rfl
  | cons e V ih => simp only [List.cons_append, cone]; split <;> exact ih _

/-- Disjoint gates add only the partners of the sites of `A`. -/
theorem mem_cone_layer {G : List (Edge n)} (hG : G.Pairwise GateDisjoint) {A : Finset (Fin n)} {x : Fin n}
    (hx : x ∈ cone A G) :
    x ∈ A ∨ ∃ e ∈ G, (e.1.1 ∈ A ∧ x = e.1.2) ∨ (e.1.2 ∈ A ∧ x = e.1.1) := by
  induction G generalizing A with
  | nil => exact Or.inl hx
  | cons e G ih =>
    rw [List.pairwise_cons] at hG
    rw [cone] at hx
    split at hx
    · next he =>
      have key : ∀ y, y ∈ insert e.1.1 (insert e.1.2 A) → y ≠ e.1.1 → y ≠ e.1.2 → y ∈ A := fun y hy h1 h2 =>
        mem_of_mem_insert_of_ne (mem_of_mem_insert_of_ne hy h1) h2
      rcases ih hG.2 hx with h | ⟨e', he', h⟩
      · by_cases h1 : x = e.1.1
        · exact he.imp (fun h => h1 ▸ h) fun h => ⟨e, List.mem_cons_self, Or.inr ⟨h, h1⟩⟩
        · by_cases h2 : x = e.1.2
          · exact he.symm.imp (fun h => h2 ▸ h) fun h => ⟨e, List.mem_cons_self, Or.inl ⟨h, h2⟩⟩
          · exact Or.inl (key x h h1 h2)
      · obtain ⟨d1, d2, d3, d4⟩ := hG.1 e' he'
        exact Or.inr ⟨e', List.mem_cons_of_mem _ he',
          h.imp (And.imp_left fun h => key _ h (Ne.symm d1) (Ne.symm d3))
            (And.imp_left fun h => key _ h (Ne.symm d2) (Ne.symm d4))⟩
    · exact (ih hG.2 hx).imp_right fun ⟨e', he', h⟩ => ⟨e', List.mem_cons_of_mem _ he', h⟩

/-- Sets that grow by at least the neighbours in each layer contain the cone. -/
theorem cone_slab_subset {σ : ℕ → Fin D × Fin 2} (B : ℕ → Finset (Fin (L ^ D))) (a s : ℕ)
    (h0 : ∀ t < s, B t ⊆ B (t + 1)) (h1 : ∀ t < s, ∀ x ∈ B t, ∀ y, gridDAdj L D x y → y ∈ B (t + 1)) :
    cone (B 0) (slab L D σ a s) ⊆ B s := by
  induction s with
  | zero => exact subset_rfl
  | succ s ih =>
    have ih' := ih (fun t ht => h0 t (by omega)) fun t ht => h1 t (by omega)
    intro x hx
    rw [slab, List.range'_1_concat, List.flatMap_append, cone_append, List.flatMap_singleton] at hx
    rcases mem_cone_layer (GridDBrick.brickLayer_pairwise _ _) hx with h | ⟨e, he, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
    · exact h0 s (by omega) (ih' h)
    · exact h1 s (by omega) _ (ih' h) _ (GridDBrick.gridDAdj_of_mem_brickLayer he)
    · exact h1 s (by omega) _ (ih' h) _ (GridD.gridDAdj_symm (GridDBrick.gridDAdj_of_mem_brickLayer he))

theorem cone_box {σ : ℕ → Fin D × Fin 2} (z : Fin (L ^ D)) (ρ a s : ℕ) :
    cone (box z ρ) (slab L D σ a s) ⊆ box z (ρ + s) :=
  cone_slab_subset (fun t => box z (ρ + t)) a s (fun t _ => box_mono z (by omega))
    fun _ _ _ hx _ h => mem_box_of_adj h hx

theorem cone_compl_box {σ : ℕ → Fin D × Fin 2} (z : Fin (L ^ D)) (ρ a s : ℕ) :
    Disjoint (cone (univ \ box z (ρ + s)) (slab L D σ a s)) (box z ρ) := by
  have h := cone_slab_subset (σ := σ) (fun t => univ \ box z (ρ + s - t)) a s
    (fun t _ => sdiff_subset_sdiff subset_rfl (box_mono z (by omega))) fun t ht x hx y hxy => by
      rw [mem_sdiff] at hx ⊢
      refine ⟨mem_univ _, fun hy => hx.2 ?_⟩
      have := mem_box_of_adj (GridD.gridDAdj_symm hxy) hy
      rwa [show ρ + s - (t + 1) + 1 = ρ + s - t by omega] at this
  simp only [Nat.sub_zero, Nat.add_sub_cancel] at h
  exact disjoint_of_subset_left h sdiff_disjoint

/-! ## Shells are connected -/

/-- Moving the coordinate `j` inside the box, while another coordinate is far from `z`, does not change `f`. -/
theorem move_coord {z : Fin (L ^ D)} {a b : ℕ} {α : Type} {f : Fin (L ^ D) → α}
    (hf : ∀ x ∈ box z b \ box z a, ∀ y ∈ box z b \ box z a, gridDAdj L D x y → f x = f y)
    {u : Fin D → Fin L} (hu : ∀ i, (u i).1 ≤ dg z i + b ∧ dg z i ≤ (u i).1 + b) {i j : Fin D} (hij : i ≠ j)
    (hi : ¬((u i).1 ≤ dg z i + a ∧ dg z i ≤ (u i).1 + a)) (v : Fin L)
    (hv : v.1 ≤ dg z j + b ∧ dg z j ≤ v.1 + b) :
    f (finFunctionFinEquiv (Function.update u j v)) = f (finFunctionFinEquiv u) := by
  have hS : ∀ t : Fin L, t.1 ≤ dg z j + b ∧ dg z j ≤ t.1 + b →
      finFunctionFinEquiv (Function.update u j t) ∈ box z b \ box z a := fun t ht => by
    rw [mem_sdiff, mem_box, mem_box]
    refine ⟨fun k => ?_, fun h => hi ?_⟩
    · rw [dg_equiv]
      by_cases hk : k = j
      · subst hk; simpa using ht
      · simpa [hk] using hu k
    · simpa [dg_equiv, hij] using h i
  have main : ∀ m : ℕ, ∀ s t : Fin L, s.1 + m = t.1 → s.1 ≤ dg z j + b ∧ dg z j ≤ s.1 + b →
      t.1 ≤ dg z j + b ∧ dg z j ≤ t.1 + b →
      f (finFunctionFinEquiv (Function.update u j s)) = f (finFunctionFinEquiv (Function.update u j t)) := by
    intro m
    induction m with
    | zero => intro s t h _ _; rw [Fin.ext (a := s) (b := t) (by omega)]
    | succ m ih =>
      intro s t h hs ht
      have hs' : s.1 + 1 < L := by omega
      rw [← ih ⟨s.1 + 1, hs'⟩ t (by simp only; omega) (by simp only; omega) ht]
      refine hf _ (hS s hs) _ (hS _ (by simp only; omega)) ((GridD.gridDAdj_iff _ _).2 ⟨j, fun k hk => ?_, Or.inl ?_⟩)
      · simp [hk]
      · simp
  have huj : Function.update u j (u j) = u := Function.update_eq_self j u
  conv_rhs => rw [← huj]
  rcases le_total v.1 (u j).1 with h | h
  · exact main ((u j).1 - v.1) _ _ (by omega) hv (hu j)
  · exact (main (v.1 - (u j).1) _ _ (by omega) (hu j) hv).symm

theorem shell_connected (hD : 2 ≤ D) {z : Fin (L ^ D)} {a b : ℕ} (hab : a < b) (hb : 2 * b + 2 ≤ L)
    {α : Type} (f : Fin (L ^ D) → α)
    (hf : ∀ x ∈ box z b \ box z a, ∀ y ∈ box z b \ box z a, gridDAdj L D x y → f x = f y) :
    (box z b \ box z a).Nonempty ∧ ∀ x ∈ box z b \ box z a, ∀ y ∈ box z b \ box z a, f x = f y := by
  have hc : ∀ i, ∃ c : Fin L, c.1 = dg z i + b ∨ c.1 + b = dg z i := fun i => by
    have := dg_lt z i
    by_cases h : dg z i + b < L
    · exact ⟨⟨_, h⟩, Or.inl rfl⟩
    · exact ⟨⟨dg z i - b, by omega⟩, Or.inr (by simp only; omega)⟩
  choose c hc using hc
  have key : ∀ x ∈ box z b \ box z a, f x = f (finFunctionFinEquiv c) := fun x hx => by
    obtain ⟨u, rfl⟩ := finFunctionFinEquiv.surjective x
    rw [mem_sdiff, mem_box, mem_box] at hx
    simp only [dg_equiv] at hx
    obtain ⟨hu, hx⟩ := hx
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    have hi' : ¬((u i).1 ≤ dg z i + a ∧ dg z i ≤ (u i).1 + a) := fun h => by have := hi h.1; omega
    have hw : ∀ s : Finset (Fin D), ∀ k, ((if k ∈ s then c k else u k : Fin L) : ℕ) ≤ dg z k + b ∧
        dg z k ≤ ((if k ∈ s then c k else u k : Fin L) : ℕ) + b := fun s k => by
      have := hc k
      have := hu k
      split <;> omega
    have hs : ∀ s : Finset (Fin D), i ∉ s →
        f (finFunctionFinEquiv fun k => if k ∈ s then c k else u k) = f (finFunctionFinEquiv u) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert j s hj ih =>
        intro his
        rw [mem_insert, not_or] at his
        rw [← ih his.2, ← move_coord hf (hw s) his.1 (by rwa [ite_eq_right his.2]) (c j) (by have := hc j; omega)]
        congr 2
        funext k
        by_cases hk : k = j
        · subst hk; simp
        · simp [hk]
    have : Nontrivial (Fin D) := Fin.nontrivial_iff_two_le.2 hD
    obtain ⟨j, hji⟩ := exists_ne i
    rw [← hs (univ.erase i) (notMem_erase _ _), ← move_coord hf (hw (univ.erase i)) hji
      (by rw [ite_eq_left (mem_erase.2 ⟨hji, mem_univ _⟩)]; have := hc j; omega) (c i) (by have := hc i; omega)]
    congr 2
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  refine ⟨⟨finFunctionFinEquiv c, ?_⟩, fun x hx y hy => (key x hx).trans (key y hy).symm⟩
  rw [mem_sdiff, mem_box, mem_box]
  simp only [dg_equiv]
  refine ⟨fun i => by have := hc i; omega, fun h => ?_⟩
  have := hc ⟨0, by omega⟩
  have := h ⟨0, by omega⟩
  omega

/-! ## The sum over the sites -/

theorem sum_sites_le {δ B : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hL : 1 ≤ L) (_ : 1 ≤ D) {ρ P : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (h1 : (L : ℝ) * r ^ (4 * P) ≤ δ) (h2 : r ^ (D * P) ≤ δ) (hB : 2 * (ρ : ℝ) + 3 ≤ B) :
    ∑ z : Fin (L ^ D), r ^ (if (cuts z ρ).card = D then D * P else 4 * (D - (cuts z ρ).card) * P) ≤ δ * B ^ D := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  let g : Fin L → ℝ := fun t => if t.1 ≤ ρ ∨ L ≤ t.1 + ρ + 1 then 1 else 1 / L
  have hterm : ∀ z : Fin (L ^ D), r ^ (if (cuts z ρ).card = D then D * P else 4 * (D - (cuts z ρ).card) * P) ≤
      δ * ∏ i, g (finFunctionFinEquiv.symm z i) := fun z => by
    have hg : ∏ i, g (finFunctionFinEquiv.symm z i) = (1 / (L : ℝ)) ^ (D - (cuts z ρ).card) := by
      have : ∀ i, g (finFunctionFinEquiv.symm z i) = if i ∈ cuts z ρ then 1 else 1 / (L : ℝ) := fun i => by
        have hm : i ∈ cuts z ρ ↔ dg z i ≤ ρ ∨ L ≤ dg z i + ρ + 1 := by simp [cuts]
        simp only [g, finFunctionFinEquiv_symm_apply_val, hm, dg]
      rw [prod_congr rfl fun i _ => this i, prod_ite, prod_const_one, one_mul, prod_const]
      congr 1
      rw [show univ.filter (fun i => i ∉ cuts z ρ) = (cuts z ρ)ᶜ by ext; simp, card_compl, Fintype.card_fin]
    rw [hg]
    split
    · next h => rw [h, Nat.sub_self, pow_zero, mul_one]; exact h2
    · next h =>
      have hle : (cuts z ρ).card ≤ D := (card_le_univ _).trans_eq (Fintype.card_fin D)
      obtain ⟨m, hm⟩ : ∃ m, D - (cuts z ρ).card = m + 1 := ⟨D - (cuts z ρ).card - 1, by omega⟩
      rw [hm, show 4 * (m + 1) * P = 4 * P * (m + 1) by ring, pow_mul]
      have h3 : r ^ (4 * P) ≤ δ * (1 / L) := by rw [mul_one_div, le_div_iff₀ hL0]; linarith
      refine (pow_le_pow_left₀ (pow_nonneg hr0 _) h3 _).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hδ0 hδ1 m.succ_ne_zero) (by positivity)
  have hsum : ∑ t, g t ≤ B := by
    have h3 : ∀ t : Fin L, g t ≤ (if t.1 ≤ ρ ∨ L ≤ t.1 + ρ + 1 then (1 : ℝ) else 0) + 1 / L := fun t => by
      have : (0 : ℝ) ≤ 1 / L := by positivity
      simp only [g]
      split <;> linarith
    have h4 : (univ.filter fun t : Fin L => t.1 ≤ ρ ∨ L ≤ t.1 + ρ + 1).card ≤ 2 * ρ + 2 := by
      refine (card_le_card_of_injOn Fin.val (t := range (ρ + 1) ∪ Ico (L - (ρ + 1)) L) (fun t ht => ?_)
        Fin.val_injective.injOn).trans ((card_union_le _ _).trans (by rw [card_range, Nat.card_Ico]; omega))
      have := (mem_filter.1 (mem_coe.1 ht)).2
      rw [mem_coe, mem_union, mem_range, mem_Ico]
      omega
    refine (sum_le_sum fun t _ => h3 t).trans ?_
    rw [sum_add_distrib, sum_boole, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hL0.ne']
    have h5 : ((univ.filter fun t : Fin L => t.1 ≤ ρ ∨ L ≤ t.1 + ρ + 1).card : ℝ) ≤ 2 * ρ + 2 := by exact_mod_cast h4
    linarith
  refine (sum_le_sum fun z _ => hterm z).trans ?_
  rw [← mul_sum, Equiv.sum_comp finFunctionFinEquiv.symm fun u : Fin D → Fin L => ∏ i, g (u i), ← Fintype.sum_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun t _ => ?_) hsum D) hδ0
  simp only [g]
  split <;> positivity

end StrongDesign.GridWeak

end
