import Misc.Designs.Sharpenings.GridSpeed.Particle
import Misc.Designs.Sharpenings.GridStrongBounds.LayerConflicts
import Misc.Designs.Sharpenings.GridStrongBounds.Runs

/-!
# At least one conflict per layer, up to a constant

A set of sites that stays neither empty nor full through `T` layers of the grid brickwork has at least `T - (3 D - 1)`
conflicts, for every order of the layers and every side `L ≥ 3 D - 1` (`conflicts_ge`).

A layer `t` without conflict is charged to a layer `s` with conflicts. Let `t'` be the previous layer of the same
direction `i`. Either the agreement of the pairs of `t'` was broken at a time `s` between `t'` and `t`, and then the
layer `s` has two conflicts that differ by one step in the direction `i`; or the set is a union of full lines at time
`t`, and then the next layer with a conflict has at least `L` of them (`charge`).
-/

open Finset

noncomputable section

namespace StrongDesign.GridBounds

open StrongDesign (brickLayer IsBrickOrder)
open GridWeak (conf IsC)

variable {L D : ℕ} {σ : ℕ → Fin D × Fin 2}

/-! ## Tools -/

private theorem exists_finset (T : ℕ) (P : ℕ → Prop) : ∃ U : Finset ℕ, ∀ t, t ∈ U ↔ t < T ∧ P t := by
  classical
  exact ⟨(range T).filter P, fun t => by rw [mem_filter, mem_range]⟩

private theorem exists_first {Q : ℕ → Prop} (h : ∃ u, Q u) : ∃ s, Q s ∧ ∀ u < s, ¬ Q u := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun u hu => Nat.find_min h hu⟩

/-- The pairs of a layer without conflict agree. -/
private theorem agree_of_free {A : ℕ → Finset (Fin (L ^ D))} {t : ℕ} (h0 : runConf σ A t = 0) :
    ∀ e ∈ brickLayer L D (σ t).1 (σ t).2, (e.1.1 ∈ A t ↔ e.1.2 ∈ A t) := fun e he => by
  have h1 : conf (brickLayer L D (σ t).1 (σ t).2) (A t) = 0 := h0
  simpa using List.countP_eq_zero.1 h1 e he

private theorem one_le_conf {a : Fin D × Fin 2} {A : Finset (Fin (L ^ D))} {x : Fin (L ^ D)}
    (h : IsC a.1 a.2 A x) : 1 ≤ conf (brickLayer L D a.1 a.2) A := by
  have h1 : ({x} : Finset (Fin (L ^ D))).card ≤ conf (brickLayer L D a.1 a.2) A :=
    GridWeak.card_le_conf fun y hy => by
      rw [mem_singleton.1 hy]
      exact h
  rwa [card_singleton] at h1

private theorem runConf_of_trivial {A : ℕ → Finset (Fin (L ^ D))} {t : ℕ} (h : A t = ∅ ∨ A t = univ) :
    runConf σ A t = 0 := by
  unfold runConf
  rcases h with h | h
  · rw [h]
    exact List.countP_eq_zero.2 fun e _ => by simp
  · rw [h]
    exact List.countP_eq_zero.2 fun e _ => by simp

/-- The set does not change during layers without conflict. -/
private theorem run_const {T : ℕ} {A : ℕ → Finset (Fin (L ^ D))} (hA : IsRun σ T A) (a : ℕ) : ∀ k, a + k ≤ T →
    (∀ u, a ≤ u → u < a + k → runConf σ A u = 0) → A (a + k) = A a
  | 0, _, _ => rfl
  | k + 1, hk, h => by
    have h1 : A (a + k + 1) = A (a + k) :=
      GridWeak.Succ.eq_of_conf (hA (a + k) (by omega)) (h (a + k) (by omega) (by omega))
    have h2 := run_const hA a k (by omega) fun u hu hu' => h u hu (by omega)
    exact h1.trans h2

/-! ## The two cases for a layer without conflict -/

/-- The previous layer of the same direction has the other parity. -/
theorem first_or_prev (hσ : IsBrickOrder D σ) (t : ℕ) : (∀ t' < t, (σ t').1 ≠ (σ t).1) ∨
    ∃ t' < t, (σ t').1 = (σ t).1 ∧ (σ t').2 ≠ (σ t).2 ∧ ∀ s, t' < s → s < t → (σ s).1 ≠ (σ t).1 := by
  by_cases h : ∀ t' < t, (σ t').1 ≠ (σ t).1
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨t₀, ht₀, h₀⟩ := h
    obtain ⟨t', ht', hmax⟩ := exists_max_image ((range t).filter fun s => (σ s).1 = (σ t).1) (fun s => s)
      ⟨t₀, mem_filter.2 ⟨mem_range.2 ht₀, h₀⟩⟩
    rw [mem_filter, mem_range] at ht'
    have hmax' : ∀ s, s < t → (σ s).1 = (σ t).1 → s ≤ t' := fun s h1 h2 =>
      hmax s (mem_filter.2 ⟨mem_range.2 h1, h2⟩)
    have h2 : ∀ r : Fin 2, 1 - r ≠ r := by decide
    have hp : (σ t').2 ≠ (σ t).2 := by
      intro hp
      have hlt : t - t' < 2 * D := by
        obtain ⟨k, hk, hs⟩ := GridSpeed.exists_layer hσ (t + 1 - 2 * D) ((σ t).1, 1 - (σ t).2)
        by_cases hc : 2 * D ≤ t
        · have hne : t + 1 - 2 * D + k ≠ t := fun h1 => by
            rw [h1] at hs
            exact h2 (σ t).2 (congrArg Prod.snd hs).symm
          have hs1 := congrArg Prod.fst hs
          have hle := hmax' (t + 1 - 2 * D + k) (by omega) hs1
          omega
        · omega
      have h3 := GridWeak.order_ne hσ t' (k := t - t') (by omega) hlt
      rw [show t' + (t - t') = t by omega] at h3
      exact h3 (Prod.ext ht'.2.symm hp.symm)
    exact ⟨t', ht'.1, ht'.2, hp, fun s h3 h4 h5 => absurd (hmax' s h4 h5) (by omega)⟩

/-- A layer `t` without conflict, and the previous layer `t'` of the same direction. -/
theorem charge {T : ℕ} {A : ℕ → Finset (Fin (L ^ D))} (hA : IsRun σ T A) {t t' : ℕ} (ht : t < T) (htt : t' < t)
    (h0 : runConf σ A t = 0) (h1 : (σ t').1 = (σ t).1) (h2 : (σ t').2 ≠ (σ t).2)
    (h3 : ∀ s, t' < s → s < t → (σ s).1 ≠ (σ t).1) :
    (∃ s, t' < s ∧ s < t ∧ Twin (σ s) (A s) (σ t).1) ∨ Cyl (σ t).1 (A t) := by
  have hQ : ∀ e ∈ brickLayer L D (σ t).1 (σ t').2, (e.1.1 ∈ A (t' + 1) ↔ e.1.2 ∈ A (t' + 1)) := fun e he =>
    (hA t' (by omega)).1 e (by rw [h1]; exact he)
  by_cases hP : ∀ e ∈ brickLayer L D (σ t).1 (σ t').2, (e.1.1 ∈ A t ↔ e.1.2 ∈ A t)
  · right
    refine cyl_of_closed fun p e he => ?_
    by_cases hp : p = (σ t).2
    · rw [hp] at he
      exact agree_of_free h0 e he
    · have h4 : ∀ a b c : Fin 2, a ≠ b → c ≠ b → a = c := by decide
      rw [h4 p _ _ hp h2] at he
      exact hP e he
  · left
    obtain ⟨s, hs1, hs2, hs3, hs4⟩ := GridWeak.exists_step
      (Q := fun τ => ∀ e ∈ brickLayer L D (σ t).1 (σ t').2, (e.1.1 ∈ A τ ↔ e.1.2 ∈ A τ)) (a := t' + 1) (b := t)
      hQ (by omega) hP
    exact ⟨s, by omega, hs2, exists_twin_of_change (h3 s (by omega) hs2) (hA s (by omega)) (r := (σ t').2) hs3 hs4⟩

/-- A set without conflicts during `2 D` consecutive layers is trivial. -/
theorem trivial_of_free (hσ : IsBrickOrder D σ) {T : ℕ} {A : ℕ → Finset (Fin (L ^ D))} (hA : IsRun σ T A) {a : ℕ}
    (ha : a + 2 * D ≤ T) (h0 : ∀ t, a ≤ t → t < a + 2 * D → runConf σ A t = 0) :
    A T = ∅ ∨ A T = univ := by
  have hc : ∀ k, k ≤ 2 * D → A (a + k) = A a := fun k hk =>
    run_const hA a k (by omega) fun u h1 h2 => h0 u h1 (by omega)
  have h1 : A a = ∅ ∨ A a = univ := by
    refine trivial_of_cyl fun i => cyl_of_closed fun p e he => ?_
    obtain ⟨k, hk, hs⟩ := GridSpeed.exists_layer hσ a (i, p)
    have h2 := agree_of_free (h0 (a + k) (by omega) (by omega)) e
    rw [hs, hc k hk.le] at h2
    exact h2 he
  have h2 : ∀ k, a + k ≤ T → (A (a + k) = ∅ ∨ A (a + k) = univ) := by
    intro k
    induction k with
    | zero => exact fun _ => h1
    | succ k ih =>
      intro hk
      have h3 := ih (by omega)
      have h4 : A (a + (k + 1)) = A (a + k) :=
        GridWeak.Succ.eq_of_conf (hA (a + k) (by omega)) (runConf_of_trivial (σ := σ) h3)
      rw [h4]
      exact h3
  have h5 := h2 (T - a) (by omega)
  rwa [show a + (T - a) = T by omega] at h5

/-! ## Counting -/

/-- The first layers of the directions. -/
private theorem card_first_le {U : Finset ℕ} (h : ∀ t ∈ U, ∀ t' < t, (σ t').1 ≠ (σ t).1) : U.card ≤ D := by
  have h1 : U.card ≤ (univ : Finset (Fin D)).card := by
    refine card_le_card_of_injOn (fun t => (σ t).1) (fun t _ => mem_coe.2 (mem_univ _)) ?_
    intro a ha b hb hab
    have hab' : (σ a).1 = (σ b).1 := hab
    rcases lt_trichotomy a b with hlt | heq | hlt
    · exact (h b (mem_coe.1 hb) a hlt hab').elim
    · exact heq
    · exact (h a (mem_coe.1 ha) b hlt hab'.symm).elim
  rwa [card_univ, Fintype.card_fin] at h1

/-- Fewer than `2 D` layers lie in a free run that ends at `b`. -/
private theorem card_free_le (hσ : IsBrickOrder D σ) {T : ℕ} {A : ℕ → Finset (Fin (L ^ D))} (hA : IsRun σ T A)
    (hT : ¬ (A T = ∅ ∨ A T = univ)) {b : ℕ} (hb : b ≤ T) {U : Finset ℕ}
    (h : ∀ t ∈ U, t < b ∧ ∀ u, t ≤ u → u < b → runConf σ A u = 0) : U.card ≤ 2 * D - 1 := by
  have hsub : U ⊆ Ico (b + 1 - 2 * D) b := fun t ht => by
    obtain ⟨h1, h2⟩ := h t ht
    rw [mem_Ico]
    refine ⟨?_, h1⟩
    by_contra hc
    exact hT (trivial_of_free hσ hA (a := t) (by omega) fun u h3 h4 => h2 u h3 (by omega))
  have h3 := card_le_card hsub
  rw [Nat.card_Ico] at h3
  omega

/-- The free layers that are charged to the layer `s`: `I` in the first case of `charge`, `J` in the second. -/
private theorem card_charged_le (hσ : IsBrickOrder D σ) (hL : 3 * D ≤ L + 1) {T : ℕ} {A : ℕ → Finset (Fin (L ^ D))}
    (hA : IsRun σ T A) (hT : ¬ (A T = ∅ ∨ A T = univ)) {s : ℕ} (hs : s < T) (h1 : 1 ≤ runConf σ A s)
    {I J : Finset ℕ}
    (hI : ∀ t ∈ I, s < t ∧ Twin (σ s) (A s) (σ t).1 ∧ ∀ u, s ≤ u → u < t → (σ u).1 ≠ (σ t).1)
    (hJ : ∀ t ∈ J, t < s ∧ Cyl (σ t).1 (A t) ∧ ∀ u, t ≤ u → u < s → runConf σ A u = 0) :
    I.card + J.card + 1 ≤ runConf σ A s := by
  have hD : 0 < D := (Nat.zero_le _).trans_lt (σ 0).1.isLt
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Finset (Fin D), Δ = I.image fun t => (σ t).1 := ⟨_, rfl⟩
  have hmem : ∀ i ∈ Δ, ∃ t ∈ I, (σ t).1 = i := fun i hi => by
    rw [hΔ] at hi
    exact mem_image.1 hi
  have hcard : Δ.card = I.card := by
    rw [hΔ]
    refine card_image_of_injOn ?_
    intro a ha b hb hab
    have hab' : (σ a).1 = (σ b).1 := hab
    have ha' := hI a (mem_coe.1 ha)
    have hb' := hI b (mem_coe.1 hb)
    rcases lt_trichotomy a b with hlt | heq | hlt
    · exact (hb'.2.2 a ha'.1.le hlt hab').elim
    · exact heq
    · exact (ha'.2.2 b hb'.1.le hlt hab'.symm).elim
  have h2 : Δ.card + 1 ≤ runConf σ A s := by
    refine twin_le_conf (a := σ s) (A := A s) h1 fun i hi => ?_
    obtain ⟨t, ht, hti⟩ := hmem i hi
    rw [← hti]
    exact (hI t ht).2.1
  have h3 : Δ.card ≤ D - 1 := by
    have h4 : Δ ⊆ univ.erase (σ s).1 := fun i hi => by
      obtain ⟨t, ht, hti⟩ := hmem i hi
      rw [← hti]
      exact mem_erase.2 ⟨((hI t ht).2.2 s le_rfl (hI t ht).1).symm, mem_univ _⟩
    have h5 := card_le_card h4
    rwa [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h5
  have h6 : J.card ≤ 2 * D - 1 := card_free_le hσ hA hT hs.le fun t ht => ⟨(hJ t ht).1, (hJ t ht).2.2⟩
  rcases J.eq_empty_or_nonempty with h | ⟨t, ht⟩
  · have h7 : J.card = 0 := card_eq_zero.2 h
    omega
  · obtain ⟨h8, h9, h10⟩ := hJ t ht
    have h11 : A s = A t := by
      have h12 := run_const hA t (s - t) (by omega) fun u hu hu' => h10 u hu (by omega)
      rwa [show t + (s - t) = s by omega] at h12
    have h13 : Cyl (σ t).1 (A s) := by
      rw [h11]
      exact h9
    have h14 : L ≤ runConf σ A s := cyl_le_conf (a := σ s) h13 h1
    omega

/-- **The count.** -/
theorem conflicts_ge (hσ : IsBrickOrder D σ) (hL : 3 * D ≤ L + 1) {T : ℕ} {A : ℕ → Finset (Fin (L ^ D))}
    (hA : IsRun σ T A) (hT : ¬ (A T = ∅ ∨ A T = univ)) : T - (3 * D - 1) ≤ ∑ t ∈ range T, runConf σ A t := by
  have hD : 0 < D := (Nat.zero_le _).trans_lt (σ 0).1.isLt
  -- the layers with conflicts, and the layers that are not charged
  obtain ⟨B, hB⟩ := exists_finset T fun s => 1 ≤ runConf σ A s
  obtain ⟨U₁, hU₁⟩ := exists_finset T fun t => ∀ t' < t, (σ t').1 ≠ (σ t).1
  obtain ⟨U₂, hU₂⟩ := exists_finset T fun t => ∀ u, t ≤ u → u < T → runConf σ A u = 0
  -- the layers charged to `s`
  have hI' : ∀ s, ∃ U : Finset ℕ, ∀ t, t ∈ U ↔ t < T ∧
      (s < t ∧ Twin (σ s) (A s) (σ t).1 ∧ ∀ u, s ≤ u → u < t → (σ u).1 ≠ (σ t).1) := fun s => exists_finset T _
  have hJ' : ∀ s, ∃ U : Finset ℕ, ∀ t, t ∈ U ↔ t < T ∧
      (t < s ∧ Cyl (σ t).1 (A t) ∧ ∀ u, t ≤ u → u < s → runConf σ A u = 0) := fun s => exists_finset T _
  choose I hI using hI'
  choose J hJ using hJ'
  obtain ⟨K, hK⟩ : ∃ K : ℕ → Finset ℕ, ∀ s, K s = insert s (I s ∪ J s) := ⟨fun s => insert s (I s ∪ J s), fun _ => rfl⟩
  have hcov : range T ⊆ (U₁ ∪ U₂) ∪ B.biUnion K := by
    intro t ht
    have ht' := mem_range.1 ht
    by_cases h0 : runConf σ A t = 0
    · rcases first_or_prev hσ t with h | ⟨t', h1, h2, h3, h4⟩
      · exact mem_union_left _ (mem_union_left _ ((hU₁ t).2 ⟨ht', h⟩))
      · rcases charge hA ht' h1 h0 h2 h3 h4 with ⟨s, hs1, hs2, hs3⟩ | hcyl
        · have h5 : 1 ≤ runConf σ A s := by
            obtain ⟨x, -, hx, -⟩ := hs3
            exact one_le_conf (a := σ s) hx
          have h6 : t ∈ I s := (hI s t).2 ⟨ht', hs2, hs3, fun u h7 h8 => h4 u (by omega) h8⟩
          have h9 : s ∈ B := (hB s).2 ⟨by omega, h5⟩
          exact mem_union_right _ (mem_biUnion.2 ⟨s, h9, by rw [hK]; exact mem_insert_of_mem (mem_union_left _ h6)⟩)
        · by_cases hU : ∀ u, t ≤ u → u < T → runConf σ A u = 0
          · exact mem_union_left _ (mem_union_right _ ((hU₂ t).2 ⟨ht', hU⟩))
          · have hex : ∃ u, t ≤ u ∧ u < T ∧ runConf σ A u ≠ 0 := by
              by_contra hno
              refine hU fun u h5 h6 => ?_
              by_contra h7
              exact hno ⟨u, h5, h6, h7⟩
            obtain ⟨s, ⟨hs1, hs2, hs3⟩, hmin⟩ := exists_first hex
            have hts : t ≠ s := fun h => hs3 (h ▸ h0)
            have h6 : t ∈ J s := (hJ s t).2 ⟨ht', by omega, hcyl, fun u h7 h8 => by
              by_contra h9
              exact hmin u h8 ⟨h7, by omega, h9⟩⟩
            have h9 : s ∈ B := (hB s).2 ⟨hs2, Nat.one_le_iff_ne_zero.2 hs3⟩
            exact mem_union_right _ (mem_biUnion.2 ⟨s, h9, by rw [hK]; exact mem_insert_of_mem (mem_union_right _ h6)⟩)
    · have h9 : t ∈ B := (hB t).2 ⟨ht', Nat.one_le_iff_ne_zero.2 h0⟩
      exact mem_union_right _ (mem_biUnion.2 ⟨t, h9, by rw [hK]; exact mem_insert_self _ _⟩)
  have h1 := card_le_card hcov
  rw [card_range] at h1
  have h2 := card_union_le (U₁ ∪ U₂) (B.biUnion K)
  have h3 := card_union_le U₁ U₂
  have h4 : U₁.card ≤ D := card_first_le (σ := σ) fun t ht => ((hU₁ t).1 ht).2
  have h5 : U₂.card ≤ 2 * D - 1 := card_free_le hσ hA hT le_rfl fun t ht => (hU₂ t).1 ht
  have h6 : ∀ s ∈ B, (K s).card ≤ runConf σ A s := fun s hs => by
    rw [hK]
    have h7 := card_charged_le hσ hL hA hT ((hB s).1 hs).1 ((hB s).1 hs).2 (I := I s) (J := J s)
      (fun t ht => ((hI s t).1 ht).2) fun t ht => ((hJ s t).1 ht).2
    have h8 := card_insert_le s (I s ∪ J s)
    have h9 := card_union_le (I s) (J s)
    omega
  have h7 : (B.biUnion K).card ≤ ∑ t ∈ range T, runConf σ A t := by
    calc (B.biUnion K).card ≤ ∑ s ∈ B, (K s).card := card_biUnion_le
      _ ≤ ∑ s ∈ B, runConf σ A s := sum_le_sum h6
      _ ≤ ∑ t ∈ range T, runConf σ A t := sum_le_sum_of_subset fun s hs => mem_range.2 ((hB s).1 hs).1
  omega

end StrongDesign.GridBounds

end
