import Designs.Weak.Relative.HigherMoments.OneCopy.OpenGroup

/-!
# States with an open group at the hub of a star

The gates of a star sweep are read backwards. A state consists of a partition `P` into averaged blocks, the open group
`g` of the hub with the threshold `τ`, and closed groups of degree at most `s`. The closed groups are of two kinds:
those in `G₁` were closed during the sweep and are paid for; those in `G₀` are single blocks of the partition with
which one started, and each of them still meets a gate.

## Main definitions and results

* `HubState x s l P g τ G₁ G₀`: the conditions on a state before the gates `l` are read;
* `HubState.join`: a gate joins the block `D` with the open group;
* `HubState.close`: a block of the open group becomes the new open group;
* `hub_tail_le`: the sum over the scales of the threshold;
* **`HubState.gate_le`**: one gate. Bounds of the form `exp (b + a Φ(P) + u |G₁| + κ log (1 + τ))` for all states are
  preserved, if the constants satisfy `HubConst`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-! ## States and their changes -/

/-- A state with the open group `g ∋ x`, the paid closed groups `G₁`, and the closed groups `G₀` that are blocks of `P`
or empty. The gates `l` are not read yet; they meet every nonempty group in `G₀`. -/
structure HubState (x : Fin n) (s : ℕ) (l : List (Edge n)) (P : List (Finset (Fin n))) (g : Finset (Fin n)) (τ : ℝ)
    (G₁ G₀ : List (Finset (Fin n))) : Prop where
  hub : x ∈ g
  nonneg : 0 ≤ τ
  le : τ ≤ s
  blocks : ValidP P
  groups : ValidP (g :: (G₁ ++ G₀))
  sub : ∀ C ∈ P, ∃ S ∈ g :: (G₁ ++ G₀), C ⊆ S
  single : ∀ S ∈ G₀, S = ∅ ∨ S ∈ P
  met : ∀ S ∈ G₀, S.Nonempty → ∃ e ∈ l, e.1.1 ∈ S ∨ e.1.2 ∈ S

namespace HubState

variable {x : Fin n} {s : ℕ} {l : List (Edge n)} {P P' G₁ G₀ R : List (Finset (Fin n))}
  {g A B C D S₁ S₂ : Finset (Fin n)} {τ τ' : ℝ} {e : Edge n}

/-- A block is contained in a group or disjoint from it. -/
theorem near (h : HubState x s l P g τ G₁ G₀) (hC : C ∈ P) {S : Finset (Fin n)} (hS : S ∈ g :: (G₁ ++ G₀)) :
    C ⊆ S ∨ Disjoint C S := by
  obtain ⟨S₀, hS₀, hCS⟩ := h.sub C hC
  by_cases hne : S₀ = S
  · rw [← hne]
    exact Or.inl hCS
  · exact Or.inr ((h.groups.disjoint_of_ne hS₀ hS hne).mono_left hCS)

theorem disj (h : HubState x s l P g τ G₁ G₀) {S : Finset (Fin n)} (hS : S ∈ G₁ ++ G₀) : Disjoint g S :=
  (List.pairwise_cons.1 h.groups.1).1 S hS

theorem perm (h : HubState x s l P g τ G₁ G₀) (hp : P.Perm P') : HubState x s l P' g τ G₁ G₀ where
  hub := h.hub
  nonneg := h.nonneg
  le := h.le
  blocks := h.blocks.perm hp
  groups := h.groups
  sub C hC := h.sub C (hp.mem_iff.2 hC)
  single S hS := (h.single S hS).imp_right hp.mem_iff.1
  met := h.met

/-- A gate inside the open group can be read without changing the state. -/
theorem drop (h : HubState x s (l ++ [e]) P g τ G₁ G₀) (h₁ : e.1.1 ∈ g) (h₂ : e.1.2 ∈ g) :
    HubState x s l P g τ G₁ G₀ where
  hub := h.hub
  nonneg := h.nonneg
  le := h.le
  blocks := h.blocks
  groups := h.groups
  sub := h.sub
  single := h.single
  met S hS hne := by
    obtain ⟨e', he', hend⟩ := h.met S hS hne
    rcases List.mem_append.1 he' with he' | he'
    · exact ⟨e', he', hend⟩
    · rw [List.mem_singleton] at he'
      rw [he'] at hend
      have hd := h.disj (List.mem_append_right _ hS)
      rcases hend with h' | h'
      · exact absurd h' (Finset.disjoint_left.1 hd h₁)
      · exact absurd h' (Finset.disjoint_left.1 hd h₂)

/-- **A gate joins `D` with the open group.** The gate has its ends in the blocks `A` and `B`, which are contained in
`g ∪ D`. The new partition `P'` has the old blocks other than `A` and `B`, and blocks inside `A ∪ B`. The set `D` is
taken out of the closed groups. -/
theorem join (h : HubState x s (l ++ [e]) (A :: B :: R) g τ G₁ G₀) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B)
    (hA : A ⊆ g ∪ D) (hB : B ⊆ g ∪ D) (hD : ∀ C ∈ R, Disjoint C D) (hP' : ValidP P')
    (hsub : ∀ C ∈ P', C ⊆ A ∪ B ∨ C ∈ R) (hR : ∀ C ∈ R, C ∈ P') (h0 : 0 ≤ τ') (hs : τ' ≤ s) :
    HubState x s l P' (g ∪ D) τ' (G₁.map fun S => S \ D) (G₀.map fun S => S \ D) := by
  have hP1 := List.pairwise_cons.1 h.blocks.1
  have hP2 := List.pairwise_cons.1 hP1.2
  -- the closed groups of the second kind that do not become empty
  have key : ∀ S ∈ G₀, (S \ D).Nonempty → S ∈ R ∧ S \ D = S := by
    intro S hS hne
    have hout : ¬ S ⊆ g ∪ D := fun hSW => by
      obtain ⟨y, hy⟩ := hne
      rw [Finset.mem_sdiff] at hy
      rcases Finset.mem_union.1 (hSW hy.1) with h' | h'
      · exact Finset.disjoint_left.1 (h.disj (List.mem_append_right _ hS)) h' hy.1
      · exact hy.2 h'
    rcases h.single S hS with h' | hSP
    · exact (hout (by rw [h']; exact Finset.empty_subset _)).elim
    · rcases List.mem_cons.1 hSP with h' | hSP
      · exact (hout (by rw [h']; exact hA)).elim
      · rcases List.mem_cons.1 hSP with h' | hSP
        · exact (hout (by rw [h']; exact hB)).elim
        · exact ⟨hSP, Finset.sdiff_eq_self_of_disjoint (hD S hSP)⟩
  have hmem : ∀ S ∈ G₁ ++ G₀, S \ D ∈ (G₁.map fun S => S \ D) ++ G₀.map fun S => S \ D := fun S hS => by
    rw [← List.map_append]
    exact List.mem_map.2 ⟨S, hS, rfl⟩
  refine ⟨Finset.mem_union_left _ h.hub, h0, hs, hP', ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← List.map_append, List.pairwise_cons]
    refine ⟨fun S' hS' => ?_, ?_⟩
    · obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hS'
      exact Finset.disjoint_union_left.2 ⟨(h.disj hS).mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩
    · exact List.pairwise_map.2 ((List.pairwise_cons.1 h.groups.1).2.imp fun h' =>
        h'.mono Finset.sdiff_subset Finset.sdiff_subset)
  · intro y
    by_cases hy : y ∈ g ∪ D
    · exact ⟨_, List.mem_cons_self, hy⟩
    · obtain ⟨S, hS, hyS⟩ := h.groups.2 y
      rcases List.mem_cons.1 hS with h' | hS
      · rw [h'] at hyS
        exact absurd (Finset.mem_union_left _ hyS) hy
      · exact ⟨S \ D, List.mem_cons_of_mem _ (hmem S hS),
          Finset.mem_sdiff.2 ⟨hyS, fun h' => hy (Finset.mem_union_right _ h')⟩⟩
  · intro C hC
    rcases hsub C hC with hCAB | hCR
    · exact ⟨_, List.mem_cons_self, hCAB.trans (Finset.union_subset hA hB)⟩
    · obtain ⟨S, hS, hCS⟩ := h.sub C (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hCR))
      rcases List.mem_cons.1 hS with h' | hS
      · rw [h'] at hCS
        exact ⟨_, List.mem_cons_self, hCS.trans Finset.subset_union_left⟩
      · exact ⟨S \ D, List.mem_cons_of_mem _ (hmem S hS), Finset.subset_sdiff.2 ⟨hCS, hD C hCR⟩⟩
  · intro S' hS'
    obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hS'
    show S \ D = ∅ ∨ S \ D ∈ P'
    rcases (S \ D).eq_empty_or_nonempty with h' | hne
    · exact Or.inl h'
    · obtain ⟨hSR, hSD⟩ := key S hS hne
      rw [hSD]
      exact Or.inr (hR S hSR)
  · intro S' hS' hne
    obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hS'
    show ∃ e ∈ l, e.1.1 ∈ S \ D ∨ e.1.2 ∈ S \ D
    obtain ⟨hSR, hSD⟩ := key S hS hne
    rw [hSD]
    obtain ⟨e', he', hend⟩ := h.met S hS (Finset.Nonempty.mono Finset.sdiff_subset hne)
    rcases List.mem_append.1 he' with he' | he'
    · exact ⟨e', he', hend⟩
    · rw [List.mem_singleton] at he'
      rw [he'] at hend
      rcases hend with h' | h'
      · exact absurd h' (Finset.disjoint_left.1 (hP1.1 S (List.mem_cons_of_mem _ hSR)) h₁)
      · exact absurd h' (Finset.disjoint_left.1 (hP2.1 S hSR) h₂)

/-- **A block of the open group becomes the open group**, with the threshold `0`. The rest of the old open group
becomes two closed groups, which have to be paid for. -/
theorem close (h : HubState x s l P g τ G₁ G₀) (hC : C ∈ P) (hx : x ∈ C) (hCg : C ⊆ g) (hS : g \ C = S₁ ∪ S₂)
    (hd : Disjoint S₁ S₂) (hsub : ∀ C' ∈ P, C' ⊆ g → C' ≠ C → C' ⊆ S₁ ∨ C' ⊆ S₂) :
    HubState x s l P C 0 (S₁ :: S₂ :: G₁) G₀ := by
  have hS₁ : S₁ ⊆ g \ C := by
    rw [hS]
    exact Finset.subset_union_left
  have hS₂ : S₂ ⊆ g \ C := by
    rw [hS]
    exact Finset.subset_union_right
  have happ : S₁ :: S₂ :: G₁ ++ G₀ = S₁ :: S₂ :: (G₁ ++ G₀) := rfl
  refine ⟨hx, le_rfl, Nat.cast_nonneg s, h.blocks, ⟨?_, ?_⟩, ?_, h.single, h.met⟩
  · rw [happ]
    refine List.pairwise_cons.2 ⟨fun S hS' => ?_, List.pairwise_cons.2 ⟨fun S hS' => ?_, List.pairwise_cons.2
      ⟨fun S hS' => ?_, (List.pairwise_cons.1 h.groups.1).2⟩⟩⟩
    · rcases List.mem_cons.1 hS' with h' | hS'
      · rw [h']
        exact Finset.disjoint_sdiff.mono_right hS₁
      · rcases List.mem_cons.1 hS' with h' | hS'
        · rw [h']
          exact Finset.disjoint_sdiff.mono_right hS₂
        · exact (h.disj hS').mono_left hCg
    · rcases List.mem_cons.1 hS' with h' | hS'
      · rw [h']
        exact hd
      · exact (h.disj hS').mono_left (hS₁.trans Finset.sdiff_subset)
    · exact (h.disj hS').mono_left (hS₂.trans Finset.sdiff_subset)
  · intro y
    rw [happ]
    obtain ⟨S, hS', hyS⟩ := h.groups.2 y
    rcases List.mem_cons.1 hS' with h' | hS'
    · rw [h'] at hyS
      by_cases hyC : y ∈ C
      · exact ⟨C, List.mem_cons_self, hyC⟩
      · have hy : y ∈ S₁ ∪ S₂ := by
          rw [← hS]
          exact Finset.mem_sdiff.2 ⟨hyS, hyC⟩
        rcases Finset.mem_union.1 hy with hy | hy
        · exact ⟨S₁, List.mem_cons_of_mem _ List.mem_cons_self, hy⟩
        · exact ⟨S₂, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hy⟩
    · exact ⟨S, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hS')), hyS⟩
  · intro C' hC'
    rw [happ]
    obtain ⟨S, hS', hCS⟩ := h.sub C' hC'
    rcases List.mem_cons.1 hS' with h' | hS'
    · rw [h'] at hCS
      by_cases hne : C' = C
      · exact ⟨C, List.mem_cons_self, hne.subset⟩
      · rcases hsub C' hC' hCS hne with h'' | h''
        · exact ⟨S₁, List.mem_cons_of_mem _ List.mem_cons_self, h''⟩
        · exact ⟨S₂, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h''⟩
    · exact ⟨S, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hS')), hCS⟩

end HubState

/-! ## The sum over the scales of the threshold -/

/-- One term of the sum: a small part of the exponent `c` pays for the larger threshold. -/
theorem hub_tail_term {C₀ c κ τ w X : ℝ} (hC : 0 ≤ C₀) (hκ : κ ≤ c / 2) (hκ1 : κ ≤ 1) (hX : 0 ≤ X) (hτ : 0 ≤ τ)
    (hw : τ ≤ w) :
    C₀ * ((1 + τ) / (1 + w)) ^ c * (X * Real.exp (κ * Real.log (2 * (1 + w)))) ≤
      2 * C₀ * Real.exp (-(c / 2 * (Real.log (1 + w) - Real.log (1 + τ)))) *
        (X * Real.exp (κ * Real.log (1 + τ))) := by
  have h1 : 0 < 1 + τ := by linarith only [hτ]
  have h2 : 0 < 1 + w := by linarith only [hτ, hw]
  have hL : Real.log (1 + τ) ≤ Real.log (1 + w) := Real.log_le_log h1 (by linarith only [hw])
  rw [Real.rpow_def_of_pos (div_pos h1 h2), Real.log_div h1.ne' h2.ne', Real.log_mul two_ne_zero h2.ne']
  generalize Real.log (1 + τ) = p at *
  generalize Real.log (1 + w) = r at *
  have h3 : Real.exp ((p - r) * c) * Real.exp (κ * (Real.log 2 + r)) ≤
      Real.exp (Real.log 2) * (Real.exp (-(c / 2 * (r - p))) * Real.exp (κ * p)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h4 := mul_nonneg (sub_nonneg.2 hκ) (sub_nonneg.2 hL)
    have h5 := mul_le_mul_of_nonneg_right hκ1 (Real.log_nonneg one_le_two)
    linarith only [h4, h5]
  rw [Real.exp_log two_pos] at h3
  calc _ = C₀ * X * (Real.exp ((p - r) * c) * Real.exp (κ * (Real.log 2 + r))) := by ring
    _ ≤ C₀ * X * (2 * (Real.exp (-(c / 2 * (r - p))) * Real.exp (κ * p))) :=
      mul_le_mul_of_nonneg_left h3 (mul_nonneg hC hX)
    _ = _ := by ring

/-- **The sum over the scales.** `F w` is the part with a Casimir operator larger than `w`. Doubling `1 + w` costs the
term `h1`, and at the last scale there is only the term `h2`. -/
theorem hub_tail_le {F : ℝ → ℝ} {C₀ c κ τ X σ : ℝ} (hC : 0 ≤ C₀) (hc : 0 < c) (hκ : κ ≤ c / 2) (hκ1 : κ ≤ 1)
    (hX : 0 ≤ X) (hτ : 0 ≤ τ)
    (h1 : ∀ w, τ ≤ w → 2 * (1 + w) ≤ 1 + σ →
      F w ≤ C₀ * ((1 + τ) / (1 + w)) ^ c * (X * Real.exp (κ * Real.log (2 * (1 + w)))) + F (2 * (1 + w) - 1))
    (h2 : ∀ w, τ ≤ w → 1 + σ < 2 * (1 + w) →
      F w ≤ C₀ * ((1 + τ) / (1 + w)) ^ c * (X * Real.exp (κ * Real.log (2 * (1 + w))))) (w : ℝ) (hw : τ ≤ w) :
    F w ≤ 2 * C₀ / (1 - Real.exp (-(c / 2 * Real.log 2))) *
      Real.exp (-(c / 2 * (Real.log (1 + w) - Real.log (1 + τ)))) * (X * Real.exp (κ * Real.log (1 + τ))) := by
  have hζ : Real.exp (-(c / 2 * Real.log 2)) < 1 :=
    Real.exp_lt_one (neg_lt_zero.2 (mul_pos (half_pos hc) (Real.log_pos one_lt_two)))
  have hζ0 := Real.exp_pos (-(c / 2 * Real.log 2))
  obtain ⟨ζ, hζe⟩ : ∃ ζ, ζ = Real.exp (-(c / 2 * Real.log 2)) := ⟨_, rfl⟩
  rw [← hζe] at hζ hζ0 ⊢
  have h1ζ : 0 < 1 - ζ := sub_pos.2 hζ
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * C₀ / (1 - ζ) := ⟨_, rfl⟩
  have hK1 : K * (1 - ζ) = 2 * C₀ := by rw [hK, div_mul_cancel₀ _ h1ζ.ne']
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact div_nonneg (by linarith only [hC]) h1ζ.le
  have hK2 : 2 * C₀ ≤ K := by linarith only [hK1, mul_nonneg hK0 hζ0.le]
  rw [← hK]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = X * Real.exp (κ * Real.log (1 + τ)) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact mul_nonneg hX (Real.exp_pos _).le
  have hterm : ∀ w, τ ≤ w → C₀ * ((1 + τ) / (1 + w)) ^ c * (X * Real.exp (κ * Real.log (2 * (1 + w)))) ≤
      2 * C₀ * Real.exp (-(c / 2 * (Real.log (1 + w) - Real.log (1 + τ)))) * Y := fun w hw => by
    rw [hY]
    exact hub_tail_term hC hκ hκ1 hX hτ hw
  rw [← hY]
  have hlast : ∀ w, τ ≤ w → 1 + σ < 2 * (1 + w) →
      F w ≤ K * Real.exp (-(c / 2 * (Real.log (1 + w) - Real.log (1 + τ)))) * Y := fun w hw hσ =>
    ((h2 w hw hσ).trans (hterm w hw)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK2 (Real.exp_pos _).le) hY0)
  have key : ∀ (m : ℕ) (w : ℝ), τ ≤ w → 1 + σ < 2 ^ (m + 1) * (1 + w) →
      F w ≤ K * Real.exp (-(c / 2 * (Real.log (1 + w) - Real.log (1 + τ)))) * Y := by
    intro m
    induction m with
    | zero => exact fun w hw h => hlast w hw (by rwa [zero_add, pow_one] at h)
    | succ m ih =>
      intro w hw h
      by_cases h' : 2 * (1 + w) ≤ 1 + σ
      · have hw0 : 0 < 1 + w := by linarith only [hτ, hw]
        have e1 : 1 + (2 * (1 + w) - 1) = 2 * (1 + w) := by ring
        have h4 := ih (2 * (1 + w) - 1) (by linarith only [hw0, hw]) (by
          rw [e1]
          rw [pow_succ] at h
          linarith only [h])
        have e2 : Real.exp (-(c / 2 * (Real.log 2 + Real.log (1 + w) - Real.log (1 + τ)))) =
            ζ * Real.exp (-(c / 2 * (Real.log (1 + w) - Real.log (1 + τ)))) := by
          rw [hζe, ← Real.exp_add]
          exact congrArg Real.exp (by ring)
        rw [e1, Real.log_mul two_ne_zero hw0.ne', e2] at h4
        have h5 := (h1 w hw h').trans (add_le_add (hterm w hw) h4)
        refine h5.trans_eq ?_
        rw [← hK1]
        ring
      · exact hlast w hw (not_le.1 h')
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 + σ) (one_lt_two : (1 : ℝ) < 2)
  refine key m w hw (hm.trans_le ?_)
  have h3 : (2 : ℝ) ^ m ≤ 2 ^ (m + 1) := pow_le_pow_right₀ one_le_two (Nat.le_succ m)
  exact h3.trans (le_mul_of_one_le_right (by positivity) (by linarith only [hτ, hw]))

/-! ## One gate -/

/-- The conditions on the constants: `a` is the weight of the potential, `κ` that of `log (1 + τ)`, `u` the cost of a
closed group, and one step increases `log (1 + τ)` by `ℓ`. -/
structure HubConst (C₀ c a κ ℓ u : ℝ) (s : ℕ) : Prop where
  C_nonneg : 0 ≤ C₀
  c_pos : 0 < c
  a_nonneg : 0 ≤ a
  a_le : a ≤ 1
  κ_nonneg : 0 ≤ κ
  κ_le : κ ≤ c / 2
  κ_le_one : κ ≤ 1
  ℓ_nonneg : 0 ≤ ℓ
  κ_mul : κ * ℓ ≤ a / 58
  tail : 2 * C₀ / (1 - Real.exp (-(c / 2 * Real.log 2))) * Real.exp (-(c / 2 * ℓ)) * Real.exp 5 ≤
    1 - Real.exp (-(a / 58))
  s_large : 2 * ℓ ≤ Real.log (1 + s)
  u_eq : 2 * u = κ / 2 * Real.log (1 + s)

/-- Keeping only the gate increases the potential by a bounded amount. -/
theorem potPhi_keepGateP_le (e : Edge n) (A B : Finset (Fin n)) (R : List (Finset (Fin n))) :
    potPhi (keepGateP e A B R) ≤ potPhi (A :: B :: R) + 5 := by
  have h0 : ∀ m, 0 ≤ Real.log (potZ m) := fun m => Real.log_nonneg (one_le_potZ m)
  have h1 : ∀ m, Real.log (potZ m) ≤ 157 / 100 := fun m => by
    linarith only [Real.log_le_sub_one_of_pos (potZ_pos m), potZ_le m]
  simp only [keepGateP, potPhi_cons]
  linarith only [h0 A.card, h0 B.card, h1 (A.erase e.1.1).card, h1 ({e.1.1, e.1.2} : Finset (Fin n)).card,
    h1 (B.erase e.1.2).card]

section Gate

variable {q t : ℕ} {α : Type} [Fintype α] [DecidableEq α] {x : Fin n} {s : ℕ} {l : List (Edge n)}
  {P G₁ G₀ R : List (Finset (Fin n))} {g A B D : Finset (Fin n)} {τ : ℝ} {e : Edge n} {C₀ c a κ ℓ u b : ℝ}
  {v : OpSpace n q t α}

/-- **A gate between the open group and another block**, if the threshold can still be increased. -/
theorem HubState.gate_join_le (hq : 2 ≤ q) (K : HubConst C₀ c a κ ℓ u s) (hgate : BlockGateBound q t α n C₀ c)
    (ih : ∀ P g τ G₁ G₀, HubState x s l P g τ G₁ G₀ → ‖openOp q t α s P g τ (G₁ ++ G₀) v‖ ^ 2 ≤
      Real.exp (b + (a * potPhi P + u * G₁.length + κ * Real.log (1 + τ))))
    (h : HubState x s (l ++ [e]) (A :: B :: R) g τ G₁ G₀) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B)
    (hD : A ⊆ g ∧ D = B ∧ e.1.1 = x ∨ B ⊆ g ∧ D = A ∧ e.1.2 = x) (hgD : Disjoint g D)
    (hroom : ℓ + Real.log (1 + τ) ≤ Real.log (1 + s)) :
    ‖openOp q t α s (A :: B :: R) g τ (G₁ ++ G₀) (avgOp q t α {e.1.1, e.1.2} v)‖ ^ 2 ≤
      Real.exp (b + (a * potPhi (A :: B :: R) + u * G₁.length + κ * Real.log (1 + τ))) := by
  have hq1 : 1 ≤ q := by omega
  have hP := h.blocks
  have hP1 := List.pairwise_cons.1 hP.1
  have hP2 := List.pairwise_cons.1 hP1.2
  have hAB : Disjoint A B := hP1.1 B List.mem_cons_self
  have hK := hP.keepGate h₁ h₂
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hτ := h.nonneg
  -- the two orientations of the gate
  have hAW : A ⊆ g ∪ D := by
    rcases hD with ⟨h', -, -⟩ | ⟨-, h', -⟩
    · exact h'.trans Finset.subset_union_left
    · rw [h']
      exact Finset.subset_union_right
  have hBW : B ⊆ g ∪ D := by
    rcases hD with ⟨-, h', -⟩ | ⟨h', -, -⟩
    · rw [h']
      exact Finset.subset_union_right
    · exact h'.trans Finset.subset_union_left
  have hDP : D ∈ A :: B :: R := by
    rcases hD with ⟨-, h', -⟩ | ⟨-, h', -⟩ <;> rw [h'] <;> simp
  have hDR : ∀ C ∈ R, Disjoint C D := fun C hC => by
    rcases hD with ⟨-, h', -⟩ | ⟨-, h', -⟩ <;> rw [h']
    · exact (hP2.1 C hC).symm
    · exact (hP1.1 C (List.mem_cons_of_mem _ hC)).symm
  have he : e.1.1 ∈ g ∧ e.1.2 ∈ D ∨ e.1.2 ∈ g ∧ e.1.1 ∈ D := by
    rcases hD with ⟨h', h'', -⟩ | ⟨h', h'', -⟩ <;> rw [h'']
    · exact Or.inl ⟨h' h₁, h₂⟩
    · exact Or.inr ⟨h' h₂, h₁⟩
  have heW := pair_subset_union he
  have heC : ({e.1.1, e.1.2} : Finset (Fin n)) ∈ keepGateP e A B R := by simp [keepGateP]
  -- the closed groups without `D`
  obtain ⟨G, hGe⟩ : ∃ G, G = (G₁ ++ G₀).map fun S => S \ D := ⟨_, rfl⟩
  have hGe' : G = (G₁.map fun S => S \ D) ++ G₀.map fun S => S \ D := by rw [hGe, List.map_append]
  have hlen : (G₁.map fun S => S \ D).length = G₁.length := List.length_map _
  -- the new states
  have J : ∀ τ', 0 ≤ τ' → τ' ≤ s → ∀ P', ValidP P' → (∀ C ∈ P', C ⊆ A ∪ B ∨ C ∈ R) → (∀ C ∈ R, C ∈ P') →
      HubState x s l P' (g ∪ D) τ' (G₁.map fun S => S \ D) (G₀.map fun S => S \ D) :=
    fun τ' h0 hs P' h1 h2 h3 => h.join h₁ h₂ hAW hBW hDR h1 h2 h3 h0 hs
  have J0 : ∀ τ', 0 ≤ τ' → τ' ≤ s →
      HubState x s l (A :: B :: R) (g ∪ D) τ' (G₁.map fun S => S \ D) (G₀.map fun S => S \ D) :=
    fun τ' h0 hs => J τ' h0 hs _ hP (fun C hC => by
      rcases List.mem_cons.1 hC with h' | hC
      · rw [h']
        exact Or.inl Finset.subset_union_left
      · rcases List.mem_cons.1 hC with h' | hC
        · rw [h']
          exact Or.inl Finset.subset_union_right
        · exact Or.inr hC) fun C hC => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC)
  have JM : ∀ τ', 0 ≤ τ' → τ' ≤ s →
      HubState x s l ((A ∪ B) :: R) (g ∪ D) τ' (G₁.map fun S => S \ D) (G₀.map fun S => S \ D) :=
    fun τ' h0 hs => J τ' h0 hs _ hP.merge (fun C hC => by
      rcases List.mem_cons.1 hC with h' | hC
      · rw [h']
        exact Or.inl (Finset.Subset.refl _)
      · exact Or.inr hC) fun C hC => List.mem_cons_of_mem _ hC
  have JK : ∀ τ', 0 ≤ τ' → τ' ≤ s →
      HubState x s l (keepGateP e A B R) (g ∪ D) τ' (G₁.map fun S => S \ D) (G₀.map fun S => S \ D) :=
    fun τ' h0 hs => J τ' h0 hs _ hK (fun C hC => by
      simp only [keepGateP, List.mem_cons] at hC
      rcases hC with h' | h' | h' | hC
      · rw [h']
        exact Or.inl ((Finset.erase_subset _ _).trans Finset.subset_union_left)
      · rw [h']
        exact Or.inl (Finset.insert_subset (Finset.mem_union_left _ h₁)
          (Finset.singleton_subset_iff.2 (Finset.mem_union_right _ h₂)))
      · rw [h']
        exact Or.inl ((Finset.erase_subset _ _).trans Finset.subset_union_right)
      · exact Or.inr hC) fun C hC => by simp [keepGateP, hC]
  have hG : ∀ S ∈ G, Disjoint (g ∪ D) S := fun S hS => (J0 0 le_rfl hs0).disj (by rwa [← hGe'])
  have hPg : ∀ C ∈ A :: B :: R, C ⊆ g ∨ Disjoint C g := fun C hC => h.near hC List.mem_cons_self
  have hPW : ∀ C ∈ A :: B :: R, C ⊆ g ∪ D ∨ Disjoint C (g ∪ D) := fun C hC =>
    (J0 0 le_rfl hs0).near hC List.mem_cons_self
  have hPG : ∀ C ∈ A :: B :: R, ∀ S ∈ G, C ⊆ S ∨ Disjoint C S := fun C hC S hS =>
    (J0 0 le_rfl hs0).near hC (List.mem_cons_of_mem _ (by rwa [← hGe']))
  have hkeep := potPhi_keepGateP_le e A B R
  -- take `D` out of the closed groups
  have hstart : ‖openOp q t α s (A :: B :: R) g τ (G₁ ++ G₀) (avgOp q t α {e.1.1, e.1.2} v)‖ ≤
      ‖openOp q t α s (A :: B :: R) g τ G (avgOp q t α {e.1.1, e.1.2} v)‖ := by
    rw [hGe, openOp_apply, openOp_apply]
    exact norm_lowOps_le_sdiff hq1 s D (List.pairwise_cons.1 h.groups.1).2 _
  refine (pow_le_pow_left₀ (norm_nonneg _) hstart 2).trans ?_
  obtain ⟨y, hy⟩ : ∃ y, y = openOp q t α s (A :: B :: R) g τ G (avgOp q t α {e.1.1, e.1.2} v) := ⟨_, rfl⟩
  rw [← hy]
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (b + (a * potPhi (A :: B :: R) + u * G₁.length + a * 5)) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact (Real.exp_pos _).le
  have hrpow : ∀ w, τ ≤ w → 0 ≤ C₀ * ((1 + τ) / (1 + w)) ^ c := fun w hw =>
    mul_nonneg K.C_nonneg (Real.rpow_nonneg (div_nonneg (by linarith only [hτ]) (by linarith only [hτ, hw])) c)
  -- the part with a larger threshold
  have h1 : ∀ w, τ ≤ w → 2 * (1 + w) ≤ 1 + s →
      ‖(1 - regionVLow q t α (g ∪ D) w) y‖ ^ 2 ≤
        C₀ * ((1 + τ) / (1 + w)) ^ c * (X * Real.exp (κ * Real.log (2 * (1 + w)))) +
          ‖(1 - regionVLow q t α (g ∪ D) (2 * (1 + w) - 1)) y‖ ^ 2 := by
    intro w hw hws
    have hw0 : 0 ≤ w := hτ.trans hw
    have hww : w ≤ 2 * (1 + w) - 1 := by linarith only [hw0]
    rw [norm_sq_eq_add_of_isStarProjection (isStarProjection_regionVLow (g ∪ D) (2 * (1 + w) - 1))
      ((1 - regionVLow q t α (g ∪ D) w) y)]
    refine add_le_add ?_ (le_of_eq ?_)
    · rw [hy]
      refine (norm_sq_gate_tail_le hgate hgD he hP h₁ h₂ hDP hG hPg hPW hPG hτ hw0 v).trans
        (mul_le_mul_of_nonneg_left ?_ (hrpow w hw))
      have h2 := ih _ _ _ _ _ (JK (2 * (1 + w) - 1) (hw0.trans hww) (by linarith only [hws]))
      rw [← hGe', hlen] at h2
      refine h2.trans ?_
      rw [hX, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h3 := mul_le_mul_of_nonneg_left hkeep K.a_nonneg
      have h4 : 1 + (2 * (1 + w) - 1) = 2 * (1 + w) := by ring
      rw [h4]
      linarith only [h3]
    · have h2 : (1 - regionVLow q t α (g ∪ D) (2 * (1 + w) - 1)) * (1 - regionVLow q t α (g ∪ D) w) =
          1 - regionVLow q t α (g ∪ D) (2 * (1 + w) - 1) := by
        rw [mul_sub, mul_one, sub_mul, one_mul, regionVLow_mul_regionVLow_of_ge (g ∪ D) hww, sub_self, sub_zero]
      rw [← mul_apply_eq_comp, h2]
  -- the part with the largest Casimir operator
  have h2 : ∀ w, τ ≤ w → 1 + (s : ℝ) < 2 * (1 + w) →
      ‖(1 - regionVLow q t α (g ∪ D) w) y‖ ^ 2 ≤
        C₀ * ((1 + τ) / (1 + w)) ^ c * (X * Real.exp (κ * Real.log (2 * (1 + w)))) := by
    intro w hw hws
    have hw0 : 0 ≤ w := hτ.trans hw
    obtain ⟨S₁, S₂, hS₁, hS₁e, hS₂, hS₂D, hst⟩ : ∃ S₁ S₂ : Finset (Fin n), S₁ ⊆ g ∧
        Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) S₁ ∧ S₂ ∈ keepGateP e A B R ∧ S₂ ⊆ D ∧
        HubState x s l (keepGateP e A B R) {e.1.1, e.1.2} 0 (S₁ :: S₂ :: G₁.map fun S => S \ D)
          (G₀.map fun S => S \ D) := by
      have hJ := JK 0 le_rfl hs0
      have hRg : ∀ C ∈ R, C ⊆ g ∪ D → C ⊆ g := fun C hC hCW z hz =>
        (Finset.mem_union.1 (hCW hz)).resolve_right (Finset.disjoint_left.1 (hDR C hC) hz)
      have hRA : ∀ C ∈ R, e.1.1 ∉ C := fun C hC =>
        Finset.disjoint_left.1 (hP1.1 C (List.mem_cons_of_mem _ hC)) h₁
      have hRB : ∀ C ∈ R, e.1.2 ∉ C := fun C hC => Finset.disjoint_left.1 (hP2.1 C hC) h₂
      rcases hD with ⟨hAg, hDB, hx⟩ | ⟨hBg, hDA, hx⟩
      · have h2g : e.1.2 ∉ g := fun h' => Finset.disjoint_left.1 hgD h' (hDB ▸ h₂)
        have h1D : e.1.1 ∉ D := Finset.disjoint_left.1 hgD (hAg h₁)
        refine ⟨g.erase e.1.1, D.erase e.1.2, Finset.erase_subset _ _, ?_, ?_, Finset.erase_subset _ _,
          hJ.close heC (by rw [← hx]; simp) heW ?_ ?_ ?_⟩
        · rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
          exact ⟨Finset.notMem_erase _ _, fun h' => h2g (Finset.mem_of_mem_erase h')⟩
        · rw [hDB]
          simp [keepGateP]
        · ext z
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
            not_or]
          constructor
          · rintro ⟨h' | h', h3, h4⟩
            · exact Or.inl ⟨h3, h'⟩
            · exact Or.inr ⟨h4, h'⟩
          · rintro (⟨h3, h'⟩ | ⟨h4, h'⟩)
            · exact ⟨Or.inl h', h3, fun h4 => h2g (h4 ▸ h')⟩
            · exact ⟨Or.inr h', fun h3 => h1D (h3 ▸ h'), h4⟩
        · exact hgD.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
        · intro C hC hCW hne
          simp only [keepGateP, List.mem_cons] at hC
          rcases hC with h' | h' | h' | hC
          · rw [h']
            exact Or.inl (Finset.erase_subset_erase _ hAg)
          · exact absurd h' hne
          · rw [h', hDB]
            exact Or.inr (Finset.Subset.refl _)
          · exact Or.inl (Finset.subset_erase.2 ⟨hRg C hC hCW, hRA C hC⟩)
      · have h1g : e.1.1 ∉ g := fun h' => Finset.disjoint_left.1 hgD h' (hDA ▸ h₁)
        have h2D : e.1.2 ∉ D := Finset.disjoint_left.1 hgD (hBg h₂)
        refine ⟨g.erase e.1.2, D.erase e.1.1, Finset.erase_subset _ _, ?_, ?_, Finset.erase_subset _ _,
          hJ.close heC (by rw [← hx]; simp) heW ?_ ?_ ?_⟩
        · rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
          exact ⟨fun h' => h1g (Finset.mem_of_mem_erase h'), Finset.notMem_erase _ _⟩
        · rw [hDA]
          simp [keepGateP]
        · ext z
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
            not_or]
          constructor
          · rintro ⟨h' | h', h3, h4⟩
            · exact Or.inl ⟨h4, h'⟩
            · exact Or.inr ⟨h3, h'⟩
          · rintro (⟨h4, h'⟩ | ⟨h3, h'⟩)
            · exact ⟨Or.inl h', fun h3 => h1g (h3 ▸ h'), h4⟩
            · exact ⟨Or.inr h', h3, fun h4 => h2D (h4 ▸ h')⟩
        · exact hgD.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
        · intro C hC hCW hne
          simp only [keepGateP, List.mem_cons] at hC
          rcases hC with h' | h' | h' | hC
          · rw [h', hDA]
            exact Or.inr (Finset.Subset.refl _)
          · exact absurd h' hne
          · rw [h']
            exact Or.inl (Finset.erase_subset_erase _ hBg)
          · exact Or.inl (Finset.subset_erase.2 ⟨hRg C hC hCW, hRB C hC⟩)
    have hτs : τ < s + 1 := by linarith only [h.le]
    rw [hy]
    refine (norm_sq_gate_break_le hq1 hgate hgD he hP h₁ h₂ hDP hG hPg hPW hPG hS₁ hS₁e hS₂ hS₂D hτ hτs hw0 v).trans
      (mul_le_mul_of_nonneg_left ?_ (hrpow w hw))
    have h3 := ih _ _ _ _ _ hst
    rw [List.cons_append, List.cons_append, ← hGe', List.length_cons, List.length_cons, hlen] at h3
    refine h3.trans ?_
    rw [hX, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h4 := mul_le_mul_of_nonneg_left hkeep K.a_nonneg
    have h5 : Real.log (1 + s) ≤ Real.log (2 * (1 + w)) :=
      Real.log_le_log (by linarith only [hs0]) hws.le
    have h6 : 0 ≤ Real.log (1 + (s : ℝ)) := Real.log_nonneg (by linarith only [hs0])
    have h7 := mul_le_mul_of_nonneg_left h5 K.κ_nonneg
    have h8 := mul_nonneg K.κ_nonneg h6
    rw [add_zero, Real.log_one, mul_zero, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    linarith only [h4, h7, h8, K.u_eq]
  -- the threshold of the next state
  have hτ1 : 0 < 1 + τ := by linarith only [hτ]
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ = Real.exp ℓ * (1 + τ) - 1 := ⟨_, rfl⟩
  have hw₀' : 1 + w₀ = Real.exp ℓ * (1 + τ) := by
    rw [hw₀]
    ring
  have hlog : Real.log (1 + w₀) = ℓ + Real.log (1 + τ) := by
    rw [hw₀', Real.log_mul (Real.exp_pos ℓ).ne' hτ1.ne', Real.log_exp]
  have hτw : τ ≤ w₀ := by
    have h3 := mul_le_mul_of_nonneg_right (Real.one_le_exp K.ℓ_nonneg) hτ1.le
    linarith only [h3, hw₀']
  have hw₀0 : 0 ≤ w₀ := hτ.trans hτw
  have hw₀s : w₀ ≤ s := by
    have h3 : 1 + w₀ ≤ 1 + s :=
      (Real.log_le_log_iff (by linarith only [hw₀0]) (by linarith only [hs0])).1 (hlog.trans_le hroom)
    linarith only [h3]
  have htail := hub_tail_le (F := fun w => ‖(1 - regionVLow q t α (g ∪ D) w) y‖ ^ 2) K.C_nonneg
    K.c_pos K.κ_le K.κ_le_one hX0 hτ h1 h2 w₀ hτw
  -- the part with the open group `g ∪ D` and the threshold `w₀`
  have hmain : ‖regionVLow q t α (g ∪ D) w₀ y‖ ^ 2 ≤
      Real.exp (b + (u * G₁.length + κ * Real.log (1 + w₀)) + a * potPhi (A :: B :: R) - a / 29) := by
    rw [hy]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_regionVLow_openOp_le Finset.subset_union_left hG τ w₀ _) 2).trans ?_
    refine norm_sq_openOp_gate_merge_le hq hP h₁ h₂ heW hG (fun C hC => ?_) K.a_nonneg K.a_le v ?_ ?_
    · rcases hC with hC | hC | hC
      · exact ⟨hPW C hC, hPG C hC⟩
      · exact ⟨(JM 0 le_rfl hs0).near hC List.mem_cons_self, fun S hS =>
          (JM 0 le_rfl hs0).near hC (List.mem_cons_of_mem _ (by rwa [← hGe']))⟩
      · exact ⟨(JK 0 le_rfl hs0).near hC List.mem_cons_self, fun S hS =>
          (JK 0 le_rfl hs0).near hC (List.mem_cons_of_mem _ (by rwa [← hGe']))⟩
    · have h3 := ih _ _ _ _ _ (JM w₀ hw₀0 hw₀s)
      rw [← hGe', hlen] at h3
      exact h3.trans_eq (congrArg Real.exp (by ring))
    · have h3 := ih _ _ _ _ _ (JK w₀ hw₀0 hw₀s)
      rw [← hGe', hlen] at h3
      exact h3.trans_eq (congrArg Real.exp (by ring))
  -- the sum
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (b + (a * potPhi (A :: B :: R) + u * G₁.length + κ * Real.log (1 + τ))) :=
    ⟨_, rfl⟩
  have hE0 : 0 < E := by
    rw [hE]
    exact Real.exp_pos _
  have h3 : ‖regionVLow q t α (g ∪ D) w₀ y‖ ^ 2 ≤ E * Real.exp (-(a / 58)) := by
    refine hmain.trans ?_
    rw [hE, ← Real.exp_add, hlog]
    refine Real.exp_le_exp.2 ?_
    linarith only [K.κ_mul]
  have h4 : ‖(1 - regionVLow q t α (g ∪ D) w₀) y‖ ^ 2 ≤ E * (1 - Real.exp (-(a / 58))) := by
    refine htail.trans ?_
    have h5 : X * Real.exp (κ * Real.log (1 + τ)) ≤ E * Real.exp 5 := by
      rw [hX, hE, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith only [K.a_le]
    have h6 : Real.log (1 + w₀) - Real.log (1 + τ) = ℓ := by
      rw [hlog]
      ring
    rw [h6]
    have hζ : Real.exp (-(c / 2 * Real.log 2)) < 1 :=
      Real.exp_lt_one (neg_lt_zero.2 (mul_pos (half_pos K.c_pos) (Real.log_pos one_lt_two)))
    have h7 : 0 ≤ 2 * C₀ / (1 - Real.exp (-(c / 2 * Real.log 2))) * Real.exp (-(c / 2 * ℓ)) :=
      mul_nonneg (div_nonneg (by linarith only [K.C_nonneg]) (sub_pos.2 hζ).le) (Real.exp_pos _).le
    calc _ ≤ 2 * C₀ / (1 - Real.exp (-(c / 2 * Real.log 2))) * Real.exp (-(c / 2 * ℓ)) * (E * Real.exp 5) :=
          mul_le_mul_of_nonneg_left h5 h7
      _ = E * (2 * C₀ / (1 - Real.exp (-(c / 2 * Real.log 2))) * Real.exp (-(c / 2 * ℓ)) * Real.exp 5) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left K.tail hE0.le
  rw [norm_sq_eq_add_of_isStarProjection (isStarProjection_regionVLow (g ∪ D) w₀) y, ← hE]
  refine (add_le_add h3 h4).trans_eq ?_
  ring

/-- **A gate inside the open group.** -/
theorem HubState.gate_inside_le (hq : 2 ≤ q) (K : HubConst C₀ c a κ ℓ u s)
    (ih : ∀ P g τ G₁ G₀, HubState x s l P g τ G₁ G₀ → ‖openOp q t α s P g τ (G₁ ++ G₀) v‖ ^ 2 ≤
      Real.exp (b + (a * potPhi P + u * G₁.length + κ * Real.log (1 + τ))))
    (h : HubState x s (l ++ [e]) (A :: B :: R) g τ G₁ G₀) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B) (hA : A ⊆ g) (hB : B ⊆ g) :
    ‖openOp q t α s (A :: B :: R) g τ (G₁ ++ G₀) (avgOp q t α {e.1.1, e.1.2} v)‖ ^ 2 ≤
      Real.exp (b + (a * potPhi (A :: B :: R) + u * G₁.length + κ * Real.log (1 + τ))) := by
  have hP := h.blocks
  have J : ∀ P', ValidP P' → (∀ C ∈ P', C ⊆ A ∪ B ∨ C ∈ R) → (∀ C ∈ R, C ∈ P') → HubState x s l P' g τ G₁ G₀ := by
    intro P' h1 h2 h3
    have h4 := h.join (D := ∅) h₁ h₂ (hA.trans Finset.subset_union_left) (hB.trans Finset.subset_union_left)
      (fun C _ => Finset.disjoint_empty_right C) h1 h2 h3 h.nonneg h.le
    have h5 : ∀ L : List (Finset (Fin n)), (L.map fun S => S \ ∅) = L := fun L => by simp
    rwa [h5, h5, Finset.union_empty] at h4
  have JM := J _ hP.merge (fun C hC => by
    rcases List.mem_cons.1 hC with h' | hC
    · rw [h']
      exact Or.inl (Finset.Subset.refl _)
    · exact Or.inr hC) fun C hC => List.mem_cons_of_mem _ hC
  have JK := J _ (hP.keepGate h₁ h₂) (fun C hC => by
    simp only [keepGateP, List.mem_cons] at hC
    rcases hC with h' | h' | h' | hC
    · rw [h']
      exact Or.inl ((Finset.erase_subset _ _).trans Finset.subset_union_left)
    · rw [h']
      exact Or.inl (Finset.insert_subset (Finset.mem_union_left _ h₁)
        (Finset.singleton_subset_iff.2 (Finset.mem_union_right _ h₂)))
    · rw [h']
      exact Or.inl ((Finset.erase_subset _ _).trans Finset.subset_union_right)
    · exact Or.inr hC) fun C hC => by simp [keepGateP, hC]
  have h3 := norm_sq_openOp_gate_merge_le hq (s := s) (W := g) (τ := τ) (G := G₁ ++ G₀)
    (β := b + (u * G₁.length + κ * Real.log (1 + τ))) hP h₁ h₂
    (Finset.insert_subset (hA h₁) (Finset.singleton_subset_iff.2 (hB h₂))) (fun S hS => h.disj hS)
    (fun C hC => by
      rcases hC with hC | hC | hC
      · exact ⟨h.near hC List.mem_cons_self, fun S hS => h.near hC (List.mem_cons_of_mem _ hS)⟩
      · exact ⟨JM.near hC List.mem_cons_self, fun S hS => JM.near hC (List.mem_cons_of_mem _ hS)⟩
      · exact ⟨JK.near hC List.mem_cons_self, fun S hS => JK.near hC (List.mem_cons_of_mem _ hS)⟩)
    K.a_nonneg K.a_le v ((ih _ _ _ _ _ JM).trans_eq (congrArg Real.exp (by ring)))
    ((ih _ _ _ _ _ JK).trans_eq (congrArg Real.exp (by ring)))
  refine h3.trans (Real.exp_le_exp.2 ?_)
  linarith only [K.a_nonneg]

/-- **One gate.** The gate contains the hub `x`. Bounds for all states after the gate give the bounds before it. -/
theorem HubState.gate_le (hq : 2 ≤ q) (K : HubConst C₀ c a κ ℓ u s) (hgate : BlockGateBound q t α n C₀ c)
    (ih : ∀ P g τ G₁ G₀, HubState x s l P g τ G₁ G₀ → ‖openOp q t α s P g τ (G₁ ++ G₀) v‖ ^ 2 ≤
      Real.exp (b + (a * potPhi P + u * G₁.length + κ * Real.log (1 + τ))))
    (h : HubState x s (l ++ [e]) P g τ G₁ G₀) (hx : e.1.1 = x ∨ e.1.2 = x) :
    ‖openOp q t α s P g τ (G₁ ++ G₀) (avgOp q t α {e.1.1, e.1.2} v)‖ ^ 2 ≤
      Real.exp (b + (a * potPhi P + u * G₁.length + κ * Real.log (1 + τ))) := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨A, hA, h₁⟩ := h.blocks.2 e.1.1
  obtain ⟨B, hB, h₂⟩ := h.blocks.2 e.1.2
  -- a block that contains the hub is in the open group
  have hhub : ∀ C ∈ P, x ∈ C → C ⊆ g := fun C hC hxC =>
    (h.near hC List.mem_cons_self).resolve_right fun hd => Finset.disjoint_left.1 hd hxC h.hub
  by_cases hAB : A = B
  · -- both ends of the gate in one block
    rw [← hAB] at h₂
    have hAg : A ⊆ g := hhub A hA (by rcases hx with h' | h' <;> rw [← h'] <;> assumption)
    rw [openOp_apply, partOp_avgOp h.blocks.1 hA (Finset.insert_subset h₁ (Finset.singleton_subset_iff.2 h₂)),
      ← openOp_apply]
    exact ih _ _ _ _ _ (h.drop (hAg h₁) (hAg h₂))
  -- the two blocks come first in the list
  obtain ⟨R, hp⟩ : ∃ R, P.Perm (A :: B :: R) :=
    ⟨(P.erase A).erase B, (List.perm_cons_erase hA).trans
      ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hAB)).2 hB)).cons A)⟩
  have hop : ∀ g τ G, openOp q t α s P g τ G = openOp q t α s (A :: B :: R) g τ G := fun g τ G => by
    rw [openOp, openOp, partOp, partOp, partCE_perm t α h.blocks.1 hp]
  have hphi : potPhi P = potPhi (A :: B :: R) := iter_potPhi_perm hp
  have hdAB : Disjoint A B := h.blocks.disjoint_of_ne hA hB hAB
  rw [hop, hphi]
  have h' := h.perm hp
  have hκ := K.κ_nonneg
  -- the case in which the threshold is too large, and the hub is in the block `C`
  have hclose : ∀ C ∈ P, x ∈ C → ¬ ℓ + Real.log (1 + τ) ≤ Real.log (1 + s) →
      (HubState x s (l ++ [e]) (A :: B :: R) C 0 ((g \ C) :: ∅ :: G₁) G₀ →
        ‖openOp q t α s (A :: B :: R) C 0 ((g \ C) :: ∅ :: G₁ ++ G₀) (avgOp q t α {e.1.1, e.1.2} v)‖ ^ 2 ≤
          Real.exp (b + (a * potPhi (A :: B :: R) + u * ((g \ C) :: ∅ :: G₁).length + κ * Real.log (1 + 0)))) →
      ‖openOp q t α s (A :: B :: R) g τ (G₁ ++ G₀) (avgOp q t α {e.1.1, e.1.2} v)‖ ^ 2 ≤
        Real.exp (b + (a * potPhi (A :: B :: R) + u * G₁.length + κ * Real.log (1 + τ))) := by
    intro C hC hxC hroom hst
    have hCP := hp.mem_iff.1 hC
    have hCg := hhub C hC hxC
    have h3 := hst (h'.close hCP hxC hCg (Finset.union_empty _).symm (Finset.disjoint_empty_right _)
      fun C' hC' hCg' hne => Or.inl (Finset.subset_sdiff.2 ⟨hCg', h'.blocks.disjoint_of_ne hC' hCP hne⟩))
    have h4 := norm_openOp_close_le hq1 (s := s) (τ := τ) (by linarith only [h.le]) h'.blocks.1 hCP
      (Finset.sdiff_subset (s := g) (t := C)) (Finset.empty_subset g) (fun S hS => (h.disj hS).symm)
      (avgOp q t α {e.1.1, e.1.2} v)
    rw [List.cons_append, List.cons_append] at h3
    refine ((pow_le_pow_left₀ (norm_nonneg _) h4 2).trans h3).trans (Real.exp_le_exp.2 ?_)
    rw [List.length_cons, List.length_cons, Nat.cast_add, Nat.cast_add, Nat.cast_one, add_zero, Real.log_one, mul_zero]
    have h5 : Real.log (1 + (s : ℝ)) / 2 ≤ Real.log (1 + τ) := by linarith only [not_le.1 hroom, K.s_large]
    have h6 := mul_le_mul_of_nonneg_left h5 hκ
    linarith only [h6, K.u_eq]
  have hroom0 : ℓ + Real.log (1 + 0) ≤ Real.log (1 + (s : ℝ)) := by
    rw [add_zero, Real.log_one]
    linarith only [K.s_large, K.ℓ_nonneg]
  rcases hx with hx | hx
  · have hAg : A ⊆ g := hhub A hA (hx ▸ h₁)
    rcases h.near hB List.mem_cons_self with hBg | hBg
    · exact h'.gate_inside_le hq K ih h₁ h₂ hAg hBg
    · by_cases hroom : ℓ + Real.log (1 + τ) ≤ Real.log (1 + s)
      · exact h'.gate_join_le hq K hgate ih h₁ h₂ (Or.inl ⟨hAg, rfl, hx⟩) hBg.symm hroom
      · exact hclose A hA (hx ▸ h₁) hroom fun hst =>
          hst.gate_join_le hq K hgate ih h₁ h₂ (Or.inl ⟨Finset.Subset.refl A, rfl, hx⟩) hdAB hroom0
  · have hBg : B ⊆ g := hhub B hB (hx ▸ h₂)
    rcases h.near hA List.mem_cons_self with hAg | hAg
    · exact h'.gate_inside_le hq K ih h₁ h₂ hAg hBg
    · by_cases hroom : ℓ + Real.log (1 + τ) ≤ Real.log (1 + s)
      · exact h'.gate_join_le hq K hgate ih h₁ h₂ (Or.inr ⟨hBg, rfl, hx⟩) hAg.symm hroom
      · exact hclose B hB (hx ▸ h₂) hroom fun hst =>
          hst.gate_join_le hq K hgate ih h₁ h₂ (Or.inr ⟨Finset.Subset.refl B, rfl, hx⟩) hdAB.symm hroom0

/-- A closed group costs its price; the open group and the empty closed groups are free. -/
theorem extraBlocks_groups_le (g : Finset (Fin n)) (hG₀ : ∀ S ∈ G₀, S = ∅) :
    extraBlocks (g :: (G₁ ++ G₀)) ≤ G₁.length := by
  have h1 : nBlocks G₀ = 0 := List.countP_eq_zero.2 fun S hS => by simp [hG₀ S hS]
  have h2 : nBlocks (G₁ ++ G₀) = nBlocks G₁ + nBlocks G₀ := List.countP_append
  have h3 : nBlocks G₁ ≤ G₁.length := List.countP_le_length
  have h4 : nBlocks (g :: (G₁ ++ G₀)) ≤ G₁.length + 1 := by
    rw [nBlocks_cons, h2, h1]
    split_ifs <;> omega
  have h5 : (nBlocks (g :: (G₁ ++ G₀)) : ℝ) ≤ G₁.length + 1 := by exact_mod_cast h4
  unfold extraBlocks
  linarith only [h5]

/-- **All gates.** Before the first gate one uses the hypothesis for states with groups. -/
theorem HubState.chanList_le (hq : 2 ≤ q) (K : HubConst C₀ c a κ ℓ u s) (hgate : BlockGateBound q t α n C₀ c)
    (hu : 0 ≤ u) {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hY : GroupBound extraBlocks s t u (a / 4) b Y) (l : List (Edge n)) (hl : ∀ e ∈ l, e.1.1 = x ∨ e.1.2 = x) :
    ∀ P g τ G₁ G₀, HubState x s l P g τ G₁ G₀ →
      ‖openOp q t α s P g τ (G₁ ++ G₀) (Rqc.vecE (chanList t 0 α l Y))‖ ^ 2 ≤
        Real.exp (b + (a * potPhi P + u * G₁.length + κ * Real.log (1 + τ))) := by
  have hq1 : 1 ≤ q := by omega
  induction l using List.reverseRecOn with
  | nil =>
    intro P g τ G₁ G₀ h
    have hτ : τ < s + 1 := by linarith only [h.le]
    have h1 := hY ⟨P, g :: (G₁ ++ G₀), h.blocks, h.groups, h.sub⟩
    have h2 : ‖openOp q t α s P g τ (G₁ ++ G₀) (Rqc.vecE Y)‖ ≤
        ‖lowOps q t α s (g :: (G₁ ++ G₀)) (partOp q t α P (Rqc.vecE Y))‖ := by
      have hc : Commute (regionVLow q t α g τ) (lowOps q t α s (G₁ ++ G₀)) := commute_lowOps fun S hS =>
        commute_regionVLow_regionLow (Or.inr (h.disj hS).symm) τ s
      have hc' : Commute (lowOp q t α s g) (lowOps q t α s (G₁ ++ G₀)) := commute_lowOps fun S hS =>
        commute_lowOp (Or.inr (h.disj hS)) s s
      rw [openOp_apply, lowOps_cons, mul_apply_eq_comp, ← regionVLow_lowOp hq1 hτ (Finset.Subset.refl g),
        ← commute_clm_apply hc, commute_clm_apply hc']
      exact Rqc.norm_apply_le_of_isStarProjection (isStarProjection_regionVLow g τ) _
    have h3 : lowOps q t α s (g :: (G₁ ++ G₀)) (partOp q t α P (Rqc.vecE Y)) =
        Rqc.vecE (groupCE s t α ⟨P, g :: (G₁ ++ G₀), h.blocks, h.groups, h.sub⟩ Y) := by
      have h4 : lowOps q t α s (g :: (G₁ ++ G₀)) =
          Rqc.hsCLM (Rqc.listComp (fun S => regionLow s t S α) (g :: (G₁ ++ G₀))) := (Rqc.hsCLM_listComp _ _).symm
      rw [h4, partOp_vecE, Rqc.hsCLM_vecE]
      rfl
    rw [h3] at h2
    rw [chanList_nil]
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    rw [norm_vecE_sq]
    refine h1.trans (Real.exp_le_exp.2 ?_)
    have h4 := mul_le_mul_of_nonneg_left (extraBlocks_groups_le (G₁ := G₁) g fun S hS => by
      by_contra hne
      obtain ⟨e, he, -⟩ := h.met S hS (Finset.nonempty_iff_ne_empty.2 hne)
      exact absurd he (by simp)) hu
    have h5 : a / 4 * extraBlocks P ≤ a * potPhi P := by
      have h6 : extraBlocks P ≤ 4 * potPhi P := by
        unfold extraBlocks
        linarith only [nBlocks_le_potPhi P]
      linarith only [mul_le_mul_of_nonneg_left h6 K.a_nonneg]
    have h7 := mul_nonneg K.κ_nonneg (Real.log_nonneg (by linarith only [h.nonneg] : (1 : ℝ) ≤ 1 + τ))
    show b + (u * extraBlocks (g :: (G₁ ++ G₀)) + a / 4 * extraBlocks P) ≤ _
    linarith only [h4, h5, h7]
  | append_singleton l e ih =>
    intro P g τ G₁ G₀ h
    rw [chanList_append, chanList_cons, chanList_nil, ← avgOp_pair_vecE]
    exact h.gate_le hq K hgate (ih fun e' he' => hl e' (List.mem_append_left _ he'))
      (hl e (List.mem_append_right _ List.mem_cons_self))

end Gate

end StrongKDesign

end
