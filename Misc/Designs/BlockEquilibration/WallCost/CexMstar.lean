import Misc.Designs.BlockEquilibration.WallCostCexStatement
import Misc.Designs.BlockEquilibration.WallCost.Reverse

/-!
# Proposition 8(a): `m*(P_M) = m*(P_M^rev) = M`

Part (a) of the counterexample of the note (section 9): `cexMstar : CexMstar`.

* Upper bound: the wall `D₀ = X ∪ (all chain sites)` crosses once per chain, at `(u_{c,r}, y_c)`, where the inside
  endpoint `u_{c,r}` leaves, and ends at `X'`, which no later gate crosses (`cm_upper`).
* Lower bound (`cm_lower`). Generic tools: `cm_rep` (the busy lemma, with a Lipschitz potential `Φ`: a phase of
  `k` repetitions of a gate list `T` that has a crossing whenever the current set is not "trivial" costs
  `min (Φ A) k`), and `cm_chain` (the chain count: every chain whose sites are not all inside or all outside
  `D` forces a crossing among its own gates, and a crossing changes the pattern of at most one chain).
  The busy phases `busy(X')`, `busy(Y')` at the end make a cheap wall end at `X'` or `Y'`, where no chain is constant.
  The phases `busy(X) busy(Y)` are not needed for the lower bound (superadditivity drops them).
* `mstar P_M^rev = M` by `mstarReverse`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

open Classical

/-! ## Generic wall lemmas -/

section Generic

variable {n : ℕ}

private theorem cm_noncross_append {A : Finset (Fin n)} :
    ∀ (W R : List (Gate n)), (∀ g ∈ W, ¬ IsCross A g) → mstarFrom (W ++ R) A = mstarFrom R A
  | [], R, _ => rfl
  | g :: W, R, h => by
    rw [List.cons_append, mstarFrom_cons_of_not_cross (h g (by simp))]
    exact cm_noncross_append W R fun g' hg' => h g' (by simp [hg'])

private theorem cm_cross_adj {A : Finset (Fin n)} {e : Gate n} (h : IsCross A e) :
    (∃ s, (s = e.fst ∨ s = e.snd) ∧ ∀ i, i ≠ s → (i ∈ A ∪ {e.fst, e.snd} ↔ i ∈ A)) ∧
    (∃ s, (s = e.fst ∨ s = e.snd) ∧ ∀ i, i ≠ s → (i ∈ A \ {e.fst, e.snd} ↔ i ∈ A)) := by
  unfold IsCross at h
  by_cases h1 : e.fst ∈ A
  · have h2 : e.snd ∉ A := fun h2 => h ⟨fun _ => h2, fun _ => h1⟩
    refine ⟨⟨e.snd, Or.inr rfl, fun i hi => ?_⟩, ⟨e.fst, Or.inl rfl, fun i hi => ?_⟩⟩
    · simp only [mem_union, mem_insert, mem_singleton]
      constructor
      · rintro (h | h | h)
        · exact h
        · exact h ▸ h1
        · exact absurd h hi
      · exact fun h => Or.inl h
    · simp only [mem_sdiff, mem_insert, mem_singleton]
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, ?_⟩
        rintro (h' | h')
        · exact hi h'
        · exact h2 (h' ▸ h)
  · have h2 : e.snd ∈ A := by
      by_contra h2
      exact h ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    refine ⟨⟨e.fst, Or.inl rfl, fun i hi => ?_⟩, ⟨e.snd, Or.inr rfl, fun i hi => ?_⟩⟩
    · simp only [mem_union, mem_insert, mem_singleton]
      constructor
      · rintro (h | h | h)
        · exact h
        · exact absurd h hi
        · exact h ▸ h2
      · exact fun h => Or.inl h
    · simp only [mem_sdiff, mem_insert, mem_singleton]
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, ?_⟩
        rintro (h' | h')
        · exact h1 (h' ▸ h)
        · exact hi h'

private theorem cm_rep_inner {T S : List (Gate n)} {Φ : Finset (Fin n) → ℕ} {k : ℕ}
    (hlip : ∀ (A A' : Finset (Fin n)) (g : Gate n), g ∈ T → IsCross A g →
      (A' = A ∪ {g.fst, g.snd} ∨ A' = A \ {g.fst, g.snd}) → Φ A ≤ Φ A' + 1)
    (hS : ∀ A, ((min (Φ A) k : ℕ) : ℕ∞) ≤ mstarFrom S A) :
    ∀ (T' : List (Gate n)), (∀ g ∈ T', g ∈ T) → ∀ A,
      ((min (Φ A) k : ℕ) : ℕ∞) ≤ mstarFrom (T' ++ S) A ∧
      ((∃ g ∈ T', IsCross A g) → ((min (Φ A) (k + 1) : ℕ) : ℕ∞) ≤ mstarFrom (T' ++ S) A) := by
  intro T'
  induction T' with
  | nil => intro _ A; exact ⟨by simpa using hS A, by simp⟩
  | cons g T' ih =>
    intro hT A
    have ih' := ih (fun x hx => hT x (List.mem_cons_of_mem _ hx))
    by_cases hA : IsLive A
    · by_cases hc : IsCross A g
      · have hg : g ∈ T := hT g (by simp)
        have key : ((min (Φ A) (k + 1) : ℕ) : ℕ∞) ≤ mstarFrom ((g :: T') ++ S) A := by
          rw [List.cons_append, mstarFrom_cons_cross hA hc, ← min_add_add_left]
          refine le_min ?_ ?_
          · have h1 := (ih' (A ∪ {g.fst, g.snd})).1
            have h2 := hlip A _ g hg hc (Or.inl rfl)
            calc ((min (Φ A) (k + 1) : ℕ) : ℕ∞)
                ≤ ((1 + min (Φ (A ∪ {g.fst, g.snd})) k : ℕ) : ℕ∞) := by
                  exact_mod_cast (by omega)
              _ = 1 + ((min (Φ (A ∪ {g.fst, g.snd})) k : ℕ) : ℕ∞) := by push_cast; rfl
              _ ≤ _ := add_le_add_right h1 _
          · have h1 := (ih' (A \ {g.fst, g.snd})).1
            have h2 := hlip A _ g hg hc (Or.inr rfl)
            calc ((min (Φ A) (k + 1) : ℕ) : ℕ∞)
                ≤ ((1 + min (Φ (A \ {g.fst, g.snd})) k : ℕ) : ℕ∞) := by
                  exact_mod_cast (by omega)
              _ = 1 + ((min (Φ (A \ {g.fst, g.snd})) k : ℕ) : ℕ∞) := by push_cast; rfl
              _ ≤ _ := add_le_add_right h1 _
        exact ⟨le_trans (by exact_mod_cast min_le_min le_rfl (Nat.le_succ k)) key, fun _ => key⟩
      · rw [List.cons_append, mstarFrom_cons_not_cross hA hc]
        refine ⟨(ih' A).1, fun ⟨g', hg', hx⟩ => (ih' A).2 ⟨g', ?_, hx⟩⟩
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hx hc
        · exact h
    · rw [List.cons_append, mstarFrom_of_not_live hA]
      exact ⟨le_top, fun _ => le_top⟩

private theorem cm_flat_mem {T : List (Gate n)} {g : Gate n} :
    ∀ {k : ℕ}, g ∈ (List.replicate k T).flatten → g ∈ T
  | 0, h => by simp at h
  | k + 1, h => by
    rw [List.replicate_succ, List.flatten_cons, List.mem_append] at h
    rcases h with h | h
    · exact h
    · exact cm_flat_mem h

/-- The busy lemma: `k` repetitions of `T`, which has a crossing whenever `A` is not `Tr`, followed by `R`,
cost at least `min (Φ A) k`, where `Φ` is 1-Lipschitz along crossings of `T` and bounded by the cost of `R`
on `Tr` sets. -/
private theorem cm_rep {T R : List (Gate n)} {Tr : Finset (Fin n) → Prop} {Φ : Finset (Fin n) → ℕ}
    (hcross : ∀ A, ¬ Tr A → ∃ g ∈ T, IsCross A g)
    (hstay : ∀ A, Tr A → ∀ g ∈ T, ¬ IsCross A g)
    (hlip : ∀ (A A' : Finset (Fin n)) (g : Gate n), g ∈ T → IsCross A g →
      (A' = A ∪ {g.fst, g.snd} ∨ A' = A \ {g.fst, g.snd}) → Φ A ≤ Φ A' + 1)
    (hR : ∀ A, Tr A → ((Φ A : ℕ) : ℕ∞) ≤ mstarFrom R A) :
    ∀ (k : ℕ) (A : Finset (Fin n)), ((min (Φ A) k : ℕ) : ℕ∞) ≤ mstarFrom ((List.replicate k T).flatten ++ R) A := by
  intro k
  induction k with
  | zero => intro A; simp
  | succ k ih =>
    intro A
    by_cases hTr : Tr A
    · rw [List.replicate_succ, List.flatten_cons, List.append_assoc,
        cm_noncross_append T _ (hstay A hTr),
        cm_noncross_append _ _ (fun g hg => hstay A hTr g (cm_flat_mem hg))]
      exact le_trans (by exact_mod_cast min_le_left _ _) (hR A hTr)
    · rw [List.replicate_succ, List.flatten_cons, List.append_assoc]
      exact (cm_rep_inner hlip ih T (fun g hg => hg) A).2 (hcross A hTr)

/-- The chain count: if every chain `c ∈ cs` that is neither inside nor outside `A` has a crossing gate among
its own gates in `T`, and `R` costs at least the number of constant chains, then `T R` costs at least `|cs|`. -/
private theorem cm_chain {cs : Finset ℕ} {S : ℕ → Finset (Fin n)} {R : List (Gate n)}
    (hdisj : ∀ c ∈ cs, ∀ c' ∈ cs, c ≠ c' → Disjoint (S c) (S c'))
    (T : List (Gate n))
    (hown : ∀ g ∈ T, ∃ c ∈ cs, g.fst ∈ S c ∧ g.snd ∈ S c)
    (hpath : ∀ A, ∀ c ∈ cs, ¬ (S c ⊆ A ∨ Disjoint (S c) A) →
      ∃ g ∈ T, g.fst ∈ S c ∧ g.snd ∈ S c ∧ IsCross A g)
    (hR : ∀ A, (((cs.filter fun c => S c ⊆ A ∨ Disjoint (S c) A).card : ℕ) : ℕ∞) ≤ mstarFrom R A) :
    ∀ A, ((cs.card : ℕ) : ℕ∞) ≤ mstarFrom (T ++ R) A := by
  have key : ∀ T' : List (Gate n), (∀ g ∈ T', g ∈ T) → ∀ A,
      (((cs.filter fun c => (S c ⊆ A ∨ Disjoint (S c) A) ∨
        ∃ g ∈ T', g.fst ∈ S c ∧ g.snd ∈ S c ∧ IsCross A g).card : ℕ) : ℕ∞) ≤ mstarFrom (T' ++ R) A := by
    intro T'
    induction T' with
    | nil =>
      intro _ A
      simpa using hR A
    | cons g T' ih =>
      intro hT A
      have ih' := ih (fun x hx => hT x (List.mem_cons_of_mem _ hx))
      by_cases hA : IsLive A
      · by_cases hc : IsCross A g
        · obtain ⟨c0, hc0, hg1, hg2⟩ := hown g (hT g (by simp))
          have agree : ∀ A' : Finset (Fin n), (∀ i, i ∉ ({g.fst, g.snd} : Finset (Fin n)) → (i ∈ A' ↔ i ∈ A)) →
              ((cs.filter fun c => (S c ⊆ A ∨ Disjoint (S c) A) ∨
                ∃ g' ∈ g :: T', g'.fst ∈ S c ∧ g'.snd ∈ S c ∧ IsCross A g').card : ℕ) ≤
              (cs.filter fun c => (S c ⊆ A' ∨ Disjoint (S c) A') ∨
                ∃ g' ∈ T', g'.fst ∈ S c ∧ g'.snd ∈ S c ∧ IsCross A' g').card + 1 := by
            intro A' hA'
            refine le_trans (card_le_card ?_) (card_insert_le c0 _)
            intro c hcmem
            rw [mem_filter] at hcmem
            obtain ⟨hcs, hG⟩ := hcmem
            by_cases hcc : c = c0
            · exact mem_insert.2 (Or.inl hcc)
            · refine mem_insert_of_mem (mem_filter.2 ⟨hcs, ?_⟩)
              have hnot : ∀ i ∈ S c, i ∉ ({g.fst, g.snd} : Finset (Fin n)) := by
                intro i hi hi'
                have hd := hdisj c hcs c0 hc0 hcc
                rw [mem_insert, mem_singleton] at hi'
                rcases hi' with rfl | rfl
                · exact disjoint_left.1 hd hi hg1
                · exact disjoint_left.1 hd hi hg2
              have hag : ∀ i ∈ S c, (i ∈ A' ↔ i ∈ A) := fun i hi => hA' i (hnot i hi)
              rcases hG with hG | ⟨g', hg', h1, h2, hx⟩
              · left
                rcases hG with hG | hG
                · left; exact fun i hi => (hag i hi).2 (hG hi)
                · right
                  rw [disjoint_left] at hG ⊢
                  exact fun i hi hi' => hG hi ((hag i hi).1 hi')
              · right
                have hg'T : g' ∈ T' := by
                  rcases List.mem_cons.1 hg' with rfl | h
                  · exfalso
                    exact disjoint_left.1 (hdisj c hcs c0 hc0 hcc) h1 hg1
                  · exact h
                refine ⟨g', hg'T, h1, h2, ?_⟩
                unfold IsCross at hx ⊢
                rwa [hag _ h1, hag _ h2]
          have hg : g ∈ T := hT g (by simp)
          rw [List.cons_append, mstarFrom_cons_cross hA hc, ← min_add_add_left]
          refine le_min ?_ ?_
          · have h1 := ih' (A ∪ {g.fst, g.snd})
            refine le_trans ?_ (add_le_add_right h1 _)
            have := agree (A ∪ {g.fst, g.snd}) (by
              intro i hi; simp only [mem_union]; simp only [mem_insert, mem_singleton] at hi
              constructor
              · rintro (h | h)
                · exact h
                · exact absurd h (by simpa using hi)
              · exact fun h => Or.inl h)
            calc (_ : ℕ∞) ≤ ((_ + 1 : ℕ) : ℕ∞) := by exact_mod_cast this
              _ = 1 + _ := by push_cast; rw [add_comm]
          · have h1 := ih' (A \ {g.fst, g.snd})
            refine le_trans ?_ (add_le_add_right h1 _)
            have := agree (A \ {g.fst, g.snd}) (by
              intro i hi; simp only [mem_sdiff]; simp only [mem_insert, mem_singleton] at hi
              constructor
              · exact fun h => h.1
              · exact fun h => ⟨h, by simpa using hi⟩)
            calc (_ : ℕ∞) ≤ ((_ + 1 : ℕ) : ℕ∞) := by exact_mod_cast this
              _ = 1 + _ := by push_cast; rw [add_comm]
        · rw [List.cons_append, mstarFrom_cons_not_cross hA hc]
          refine le_trans ?_ (ih' A)
          refine Nat.cast_le.2 (card_le_card fun c hcm => ?_)
          rw [mem_filter] at hcm ⊢
          refine ⟨hcm.1, ?_⟩
          rcases hcm.2 with h | ⟨g', hg', h1, h2, hx⟩
          · exact Or.inl h
          · right
            refine ⟨g', ?_, h1, h2, hx⟩
            rcases List.mem_cons.1 hg' with rfl | h
            · exact absurd hx hc
            · exact h
      · rw [List.cons_append, mstarFrom_of_not_live hA]
        exact le_top
  intro A
  refine le_trans ?_ (key T (fun g hg => hg) A)
  refine Nat.cast_le.2 (le_of_eq ?_)
  symm
  have : (cs.filter fun c => (S c ⊆ A ∨ Disjoint (S c) A) ∨
        ∃ g ∈ T, g.fst ∈ S c ∧ g.snd ∈ S c ∧ IsCross A g) = cs := by
    refine (filter_eq_self).2 fun c hc => ?_
    by_cases h : S c ⊆ A ∨ Disjoint (S c) A
    · exact Or.inl h
    · exact Or.inr (hpath A c hc h)
  rw [this]

end Generic


/-! ## The family: values -/

section Values

variable {M r : ℕ}

private theorem cm_mul_inj {a a' t t' r : ℕ} (ht : t < r) (ht' : t' < r) (h : a * r + t = a' * r + t') :
    a = a' ∧ t = t' := by
  rcases lt_trichotomy a a' with hlt | heq | hgt
  · have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this; omega
  · subst heq; omega
  · have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_mul] at this; omega

private theorem cm_u_val (a t : ℕ) : cexU M r (a + 1) (t + 1) = 2 * M + 2 + a * r + t := by
  simp [cexU]

private theorem cm_u_last (a : ℕ) : cexU M r (a + 1) r = 2 * M + 2 + a * r + (r - 1) := by
  simp [cexU]

private theorem cm_u_lt {a t : ℕ} (ha : a < M) (ht : t < r) : 2 * M + 2 + a * r + t < cexSites M r := by
  unfold cexSites
  have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt ha)
  rw [Nat.succ_mul] at this
  have h2 : (r + 2) * M = M * r + 2 * M := by ring
  omega

private theorem cm_chainSite_zero (c : ℕ) : chainSite M r c 0 = c := by simp [chainSite]

private theorem cm_chainSite_u {c j : ℕ} (hj : 1 ≤ j) (hjr : j ≤ r) : chainSite M r c j = cexU M r c j := by
  simp [chainSite, show j ≠ 0 by omega, hjr]

private theorem cm_chainSite_y (c : ℕ) : chainSite M r c (r + 1) = cexY M c := by
  simp [chainSite]

private theorem cm_chainSite_inj {c c' j j' : ℕ} (hc : 1 ≤ c) (hcM : c ≤ M) (hc' : 1 ≤ c') (hc'M : c' ≤ M)
    (hj : j ≤ r + 1) (hj' : j' ≤ r + 1) (h : chainSite M r c j = chainSite M r c' j') : c = c' ∧ j = j' := by
  obtain ⟨a, rfl⟩ : ∃ a, c = a + 1 := ⟨c - 1, by omega⟩
  obtain ⟨a', rfl⟩ : ∃ a', c' = a' + 1 := ⟨c' - 1, by omega⟩
  by_cases h0 : j = 0
  · subst h0
    by_cases h0' : j' = 0
    · subst h0'; simp [cm_chainSite_zero] at h; omega
    · by_cases h1 : j' ≤ r
      · rw [cm_chainSite_zero, cm_chainSite_u (by omega) h1] at h
        obtain ⟨t, rfl⟩ : ∃ t, j' = t + 1 := ⟨j' - 1, by omega⟩
        rw [cm_u_val] at h; omega
      · have : j' = r + 1 := by omega
        subst this
        rw [cm_chainSite_zero, cm_chainSite_y] at h; simp [cexY] at h; omega
  · by_cases h1 : j ≤ r
    · rw [cm_chainSite_u (by omega) h1] at h
      obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
      rw [cm_u_val] at h
      by_cases h0' : j' = 0
      · subst h0'; rw [cm_chainSite_zero] at h; omega
      · by_cases h1' : j' ≤ r
        · rw [cm_chainSite_u (by omega) h1'] at h
          obtain ⟨t', rfl⟩ : ∃ t', j' = t' + 1 := ⟨j' - 1, by omega⟩
          rw [cm_u_val] at h
          have := cm_mul_inj (a := a) (a' := a') (t := t) (t' := t') (r := r) (by omega) (by omega) (by omega)
          omega
        · have : j' = r + 1 := by omega
          subst this
          rw [cm_chainSite_y] at h; simp [cexY] at h; omega
    · have : j = r + 1 := by omega
      subst this
      rw [cm_chainSite_y] at h
      by_cases h0' : j' = 0
      · subst h0'; rw [cm_chainSite_zero] at h; simp [cexY] at h; omega
      · by_cases h1' : j' ≤ r
        · rw [cm_chainSite_u (by omega) h1'] at h
          obtain ⟨t', rfl⟩ : ∃ t', j' = t' + 1 := ⟨j' - 1, by omega⟩
          rw [cm_u_val] at h; simp [cexY] at h; omega
        · have : j' = r + 1 := by omega
          subst this
          rw [cm_chainSite_y] at h; simp [cexY] at h; omega

private theorem cm_chainSite_lt {c j : ℕ} (hc : 1 ≤ c) (hcM : c ≤ M) (hj : j ≤ r + 1) :
    chainSite M r c j < cexSites M r := by
  obtain ⟨a, rfl⟩ : ∃ a, c = a + 1 := ⟨c - 1, by omega⟩
  unfold cexSites
  have h2 : (r + 2) * M = M * r + 2 * M := by ring
  by_cases h0 : j = 0
  · subst h0; rw [cm_chainSite_zero]; nlinarith
  · by_cases h1 : j ≤ r
    · rw [cm_chainSite_u (by omega) h1]
      obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
      rw [cm_u_val]; exact cm_u_lt (by omega) (by omega)
    · have : j = r + 1 := by omega
      subst this
      rw [cm_chainSite_y]; simp [cexY]; nlinarith

end Values

/-! ## The family: lists and sets -/

section Lists

variable {M r : ℕ}

private theorem cm_mem_cexCs {c : ℕ} : c ∈ cexCs M ↔ 1 ≤ c ∧ c ≤ M := by
  simp only [cexCs, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro h; exact ⟨c - 1, by omega, by omega⟩

private theorem cm_mem_xp {i : ℕ} :
    i ∈ cexXp M r ↔ i ≤ M ∨ ∃ a t, a < M ∧ t + 1 < r ∧ i = 2 * M + 2 + a * r + t := by
  simp only [cexXp, cexXs, List.mem_append, List.mem_range, List.mem_flatMap, List.mem_map, cm_mem_cexCs]
  constructor
  · rintro (h | ⟨c, hc, s, hs, rfl⟩)
    · left; omega
    · right
      obtain ⟨a, rfl⟩ : ∃ a, c = a + 1 := ⟨c - 1, by omega⟩
      exact ⟨a, s, by omega, by omega, cm_u_val a s⟩
  · rintro (h | ⟨a, t, ha, ht, rfl⟩)
    · left; omega
    · right; exact ⟨a + 1, by omega, t, by omega, cm_u_val a t⟩

private theorem cm_mem_yp {i : ℕ} :
    i ∈ cexYp M r ↔ (M + 1 ≤ i ∧ i ≤ 2 * M + 1) ∨ ∃ a, a < M ∧ i = 2 * M + 2 + a * r + (r - 1) := by
  simp only [cexYp, cexYs, List.mem_append, List.mem_range, List.mem_map, cm_mem_cexCs]
  constructor
  · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
    · left; simp [cexY]; omega
    · right
      obtain ⟨a, rfl⟩ : ∃ a, c = a + 1 := ⟨c - 1, by omega⟩
      exact ⟨a, by omega, by simp [cexU]⟩
  · rintro (h | ⟨a, ha, rfl⟩)
    · left; exact ⟨i - (M + 1), by omega, by simp [cexY]; omega⟩
    · right; exact ⟨a + 1, by omega, by simp [cexU]⟩

private theorem cm_xp_lt {i : ℕ} (h : i ∈ cexXp M r) : i < cexSites M r := by
  rw [cm_mem_xp] at h
  rcases h with h | ⟨a, t, ha, ht, rfl⟩
  · unfold cexSites; nlinarith
  · exact cm_u_lt ha (by omega)

private theorem cm_yp_lt (hr : 1 ≤ r) {i : ℕ} (h : i ∈ cexYp M r) : i < cexSites M r := by
  rw [cm_mem_yp] at h
  rcases h with h | ⟨a, ha, rfl⟩
  · unfold cexSites; nlinarith
  · exact cm_u_lt ha (by omega)

private theorem cm_xp_yp_disj {i : ℕ} (h1 : i ∈ cexXp M r) (h2 : i ∈ cexYp M r) : False := by
  rw [cm_mem_xp] at h1
  rw [cm_mem_yp] at h2
  rcases h1 with h1 | ⟨a, t, ha, ht, rfl⟩
  · rcases h2 with h2 | ⟨a, ha, rfl⟩ <;> omega
  · rcases h2 with h2 | ⟨a', ha', h⟩
    · omega
    · have := cm_mul_inj (a := a) (a' := a') (t := t) (t' := r - 1) (r := r) (by omega) (by omega) (by omega)
      omega

private theorem cm_cover (hr : 1 ≤ r) {i : ℕ} (h : i < cexSites M r) : i ∈ cexXp M r ∨ i ∈ cexYp M r := by
  rw [cm_mem_xp, cm_mem_yp]
  by_cases h1 : i ≤ M
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : i ≤ 2 * M + 1
    · exact Or.inr (Or.inl ⟨by omega, h2⟩)
    · have hq : i - (2 * M + 2) < M * r := by
        unfold cexSites at h
        have : (r + 2) * M = M * r + 2 * M := by ring
        omega
      have hdm := Nat.div_add_mod (i - (2 * M + 2)) r
      have hmod : (i - (2 * M + 2)) % r < r := Nat.mod_lt _ (by omega)
      have hdiv : (i - (2 * M + 2)) / r < M := (Nat.div_lt_iff_lt_mul (by omega)).2 (by linarith)
      by_cases h3 : (i - (2 * M + 2)) % r + 1 < r
      · refine Or.inl (Or.inr ⟨(i - (2 * M + 2)) / r, (i - (2 * M + 2)) % r, hdiv, h3, ?_⟩)
        have : r * ((i - (2 * M + 2)) / r) = (i - (2 * M + 2)) / r * r := by ring
        omega
      · refine Or.inr (Or.inr ⟨(i - (2 * M + 2)) / r, hdiv, ?_⟩)
        have : r * ((i - (2 * M + 2)) / r) = (i - (2 * M + 2)) / r * r := by ring
        omega

end Lists

/-! ## Gates from pairs, stars -/

section Stars

private theorem cm_pairGates_mem {n : ℕ} {L : List (ℕ × ℕ)} {g : Gate n} (h : g ∈ pairGates n L) :
    ∃ p ∈ L, g.fst.val = p.1 ∧ g.snd.val = p.2 := by
  unfold pairGates at h
  rw [List.mem_filterMap] at h
  obtain ⟨p, hp, hpg⟩ := h
  split at hpg
  · cases hpg
    exact ⟨p, hp, rfl, rfl⟩
  · cases hpg

private theorem cm_pairGates_ex {n : ℕ} {L : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ L) (h1 : p.1 < n)
    (h2 : p.2 < n) (h3 : p.1 ≠ p.2) : ∃ g ∈ pairGates n L, g.fst.val = p.1 ∧ g.snd.val = p.2 := by
  refine ⟨⟨⟨p.1, h1⟩, ⟨p.2, h2⟩, fun e => h3 (congrArg Fin.val e)⟩, ?_, rfl, rfl⟩
  unfold pairGates
  rw [List.mem_filterMap]
  exact ⟨p, hp, by simp [h1, h2, h3]⟩

private theorem cm_pairGates_append (n : ℕ) (L₁ L₂ : List (ℕ × ℕ)) :
    pairGates n (L₁ ++ L₂) = pairGates n L₁ ++ pairGates n L₂ := List.filterMap_append

private theorem cm_pairGates_flatten (n : ℕ) (L : List (ℕ × ℕ)) :
    ∀ k : ℕ, pairGates n (List.replicate k L).flatten = (List.replicate k (pairGates n L)).flatten
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, List.flatten_cons, cm_pairGates_append, cm_pairGates_flatten n L k,
      List.replicate_succ, List.flatten_cons]

/-- The gates of one repetition of the star `(z, hub)`, `z ∈ Zs \ {hub}`. -/
private def cm_starG (n : ℕ) (Zs : List ℕ) (hub : ℕ) : List (Gate n) :=
  pairGates n ((Zs.filter (· ≠ hub)).map fun z => (z, hub))

private theorem cm_busy_gates (n Q : ℕ) (Zs : List ℕ) (hub : ℕ) :
    pairGates n (busyPairs Q Zs hub) = (List.replicate Q (cm_starG n Zs hub)).flatten :=
  cm_pairGates_flatten n _ Q

/-- The set of sites whose value lies in `P`. -/
private def cm_ps (n : ℕ) (P : ℕ → Prop) : Finset (Fin n) := univ.filter fun i => P i.val

private theorem cm_mem_ps {n : ℕ} {P : ℕ → Prop} {i : Fin n} : i ∈ cm_ps n P ↔ P i.val := by
  simp [cm_ps]

private theorem cm_star_mem {n : ℕ} {Zs : List ℕ} {hub : ℕ} (hhub : hub ∈ Zs) {g : Gate n}
    (hg : g ∈ cm_starG n Zs hub) :
    g.fst ∈ cm_ps n (· ∈ Zs) ∧ g.snd ∈ cm_ps n (· ∈ Zs) := by
  obtain ⟨p, hp, h1, h2⟩ := cm_pairGates_mem hg
  simp only [List.mem_map, List.mem_filter] at hp
  obtain ⟨z, ⟨hz, _⟩, rfl⟩ := hp
  rw [cm_mem_ps, cm_mem_ps, h1, h2]
  exact ⟨hz, hhub⟩

private theorem cm_star_stay {n : ℕ} {Zs : List ℕ} {hub : ℕ} (hhub : hub ∈ Zs) {A : Finset (Fin n)}
    (hA : cm_ps n (· ∈ Zs) ⊆ A ∨ Disjoint (cm_ps n (· ∈ Zs)) A) :
    ∀ g ∈ cm_starG n Zs hub, ¬ IsCross A g := by
  intro g hg
  obtain ⟨h1, h2⟩ := cm_star_mem hhub hg
  unfold IsCross
  rw [not_not]
  rcases hA with hA | hA
  · exact ⟨fun _ => hA h2, fun _ => hA h1⟩
  · exact ⟨fun h => absurd h (disjoint_left.1 hA h1), fun h => absurd h (disjoint_left.1 hA h2)⟩

private theorem cm_star_cross {n : ℕ} {Zs : List ℕ} {hub : ℕ} (hhub : hub ∈ Zs) (hlt : ∀ z ∈ Zs, z < n)
    {A : Finset (Fin n)} (hA : ¬ (cm_ps n (· ∈ Zs) ⊆ A ∨ Disjoint (cm_ps n (· ∈ Zs)) A)) :
    ∃ g ∈ cm_starG n Zs hub, IsCross A g := by
  rw [not_or, Finset.not_subset, Finset.not_disjoint_iff] at hA
  obtain ⟨⟨b, hb, hbA⟩, ⟨a, ha, haA⟩⟩ := hA
  rw [cm_mem_ps] at hb ha
  have hub' : hub < n := hlt hub hhub
  by_cases hH : (⟨hub, hub'⟩ : Fin n) ∈ A
  · have hne : b.val ≠ hub := fun h => hbA (by convert hH using 1; exact Fin.ext h)
    obtain ⟨g, hg, hg1, hg2⟩ := cm_pairGates_ex (n := n)
      (L := (Zs.filter (· ≠ hub)).map fun z => (z, hub)) (p := (b.val, hub))
      (List.mem_map.2 ⟨b.val, List.mem_filter.2 ⟨hb, by simpa using hne⟩, rfl⟩) b.isLt hub' hne
    refine ⟨g, hg, ?_⟩
    have e1 : g.fst = b := Fin.ext hg1
    have e2 : g.snd = ⟨hub, hub'⟩ := Fin.ext hg2
    unfold IsCross
    rw [e1, e2]
    exact fun h => hbA (h.2 hH)
  · have hne : a.val ≠ hub := fun h => hH (by convert haA using 1; exact (Fin.ext h).symm)
    obtain ⟨g, hg, hg1, hg2⟩ := cm_pairGates_ex (n := n)
      (L := (Zs.filter (· ≠ hub)).map fun z => (z, hub)) (p := (a.val, hub))
      (List.mem_map.2 ⟨a.val, List.mem_filter.2 ⟨ha, by simpa using hne⟩, rfl⟩) a.isLt hub' hne
    refine ⟨g, hg, ?_⟩
    have e1 : g.fst = a := Fin.ext hg1
    have e2 : g.snd = ⟨hub, hub'⟩ := Fin.ext hg2
    unfold IsCross
    rw [e1, e2]
    exact fun h => hH (h.1 haA)

end Stars

/-! ## The end phases: a potential for `busy(X') busy(Y')` -/

section Potential

variable {n : ℕ}

/-- Lower bound for the cost of `busy(Y')` from `A`: the number of sites of `Y` that must still change. -/
private def cm_Phi (X Y A : Finset (Fin n)) : ℕ :=
  if X ⊆ A then (A ∩ Y).card else if Disjoint X A then (Y \ A).card else 0

private theorem cm_Phi_lip {X Y A A' : Finset (Fin n)} {s : Fin n} (hXY : Disjoint X Y) (hs : s ∈ Y)
    (h : ∀ i, i ≠ s → (i ∈ A' ↔ i ∈ A)) : cm_Phi X Y A ≤ cm_Phi X Y A' + 1 := by
  have hsX : s ∉ X := fun hx => disjoint_left.1 hXY hx hs
  have hsub : X ⊆ A ↔ X ⊆ A' := by
    constructor
    · intro hX i hi; exact (h i (fun e => hsX (e ▸ hi))).2 (hX hi)
    · intro hX i hi; exact (h i (fun e => hsX (e ▸ hi))).1 (hX hi)
  have hdis : Disjoint X A ↔ Disjoint X A' := by
    constructor
    · intro hX; rw [disjoint_left] at hX ⊢
      intro i hi hi'; exact hX hi ((h i (fun e => hsX (e ▸ hi))).1 hi')
    · intro hX; rw [disjoint_left] at hX ⊢
      intro i hi hi'; exact hX hi ((h i (fun e => hsX (e ▸ hi))).2 hi')
  unfold cm_Phi
  by_cases h1 : X ⊆ A
  · have h1' := hsub.1 h1
    simp only [h1, h1', ↓reduceIte]
    refine le_trans (card_le_card (t := insert s (A' ∩ Y)) ?_) (card_insert_le _ _)
    intro i hi
    rw [mem_inter] at hi
    by_cases e : i = s
    · exact mem_insert.2 (Or.inl e)
    · exact mem_insert_of_mem (mem_inter.2 ⟨(h i e).2 hi.1, hi.2⟩)
  · have h1' : ¬ X ⊆ A' := fun h' => h1 (hsub.2 h')
    simp only [h1, h1', ↓reduceIte]
    by_cases h2 : Disjoint X A
    · have h2' := hdis.1 h2
      simp only [h2, h2', ↓reduceIte]
      refine le_trans (card_le_card (t := insert s (Y \ A')) ?_) (card_insert_le _ _)
      intro i hi
      rw [mem_sdiff] at hi
      by_cases e : i = s
      · exact mem_insert.2 (Or.inl e)
      · exact mem_insert_of_mem (mem_sdiff.2 ⟨hi.1, fun h' => hi.2 ((h i e).1 h')⟩)
    · have h2' : ¬ Disjoint X A' := fun h' => h2 (hdis.2 h')
      simp only [h2, h2', ↓reduceIte]
      exact Nat.zero_le _

private theorem cm_Phi_zero {X Y A : Finset (Fin n)} (hcov : ∀ i, i ∈ X ∨ i ∈ Y) (hne : A.Nonempty)
    (hA : A ≠ univ) (hTr : Y ⊆ A ∨ Disjoint Y A) : cm_Phi X Y A = 0 := by
  unfold cm_Phi
  by_cases h1 : X ⊆ A
  · simp only [h1, ↓reduceIte]
    rcases hTr with h | h
    · exfalso; apply hA; refine eq_univ_of_forall fun i => ?_
      rcases hcov i with hi | hi
      · exact h1 hi
      · exact h hi
    · rw [Finset.card_eq_zero, eq_empty_iff_forall_notMem]
      intro i hi; exact disjoint_left.1 h (mem_inter.1 hi).2 (mem_inter.1 hi).1
  · simp only [h1, ↓reduceIte]
    by_cases h2 : Disjoint X A
    · simp only [h2, ↓reduceIte]
      rcases hTr with h | h
      · rw [Finset.card_eq_zero, eq_empty_iff_forall_notMem]
        intro i hi; exact (mem_sdiff.1 hi).2 (h (mem_sdiff.1 hi).1)
      · exfalso
        obtain ⟨a, ha⟩ := hne
        rcases hcov a with hi | hi
        · exact disjoint_left.1 h2 hi ha
        · exact disjoint_left.1 h hi ha
    · simp only [h2, ↓reduceIte]

end Potential

/-! ## The lower bound -/

section Lower

variable {M r Q : ℕ}

/-- The sites of chain `c`: `w_0 = x_c, w_1 = u_{c,1}, …, w_r = u_{c,r}, w_{r+1} = y_c`. -/
private def cm_S (M r c : ℕ) : Finset (Fin (cexSites M r)) :=
  cm_ps _ fun i => ∃ j, j ≤ r + 1 ∧ chainSite M r c j = i

private theorem cm_mem_S {c : ℕ} {i : Fin (cexSites M r)} :
    i ∈ cm_S M r c ↔ ∃ j, j ≤ r + 1 ∧ chainSite M r c j = i.val := cm_mem_ps

/-- The number of chains that lie entirely inside or entirely outside `A`. -/
private def cm_N (M r : ℕ) (A : Finset (Fin (cexSites M r))) : ℕ :=
  ((Icc 1 M).filter fun c => cm_S M r c ⊆ A ∨ Disjoint (cm_S M r c) A).card

private theorem cm_N_le (A : Finset (Fin (cexSites M r))) : cm_N M r A ≤ M := by
  unfold cm_N
  refine le_trans (card_filter_le _ _) ?_
  simp

private theorem cm_S_disj (hc : 1 ≤ c ∧ c ≤ M) (hc' : 1 ≤ c' ∧ c' ≤ M) (h : c ≠ c') :
    Disjoint (cm_S M r c) (cm_S M r c') := by
  rw [disjoint_left]
  intro i hi hi'
  rw [cm_mem_S] at hi hi'
  obtain ⟨j, hj, e⟩ := hi
  obtain ⟨j', hj', e'⟩ := hi'
  exact h (cm_chainSite_inj hc.1 hc.2 hc'.1 hc'.2 hj hj' (e.trans e'.symm)).1

private theorem cm_N_lip {A A' : Finset (Fin (cexSites M r))} {s : Fin (cexSites M r)}
    (h : ∀ i, i ≠ s → (i ∈ A' ↔ i ∈ A)) : cm_N M r A ≤ cm_N M r A' + 1 := by
  have key : ∀ c, s ∉ cm_S M r c → (cm_S M r c ⊆ A ∨ Disjoint (cm_S M r c) A) →
      (cm_S M r c ⊆ A' ∨ Disjoint (cm_S M r c) A') := by
    intro c hs hc
    have hag : ∀ i ∈ cm_S M r c, (i ∈ A' ↔ i ∈ A) := fun i hi => h i (fun e => hs (e ▸ hi))
    rcases hc with hc | hc
    · exact Or.inl fun i hi => (hag i hi).2 (hc hi)
    · right; rw [disjoint_left] at hc ⊢
      exact fun i hi hi' => hc hi ((hag i hi).1 hi')
  unfold cm_N
  by_cases hex : ∃ c0 ∈ Icc 1 M, s ∈ cm_S M r c0
  · obtain ⟨c0, hc0, hs0⟩ := hex
    refine le_trans (card_le_card (t := insert c0 ((Icc 1 M).filter fun c =>
      cm_S M r c ⊆ A' ∨ Disjoint (cm_S M r c) A')) ?_) (card_insert_le _ _)
    intro c hc
    rw [mem_filter] at hc
    by_cases e : c = c0
    · exact mem_insert.2 (Or.inl e)
    · refine mem_insert_of_mem (mem_filter.2 ⟨hc.1, key c ?_ hc.2⟩)
      intro hs
      have hc1 := mem_Icc.1 hc.1
      have hc01 := mem_Icc.1 hc0
      exact disjoint_left.1 (cm_S_disj hc1 hc01 e) hs hs0
  · push Not at hex
    refine le_trans (card_le_card ?_) (Nat.le_succ _)
    intro c hc
    rw [mem_filter] at hc ⊢
    exact ⟨hc.1, key c (hex c hc.1) hc.2⟩

private def cm_fy (M r c : ℕ) : Fin (cexSites M r) :=
  if h : cexY M c < cexSites M r then ⟨cexY M c, h⟩ else ⟨0, by unfold cexSites; omega⟩

private theorem cm_fy_val {c : ℕ} (hc : c ≤ M) : (cm_fy M r c).val = cexY M c := by
  have : cexY M c < cexSites M r := by unfold cexSites cexY; nlinarith
  simp [cm_fy, this]

private theorem cm_N_le_Phi (hr : 1 ≤ r) {A : Finset (Fin (cexSites M r))}
    (hTr : cm_ps _ (· ∈ cexXp M r) ⊆ A ∨ Disjoint (cm_ps _ (· ∈ cexXp M r)) A) :
    cm_N M r A ≤ cm_Phi (cm_ps _ (· ∈ cexXp M r)) (cm_ps _ (· ∈ cexYp M r)) A := by
  have hfS : ∀ c ∈ Icc 1 M, cm_fy M r c ∈ cm_S M r c := by
    intro c hc
    rw [mem_Icc] at hc
    exact cm_mem_S.2 ⟨r + 1, le_rfl, by rw [cm_chainSite_y, cm_fy_val hc.2]⟩
  have hfY : ∀ c ∈ Icc 1 M, cm_fy M r c ∈ cm_ps _ (· ∈ cexYp M r) := by
    intro c hc
    rw [mem_Icc] at hc
    rw [cm_mem_ps, cm_fy_val hc.2, cm_mem_yp]
    left; simp [cexY]; omega
  have hinj : Set.InjOn (cm_fy M r) (Icc 1 M : Finset ℕ) := by
    intro c hc c' hc' e
    have := congrArg Fin.val e
    rw [cm_fy_val (mem_Icc.1 hc).2, cm_fy_val (mem_Icc.1 hc').2] at this
    simpa [cexY] using this
  have hxS : ∀ c ∈ Icc 1 M, ∃ x ∈ cm_S M r c, x ∈ cm_ps _ (· ∈ cexXp M r) := by
    intro c hc
    rw [mem_Icc] at hc
    have hlt : c < cexSites M r := by unfold cexSites; nlinarith
    refine ⟨⟨c, hlt⟩, cm_mem_S.2 ⟨0, by omega, cm_chainSite_zero c⟩, ?_⟩
    rw [cm_mem_ps, cm_mem_xp]; left; exact hc.2
  unfold cm_Phi
  by_cases h1 : cm_ps _ (· ∈ cexXp M r) ⊆ A
  · simp only [h1, ↓reduceIte]
    unfold cm_N
    refine card_le_card_of_injOn (cm_fy M r) ?_ (hinj.mono fun c hc => mem_coe.2 (mem_filter.1 (mem_coe.1 hc)).1)
    intro c hc
    have hc := mem_filter.1 (mem_coe.1 hc)
    rw [mem_coe]
    obtain ⟨x, hxc, hxX⟩ := hxS c hc.1
    have hSA : cm_S M r c ⊆ A := by
      rcases hc.2 with h | h
      · exact h
      · exact absurd (h1 hxX) (disjoint_left.1 h hxc)
    exact mem_inter.2 ⟨hSA (hfS c hc.1), hfY c hc.1⟩
  · have h2 : Disjoint (cm_ps _ (· ∈ cexXp M r)) A := hTr.resolve_left h1
    simp only [h1, h2, ↓reduceIte]
    unfold cm_N
    refine card_le_card_of_injOn (cm_fy M r) ?_ (hinj.mono fun c hc => mem_coe.2 (mem_filter.1 (mem_coe.1 hc)).1)
    intro c hc
    have hc := mem_filter.1 (mem_coe.1 hc)
    rw [mem_coe]
    obtain ⟨x, hxc, hxX⟩ := hxS c hc.1
    have hSA : Disjoint (cm_S M r c) A := by
      rcases hc.2 with h | h
      · exact absurd (h hxc) (disjoint_left.1 h2 hxX)
      · exact h
    exact mem_sdiff.2 ⟨hfY c hc.1, fun h => disjoint_left.1 hSA (hfS c hc.1) h⟩

/-- The gates of the end phases. -/
private def cm_G3 (M r Q : ℕ) : List (Gate (cexSites M r)) :=
  (List.replicate Q (cm_starG (cexSites M r) (cexXp M r) 0)).flatten

private def cm_G4 (M r Q : ℕ) : List (Gate (cexSites M r)) :=
  (List.replicate Q (cm_starG (cexSites M r) (cexYp M r) (cexY M 0))).flatten

private theorem cm_R (hr : 1 ≤ r) (hMQ : M ≤ Q) (A : Finset (Fin (cexSites M r))) :
    ((cm_N M r A : ℕ) : ℕ∞) ≤ mstarFrom (cm_G3 M r Q ++ cm_G4 M r Q) A := by
  set X : Finset (Fin (cexSites M r)) := cm_ps (cexSites M r) (· ∈ cexXp M r) with hX
  set Y : Finset (Fin (cexSites M r)) := cm_ps (cexSites M r) (· ∈ cexYp M r) with hY
  have hX0 : 0 ∈ cexXp M r := cm_mem_xp.2 (Or.inl (Nat.zero_le _))
  have hY0 : cexY M 0 ∈ cexYp M r := cm_mem_yp.2 (Or.inl (by simp [cexY]; omega))
  have hltX : ∀ z ∈ cexXp M r, z < cexSites M r := fun z hz => cm_xp_lt hz
  have hltY : ∀ z ∈ cexYp M r, z < cexSites M r := fun z hz => cm_yp_lt hr hz
  have hcov : ∀ i : Fin (cexSites M r), i ∈ X ∨ i ∈ Y := by
    intro i
    rcases cm_cover hr i.isLt with h | h
    · exact Or.inl (cm_mem_ps.2 h)
    · exact Or.inr (cm_mem_ps.2 h)
  have hXY : Disjoint X Y := by
    rw [disjoint_left]
    intro i h1 h2
    exact cm_xp_yp_disj (cm_mem_ps.1 h1) (cm_mem_ps.1 h2)
  -- the last phase
  have rep4 := cm_rep (T := cm_starG (cexSites M r) (cexYp M r) (cexY M 0)) (R := [])
    (Tr := fun A => Y ⊆ A ∨ Disjoint Y A) (Φ := cm_Phi X Y)
    (fun A hA => cm_star_cross hY0 hltY hA)
    (fun A hA => cm_star_stay hY0 hA)
    (by
      intro A A' g hg hc hA'
      obtain ⟨⟨s1, hs1, h1⟩, ⟨s2, hs2, h2⟩⟩ := cm_cross_adj hc
      obtain ⟨hg1, hg2⟩ := cm_star_mem hY0 hg
      rcases hA' with rfl | rfl
      · refine cm_Phi_lip hXY ?_ h1
        rcases hs1 with rfl | rfl
        · exact hg1
        · exact hg2
      · refine cm_Phi_lip hXY ?_ h2
        rcases hs2 with rfl | rfl
        · exact hg1
        · exact hg2)
    (by
      intro A hTr
      by_cases hlive : IsLive A
      · rw [cm_Phi_zero hcov hlive.1 hlive.2 hTr]; simp
      · simp only [mstarFrom_nil, hlive, ↓reduceIte, le_top])
  have hR3 : ∀ A : Finset (Fin (cexSites M r)), (X ⊆ A ∨ Disjoint X A) →
      ((cm_N M r A : ℕ) : ℕ∞) ≤ mstarFrom (cm_G4 M r Q) A := by
    intro A hTr
    have := rep4 Q A
    rw [List.append_nil] at this
    refine le_trans ?_ this
    exact_mod_cast le_min (cm_N_le_Phi hr hTr) (le_trans (cm_N_le A) hMQ)
  have rep3 := cm_rep (T := cm_starG (cexSites M r) (cexXp M r) 0) (R := cm_G4 M r Q)
    (Tr := fun A => X ⊆ A ∨ Disjoint X A) (Φ := cm_N M r)
    (fun A hA => cm_star_cross hX0 hltX hA)
    (fun A hA => cm_star_stay hX0 hA)
    (by
      intro A A' g hg hc hA'
      obtain ⟨⟨s1, hs1, h1⟩, ⟨s2, hs2, h2⟩⟩ := cm_cross_adj hc
      rcases hA' with rfl | rfl
      · exact cm_N_lip h1
      · exact cm_N_lip h2)
    hR3 Q A
  have : min (cm_N M r A) Q = cm_N M r A := min_eq_left (le_trans (cm_N_le A) hMQ)
  rw [this] at rep3
  exact rep3

/-- The gates of the chains and of the zippers. -/
private def cm_GC (M r : ℕ) : List (Gate (cexSites M r)) :=
  pairGates (cexSites M r) ((cexCs M).flatMap (chainPairs M r))

private def cm_GZ (M r : ℕ) : List (Gate (cexSites M r)) :=
  pairGates (cexSites M r) ((cexCs M).flatMap (zipperPairs M r))

private theorem cm_hown {g : Gate (cexSites M r)} (hg : g ∈ cm_GC M r ++ cm_GZ M r) :
    ∃ c ∈ Icc 1 M, g.fst ∈ cm_S M r c ∧ g.snd ∈ cm_S M r c := by
  rw [List.mem_append] at hg
  rcases hg with hg | hg
  · obtain ⟨p, hp, h1, h2⟩ := cm_pairGates_mem hg
    simp only [List.mem_flatMap, cm_mem_cexCs, chainPairs, List.mem_map, List.mem_range] at hp
    obtain ⟨c, hc, i, hi, rfl⟩ := hp
    exact ⟨c, mem_Icc.2 hc, cm_mem_S.2 ⟨i, by omega, h1.symm⟩, cm_mem_S.2 ⟨i + 1, by omega, h2.symm⟩⟩
  · obtain ⟨p, hp, h1, h2⟩ := cm_pairGates_mem hg
    simp only [List.mem_flatMap, cm_mem_cexCs, zipperPairs, List.mem_map, List.mem_reverse,
      List.mem_range] at hp
    obtain ⟨c, hc, s, ⟨s0, hs0, rfl⟩, i, hi, rfl⟩ := hp
    exact ⟨c, mem_Icc.2 hc, cm_mem_S.2 ⟨s0 + 1 + i, by omega, h1.symm⟩, cm_mem_S.2 ⟨s0 + 1 - 1, by omega, h2.symm⟩⟩

private theorem cm_hpath (hr : 1 ≤ r) {c : ℕ} (hc : c ∈ Icc 1 M) (A : Finset (Fin (cexSites M r)))
    (h : ¬ (cm_S M r c ⊆ A ∨ Disjoint (cm_S M r c) A)) :
    ∃ g ∈ cm_GC M r ++ cm_GZ M r, g.fst ∈ cm_S M r c ∧ g.snd ∈ cm_S M r c ∧ IsCross A g := by
  rw [mem_Icc] at hc
  by_contra hno
  push Not at hno
  apply h
  have hlt : ∀ j, j ≤ r + 1 → chainSite M r c j < cexSites M r := fun j hj =>
    cm_chainSite_lt hc.1 hc.2 hj
  have step : ∀ j, j ≤ r → ∀ a b : Fin (cexSites M r), a.val = chainSite M r c j →
      b.val = chainSite M r c (j + 1) → (a ∈ A ↔ b ∈ A) := by
    intro j hj a b ha hb
    have hne : chainSite M r c j ≠ chainSite M r c (j + 1) := fun e =>
      absurd (cm_chainSite_inj hc.1 hc.2 hc.1 hc.2 (by omega) (by omega) e).2 (by omega)
    obtain ⟨g, hg, hg1, hg2⟩ := cm_pairGates_ex (n := cexSites M r)
      (L := (cexCs M).flatMap (chainPairs M r)) (p := (chainSite M r c j, chainSite M r c (j + 1)))
      (List.mem_flatMap.2 ⟨c, cm_mem_cexCs.2 hc, by
        simp only [chainPairs, List.mem_map, List.mem_range]; exact ⟨j, by omega, rfl⟩⟩)
      (hlt j (by omega)) (hlt (j + 1) (by omega)) hne
    have e1 : g.fst = a := Fin.ext (by simpa using hg1.trans ha.symm)
    have e2 : g.snd = b := Fin.ext (by simpa using hg2.trans hb.symm)
    have := hno g (List.mem_append_left _ hg) (cm_mem_S.2 ⟨j, by omega, hg1.symm⟩)
      (cm_mem_S.2 ⟨j + 1, by omega, hg2.symm⟩)
    unfold IsCross at this
    rw [not_not, e1, e2] at this
    exact this
  have x0lt : c < cexSites M r := by simpa [cm_chainSite_zero] using hlt 0 (by omega)
  have all : ∀ j, j ≤ r + 1 → ∀ a : Fin (cexSites M r), a.val = chainSite M r c j →
      (a ∈ A ↔ (⟨c, x0lt⟩ : Fin (cexSites M r)) ∈ A) := by
    intro j
    induction j with
    | zero =>
      intro _ a ha
      have : a = ⟨c, x0lt⟩ := Fin.ext (by simpa [cm_chainSite_zero] using ha)
      rw [this]
    | succ j ih =>
      intro hj a ha
      have hb := hlt j (by omega)
      rw [← step j (by omega) ⟨_, hb⟩ a rfl ha]
      exact ih (by omega) ⟨_, hb⟩ rfl
  by_cases hx : (⟨c, x0lt⟩ : Fin (cexSites M r)) ∈ A
  · left
    intro i hi
    obtain ⟨j, hj, e⟩ := cm_mem_S.1 hi
    exact (all j hj i e.symm).2 hx
  · right
    rw [disjoint_left]
    intro i hi hiA
    obtain ⟨j, hj, e⟩ := cm_mem_S.1 hi
    exact hx ((all j hj i e.symm).1 hiA)

private theorem cm_lower (hr : 1 ≤ r) (hMQ : M ≤ Q) (A : Finset (Fin (cexSites M r))) :
    ((M : ℕ) : ℕ∞) ≤ mstarFrom ((cm_GC M r ++ cm_GZ M r) ++ (cm_G3 M r Q ++ cm_G4 M r Q)) A := by
  have := cm_chain (cs := Icc 1 M) (S := cm_S M r) (R := cm_G3 M r Q ++ cm_G4 M r Q)
    (fun c hc c' hc' h => cm_S_disj (mem_Icc.1 hc) (mem_Icc.1 hc') h) (cm_GC M r ++ cm_GZ M r)
    (fun g hg => cm_hown hg) (fun A c hc h => cm_hpath hr hc A h) (fun A => cm_R hr hMQ A) A
  simpa using this

end Lower

/-! ## Decomposition of the list, and the lower bound -/

section Decomp

variable {M r Q : ℕ}

private theorem cm_list_eq :
    cexList M r Q =
      (((List.replicate Q (cm_starG (cexSites M r) (cexXs M) 0)).flatten ++
        (List.replicate Q (cm_starG (cexSites M r) (cexYs M) (cexY M 0))).flatten) ++
      ((cm_GC M r ++ cm_GZ M r) ++ (cm_G3 M r Q ++ cm_G4 M r Q))) := by
  unfold cexList cexPairs
  simp only [cm_pairGates_append, cm_busy_gates, cm_GC, cm_GZ, cm_G3, cm_G4, List.append_assoc]

private theorem cm_mstar_ge (hr : 1 ≤ r) (hMQ : M ≤ Q) : ((M : ℕ) : ℕ∞) ≤ mstar (cexList M r Q) := by
  refine le_mstar fun A => ?_
  rw [cm_list_eq]
  refine le_trans ?_ (mstarFrom_append_ge _ _ A)
  refine le_trans ?_ le_add_self
  exact le_mstar fun B => cm_lower hr hMQ B

end Decomp

/-! ## The upper bound -/

section Upper

variable {M r Q : ℕ}

private theorem cm_pairGates_flatMap (n : ℕ) (f : ℕ → List (ℕ × ℕ)) :
    ∀ L : List ℕ, pairGates n (L.flatMap f) = L.flatMap fun c => pairGates n (f c)
  | [] => rfl
  | c :: L => by
    rw [List.flatMap_cons, List.flatMap_cons, cm_pairGates_append, cm_pairGates_flatMap n f L]

private theorem cm_pairGates_single (n : ℕ) {p : ℕ × ℕ} (h : p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) :
    ∃ g : Gate n, pairGates n [p] = [g] ∧ g.fst.val = p.1 ∧ g.snd.val = p.2 := by
  refine ⟨⟨⟨p.1, h.1⟩, ⟨p.2, h.2.1⟩, fun e => h.2.2 (congrArg Fin.val e)⟩, ?_, rfl, rfl⟩
  simp [pairGates, h.1, h.2.1, h.2.2]

private theorem cm_noncross_pairs {n : ℕ} {P : ℕ → Prop} {L : List (ℕ × ℕ)}
    (hP : ∀ p ∈ L, (P p.1 ↔ P p.2)) : ∀ g ∈ pairGates n L, ¬ IsCross (cm_ps n P) g := by
  intro g hg
  obtain ⟨p, hp, h1, h2⟩ := cm_pairGates_mem hg
  unfold IsCross
  rw [not_not, cm_mem_ps, cm_mem_ps, h1, h2]
  exact hP p hp

private theorem cm_starG_noncross {n : ℕ} {P : ℕ → Prop} {Zs : List ℕ} {hub : ℕ}
    (hP : ∀ z ∈ Zs, (P z ↔ P hub)) : ∀ g ∈ cm_starG n Zs hub, ¬ IsCross (cm_ps n P) g := by
  refine cm_noncross_pairs ?_
  intro p hp
  simp only [List.mem_map, List.mem_filter] at hp
  obtain ⟨z, ⟨hz, _⟩, rfl⟩ := hp
  exact hP z hz

private theorem cm_replicate_noncross {n : ℕ} {P : ℕ → Prop} {Zs : List ℕ} {hub : ℕ} (k : ℕ)
    (hP : ∀ z ∈ Zs, (P z ↔ P hub)) : ∀ g ∈ (List.replicate k (cm_starG n Zs hub)).flatten,
      ¬ IsCross (cm_ps n P) g :=
  fun g hg => cm_starG_noncross hP g (cm_flat_mem hg)

/-- The wall after `k` chains: `X ∪ {chain sites}` minus `u_{1,r}, …, u_{k,r}`. -/
private def cm_pr (M r k v : ℕ) : Prop :=
  v ≤ M ∨ (2 * M + 2 ≤ v ∧ ∀ a, a < k → v ≠ 2 * M + 2 + a * r + (r - 1))

private def cm_Ast (M r k : ℕ) : Finset (Fin (cexSites M r)) := cm_ps _ (cm_pr M r k)

private theorem cm_pr_succ {k v : ℕ} :
    (cm_pr M r k v ∧ v ≠ 2 * M + 2 + k * r + (r - 1)) ↔ cm_pr M r (k + 1) v := by
  unfold cm_pr
  constructor
  · rintro ⟨h | ⟨h1, h2⟩, h3⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, fun a ha => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | rfl
      · exact h2 a h
      · exact h3
  · rintro (h | ⟨h1, h2⟩)
    · exact ⟨Or.inl h, by omega⟩
    · exact ⟨Or.inr ⟨h1, fun a ha => h2 a (by omega)⟩, h2 k (by omega)⟩

private theorem cm_Ast_live (k : ℕ) : IsLive (cm_Ast M r k) := by
  constructor
  · refine ⟨⟨0, by unfold cexSites; omega⟩, cm_mem_ps.2 (Or.inl (Nat.zero_le _))⟩
  · intro h
    have hlt : M + 1 < cexSites M r := by unfold cexSites; nlinarith
    have : (⟨M + 1, hlt⟩ : Fin (cexSites M r)) ∈ cm_Ast M r k := by rw [h]; exact mem_univ _
    rcases cm_mem_ps.1 this with h1 | ⟨h1, _⟩
    · simp at h1
    · simp at h1; omega

private theorem cm_pr_chain_u {k i : ℕ} (hk : k < M) (hi : i ≤ r) :
    cm_pr M r k (chainSite M r (k + 1) i) := by
  by_cases h0 : i = 0
  · subst h0; rw [cm_chainSite_zero]; exact Or.inl (by omega)
  · obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
    rw [cm_chainSite_u (by omega) hi, cm_u_val]
    refine Or.inr ⟨by omega, fun a ha h => ?_⟩
    have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt ha)
    rw [Nat.succ_mul] at this
    omega

private theorem cm_pr_y {k c : ℕ} (hc : c ≤ M) : ¬ cm_pr M r k (cexY M c) := by
  unfold cm_pr cexY; omega

private theorem cm_pr_M_chain {c j : ℕ} (hc : 1 ≤ c ∧ c ≤ M) (hj : j < r) : cm_pr M r M (chainSite M r c j) := by
  by_cases h0 : j = 0
  · subst h0; rw [cm_chainSite_zero]; exact Or.inl hc.2
  · obtain ⟨a, rfl⟩ : ∃ a, c = a + 1 := ⟨c - 1, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
    rw [cm_chainSite_u (by omega) (by omega), cm_u_val]
    refine Or.inr ⟨by omega, fun a' ha' h => ?_⟩
    have := cm_mul_inj (a := a) (a' := a') (t := t) (t' := r - 1) (r := r) (by omega) (by omega) (by omega)
    omega

private theorem cm_pr_M_xp {v : ℕ} (h : v ∈ cexXp M r) : cm_pr M r M v := by
  rw [cm_mem_xp] at h
  rcases h with h | ⟨a, t, ha, ht, rfl⟩
  · exact Or.inl h
  · refine Or.inr ⟨by omega, fun a' ha' e => ?_⟩
    have := cm_mul_inj (a := a) (a' := a') (t := t) (t' := r - 1) (r := r) (by omega) (by omega) (by omega)
    omega

private theorem cm_pr_M_yp {v : ℕ} (h : v ∈ cexYp M r) : ¬ cm_pr M r M v := by
  rw [cm_mem_yp] at h
  unfold cm_pr
  rcases h with h | ⟨a, ha, rfl⟩
  · omega
  · rintro (h | ⟨_, h⟩)
    · omega
    · exact h a ha rfl

private theorem cm_GZ_noncross : ∀ g ∈ cm_GZ M r, ¬ IsCross (cm_Ast M r M) g := by
  refine cm_noncross_pairs (P := cm_pr M r M) ?_
  intro p hp
  simp only [List.mem_flatMap, cm_mem_cexCs, zipperPairs, List.mem_map, List.mem_reverse,
    List.mem_range] at hp
  obtain ⟨c, hc, s, ⟨s0, hs0, rfl⟩, i, hi, rfl⟩ := hp
  have h1 := cm_pr_M_chain (M := M) (r := r) (c := c) (j := s0 + 1 + i) hc (by omega)
  have h2 := cm_pr_M_chain (M := M) (r := r) (c := c) (j := s0 + 1 - 1) hc (by omega)
  exact ⟨fun _ => h2, fun _ => h1⟩

private theorem cm_G3_noncross : ∀ g ∈ cm_G3 M r Q, ¬ IsCross (cm_Ast M r M) g :=
  cm_replicate_noncross (P := cm_pr M r M) Q fun _ hz =>
    ⟨fun _ => cm_pr_M_xp (cm_mem_xp.2 (Or.inl (Nat.zero_le _))), fun _ => cm_pr_M_xp hz⟩

private theorem cm_G4_noncross : ∀ g ∈ cm_G4 M r Q, ¬ IsCross (cm_Ast M r M) g :=
  cm_replicate_noncross (P := cm_pr M r M) Q fun z hz =>
    ⟨fun h => absurd h (cm_pr_M_yp hz),
      fun h => absurd h (cm_pr_M_yp (cm_mem_yp.2 (Or.inl (by simp [cexY]; omega))))⟩

/-- One chain: all its gates but the last are inside the wall; the last, `(u_{c,r}, y_c)`, crosses, and
`u_{c,r}` leaves. -/
private theorem cm_ub_chain (hr : 1 ≤ r) {k : ℕ} (hk : k < M) (R : List (Gate (cexSites M r))) :
    mstarFrom (pairGates (cexSites M r) (chainPairs M r (k + 1)) ++ R) (cm_Ast M r k) ≤
      1 + mstarFrom R (cm_Ast M r (k + 1)) := by
  have hsplit : chainPairs M r (k + 1) =
      (List.range r).map (fun i => (chainSite M r (k + 1) i, chainSite M r (k + 1) (i + 1))) ++
        [(chainSite M r (k + 1) r, chainSite M r (k + 1) (r + 1))] := by
    unfold chainPairs; rw [List.range_succ, List.map_append]; rfl
  have hu : chainSite M r (k + 1) r = 2 * M + 2 + k * r + (r - 1) := by
    rw [cm_chainSite_u hr le_rfl, cm_u_last]
  have hy : chainSite M r (k + 1) (r + 1) = M + 1 + (k + 1) := by
    rw [cm_chainSite_y]; rfl
  have hult : chainSite M r (k + 1) r < cexSites M r := cm_chainSite_lt (M := M) (r := r) (c := k + 1) (j := r) (by omega) (by omega) (by omega)
  have hylt : chainSite M r (k + 1) (r + 1) < cexSites M r :=
    cm_chainSite_lt (M := M) (r := r) (c := k + 1) (j := r + 1) (by omega) (by omega) (by omega)
  obtain ⟨g0, hg0, e1, e2⟩ := cm_pairGates_single (cexSites M r)
    (p := (chainSite M r (k + 1) r, chainSite M r (k + 1) (r + 1)))
    ⟨hult, hylt, by simp only [hu, hy]; omega⟩
  have hnc : ∀ g ∈ pairGates (cexSites M r)
      ((List.range r).map (fun i => (chainSite M r (k + 1) i, chainSite M r (k + 1) (i + 1)))),
      ¬ IsCross (cm_Ast M r k) g := by
    refine cm_noncross_pairs (P := cm_pr M r k) ?_
    intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    exact ⟨fun _ => cm_pr_chain_u (i := i + 1) hk (by omega), fun _ => cm_pr_chain_u (i := i) hk (by omega)⟩
  have hcross : IsCross (cm_Ast M r k) g0 := by
    unfold IsCross
    rw [cm_Ast, cm_mem_ps, cm_mem_ps, e1, e2]
    intro h
    have h2 : cm_pr M r k (chainSite M r (k + 1) (r + 1)) := h.1 (cm_pr_chain_u (i := r) hk le_rfl)
    rw [cm_chainSite_y] at h2
    exact cm_pr_y (M := M) (r := r) (k := k) (c := k + 1) (by omega) h2
  rw [hsplit, cm_pairGates_append, hg0, List.append_assoc, List.singleton_append,
    cm_noncross_append _ _ hnc, mstarFrom_cons_cross (cm_Ast_live (M := M) (r := r) k) hcross]
  have hset : cm_Ast M r k \ {g0.fst, g0.snd} = cm_Ast M r (k + 1) := by
    ext i
    rw [mem_sdiff, cm_Ast, cm_Ast, cm_mem_ps, cm_mem_ps, mem_insert, mem_singleton, Fin.ext_iff, Fin.ext_iff,
      e1, e2, ← cm_pr_succ, hu, hy]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨h, fun e => h' (Or.inl e)⟩
    · rintro ⟨h, h'⟩
      refine ⟨h, ?_⟩
      rintro (e | e)
      · exact h' e
      · exact cm_pr_y (M := M) (r := r) (k := k) (c := k + 1) (by omega) (by simpa [cexY, e] using h)
  rw [hset]
  exact add_le_add_right (min_le_right _ _) _

private def cm_lst (k m : ℕ) : List ℕ := (List.range m).map fun a => k + 1 + a

private theorem cm_lst_succ (k m : ℕ) : cm_lst k (m + 1) = (k + 1) :: cm_lst (k + 1) m := by
  simp only [cm_lst, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  omega

private theorem cm_cexCs_eq : cexCs M = cm_lst 0 M := by
  simp only [cexCs, cm_lst]
  refine List.map_congr_left fun a _ => ?_
  omega

private theorem cm_ub_chains (hr : 1 ≤ r) (R : List (Gate (cexSites M r))) :
    ∀ m k, k + m = M →
      mstarFrom (((cm_lst k m).flatMap fun c => pairGates (cexSites M r) (chainPairs M r c)) ++ R)
        (cm_Ast M r k) ≤ (m : ℕ∞) + mstarFrom R (cm_Ast M r M) := by
  intro m
  induction m with
  | zero =>
    intro k hk
    have : k = M := by omega
    subst this
    simp [cm_lst]
  | succ m ih =>
    intro k hk
    rw [cm_lst_succ, List.flatMap_cons, List.append_assoc]
    refine le_trans (cm_ub_chain hr (by omega) _) ?_
    have := ih (k + 1) (by omega)
    calc (1 : ℕ∞) + mstarFrom _ (cm_Ast M r (k + 1)) ≤ 1 + ((m : ℕ∞) + mstarFrom R (cm_Ast M r M)) :=
          add_le_add_right this _
      _ = ((m + 1 : ℕ) : ℕ∞) + mstarFrom R (cm_Ast M r M) := by push_cast; ring

private theorem cm_mstarFrom_le (hr : 1 ≤ r) : mstarFrom (cexList M r Q) (cm_Ast M r 0) ≤ (M : ℕ∞) := by
  rw [cm_list_eq]
  have h12 : ∀ g ∈ (List.replicate Q (cm_starG (cexSites M r) (cexXs M) 0)).flatten ++
      (List.replicate Q (cm_starG (cexSites M r) (cexYs M) (cexY M 0))).flatten,
      ¬ IsCross (cm_Ast M r 0) g := by
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · refine cm_replicate_noncross (P := cm_pr M r 0) Q (fun z hz => ?_) g hg
      simp only [cexXs, List.mem_range] at hz
      exact ⟨fun _ => Or.inl (Nat.zero_le _), fun _ => Or.inl (by omega)⟩
    · refine cm_replicate_noncross (P := cm_pr M r 0) Q (fun z hz => ?_) g hg
      simp only [cexYs, List.mem_map, List.mem_range] at hz
      obtain ⟨c, hc, rfl⟩ := hz
      exact ⟨fun h => absurd h (cm_pr_y (by omega)), fun h => absurd h (cm_pr_y (by omega))⟩
  rw [cm_noncross_append _ _ h12, List.append_assoc]
  have hGC : cm_GC M r = (cm_lst 0 M).flatMap fun c => pairGates (cexSites M r) (chainPairs M r c) := by
    unfold cm_GC; rw [cm_pairGates_flatMap, cm_cexCs_eq]
  rw [hGC]
  refine le_trans (cm_ub_chains hr (cm_GZ M r ++ (cm_G3 M r Q ++ cm_G4 M r Q)) M 0 (by omega)) ?_
  have h0 : mstarFrom (cm_GZ M r ++ (cm_G3 M r Q ++ cm_G4 M r Q)) (cm_Ast M r M) = 0 := by
    have hnc : ∀ g ∈ cm_GZ M r ++ (cm_G3 M r Q ++ cm_G4 M r Q), ¬ IsCross (cm_Ast M r M) g := by
      intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact cm_GZ_noncross g hg
      · rcases List.mem_append.1 hg with hg | hg
        · exact cm_G3_noncross g hg
        · exact cm_G4_noncross g hg
    have := cm_noncross_append _ [] hnc
    rw [List.append_nil] at this
    rw [this, mstarFrom_nil]
    simp [cm_Ast_live M]
  rw [h0]
  simp

end Upper

/-- **Proposition 8(a)**: `m*(P_M) = m*(P_M^rev) = M` when `Q ≥ M`. -/
theorem cexMstar : CexMstar := by
  intro M r Q hM hr hMQ
  have h : mstar (cexList M r Q) = M :=
    le_antisymm (le_trans (mstar_le _ _) (cm_mstarFrom_le hr)) (cm_mstar_ge hr hMQ)
  refine ⟨h, ?_⟩
  rw [mstarReverse _ _ (by unfold cexSites; omega), h]

end BlockEquilibration
