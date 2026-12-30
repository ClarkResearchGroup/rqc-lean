import Designs.Weak.Relative.HigherMoments.EveryCircuit.FrontierStage

/-!
# The links in the rest of a window

The links of a window are found step by step. After some blocks have been joined, a part of the window has been read,
and threads wait at the sites `Z` of the joined blocks for the rest of the window. This file proves that the rest
provides what is needed: links between the other blocks, and readings that finish their threads together with those
that wait. No operator occurs.

## Main definitions and results

* `exists_crossing_gate`: some gate leads out of the joined blocks.
* `grown`, `exists_representatives`: the blocks that are joined by one stage, and one touched site in each new one.
* `TourStage`: the conclusion of `exists_stage` for given gates. `TourStage.pair`: two sites that meet.
* `frontier_step`: one stage, with the choice of all classes.
* **`exists_frontier`**: the statement for the rest of the window, after some blocks have been joined.

**Proof of `exists_frontier`**, by induction on the number of new blocks. Let `O` be the union of the old blocks. If
there is no new block, `Z = []`. Otherwise some gate `{u, v}` has `u ∈ O` and `v ∉ O`, since all sites are connected
to `O`. Take `p` and `r` from `exists_stage` for `W` and `u`. As `r` has no gate on `u`, this gate is in `p`, so `p`
touches the old site `u` and the block of `v`. Let `O'` be `O` and all blocks that `p` touches. The statement for `r`
and `O'` gives sites `Z'`. They are of three kinds: sites touched by `p` (*exits* of this stage), untouched sites of
new blocks touched by `p` (*side sites* of these blocks), and untouched sites in `O`. Let `Z` be `u` and the sites of
the third kind.

*Classes.* Given the two classes of `u`, the other three are used for the links of this stage. Apply `exists_stage` with
one touched site `a` of each new block as entries (with `a = v` for the block of `v`), and with the exits. In the block
of `a` the tour uses two classes at most. The links at the side sites `z₁, z₂, ...` of this block are those between the
block and `b z₁`, between `b z₁` and `b z₂`, and so on. They have the third class and one of the other two in turn. Now
both classes at each site of `Z'` are known, and the statement for `r` gives the partners `b`. Set `b u = v`.

*Runs.* For a class of this stage: `exists_stage`, after which the threads are those of `Waiting` for `r`. For a class
of `u`: if the thread of `u` is there, `exists_stage` with the two entries `u` and `v`, no exit, for the one class in
which the tour of two stations has its link; the sites `u` and `v = b u` disappear from the thread. If it is not there,
`Run.pass_all`.

*Count.* Let the stage have `m` new blocks, `j` exits and `i` side sites. Then `|Z| = |Z'| - j - i + 1`. For one class
the stage costs at most `4 (m + j)` or 8 events, so the number of events plus `4 |Z|` grows by at most `4 m + 8`, which
is at most `16 m`. In one class an entry and an exit have one site, and a side site has two. So the number of sites plus
`2 |Z|` grows by at most `m + 2`, which is at most `5 m`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-! ## The blocks of a stage -/

/-- A gate between a union `O` of blocks and the rest. -/
theorem exists_crossing_gate {P : List (Finset (Fin n))} {W : List (Edge n)} {O : Finset (Fin n)}
    (hO : ∀ B ∈ P, B ⊆ O ∨ Disjoint B O) {x o : Fin n} (h : Relation.ReflTransGen (Adjacent P W) x o) (hx : x ∉ O)
    (ho : o ∈ O) : ∃ e ∈ W, ∃ u v, IsGate e u v ∧ u ∈ O ∧ v ∉ O := by
  induction h with
  | refl => exact (hx ho).elim
  | @tail y z _ hyz ih =>
    by_cases hy : y ∈ O
    · exact ih hy
    · rcases hyz with ⟨B, hB, hyB, hzB⟩ | ⟨e, he, hyz⟩
      · rcases hO B hB with h1 | h1
        · exact (hy (h1 hyB)).elim
        · exact (Finset.disjoint_left.1 h1 hzB ho).elim
      · exact ⟨e, he, z, y, hyz.elim (fun h => Or.inr ⟨h.2, h.1⟩) fun h => Or.inl ⟨h.2, h.1⟩, ho, hy⟩

open Classical in
/-- The sites of `O` and of all blocks that `p` touches. -/
def grown (P : List (Finset (Fin n))) (O : Finset (Fin n)) (p : List (Edge n)) : Finset (Fin n) :=
  Finset.univ.filter fun x => x ∈ O ∨ ∃ y, SameBlock P x y ∧ Touched p y

section Grown

variable {P : List (Finset (Fin n))} {O : Finset (Fin n)} {p : List (Edge n)}

theorem mem_grown {x : Fin n} : x ∈ grown P O p ↔ x ∈ O ∨ ∃ y, SameBlock P x y ∧ Touched p y := by simp [grown]

/-- A union of blocks contains the block of each of its sites. -/
theorem mem_of_sameBlock (hO : ∀ B ∈ P, B ⊆ O ∨ Disjoint B O) {x y : Fin n} (h : SameBlock P x y) (hx : x ∈ O) :
    y ∈ O := by
  obtain ⟨B, hB, hxB, hyB⟩ := h
  rcases hO B hB with h1 | h1
  · exact h1 hyB
  · exact (Finset.disjoint_left.1 h1 hxB hx).elim

theorem grown_closed (hP : ValidP P) (hO : ∀ B ∈ P, B ⊆ O ∨ Disjoint B O) {x y : Fin n} (h : SameBlock P x y)
    (hx : x ∈ grown P O p) : y ∈ grown P O p := by
  rcases mem_grown.1 hx with h1 | ⟨z, hz, hzp⟩
  · exact mem_grown.2 (Or.inl (mem_of_sameBlock hO h h1))
  · exact mem_grown.2 (Or.inr ⟨z, h.swap.trans hP hz, hzp⟩)

theorem grown_blocks (hP : ValidP P) (hO : ∀ B ∈ P, B ⊆ O ∨ Disjoint B O) :
    ∀ B ∈ P, B ⊆ grown P O p ∨ Disjoint B (grown P O p) := by
  intro B hB
  by_cases h : ∃ x ∈ B, x ∈ grown P O p
  · obtain ⟨x, hx, hx'⟩ := h
    exact Or.inl fun y hy => grown_closed hP hO ⟨B, hB, hx, hy⟩ hx'
  · exact Or.inr (Finset.disjoint_left.2 fun x hx hx' => h ⟨x, hx, hx'⟩)

theorem countP_add_le {α : Type*} {q₁ q₂ q₃ : α → Bool} : ∀ l : List α,
    (∀ x ∈ l, (q₁ x = true → q₂ x = true → False) ∧ (q₁ x = true ∨ q₂ x = true → q₃ x = true)) →
      l.countP q₁ + l.countP q₂ ≤ l.countP q₃
  | [], _ => by simp
  | x :: l, h => by
    have h1 := countP_add_le l fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨h2, h3⟩ := h x List.mem_cons_self
    simp only [List.countP_cons]
    cases hq₁ : q₁ x <;> cases hq₂ : q₂ x <;> cases hq₃ : q₃ x <;> simp_all <;> omega

/-- One touched site in each new block that `p` touches. The site `v` is one of them. -/
theorem exists_representatives (hP : ValidP P) (hO : ∀ B ∈ P, B ⊆ O ∨ Disjoint B O) {v : Fin n} (hv : v ∉ O)
    (hvp : Touched p v) : ∃ A : List (Fin n), v ∈ A ∧ (∀ a ∈ A, a ∉ O ∧ Touched p a) ∧
      (A.Pairwise fun x y => ¬ SameBlock P x y) ∧ (∀ x ∈ grown P O p, x ∉ O → ∃ a ∈ A, SameBlock P x a) ∧
        newBlocks P (grown P O p) + A.length ≤ newBlocks P O := by
  classical
  have hmem : ∀ B, B ∈ P.filter (fun B => decide (¬ B ⊆ O ∧ ∃ y ∈ B, Touched p y)) ↔
      B ∈ P ∧ ¬ B ⊆ O ∧ ∃ y ∈ B, Touched p y := fun B => by simp [List.mem_filter]
  have hpick : ∀ B : Finset (Fin n), ∃ a, (∃ y ∈ B, Touched p y) → a ∈ B ∧ Touched p a ∧ (v ∈ B → a = v) := by
    intro B
    by_cases hvB : v ∈ B
    · exact ⟨v, fun _ => ⟨hvB, hvp, fun _ => rfl⟩⟩
    · by_cases h : ∃ y ∈ B, Touched p y
      · obtain ⟨y, hy, hyp⟩ := h
        exact ⟨y, fun _ => ⟨hy, hyp, fun h' => (hvB h').elim⟩⟩
      · exact ⟨v, fun h' => (h h').elim⟩
  choose pick hpick using hpick
  refine ⟨(P.filter fun B => decide (¬ B ⊆ O ∧ ∃ y ∈ B, Touched p y)).map pick, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨B, hB, hvB⟩ := hP.2 v
    exact List.mem_map.2 ⟨B, (hmem B).2 ⟨hB, fun h => hv (h hvB), v, hvB, hvp⟩, (hpick B ⟨v, hvB, hvp⟩).2.2 hvB⟩
  · intro a ha
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 ha
    obtain ⟨h1, h2, h3⟩ := (hmem B).1 hB
    exact ⟨Finset.disjoint_left.1 ((hO B h1).resolve_left h2) (hpick B h3).1, (hpick B h3).2.1⟩
  · refine List.pairwise_map.2 ((hP.1.filter _).imp_of_mem ?_)
    rintro B C hB hC hBC ⟨F, hF, h1, h2⟩
    obtain ⟨h3, -, h4⟩ := (hmem B).1 hB
    obtain ⟨h5, -, h6⟩ := (hmem C).1 hC
    obtain rfl := hP.eq_of_mem hF h3 h1 (hpick B h4).1
    obtain rfl := hP.eq_of_mem hF h5 h2 (hpick C h6).1
    exact Finset.disjoint_left.1 hBC h1 h1
  · intro x hx hxO
    obtain ⟨y, ⟨B, hB, hxB, hyB⟩, hy⟩ := (mem_grown.1 hx).resolve_left hxO
    exact ⟨pick B, List.mem_map_of_mem ((hmem B).2 ⟨hB, fun h => hxO (h hxB), y, hyB, hy⟩), B, hB, hxB,
      (hpick B ⟨y, hyB, hy⟩).1⟩
  · rw [List.length_map, ← List.countP_eq_length_filter]
    refine countP_add_le P fun B hB => ?_
    simp only [decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · rintro h1 ⟨-, y, hy, hyp⟩
      exact h1 fun x hx => mem_grown.2 (Or.inr ⟨y, ⟨B, hB, hx, hy⟩, hyp⟩)
    · rintro (h1 | h1)
      · exact fun h2 => h1 fun x hx => mem_grown.2 (Or.inl (h2 hx))
      · exact h1.1

/-- All sites are connected with the joined blocks by the gates that are not read yet. -/
theorem connected_grown (hP : ValidP P) {W r : List (Edge n)} (hW : ∀ e ∈ W, e ∈ r ∨ e ∈ p) {x o : Fin n} (ho : o ∈ O)
    (h : Relation.ReflTransGen (Adjacent P W) x o) :
    ∃ o' ∈ grown P O p, Relation.ReflTransGen (Adjacent P r) x o' := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨o, mem_grown.2 (Or.inl ho), .refl⟩
  | @head x y hxy _ ih =>
    obtain ⟨o', ho', hy⟩ := ih
    rcases hxy with hxy | ⟨e, he, hxy⟩
    · exact ⟨o', ho', .head (Or.inl hxy) hy⟩
    · rcases hW e he with h1 | h1
      · exact ⟨o', ho', .head (Or.inr ⟨e, h1, hxy⟩) hy⟩
      · exact ⟨x, mem_grown.2 (Or.inr ⟨x, .refl hP x, e, h1, hxy.elim (fun h => Or.inl h.1) fun h => Or.inr h.1⟩),
          .refl⟩

end Grown

/-! ## The gates of a stage -/

/-- The conclusion of `exists_stage` for the gates `p` and the site `u`. -/
def TourStage (p : List (Edge n)) (u : Fin n) : Prop :=
  ∀ A Z : List (Fin n), A.Nodup → Z.Nodup → (∀ a ∈ A, a = u ∨ Touched p a) →
    (∀ z ∈ Z, z ≠ u ∧ Touched p z) → A ++ Z ≠ [] → ∀ α β : Fin 3, α ≠ β →
      ∃ w : List (Fin 3 × (Fin n ⊕ Fin n)), (w.map Prod.snd).Perm (A.map Sum.inl ++ Z.map Sum.inr) ∧
        (w.map Prod.fst).head? = some α ∧ (w.map Prod.fst ++ [β]).IsChain (· ≠ ·) ∧
        ∀ (l r : Fin n → List (Fin n)) (b : Fin n → Fin n), (∀ a ∈ A, Even (l a).length ∧ Even (r a).length ∧
            ∀ x ∈ l a ++ r a, x ≠ u ∧ ¬ Touched p x) → (∀ z ∈ Z, b z ≠ u ∧ ¬ Touched p (b z)) →
          ∀ (c : Fin 3) (F : List (Thread n)) (i : ℕ), i < 3 → (∀ x ∈ threadSites F, x ≠ u ∧ ¬ Touched p x) →
            ∀ f, ∃ k f', k ≤ 4 * (A.length + Z.length) ∧
              Run ⟨atLevel i (tourIn (station l r b) c w) ++ F, none, f⟩ p k
                ⟨atLevel (i + 1) (tourOut (station l r b) c w) ++ F, none, f'⟩

/-- **Two sites meet.** The stage with the two entries `u` and `v` for one thread that contains them as neighbours. -/
theorem TourStage.pair {p : List (Edge n)} {u v : Fin n} (h : TourStage p u) (hvu : v ≠ u) (hv : Touched p v) (i : ℕ)
    (t : List (Fin n)) (F : List (Thread n)) (hi : i < 3) (ht : Even t.length) (htu : ∀ x ∈ t, x ≠ u ∧ ¬ Touched p x)
    (hF : ∀ x ∈ threadSites F, x ≠ u ∧ ¬ Touched p x) (f : Option (Edge n)) : ∃ k f' t', k ≤ 8 ∧
      (t' = t ∨ t' = t.reverse) ∧ Run ⟨⟨i, t.reverse ++ [u, v]⟩ :: F, none, f⟩ p k ⟨⟨i + 1, t'⟩ :: F, none, f'⟩ := by
  obtain ⟨w, hperm, -, -, hrun⟩ := h [u, v] [] (by simpa using hvu.symm) List.nodup_nil
    (by simpa using Or.inr hv) (by simp) (by simp) 0 1 (by decide)
  have hlen : w.length = 2 := by simpa using hperm.length_eq
  obtain ⟨⟨α, s₁⟩, ⟨c, s₂⟩, rfl⟩ := List.length_eq_two.1 hlen
  have hs : s₁ = Sum.inl u ∧ s₂ = Sum.inl v ∨ s₁ = Sum.inl v ∧ s₂ = Sum.inl u := by
    have h1 : s₁ ∈ [Sum.inl u, Sum.inl v] := hperm.subset (by simp)
    have h2 : s₂ ∈ [Sum.inl u, Sum.inl v] := hperm.subset (by simp)
    have h3 : ([s₁, s₂] : List (Fin n ⊕ Fin n)).Nodup := hperm.nodup_iff.2 (by simpa using hvu.symm)
    have h4 : s₁ ≠ s₂ := by simpa using h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact (h4 rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (h4 rfl).elim
  have ht' : Even t.reverse.length := by rwa [List.length_reverse]
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨k, f', hk, hr⟩ := hrun (fun _ => []) (fun x => if x = u then t.reverse else []) id (by
      intro a _
      refine ⟨Even.zero, ?_, fun x hx => ?_⟩
      · split_ifs
        · exact ht'
        · exact Even.zero
      · split_ifs at hx
        · exact htu x (by simpa using hx)
        · exact (List.not_mem_nil hx).elim) (by simp) c F i hi hF f
    refine ⟨k, f', t.reverse, by simpa using hk, Or.inr rfl, ?_⟩
    have e1 : atLevel i (tourIn (station (fun _ => []) (fun x => if x = u then t.reverse else []) id) c
        [(α, Sum.inl u), (c, Sum.inl v)]) = [⟨i, t.reverse ++ [u, v]⟩] := by
      simp [atLevel, tourIn, station, Station.entry]
    have e2 : atLevel (i + 1) (tourOut (station (fun _ => []) (fun x => if x = u then t.reverse else []) id) c
        [(α, Sum.inl u), (c, Sum.inl v)]) = [⟨i + 1, t.reverse⟩] := by
      simp [atLevel, tourOut, station, Station.entry]
    rw [e1, e2] at hr
    exact hr
  · obtain ⟨k, f', hk, hr⟩ := hrun (fun x => if x = u then t else []) (fun _ => []) id (by
      intro a _
      refine ⟨?_, Even.zero, fun x hx => ?_⟩
      · split_ifs
        · exact ht
        · exact Even.zero
      · rw [List.append_nil] at hx
        split_ifs at hx
        · exact htu x hx
        · exact (List.not_mem_nil hx).elim) (by simp) c F i hi hF f
    refine ⟨k, f', t, by simpa using hk, Or.inl rfl, ?_⟩
    have e1 : atLevel i (tourIn (station (fun x => if x = u then t else []) (fun _ => []) id) c
        [(α, Sum.inl v), (c, Sum.inl u)]) = [⟨i, v :: u :: t⟩] := by
      simp [atLevel, tourIn, station, Station.entry]
    have e2 : atLevel (i + 1) (tourOut (station (fun x => if x = u then t else []) (fun _ => []) id) c
        [(α, Sum.inl v), (c, Sum.inl u)]) = [⟨i + 1, t⟩] := by
      simp [atLevel, tourOut, station, Station.entry]
    rw [e1, e2] at hr
    exact (Run.flip_head (by simp) _ _).free_trans hr

/-! ## The classes of a stage -/

/-- The three classes different from two given ones. -/
theorem exists_other_classes {a b : Fin 5} (hab : a ≠ b) : ∃ g : Fin 3 → Fin 5, Function.Injective g ∧
    (∀ i, ¬ (g i = a ∨ g i = b)) ∧ ∀ c, ¬ (c = a ∨ c = b) → ∃ i, c = g i := by
  have hs : (Finset.univ \ {a, b} : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hab]
    rfl
  refine ⟨(Finset.univ \ {a, b} : Finset (Fin 5)).orderEmbOfFin hs, RelEmbedding.injective _, fun i => ?_,
    fun c hc => ?_⟩
  · have h1 := Finset.orderEmbOfFin_mem (Finset.univ \ {a, b} : Finset (Fin 5)) hs i
    simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] using h1
  · have h1 : c ∈ Set.range ((Finset.univ \ {a, b} : Finset (Fin 5)).orderEmbOfFin hs) := by
      rw [Finset.range_orderEmbOfFin]
      simpa using hc
    obtain ⟨i, hi⟩ := h1
    exact ⟨i, hi.symm⟩

/-- A third class. -/
theorem exists_third_class : ∃ ε : Fin 3 → Fin 3 → Fin 3, ∀ a b, ε a b ≠ a ∧ ε a b ≠ b := by
  have h : ∀ a b : Fin 3, ∃ c, c ≠ a ∧ c ≠ b := by decide
  choose ε hε using h
  exact ⟨ε, hε⟩

/-- **One stage.** From the statement for the rest `r` and the blocks `grown P O p` to that for `r ++ p` and `O`. -/
theorem frontier_step {P : List (Finset (Fin n))} (hP : ValidP P) {O : Finset (Fin n)}
    (hO : ∀ B ∈ P, B ⊆ O ∨ Disjoint B O) {p r : List (Edge n)} {u v : Fin n} (hu : u ∈ O) (hup : Touched p u)
    (hv : v ∉ O) (hvp : Touched p v) (hst : TourStage p u) (hr : ∀ e ∈ r, ¬ OnGate e u) {W'' : List (Edge n)}
    {Z' : List (Fin n)} (hW'' : Reorder r W'') (hZ' : Z'.Nodup) (hZm : ∀ z ∈ Z', z ∈ grown P O p ∧ Touched W'' z)
    (hF : ∀ pr : Fin n → Fin 5 × Fin 5, (∀ z, (pr z).1 ≠ (pr z).2) →
      ∃ b Λ T, Frontier P (grown P O p) W'' Z' pr b Λ T) :
    ∃ Z, Z.Nodup ∧ (∀ z ∈ Z, z ∈ O ∧ Touched (W'' ++ p) z) ∧ ∀ pr : Fin n → Fin 5 × Fin 5,
      (∀ z, (pr z).1 ≠ (pr z).2) → ∃ b Λ T, Frontier P O (W'' ++ p) Z pr b Λ T := by
  classical
  have hzu : ∀ z ∈ Z', z ≠ u := by
    rintro z hz rfl
    obtain ⟨g, hg, hgz⟩ := (hW''.touched_iff z).2 (hZm z hz).2
    exact hr g hg hgz
  refine ⟨u :: oldSites O p Z', List.nodup_cons.2 ⟨fun h1 => hzu u (mem_oldSites.1 h1).1 rfl, oldSites_nodup hZ'⟩,
    fun z hz => ?_, fun pr hpr => ?_⟩
  · rcases List.mem_cons.1 hz with rfl | hz
    · obtain ⟨e, he, h1⟩ := hup
      exact ⟨hu, e, List.mem_append_right _ he, h1⟩
    · obtain ⟨h1, h2, -⟩ := mem_oldSites.1 hz
      obtain ⟨e, he, h3⟩ := (hZm z h1).2
      exact ⟨h2, e, List.mem_append_left _ he, h3⟩
  obtain ⟨A, hvA, hAnew, hAsep, hAcov, hAcount⟩ := exists_representatives hP hO hv hvp
  have hAn : A.Nodup := hAsep.imp fun {x y} (hxy : ¬ SameBlock P x y) (h' : x = y) =>
    hxy (h' ▸ .refl hP x)
  -- the tour
  obtain ⟨w₃, hperm, -, hch, hrun⟩ := hst A (exitSites p Z') hAn (exitSites_nodup hZ')
    (fun a ha => Or.inr (hAnew a ha).2) (fun z hz => ⟨hzu z (mem_exitSites.1 hz).1, (mem_exitSites.1 hz).2⟩)
    (List.ne_nil_of_mem (List.mem_append_left _ hvA)) 0 1 (by decide)
  have hwn : (w₃.map Prod.snd).Nodup := by
    refine hperm.nodup_iff.2 (List.nodup_append.2 ⟨hAn.map Sum.inl_injective,
      (exitSites_nodup hZ').map Sum.inr_injective, fun x hx y hy hxy => ?_⟩)
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
    exact Sum.inl_ne_inr hxy
  have hinl : ∀ a, Sum.inl a ∈ w₃.map Prod.snd ↔ a ∈ A := fun a => by
    rw [hperm.mem_iff]
    simp
  have hinr : ∀ z, Sum.inr z ∈ w₃.map Prod.snd ↔ z ∈ exitSites p Z' := fun z => by
    rw [hperm.mem_iff]
    simp
  have hsub : ∀ c, (used c w₃).Sublist (w₃.map Prod.snd) := fun c =>
    (used_sublist c w₃ (List.IsChain.left_of_append hch)).1
  obtain ⟨lc, rc, hlr, -, hcls⟩ := exists_tour_classes (1 : Fin 3) (show (0 : Fin 3) ≠ 1 by decide) w₃ hwn hch
  -- the classes
  obtain ⟨g, hg, hgu, hgs⟩ := exists_other_classes (hpr u)
  obtain ⟨ε, hε⟩ := exists_third_class
  obtain ⟨cl, hcl⟩ : ∃ cl : Fin n → Fin 5, ∀ a, cl a = g (ε (lc (.inl a)) (rc (.inl a))) := ⟨_, fun _ => rfl⟩
  obtain ⟨cl', hcl'⟩ : ∃ cl' : Fin n → Fin 5, ∀ a, cl' a = g (lc (.inl a)) := ⟨_, fun _ => rfl⟩
  have hcc : ∀ a, cl a ≠ cl' a := fun a h1 => by
    rw [hcl, hcl'] at h1
    exact (hε _ _).1 (hg h1)
  have hrep : ∀ z, ∃ a, ∀ a' ∈ A, SameBlock P a' z → a = a' := fun z => by
    by_cases h1 : ∃ a ∈ A, SameBlock P a z
    · obtain ⟨a, ha, haz⟩ := h1
      refine ⟨a, fun a' ha' haz' => ?_⟩
      by_contra hne
      exact rel_of_pairwise (R := fun x y => ¬ SameBlock P x y) (fun h' h'' => h' h''.swap) hAsep a ha a' ha' hne
        (haz.trans hP haz'.swap)
    · exact ⟨z, fun a' ha' haz' => (h1 ⟨a', ha', haz'⟩).elim⟩
  choose rep hrep using hrep
  obtain ⟨pr', hpr', hold, hexit, hside⟩ : ∃ pr' : Fin n → Fin 5 × Fin 5, (∀ z, (pr' z).1 ≠ (pr' z).2) ∧
      (∀ z, z ∈ O → ¬ Touched p z → pr' z = pr z) ∧
        (∀ z, Touched p z → pr' z = (g (lc (.inr z)), g (rc (.inr z)))) ∧
          ∀ z, z ∉ O → ¬ Touched p z → pr' z = (cl (rep z), cl' (rep z)) := by
    refine ⟨fun z => if Touched p z then (g (lc (.inr z)), g (rc (.inr z))) else
      if z ∈ O then pr z else (cl (rep z), cl' (rep z)),
        fun z => ?_, fun z h1 h2 => ?_, fun z h1 => ?_, fun z h1 h2 => ?_⟩
    · dsimp only
      split_ifs
      · exact fun h1 => hlr _ (hg h1)
      · exact hpr z
      · exact hcc _
    · simp only [h2, ite_false, h1, ite_true]
    · simp only [h1, ite_true]
    · simp only [h2, ite_false, h1]
  obtain ⟨b', Λ', T', F'⟩ := hF pr' hpr'
  have hb : ∀ z ∈ Z', b' z ≠ u ∧ ¬ Touched p (b' z) := fun z hz =>
    ⟨fun h1 => F'.partner z hz (h1 ▸ mem_grown.2 (Or.inl hu)),
      fun h1 => F'.partner z hz (mem_grown.2 (Or.inr ⟨_, .refl hP _, h1⟩))⟩
  -- the links at the side sites
  have hsideA : ∀ a ∈ A, ∀ z ∈ sideSites P O p Z' a, z ∈ Z' ∧ pr' z = (cl a, cl' a) := fun a ha z hz => by
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := mem_sideSites.1 hz
    exact ⟨h1, by rw [hside z h2 h3, hrep z a ha h4]⟩
  obtain ⟨L, D, E, Q, hS⟩ := exists_sideLinks_all (pr := pr') (b := b') hP (sideSites P O p Z') cl cl' A hAsep
    (fun a ha => by
      refine ⟨hcc a, sideSites_nodup hZ', ?_, fun z hz => ?_⟩
      · refine (sideSites_nodup hZ' : (sideSites P O p Z' a).Nodup).imp_of_mem fun {x y} hx hy hxy hbb => ?_
        obtain ⟨h1, h2⟩ := hsideA a ha x hx
        obtain ⟨h3, h4⟩ := hsideA a ha y hy
        have h5 := List.pairwise_map.1 (List.pairwise_append.1 (F'.separated (cl a))).2.1
        refine rel_of_pairwise (R := fun x y => ¬ SameBlock P (b' x) (b' y)) (fun h' h'' => h' h''.swap) h5 x
          (List.mem_filter.2 ⟨h1, by simp [h2]⟩) y (List.mem_filter.2 ⟨h3, by simp [h4]⟩) hxy ?_
        rw [hbb]
        exact .refl hP _
      · obtain ⟨h1, h2⟩ := hsideA a ha z hz
        refine ⟨(mem_sideSites.1 hz).2, fun h3 => F'.partner z h1 (grown_closed hP hO h3 ?_), ?_, ?_⟩
        · exact mem_grown.2 (Or.inr ⟨a, .refl hP a, (hAnew a ha).2⟩)
        · exact Or.inl (by rw [h2])
        · exact Or.inr (by rw [h2]))
  -- the tour with the new names of the classes
  have hused : ∀ c, used c (w₃.map (Prod.map g id)) = [] ∨
      ∃ c₃, c = g c₃ ∧ used c (w₃.map (Prod.map g id)) = used c₃ w₃ := fun c => by
    by_cases hc : ∃ c₃, c = g c₃
    · obtain ⟨c₃, rfl⟩ := hc
      exact Or.inr ⟨c₃, rfl, used_map hg c₃ w₃⟩
    · refine Or.inl (used_eq_nil fun i hi h1 => ?_)
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
      exact hc ⟨j.1, h1.symm⟩
  have S : Stage P O (grown P O p) p W'' u v A Z' pr pr' b' cl (w₃.map (Prod.map g id)) Λ' T' L D E Q :=
    { valid := hP
      sub := fun x hx => mem_grown.2 (Or.inl hx)
      closed := fun x y hxy hx => grown_closed hP hO hxy hx
      touched := fun x hx => mem_grown.2 (Or.inr ⟨x, .refl hP x, hx⟩)
      u_old := hu
      v_mem := hvA
      new := hAnew
      sep := hAsep
      cover := hAcov
      count := hAcount
      nodup := hZ'
      waits := fun z hz => ⟨(hZm z hz).1, hzu z hz⟩
      old_class := fun z _ h1 h2 => hold z h1 h2
      new_class := fun z hz h1 c hc => by
        by_cases h2 : Touched p z
        · rw [hexit z h2] at hc
          rcases hc with rfl | rfl <;> exact hgu _
        · rw [hside z (fun h3 => h1 ⟨h3, h2⟩) h2, hcl, hcl'] at hc
          rcases hc with rfl | rfl <;> exact hgu _
      tour_nodup := fun c => by
        rcases hused c with h1 | ⟨c₃, -, h1⟩
        · rw [h1]
          exact List.nodup_nil
        · rw [h1]
          exact (hsub c₃).nodup hwn
      tour_class := fun i hi => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
        exact hgu j.1
      entry := fun c a ha => by
        rcases hused c with h1 | ⟨c₃, rfl, h1⟩
        · rw [h1] at ha
          exact (List.not_mem_nil ha).elim
        · rw [h1] at ha
          refine ⟨(hinl a).1 ((hsub c₃).subset ha), fun h2 => ?_⟩
          rw [hcl] at h2
          have h3 := hg h2
          rcases hcls c₃ _ ha with h4 | h4
          · exact (hε _ _).1 (h3.symm.trans h4)
          · exact (hε _ _).2 (h3.symm.trans h4)
      exit := fun c z hz => by
        rcases hused c with h1 | ⟨c₃, rfl, h1⟩
        · rw [h1] at hz
          exact (List.not_mem_nil hz).elim
        · rw [h1] at hz
          obtain ⟨h2, h3⟩ := mem_exitSites.1 ((hinr z).1 ((hsub c₃).subset hz))
          refine ⟨h2, h3, ?_⟩
          rw [hexit z h3]
          exact (hcls c₃ _ hz).imp (congrArg g) (congrArg g)
      end_class := fun a _ => by
        rw [hcl]
        exact hgu _
      all_entries := fun a ha => by
        obtain ⟨i, hi, h1⟩ := List.mem_map.1 ((hinl a).2 ha)
        exact ⟨_, List.mem_map_of_mem hi, h1⟩
      all_exits := fun z hz hzp => by
        obtain ⟨i, hi, h1⟩ := List.mem_map.1 ((hinr z).2 (mem_exitSites.2 ⟨hz, hzp⟩))
        exact ⟨_, List.mem_map_of_mem hi, h1⟩
      rest := F'
      side := hS }
  have hvu : v ≠ u := fun h1 => hv (h1 ▸ hu)
  obtain ⟨Λ, T, h1⟩ := S.frontier (fun c hc F hFu f => by
    obtain ⟨c₃, rfl⟩ := hgs c hc
    rw [tourIn_map _ hg, tourOut_map _ hg]
    exact hrun (fun _ => []) (fun _ => []) b'
      (fun a _ => ⟨Even.zero, Even.zero, fun x hx => (List.not_mem_nil hx).elim⟩)
      (fun z hz => hb z (mem_exitSites.1 hz).1) c₃ F 0 (by norm_num) hFu f)
    fun i t F hi ht htu hFu f => hst.pair hvu hvp i t F hi ht htu hFu f
  exact ⟨_, Λ, T, h1⟩

/-! ## The rest of a window -/

/-- **The rest of a window.** Let `O` be a union of blocks to which all sites are connected. There are an order of
reading and sites `Z` of `O`, on which the order still acts, with the following property. If two different classes are
given at each site of `Z`, there are links between the new blocks, in five classes, that connect every new block with
the partner of a site in `Z`, and the threads of these links can be finished together with threads that wait at the
sites `Z`. -/
theorem exists_frontier (P : List (Finset (Fin n))) (hP : ValidP P) (W : List (Edge n)) (O : Finset (Fin n))
    (hO : ∀ B ∈ P, B ⊆ O ∨ Disjoint B O) (hW : ∀ x, ∃ o ∈ O, Relation.ReflTransGen (Adjacent P W) x o) :
    ∃ W' Z, Reorder W W' ∧ Z.Nodup ∧ (∀ z ∈ Z, z ∈ O ∧ Touched W' z) ∧
      ∀ pr : Fin n → Fin 5 × Fin 5, (∀ z, (pr z).1 ≠ (pr z).2) → ∃ b Λ T, Frontier P O W' Z pr b Λ T := by
  induction hN : newBlocks P O using Nat.strong_induction_on generalizing W O with
  | _ N ih =>
  by_cases hall : ∀ B ∈ P, B ⊆ O
  · -- all blocks are joined
    refine ⟨W, [], .refl W, List.nodup_nil, fun z hz => (List.not_mem_nil hz).elim, fun pr _ =>
      ⟨id, fun _ => [], fun _ => [], ?_⟩⟩
    exact
      { partner := fun z hz => (List.not_mem_nil hz).elim
        start := fun _ => ⟨.nil, List.nodup_nil⟩
        new := fun _ x hx => (List.not_mem_nil hx).elim
        fresh := fun _ z hz => (List.not_mem_nil hz).elim
        size := fun _ => Nat.zero_le _
        separated := fun _ => .nil
        connected := fun x hx => by
          obtain ⟨B, hB, hxB⟩ := hP.2 x
          exact (hx (hall B hB hxB)).elim
        run := fun c D Q _ hD hw f => by
          obtain rfl : D = [] := List.eq_nil_iff_forall_not_mem.2 fun z hz => List.not_mem_nil (hD z hz)
          obtain rfl := hw.eq_nil
          obtain ⟨f', h1⟩ := Run.pass_all (T := []) (W := W) (fun x hx => (List.not_mem_nil hx).elim) none f
          exact ⟨0, f', Nat.zero_le _, h1⟩ }
  · push Not at hall
    obtain ⟨B, hB, hBO⟩ := hall
    obtain ⟨x, hxB, hxO⟩ := Finset.not_subset.1 hBO
    obtain ⟨o, ho, hxo⟩ := hW x
    obtain ⟨e, he, u, v, hguv, hu, hv⟩ := exists_crossing_gate hO hxo hxO ho
    obtain ⟨p, r, hWp, hr, hst⟩ := exists_stage W u
    have hmem : ∀ e ∈ W, e ∈ r ∨ e ∈ p := fun e he => List.mem_append.1 (hWp.perm.mem_iff.1 he)
    have huv : OnGate e u ∧ OnGate e v := by
      rcases hguv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Or.inl h1, Or.inr h2⟩
      · exact ⟨Or.inr h1, Or.inl h2⟩
    have hep : e ∈ p := (hmem e he).resolve_left fun h1 => hr e h1 huv.1
    have hvp : Touched p v := ⟨e, hep, huv.2⟩
    obtain ⟨A, hvA, -, -, -, hcount⟩ := exists_representatives hP hO hv hvp
    have hA := List.length_pos_of_mem hvA
    obtain ⟨W'', Z', h1, h2, h3, h4⟩ := ih (newBlocks P (grown P O p)) (by omega) r (grown P O p) (grown_blocks hP hO)
      (fun x => by
        obtain ⟨o, ho, hxo⟩ := hW x
        exact connected_grown hP hmem ho hxo) rfl
    obtain ⟨Z, h5, h6, h7⟩ := frontier_step hP hO hu ⟨e, hep, huv.1⟩ hv hvp hst hr h1 h2 h3 h4
    exact ⟨W'' ++ p, Z, hWp.trans (h1.append_right p), h5, h6, h7⟩

end StrongKDesign

end
