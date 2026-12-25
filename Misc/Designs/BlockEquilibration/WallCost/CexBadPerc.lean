import Designs.TwoCopies.ConnectedBlocks.SetPartitions

/-!
# Proposition 8(b): percolation along a list of edges

Tools for Note 9(b) ("Genealogy"). `cb_perc th E s F` is the expectation of `F (s ⊔ ⨆_{open e} e)` when the
edges of the list `E` are open independently with probability `1 - th` (closed with probability `th`),
written as a recursion along `E`.

## Main results

* `cb_perc_append`, `cb_perc_perm`, `cb_perc_map`, `cb_perc_loops`: the recursion along an appended list, invariance
  under permutations and reorientations of the edges, and removal of self-loops;
* `cb_perc_bundle`: `m` parallel copies of an edge act as one edge, open with probability `1 - th ^ m`;
* `cb_perc_dead`: attaching a vertex that is a singleton and is not touched later changes nothing;
* `cb_perc_chains`: `M` chains of bundles between `x` and `y`, with interiors disjoint, leave `x` and `y`
  disconnected with probability `∏_c (1 - A_c)`, `A_c` the probability that chain `c` is open (Note 9(b), steps 3
  and 4).
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {V : Type*}

/-- Percolation along the edge list `E` (edge open with probability `1 - th`), from the partition `s`. -/
def cb_perc (th : ℝ) : List (V × V) → Setoid V → (Setoid V → ℝ) → ℝ
  | [], s, F => F s
  | e :: E, s, F => (1 - th) * cb_perc th E (s ⊔ pairS e.1 e.2) F + th * cb_perc th E s F

theorem cb_perc_append (th : ℝ) (E₁ E₂ : List (V × V)) (s : Setoid V) (F : Setoid V → ℝ) :
    cb_perc th (E₁ ++ E₂) s F = cb_perc th E₁ s (fun s' => cb_perc th E₂ s' F) := by
  induction E₁ generalizing s with
  | nil => rfl
  | cons e E ih => simp only [List.cons_append, cb_perc, ih]

theorem cb_perc_perm (th : ℝ) {E E' : List (V × V)} (h : E.Perm E') (s : Setoid V)
    (F : Setoid V → ℝ) : cb_perc th E s F = cb_perc th E' s F := by
  induction h generalizing s with
  | nil => rfl
  | cons e _ ih => simp only [cb_perc, ih]
  | swap e f E =>
    simp only [cb_perc, sup_right_comm]
    ring
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

theorem cb_pairS_comm (a b : V) : pairS a b = pairS b a :=
  le_antisymm (pairS_le.2 (Setoid.symm' _ (pairS_le.1 le_rfl)))
    (pairS_le.2 (Setoid.symm' _ (pairS_le.1 le_rfl)))

theorem cb_perc_map (th : ℝ) (f : V × V → V × V) {E : List (V × V)}
    (hf : ∀ e ∈ E, pairS (f e).1 (f e).2 = pairS e.1 e.2) (s : Setoid V) (F : Setoid V → ℝ) :
    cb_perc th (E.map f) s F = cb_perc th E s F := by
  induction E generalizing s with
  | nil => rfl
  | cons e E ih =>
    simp only [List.map_cons, cb_perc]
    rw [hf e List.mem_cons_self, ih (fun e he => hf e (List.mem_cons_of_mem _ he)),
      ih (fun e he => hf e (List.mem_cons_of_mem _ he))]

/-- Edges inside a class change nothing. -/
theorem cb_perc_loops (th : ℝ) {L : List (V × V)} (s : Setoid V) (hL : ∀ e ∈ L, s e.1 e.2)
    (F : Setoid V → ℝ) : cb_perc th L s F = F s := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [cb_perc]
    rw [sup_pairS_eq_self (hL e List.mem_cons_self),
      ih (fun e he => hL e (List.mem_cons_of_mem _ he))]
    ring

/-- `m` parallel copies of the edge `(a, b)`. -/
theorem cb_perc_bundle (th : ℝ) (m : ℕ) (a b : V) (E : List (V × V)) (s : Setoid V)
    (F : Setoid V → ℝ) :
    cb_perc th (List.replicate m (a, b) ++ E) s F =
      (1 - th ^ m) * cb_perc th E (s ⊔ pairS a b) F + th ^ m * cb_perc th E s F := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, cb_perc, ih, ih]
    simp only [sup_assoc, sup_idem]
    ring

/-! ## Singletons that are not touched again -/

/-- `w` is alone in its class. -/
def cb_single (s : Setoid V) (w : V) : Prop := ∀ y, s w y → y = w

theorem cb_single_bot (w : V) : cb_single (⊥ : Setoid V) w := fun _ h => (h : w = _).symm

theorem cb_single_sup {s : Setoid V} {w a b : V} (hw : cb_single s w) (ha : a ≠ w) (hb : b ≠ w) :
    cb_single (s ⊔ pairS a b) w := by
  intro y h
  rcases (sup_pairS_rel s a b w y).1 h with h | ⟨h, _⟩ | ⟨h, _⟩
  · exact hw y h
  · exact absurd (hw a h) ha
  · exact absurd (hw b h) hb

theorem cb_sup_dead_rel {s : Setoid V} {w a x y : V} (hw : cb_single s w) (hx : x ≠ w) (hy : y ≠ w) :
    (s ⊔ pairS a w) x y ↔ s x y := by
  rw [sup_pairS_rel]
  constructor
  · rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
    · exact h
    · exact absurd (hw y h) hy
    · exact absurd (hw x (s.symm h)) hx
  · exact Or.inl

open Classical in
/-- `1` if `x` and `y` are in different classes. -/
def cb_sep (x y : V) (s : Setoid V) : ℝ := if s x y then 0 else 1

/-- Attaching a singleton that no later edge touches changes nothing. -/
theorem cb_perc_dead (th : ℝ) {x y w a : V} {E : List (V × V)} (s : Setoid V) (hw : cb_single s w)
    (hE : ∀ e ∈ E, e.1 ≠ w ∧ e.2 ≠ w) (hx : x ≠ w) (hy : y ≠ w) :
    cb_perc th E (s ⊔ pairS a w) (cb_sep x y) = cb_perc th E s (cb_sep x y) := by
  induction E generalizing s with
  | nil =>
    have key := cb_sup_dead_rel (a := a) hw hx hy
    simp only [cb_perc, cb_sep]
    by_cases h : s x y
    · simp [h, key.2 h]
    · simp [h, mt key.1 h]
  | cons e E ih =>
    have hE' : ∀ e ∈ E, e.1 ≠ w ∧ e.2 ≠ w := fun e he => hE e (List.mem_cons_of_mem _ he)
    obtain ⟨h1, h2⟩ := hE e List.mem_cons_self
    simp only [cb_perc]
    rw [sup_right_comm, ih _ (cb_single_sup hw h1 h2) hE', ih _ hw hE']

theorem cb_perc_sep_rel (th : ℝ) {x y : V} (E : List (V × V)) (s : Setoid V) (h : s x y) :
    cb_perc th E s (cb_sep x y) = 0 := by
  induction E generalizing s with
  | nil => simp [cb_perc, cb_sep, h]
  | cons e E ih =>
    simp only [cb_perc]
    rw [ih _ ((le_sup_left : s ≤ s ⊔ pairS e.1 e.2) h), ih _ h]
    ring

theorem cb_sup_pairS_trans (s : Setoid V) (a w b : V) :
    s ⊔ pairS a w ⊔ pairS w b = s ⊔ pairS a b ⊔ pairS a w := by
  have l1 : ∀ t u : Setoid V, t ≤ t ⊔ u := fun _ _ => le_sup_left
  have l2 : ∀ t u : Setoid V, u ≤ t ⊔ u := fun _ _ => le_sup_right
  have pr : ∀ c d : V, (pairS c d) c d := fun c d => pairS_le.1 le_rfl
  apply le_antisymm
  · refine sup_le (sup_le ((l1 _ _).trans (l1 _ _)) (l2 _ _)) (pairS_le.2 ?_)
    have h1 : (s ⊔ pairS a b ⊔ pairS a w) a w := l2 _ _ (pr a w)
    have h2 : (s ⊔ pairS a b ⊔ pairS a w) a b := ((l2 s _).trans (l1 _ _)) (pr a b)
    exact Setoid.trans' _ (Setoid.symm' _ h1) h2
  · refine sup_le (sup_le ((l1 _ _).trans (l1 _ _)) (pairS_le.2 ?_)) ((l2 s _).trans (l1 _ _))
    have h1 : (s ⊔ pairS a w ⊔ pairS w b) a w := ((l2 s _).trans (l1 _ _)) (pr a w)
    have h2 : (s ⊔ pairS a w ⊔ pairS w b) w b := l2 _ _ (pr w b)
    exact Setoid.trans' _ h1 h2

/-! ## A chain of bundles -/

/-- The bundles `j, …, j + d - 1` of a chain with vertices `v` and multiplicities `m`. -/
def cb_bundles (v : ℕ → V) (m : ℕ → ℕ) (j d : ℕ) : List (V × V) :=
  (List.range' j d).flatMap fun k => List.replicate (m k) (v k, v (k + 1))

theorem cb_perc_path (th : ℝ) {x y : V} (v : ℕ → V) (m : ℕ → ℕ) (rest : List (V × V)) (d : ℕ) :
    ∀ (j : ℕ) (s : Setoid V),
      (∀ i, j < i → i < j + d → ∀ k, j ≤ k → k ≤ j + d → v i = v k → i = k) →
      (∀ i, j < i → i < j + d → cb_single s (v i)) →
      (∀ i, j < i → i < j + d → x ≠ v i ∧ y ≠ v i ∧ ∀ e ∈ rest, e.1 ≠ v i ∧ e.2 ≠ v i) →
      cb_perc th (cb_bundles v m j d ++ rest) s (cb_sep x y) =
        (∏ k ∈ range d, (1 - th ^ m (j + k))) *
            cb_perc th rest (s ⊔ pairS (v j) (v (j + d))) (cb_sep x y) +
          (1 - ∏ k ∈ range d, (1 - th ^ m (j + k))) * cb_perc th rest s (cb_sep x y) := by
  induction d with
  | zero =>
    intro j s _ _ _
    simp [cb_bundles, sup_pairS_eq_self (s.refl (v j))]
  | succ d ih =>
    intro j s hv hs hr
    have hb : cb_bundles v m j (d + 1) =
        List.replicate (m j) (v j, v (j + 1)) ++ cb_bundles v m (j + 1) d := by
      simp [cb_bundles, List.range'_succ]
    rw [hb, List.append_assoc, cb_perc_bundle]
    by_cases hd : d = 0
    · subst hd
      simp [cb_bundles]
    set a := v j with ha
    set w := v (j + 1) with hw
    have hbe : v (j + (d + 1)) = v (j + 1 + d) := by rw [show j + 1 + d = j + (d + 1) by ring]
    rw [hbe]
    set b := v (j + 1 + d) with hb
    have haw : a ≠ w := fun h => by
      have := hv (j + 1) (by omega) (by omega) j le_rfl (by omega) h.symm
      omega
    have hbw : b ≠ w := fun h => by
      have := hv (j + 1) (by omega) (by omega) (j + 1 + d) (by omega) (by omega) h.symm
      omega
    have hv' : ∀ i, j + 1 < i → i < j + 1 + d → ∀ k, j + 1 ≤ k → k ≤ j + 1 + d → v i = v k → i = k :=
      fun i h1 h2 k h3 h4 he => hv i (by omega) (by omega) k (by omega) (by omega) he
    have hr' : ∀ i, j + 1 < i → i < j + 1 + d → x ≠ v i ∧ y ≠ v i ∧ ∀ e ∈ rest, e.1 ≠ v i ∧ e.2 ≠ v i :=
      fun i h1 h2 => hr i (by omega) (by omega)
    have hs1 : ∀ i, j + 1 < i → i < j + 1 + d → cb_single (s ⊔ pairS a w) (v i) := by
      intro i h1 h2
      refine cb_single_sup (hs i (by omega) (by omega)) (fun h => ?_) (fun h => ?_)
      · have := hv i (by omega) (by omega) j le_rfl (by omega) h.symm
        omega
      · have := hv i (by omega) (by omega) (j + 1) (by omega) (by omega) h.symm
        omega
    have hs2 : ∀ i, j + 1 < i → i < j + 1 + d → cb_single s (v i) :=
      fun i h1 h2 => hs i (by omega) (by omega)
    obtain ⟨hxw, hyw, hrw⟩ := hr (j + 1) (by omega) (by omega)
    have hdw : ∀ t : Setoid V, cb_single t w → ∀ c, cb_perc th rest (t ⊔ pairS c w) (cb_sep x y) =
        cb_perc th rest t (cb_sep x y) :=
      fun t ht c => cb_perc_dead th t ht hrw hxw hyw
    have hws := hs (j + 1) (by omega) (by omega)
    rw [ih (j + 1) _ hv' hs1 hr', ih (j + 1) _ hv' hs2 hr', cb_sup_pairS_trans,
      hdw _ (cb_single_sup hws haw hbw), hdw _ hws, cb_pairS_comm w b, hdw _ hws]
    have hprod : ∏ k ∈ range (d + 1), (1 - th ^ m (j + k)) =
        (1 - th ^ m j) * ∏ k ∈ range d, (1 - th ^ m (j + 1 + k)) := by
      rw [Finset.prod_range_succ', mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun k _ => by rw [show j + (k + 1) = j + 1 + k by ring]
    rw [hprod]
    ring

theorem cb_mem_bundles {v : ℕ → V} {m : ℕ → ℕ} {j d : ℕ} {e : V × V} (he : e ∈ cb_bundles v m j d) :
    ∃ k, j ≤ k ∧ k < j + d ∧ e = (v k, v (k + 1)) := by
  simp only [cb_bundles, List.mem_flatMap, List.mem_range', List.mem_replicate] at he
  obtain ⟨_, ⟨i, hi, rfl⟩, _, rfl⟩ := he
  exact ⟨j + i, by omega, by omega, by simp⟩

/-- `M` chains between `x` and `y` with disjoint interiors. -/
theorem cb_perc_chains (th : ℝ) {x y : V} (r : ℕ) (v : ℕ → ℕ → V) (m : ℕ → ℕ) (cs : List ℕ)
    (hcs : cs.Nodup) (h0 : ∀ c ∈ cs, v c 0 = x) (h1 : ∀ c ∈ cs, v c (r + 1) = y)
    (hinj : ∀ c ∈ cs, ∀ i, 0 < i → i ≤ r → ∀ c' ∈ cs, ∀ k, k ≤ r + 1 → v c i = v c' k →
      c = c' ∧ i = k)
    (s : Setoid V) (hs : ∀ c ∈ cs, ∀ i, 0 < i → i ≤ r → cb_single s (v c i)) :
    cb_perc th (cs.flatMap fun c => cb_bundles (v c) m 0 (r + 1)) s (cb_sep x y) =
      (1 - ∏ k ∈ range (r + 1), (1 - th ^ m k)) ^ cs.length * cb_sep x y s := by
  induction cs with
  | nil => simp [cb_perc]
  | cons c cs ih =>
    have hc := List.mem_cons_self (a := c) (l := cs)
    have hsub : ∀ c' ∈ cs, c' ∈ c :: cs := fun c' h => List.mem_cons_of_mem _ h
    have hnc : c ∉ cs := (List.nodup_cons.1 hcs).1
    rw [List.flatMap_cons]
    rw [cb_perc_path th (v c) m _ (r + 1) 0 s ?_ ?_ ?_]
    · rw [zero_add, h0 c hc, h1 c hc, cb_perc_sep_rel th _ _ ((le_sup_right : pairS x y ≤ s ⊔ pairS x y)
        (pairS_le.1 le_rfl)), ih (List.nodup_cons.1 hcs).2 (fun c' h => h0 c' (hsub c' h))
        (fun c' h => h1 c' (hsub c' h))
        (fun c' h i h1 h2 c'' h' k hk he => hinj c' (hsub c' h) i h1 h2 c'' (hsub c'' h') k hk he)
        (fun c' h => hs c' (hsub c' h))]
      simp only [zero_add, List.length_cons, pow_succ]
      ring
    · intro i h1 h2 k _ hk he
      exact (hinj c hc i h1 (by omega) c hc k (by omega) he).2
    · intro i h1 h2
      exact hs c hc i h1 (by omega)
    · intro i hi1 hi2
      refine ⟨fun h => ?_, fun h => ?_, fun e he => ?_⟩
      · have := (hinj c hc i hi1 (by omega) c hc 0 (by omega) (h.symm.trans (h0 c hc).symm)).2
        omega
      · have := (hinj c hc i hi1 (by omega) c hc (r + 1) le_rfl (h.symm.trans (h1 c hc).symm)).2
        omega
      · obtain ⟨c', hc', he'⟩ := List.mem_flatMap.1 he
        obtain ⟨k, _, hk, rfl⟩ := cb_mem_bundles he'
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := (hinj c hc i hi1 (by omega) c' (hsub c' hc') k (by omega) h.symm).1
          exact hnc (this ▸ hc')
        · have := (hinj c hc i hi1 (by omega) c' (hsub c' hc') (k + 1) (by omega) h.symm).1
          exact hnc (this ▸ hc')

end BlockEquilibration
