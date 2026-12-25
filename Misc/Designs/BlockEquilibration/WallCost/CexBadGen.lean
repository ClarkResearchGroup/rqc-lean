import Misc.Designs.BlockEquilibration.WallCostStatement
import Misc.Designs.BlockEquilibration.WallCost.CexBadPerc

/-!
# Proposition 8(b): the genealogy as percolation

Note 9(b) ("Genealogy"). For a list `D` of directed gates (`(u, v)`: `u` copies `v`) and a label map `l`,
`cb_gen D l` is the list of genealogy edges `(l u, l v)` (labels updated by `l ∘ relabel u v` after each gate) and
`cb_lab D l` the final labels.

## Main results

* `cb_fixValue_eq_perc`: `fixValue θ D (s.comap l) = cb_perc θ (cb_gen D l) s (numClasses (· .comap (cb_lab D l)) - 1)`:
  the process with fixed directions is percolation (edges open with probability `1 - θ`) on the genealogy;
* `cb_fixValue_busy`: gates `(u, v)` whose `u` already carries the label of `v`, or carries a label of its own, act
  deterministically (`fixValue θ (D ++ R) (⊥.comap l) = fixValue θ R (⊥.comap (cb_lab D l))`);
* `cb_gen_comp`, `cb_lab_comp`, `cb_busyOK_comp`: transport along an injective map of sites (from `Fin n` to `ℕ`);
* `cb_gen_append`, `cb_lab_append`, `cb_gen_fresh`, `cb_lab_fresh`: the genealogy of an appended list, and of a list
  whose first sites are never used again (`cb_fresh`);
* `cb_numClasses_two`: with final labels in `{a, b}`, `numClasses (s.comap L) - 1 = cb_sep a b s`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {α W : Type*} [DecidableEq α]

/-- The genealogy edges. -/
def cb_gen : List (α × α) → (α → W) → List (W × W)
  | [], _ => []
  | d :: D, l => (l d.1, l d.2) :: cb_gen D (l ∘ relabel d.1 d.2)

/-- The final labels. -/
def cb_lab : List (α × α) → (α → W) → α → W
  | [], l => l
  | d :: D, l => cb_lab D (l ∘ relabel d.1 d.2)

theorem cb_gen_append (D₁ D₂ : List (α × α)) (l : α → W) :
    cb_gen (D₁ ++ D₂) l = cb_gen D₁ l ++ cb_gen D₂ (cb_lab D₁ l) := by
  induction D₁ generalizing l with
  | nil => rfl
  | cons d D ih => simp [cb_gen, cb_lab, ih]

theorem cb_lab_append (D₁ D₂ : List (α × α)) (l : α → W) :
    cb_lab (D₁ ++ D₂) l = cb_lab D₂ (cb_lab D₁ l) := by
  induction D₁ generalizing l with
  | nil => rfl
  | cons d D ih => simp [cb_lab, ih]

theorem cb_relabel_comp {β : Type*} [DecidableEq β] {φ : α → β} (hφ : Function.Injective φ) (u v : α) :
    φ ∘ relabel u v = relabel (φ u) (φ v) ∘ φ := by
  funext x
  by_cases hx : x = u
  · subst hx
    simp [relabel]
  · have : φ x ≠ φ u := fun h => hx (hφ h)
    simp [relabel, Function.update, hx, this]

theorem cb_gen_comp {β : Type*} [DecidableEq β] {φ : α → β} (hφ : Function.Injective φ)
    (D : List (α × α)) (g : β → W) :
    cb_gen D (g ∘ φ) = cb_gen (D.map (Prod.map φ φ)) g := by
  induction D generalizing g with
  | nil => rfl
  | cons d D ih =>
    simp only [cb_gen, List.map_cons, Prod.map_fst, Prod.map_snd, Function.comp_apply]
    rw [Function.comp_assoc, cb_relabel_comp hφ, ← Function.comp_assoc, ih]

theorem cb_lab_comp {β : Type*} [DecidableEq β] {φ : α → β} (hφ : Function.Injective φ)
    (D : List (α × α)) (g : β → W) :
    cb_lab D (g ∘ φ) = cb_lab (D.map (Prod.map φ φ)) g ∘ φ := by
  induction D generalizing g with
  | nil => rfl
  | cons d D ih =>
    simp only [cb_lab, List.map_cons, Prod.map_fst, Prod.map_snd]
    rw [Function.comp_assoc, cb_relabel_comp hφ, ← Function.comp_assoc, ih]

/-! ## The process with fixed directions is percolation on the genealogy -/

variable {n : ℕ}

theorem cb_fixValue_eq_perc (th : ℝ) (D : List (Fin n × Fin n)) (l : Fin n → W) (s : Setoid W) :
    fixValue th D (s.comap l) =
      cb_perc th (cb_gen D l) s (fun s' => (numClasses (s'.comap (cb_lab D l)) : ℝ) - 1) := by
  induction D generalizing l s with
  | nil => rfl
  | cons d D ih =>
    obtain ⟨u, v⟩ := d
    have hcomap : (s ⊔ pairS (l u) (l v)).comap (l ∘ relabel u v) = s.comap l ⊔ pairS u v := by
      rw [Setoid.comap_comp, comap_sup_pairS]
      exact moveS_sup_pairS _ u v
    have hm : moveTo (s.comap l) u v = s.comap (l ∘ relabel u v) := rfl
    simp only [fixValue, cb_gen, cb_lab, cb_perc]
    rw [hm, ih, joinPair_eq_pairS', ← hcomap, ih]
where
  joinPair_eq_pairS' (a b : Fin n) : joinPair a b = pairS a b := rfl

/-- The condition for a deterministic gate: `u` already has the label of `v`, or no other site has the label
of `u`. -/
def cb_busyOK : List (α × α) → (α → W) → Prop
  | [], _ => True
  | d :: D, l => (l d.1 = l d.2 ∨ ∀ y, l y = l d.1 → y = d.1) ∧ cb_busyOK D (l ∘ relabel d.1 d.2)

theorem cb_busyOK_append {D₁ D₂ : List (α × α)} {l : α → W} (h₁ : cb_busyOK D₁ l)
    (h₂ : cb_busyOK D₂ (cb_lab D₁ l)) : cb_busyOK (D₁ ++ D₂) l := by
  induction D₁ generalizing l with
  | nil => exact h₂
  | cons d D ih => exact ⟨h₁.1, ih h₁.2 h₂⟩

theorem cb_busyOK_comp {β : Type*} [DecidableEq β] {φ : α → β} (hφ : Function.Injective φ)
    {D : List (α × α)} {g : β → W} (h : cb_busyOK (D.map (Prod.map φ φ)) g) : cb_busyOK D (g ∘ φ) := by
  induction D generalizing g with
  | nil => trivial
  | cons d D ih =>
    simp only [cb_busyOK, List.map_cons, Prod.map_fst, Prod.map_snd] at h
    refine ⟨?_, ?_⟩
    · rcases h.1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr fun y hy => hφ (h1 (φ y) hy)
    · rw [Function.comp_assoc, cb_relabel_comp hφ, ← Function.comp_assoc]
      exact ih h.2

theorem cb_fixValue_busy_cons (th : ℝ) (u v : Fin n) (D : List (Fin n × Fin n)) (l : Fin n → W)
    (h : l u = l v ∨ ∀ y, l y = l u → y = u) :
    fixValue th ((u, v) :: D) ((⊥ : Setoid W).comap l) =
      fixValue th D ((⊥ : Setoid W).comap (l ∘ relabel u v)) := by
  rcases h with h | h
  · have hl : l ∘ relabel u v = l := by
      funext x
      by_cases hx : x = u
      · subst hx; simp [relabel, h]
      · simp [relabel, Function.update, hx]
    have hrel : ((⊥ : Setoid W).comap l) u v := by
      rw [Setoid.comap_rel]; exact h
    simp only [fixValue]
    rw [hl, joinPair, ← pairS, sup_pairS_eq_self hrel]
    have : moveTo ((⊥ : Setoid W).comap l) u v = (⊥ : Setoid W).comap l := moveS_eq_self hrel
    rw [this]
    ring
  · have huv : l v ≠ l u ∨ v = u := by
      by_cases hv : v = u
      · exact Or.inr hv
      · exact Or.inl fun e => hv (h v e)
    have hsup : (⊥ : Setoid W).comap l ⊔ pairS u v = (⊥ : Setoid W).comap (l ∘ relabel u v) := by
      have hcomap : (⊥ ⊔ pairS (l u) (l v)).comap (l ∘ relabel u v) =
          (⊥ : Setoid W).comap l ⊔ pairS u v := by
        rw [Setoid.comap_comp, comap_sup_pairS]
        exact moveS_sup_pairS _ u v
      rw [← hcomap, bot_sup_eq]
      ext x y
      simp only [Setoid.comap_rel]
      have hb := sup_pairS_rel (⊥ : Setoid W) (l u) (l v) ((l ∘ relabel u v) x) ((l ∘ relabel u v) y)
      rw [bot_sup_eq] at hb
      rw [hb]
      have hne : ∀ z, (l ∘ relabel u v) z ≠ l u ∨ v = u := by
        intro z
        rcases huv with huv | huv
        · left
          by_cases hz : z = u
          · subst hz; simp [relabel, huv]
          · simp only [Function.comp_apply, relabel, Function.update, hz, dite_false, id]
            exact fun e => hz (h z e)
        · exact Or.inr huv
      constructor
      · rintro (e | ⟨e1, e2⟩ | ⟨e1, e2⟩)
        · exact e
        · rcases hne x with hx | hx
          · exact absurd (e1 : _ = _) hx
          · subst hx; exact (e1 : _ = _).trans (e2 : _ = _)
        · rcases hne y with hy | hy
          · exact absurd (e2 : _ = _).symm hy
          · subst hy; exact (e1 : _ = _).trans (e2 : _ = _)
      · exact Or.inl
    simp only [fixValue]
    rw [show joinPair u v = pairS u v from rfl, hsup]
    have : moveTo ((⊥ : Setoid W).comap l) u v = (⊥ : Setoid W).comap (l ∘ relabel u v) := rfl
    rw [this]
    ring

theorem cb_fixValue_busy (th : ℝ) (D R : List (Fin n × Fin n)) (l : Fin n → W) (h : cb_busyOK D l) :
    fixValue th (D ++ R) ((⊥ : Setoid W).comap l) = fixValue th R ((⊥ : Setoid W).comap (cb_lab D l)) := by
  induction D generalizing l with
  | nil => rfl
  | cons d D ih =>
    obtain ⟨u, v⟩ := d
    rw [List.cons_append, cb_fixValue_busy_cons th u v _ l h.1, ih _ h.2]
    rfl

/-! ## Gates whose first sites are not used again -/

/-- No first site of a gate occurs in a later gate. -/
def cb_fresh : List (α × α) → Prop
  | [] => True
  | d :: D => (∀ e ∈ D, e.1 ≠ d.1 ∧ e.2 ≠ d.1) ∧ cb_fresh D

/-- The site `x` is moved to by the gates: the second site of the first gate whose first site is `x`. -/
def cb_look : List (α × α) → α → α
  | [], x => x
  | d :: D, x => if x = d.1 then d.2 else cb_look D x

theorem cb_look_of_not_mem {D : List (α × α)} {x : α} (h : ∀ e ∈ D, e.1 ≠ x) : cb_look D x = x := by
  induction D with
  | nil => rfl
  | cons d D ih =>
    have hne : ¬ x = d.1 := fun e => h d List.mem_cons_self e.symm
    simp only [cb_look, hne, ↓reduceIte]
    exact ih fun e he => h e (List.mem_cons_of_mem _ he)

theorem cb_look_mem {D : List (α × α)} {x : α} : cb_look D x = x ∨ ∃ e ∈ D, cb_look D x = e.2 := by
  induction D with
  | nil => exact Or.inl rfl
  | cons d D ih =>
    simp only [cb_look]
    split_ifs
    · exact Or.inr ⟨d, List.mem_cons_self, rfl⟩
    · rcases ih with h | ⟨e, he, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, h⟩

theorem cb_lab_fresh {D : List (α × α)} (h : cb_fresh D) (l : α → W) : cb_lab D l = l ∘ cb_look D := by
  induction D generalizing l with
  | nil => rfl
  | cons d D ih =>
    simp only [cb_lab]
    rw [ih h.2]
    funext x
    simp only [Function.comp_apply, cb_look]
    by_cases hx : x = d.1
    · subst hx
      simp only [↓reduceIte]
      rw [cb_look_of_not_mem fun e he => (h.1 e he).1]
      simp [relabel]
    · simp only [hx, ↓reduceIte]
      have : cb_look D x ≠ d.1 := by
        rcases cb_look_mem (D := D) (x := x) with e | ⟨e, he, e'⟩
        · rw [e]; exact hx
        · rw [e']; exact (h.1 e he).2
      simp [relabel, Function.update, this]

theorem cb_gen_fresh {D : List (α × α)} (h : cb_fresh D) (l : α → W) :
    cb_gen D l = D.map fun d => (l d.1, l d.2) := by
  induction D generalizing l with
  | nil => rfl
  | cons d D ih =>
    simp only [cb_gen, List.map_cons]
    rw [ih h.2]
    congr 1
    refine List.map_congr_left fun e he => ?_
    obtain ⟨h1, h2⟩ := h.1 e he
    simp [relabel, Function.update, h1, h2]

/-! ## Stars and busy phases -/

theorem cb_lab_of_not_first {D : List (α × α)} {x : α} (h : ∀ d ∈ D, d.1 ≠ x) (l : α → W) :
    cb_lab D l x = l x := by
  induction D generalizing l with
  | nil => rfl
  | cons d D ih =>
    simp only [cb_lab]
    rw [ih (fun e he => h e (List.mem_cons_of_mem _ he))]
    have : x ≠ d.1 := fun e => h d List.mem_cons_self e.symm
    simp [relabel, Function.update, this]

/-- Gates inside a class: labels unchanged, edges are self-loops. -/
theorem cb_lab_loops {D : List (α × α)} {l : α → W} (h : ∀ d ∈ D, l d.1 = l d.2) :
    cb_lab D l = l ∧ (∀ e ∈ cb_gen D l, e.1 = e.2) ∧ cb_busyOK D l := by
  induction D with
  | nil => exact ⟨rfl, fun e he => by simp [cb_gen] at he, trivial⟩
  | cons d D ih =>
    have hl : l ∘ relabel d.1 d.2 = l := by
      funext x
      by_cases hx : x = d.1
      · subst hx; simp [relabel, h d List.mem_cons_self]
      · simp [relabel, Function.update, hx]
    obtain ⟨h1, h2, h3⟩ := ih fun e he => h e (List.mem_cons_of_mem _ he)
    refine ⟨by simp only [cb_lab, hl, h1], ?_, Or.inl (h d List.mem_cons_self), by rw [hl]; exact h3⟩
    simp only [cb_gen, hl, List.mem_cons]
    rintro e (rfl | he)
    · exact h d List.mem_cons_self
    · exact h2 e he

omit [DecidableEq α] in
theorem cb_fresh_star {P : List α} {b : α} (hP : P.Nodup) (hb : b ∉ P) :
    cb_fresh (P.map fun z => (z, b)) := by
  induction P with
  | nil => trivial
  | cons z P ih =>
    obtain ⟨hz, hP'⟩ := List.nodup_cons.1 hP
    have hbz : b ≠ z := fun e => hb (e ▸ List.mem_cons_self)
    refine ⟨?_, ih hP' fun h => hb (List.mem_cons_of_mem _ h)⟩
    intro e he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
    exact ⟨fun e => hz (by simp only at e; exact e ▸ hy), hbz⟩

theorem cb_look_star (P : List α) (b x : α) :
    cb_look (P.map fun z => (z, b)) x = if x ∈ P then b else x := by
  induction P with
  | nil => simp [cb_look]
  | cons z P ih =>
    simp only [List.map_cons, cb_look, ih, List.mem_cons]
    by_cases hx : x = z <;> simp [hx]

theorem cb_lab_star {P : List α} {b : α} (hP : P.Nodup) (hb : b ∉ P) (l : α → W) :
    cb_lab (P.map fun z => (z, b)) l = fun x => if x ∈ P then l b else l x := by
  rw [cb_lab_fresh (cb_fresh_star hP hb)]
  funext x
  simp only [Function.comp_apply, cb_look_star]
  split_ifs <;> rfl

theorem cb_gen_star {P : List α} {b : α} (hP : P.Nodup) (hb : b ∉ P) (l : α → W) :
    cb_gen (P.map fun z => (z, b)) l = P.map fun z => (l z, l b) := by
  rw [cb_gen_fresh (cb_fresh_star hP hb), List.map_map]
  rfl

theorem cb_busyOK_star {P : List α} {b : α} (hP : P.Nodup) (hb : b ∉ P) (l : α → W)
    (h : ∀ z ∈ P, ∀ y, l y = l z → y = z) : cb_busyOK (P.map fun z => (z, b)) l := by
  induction P generalizing l with
  | nil => trivial
  | cons z P ih =>
    obtain ⟨hz, hP'⟩ := List.nodup_cons.1 hP
    refine ⟨Or.inr (h z List.mem_cons_self), ih hP' (fun h' => hb (List.mem_cons_of_mem _ h')) _ ?_⟩
    intro z' hz' y hy
    have hzz : z' ≠ z := fun e => hz (e ▸ hz')
    have hbz' : b ≠ z' := fun e => hb (e ▸ List.mem_cons_of_mem _ hz')
    simp only [Function.comp_apply, relabel, Function.update, hzz, dite_false, id] at hy
    by_cases hyz : y = z
    · subst hyz
      simp only [dite_true] at hy
      exact absurd (h z' (List.mem_cons_of_mem _ hz') b hy) hbz'
    · simp only [hyz, dite_false] at hy
      exact h z' (List.mem_cons_of_mem _ hz') y hy

/-- The busy phase (`busyPairs Q Z h` of the statement file, for any type of sites): labels. -/
theorem cb_busy_lab (Q : ℕ) (hQ : 1 ≤ Q) (Z : List α) (h : α) (hZ : (Z.filter (· ≠ h)).Nodup)
    (l : α → W) :
    cb_lab (List.replicate Q ((Z.filter (· ≠ h)).map fun z => (z, h))).flatten l = fun x => if x ∈ Z.filter (· ≠ h) then l h else l x := by
  obtain ⟨q, rfl⟩ : ∃ q, Q = q + 1 := ⟨Q - 1, by omega⟩
  clear hQ
  have hb : h ∉ Z.filter (· ≠ h) := by simp
  rw [List.replicate_succ, List.flatten_cons, cb_lab_append, cb_lab_star hZ hb]
  set l' : α → W := fun x => if x ∈ Z.filter (· ≠ h) then l h else l x
  have hl' : ∀ d ∈ (Z.filter (· ≠ h)).map (fun z => (z, h)), l' d.1 = l' d.2 := by
    intro d hd
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hd
    simp only [l', hz, hb, ↓reduceIte]
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [List.replicate_succ, List.flatten_cons, cb_lab_append, (cb_lab_loops hl').1, ih]

/-- The busy phase: genealogy edges, the star of the first repetition followed by self-loops. -/
theorem cb_busy_gen (Q : ℕ) (hQ : 1 ≤ Q) (Z : List α) (h : α) (hZ : (Z.filter (· ≠ h)).Nodup)
    (l : α → W) : ∃ L, cb_gen (List.replicate Q ((Z.filter (· ≠ h)).map fun z => (z, h))).flatten l = (Z.filter (· ≠ h)).map (fun z => (l z, l h)) ++ L ∧
      ∀ e ∈ L, e.1 = e.2 := by
  obtain ⟨q, rfl⟩ : ∃ q, Q = q + 1 := ⟨Q - 1, by omega⟩
  clear hQ
  have hb : h ∉ Z.filter (· ≠ h) := by simp
  rw [List.replicate_succ, List.flatten_cons, cb_gen_append, cb_gen_star hZ hb]
  refine ⟨_, rfl, ?_⟩
  · rw [cb_lab_star hZ hb]
    set l' : α → W := fun x => if x ∈ Z.filter (· ≠ h) then l h else l x
    have hl' : ∀ d ∈ (Z.filter (· ≠ h)).map (fun z => (z, h)), l' d.1 = l' d.2 := by
      intro d hd
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hd
      simp only [l', hz, hb, ↓reduceIte]
    induction q with
    | zero => simp [cb_gen]
    | succ q ih =>
      rw [List.replicate_succ, List.flatten_cons, cb_gen_append, (cb_lab_loops hl').1]
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact (cb_lab_loops hl').2.1 e he
      · exact ih e he

theorem cb_busy_ok (Q : ℕ) (hQ : 1 ≤ Q) (Z : List α) (h : α) (hZ : (Z.filter (· ≠ h)).Nodup)
    (l : α → W) (hl : ∀ z ∈ Z.filter (· ≠ h), ∀ y, l y = l z → y = z) :
    cb_busyOK (List.replicate Q ((Z.filter (· ≠ h)).map fun z => (z, h))).flatten l := by
  obtain ⟨q, rfl⟩ : ∃ q, Q = q + 1 := ⟨Q - 1, by omega⟩
  clear hQ
  have hb : h ∉ Z.filter (· ≠ h) := by simp
  rw [List.replicate_succ, List.flatten_cons]
  refine cb_busyOK_append (cb_busyOK_star hZ hb l hl) ?_
  rw [cb_lab_star hZ hb]
  set l' : α → W := fun x => if x ∈ Z.filter (· ≠ h) then l h else l x
  have hl' : ∀ d ∈ (Z.filter (· ≠ h)).map (fun z => (z, h)), l' d.1 = l' d.2 := by
    intro d hd
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hd
    simp only [l', hz, hb, ↓reduceIte]
  induction q with
  | zero => trivial
  | succ q ih =>
    rw [List.replicate_succ, List.flatten_cons]
    exact cb_busyOK_append (cb_lab_loops hl').2.2 (by rw [(cb_lab_loops hl').1]; exact ih)

/-! ## The final count -/

theorem cb_numClasses_two {L : Fin n → W} {a b : W} (hL : ∀ x, L x = a ∨ L x = b)
    {xa xb : Fin n} (ha : L xa = a) (hb : L xb = b) (s : Setoid W) :
    (numClasses (s.comap L) : ℝ) - 1 = cb_sep a b s := by
  have : Nonempty (Fin n) := ⟨xa⟩
  have hx : ∀ x, s.comap L x xa ∨ s.comap L x xb := by
    intro x
    simp only [Setoid.comap_rel, ha, hb]
    rcases hL x with h | h <;> rw [h]
    · exact Or.inl (s.refl a)
    · exact Or.inr (s.refl b)
  by_cases h : s a b
  · have htop : s.comap L = ⊤ := by
      refine eq_top_iff.2 fun x y _ => ?_
      simp only [Setoid.comap_rel]
      rcases hL x with hx | hx <;> rcases hL y with hy | hy <;> rw [hx, hy] <;>
        first | exact s.refl _ | exact h | exact s.symm h
    simp [cb_sep, h, htop, numClasses_top]
  · have hn : ¬ s.comap L xa xb := by
      simp only [Setoid.comap_rel, ha, hb]; exact h
    have htop : s.comap L ⊔ pairS xa xb = ⊤ := by
      refine eq_top_iff.2 fun x y _ => ?_
      have hab' : (s.comap L ⊔ pairS xa xb) xa xb :=
        (le_sup_right : pairS xa xb ≤ s.comap L ⊔ pairS xa xb) (pairS_le.1 le_rfl)
      have hle : s.comap L ≤ s.comap L ⊔ pairS xa xb := le_sup_left
      have hx' : ∀ x, (s.comap L ⊔ pairS xa xb) x xa := by
        intro x
        rcases hx x with h | h
        · exact hle h
        · exact Setoid.trans' _ (hle h) (Setoid.symm' _ hab')
      exact Setoid.trans' _ (hx' x) (Setoid.symm' _ (hx' y))
    have := numClasses_sup_pairS_of_not_rel hn
    rw [htop, numClasses_top] at this
    have h2 : numClasses (s.comap L) = 2 := by omega
    simp [cb_sep, h, h2]
    norm_num

end BlockEquilibration
