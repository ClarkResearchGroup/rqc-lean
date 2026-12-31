import Misc.Designs.Sharpenings.StrongAdditiveUniform.SiteLaw

/-!
# The light cones of a set of sites, gate by gate

We follow the light cones of the sites of `B` through a list of gates. The head of the list is the gate that acts first on the
operators, so it is the last gate of the circuit. A gate with exactly one end in the union of the cones adds its other end to every
cone that it meets, and both ends get a new depth. A gate with both ends in the union kills the cones that it meets.

## Main definitions

* `ConeSt`, `ConeSt.start`, `ConeSt.step`, `ConeSt.run`: the cones, the depth of every site and the dead sites of `B`;
* `ConeSt.bad`: the sites of `B` that are dead, have a large cone or have a cone with a site of small depth.

## Main results

* `ConeSt.Inv.run`: the cone of a site that is not dead is disjoint from the other cones.
-/

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign

variable {n : ℕ}

/-- The light cones of the sites, the depth of the sites in the cones, and the sites whose cone met another cone or itself. -/
structure ConeSt (n : ℕ) where
  /-- The light cone of a site. -/
  c : Fin n → Finset (Fin n)
  /-- The number of gates on the way to a site. -/
  d : Fin n → ℕ
  /-- The sites whose cone is given up. -/
  dead : Finset (Fin n)

namespace ConeSt

/-- No gates. -/
def start (n : ℕ) : ConeSt n := ⟨fun i => {i}, fun _ => 0, ∅⟩

/-- The union of the cones of the sites of `B`. -/
def cov (B : Finset (Fin n)) (σ : ConeSt n) : Finset (Fin n) := B.biUnion σ.c

/-- The gate `e` meets the cone of `i`. -/
def Meets (σ : ConeSt n) (e : Edge n) (i : Fin n) : Prop := e.1.1 ∈ σ.c i ∨ e.1.2 ∈ σ.c i

instance (σ : ConeSt n) (e : Edge n) (i : Fin n) : Decidable (σ.Meets e i) := inferInstanceAs (Decidable (_ ∨ _))

/-- One gate. -/
def step (B : Finset (Fin n)) (σ : ConeSt n) (e : Edge n) : ConeSt n where
  c i := if σ.Meets e i then insert e.1.1 (insert e.1.2 (σ.c i)) else σ.c i
  d v := if (v = e.1.1 ∨ v = e.1.2) ∧ ¬ (e.1.1 ∈ cov B σ ↔ e.1.2 ∈ cov B σ) then
      (if e.1.1 ∈ cov B σ then σ.d e.1.1 else σ.d e.1.2) + 1 else σ.d v
  dead := if e.1.1 ∈ cov B σ ∧ e.1.2 ∈ cov B σ then σ.dead ∪ B.filter fun i => σ.Meets e i else σ.dead

/-- A list of gates, the head first. -/
def run (B : Finset (Fin n)) (σ : ConeSt n) (l : List (Edge n)) : ConeSt n := l.foldl (step B) σ

/-- The sites of `B` that are dead, have a cone of more than `b` sites or have a cone with a site of depth less than `j`. -/
def bad (B : Finset (Fin n)) (j b : ℕ) (σ : ConeSt n) : Finset (Fin n) :=
  B.filter fun i => i ∈ σ.dead ∨ b < (σ.c i).card ∨ ∃ v ∈ σ.c i, σ.d v < j

/-- The cone of a site of `B` that is not dead is disjoint from the other cones. -/
def Inv (B : Finset (Fin n)) (σ : ConeSt n) : Prop :=
  ∀ i ∈ B, i ∉ σ.dead → ∀ j ∈ B, j ≠ i → Disjoint (σ.c i) (σ.c j)

theorem run_nil (B : Finset (Fin n)) (σ : ConeSt n) : run B σ [] = σ := rfl

theorem run_cons (B : Finset (Fin n)) (σ : ConeSt n) (e : Edge n) (l : List (Edge n)) :
    run B σ (e :: l) = run B (step B σ e) l := rfl

theorem mem_cov {B : Finset (Fin n)} {σ : ConeSt n} {i v : Fin n} (hi : i ∈ B) (hv : v ∈ σ.c i) : v ∈ cov B σ :=
  Finset.mem_biUnion.2 ⟨i, hi, hv⟩

theorem step_c_of_meets {B : Finset (Fin n)} {σ : ConeSt n} {e : Edge n} {i : Fin n} (h : σ.Meets e i) :
    (step B σ e).c i = insert e.1.1 (insert e.1.2 (σ.c i)) := ite_eq_left h

theorem step_c_of_not {B : Finset (Fin n)} {σ : ConeSt n} {e : Edge n} {i : Fin n} (h : ¬ σ.Meets e i) :
    (step B σ e).c i = σ.c i := ite_eq_right h

theorem subset_step (B : Finset (Fin n)) (σ : ConeSt n) (e : Edge n) (i : Fin n) : σ.c i ⊆ (step B σ e).c i := by
  by_cases h : σ.Meets e i
  · rw [step_c_of_meets h]
    exact fun v hv => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)
  · rw [step_c_of_not h]

theorem dead_subset_step (B : Finset (Fin n)) (σ : ConeSt n) (e : Edge n) : σ.dead ⊆ (step B σ e).dead := by
  unfold step
  dsimp only
  split_ifs
  · exact Finset.subset_union_left
  · exact Finset.Subset.refl _

theorem subset_run (B : Finset (Fin n)) (l : List (Edge n)) (σ : ConeSt n) (i : Fin n) : σ.c i ⊆ (run B σ l).c i := by
  induction l generalizing σ with
  | nil => exact Finset.Subset.refl _
  | cons e l ih => exact (subset_step B σ e i).trans (ih _)

theorem dead_subset_run (B : Finset (Fin n)) (l : List (Edge n)) (σ : ConeSt n) : σ.dead ⊆ (run B σ l).dead := by
  induction l generalizing σ with
  | nil => exact Finset.Subset.refl _
  | cons e l ih => exact (dead_subset_step B σ e).trans (ih _)

/-- A gate that meets the cone of a site which stays alive has exactly one end in the union of the cones. -/
theorem not_both {B : Finset (Fin n)} {σ : ConeSt n} {e : Edge n} {i : Fin n} (hi : i ∈ B) (hd : i ∉ (step B σ e).dead)
    (h : σ.Meets e i) : ¬ (e.1.1 ∈ cov B σ ∧ e.1.2 ∈ cov B σ) := by
  intro hb
  apply hd
  have e1 : (step B σ e).dead = σ.dead ∪ B.filter fun i => σ.Meets e i := ite_eq_left hb
  rw [e1]
  exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hi, h⟩)

/-- The two ends of a gate that meets the cone of a site which stays alive. -/
theorem exists_ends {B : Finset (Fin n)} {σ : ConeSt n} {e : Edge n} {i : Fin n} (hi : i ∈ B) (hd : i ∉ (step B σ e).dead)
    (h : σ.Meets e i) : ∃ a b : Fin n, (e.1 = (a, b) ∨ e.1 = (b, a)) ∧ a ∈ σ.c i ∧ b ∉ cov B σ ∧
      (step B σ e).c i = insert b (σ.c i) ∧ (step B σ e).d a = σ.d a + 1 ∧ (step B σ e).d b = σ.d a + 1 ∧
        ∀ v, v ≠ a → v ≠ b → (step B σ e).d v = σ.d v := by
  have hb := not_both hi hd h
  have hne : e.1.1 ≠ e.1.2 := e.2
  rcases h with h1 | h1
  · have c1 : e.1.1 ∈ cov B σ := mem_cov hi h1
    have c2 : e.1.2 ∉ cov B σ := fun c2 => hb ⟨c1, c2⟩
    refine ⟨e.1.1, e.1.2, Or.inl rfl, h1, c2, ?_, ?_, ?_, ?_⟩
    · rw [step_c_of_meets (Or.inl h1), Finset.insert_comm, Finset.insert_eq_of_mem h1]
    · simp [step, c1, c2]
    · simp [step, c1, c2]
    · intro v hv hv'
      simp [step, hv, hv']
  · have c1 : e.1.2 ∈ cov B σ := mem_cov hi h1
    have c2 : e.1.1 ∉ cov B σ := fun c2 => hb ⟨c2, c1⟩
    refine ⟨e.1.2, e.1.1, Or.inr rfl, h1, c2, ?_, ?_, ?_, ?_⟩
    · rw [step_c_of_meets (Or.inr h1), Finset.insert_eq_of_mem h1]
    · simp [step, c1, c2]
    · simp [step, c1, c2]
    · intro v hv hv'
      simp [step, hv, hv']

theorem inv_start (B : Finset (Fin n)) : Inv B (start n) := fun _ _ _ _ _ hj => Finset.disjoint_singleton.2 (Ne.symm hj)

theorem Inv.step {B : Finset (Fin n)} {σ : ConeSt n} (h : Inv B σ) (e : Edge n) : Inv B (step B σ e) := by
  intro i hi hd j hj hji
  have h0 := h i hi (fun h' => hd (dead_subset_step B σ e h')) j hj hji
  by_cases hm : σ.Meets e i
  · obtain ⟨a, b, he, ha, hb, hc, -⟩ := exists_ends hi hd hm
    have hb1 : b ∉ σ.c i := fun h' => hb (mem_cov hi h')
    have hb2 : b ∉ σ.c j := fun h' => hb (mem_cov hj h')
    have hj' : ¬ σ.Meets e j := by
      have ha2 : a ∉ σ.c j := Finset.disjoint_left.1 h0 ha
      rintro (h1 | h1)
      · rcases he with he | he <;> rw [he] at h1
        · exact ha2 h1
        · exact hb2 h1
      · rcases he with he | he <;> rw [he] at h1
        · exact hb2 h1
        · exact ha2 h1
    rw [hc, step_c_of_not hj']
    exact Finset.disjoint_insert_left.2 ⟨hb2, h0⟩
  · rw [step_c_of_not hm]
    by_cases hj' : σ.Meets e j
    · rw [step_c_of_meets hj']
      have h1 : e.1.1 ∉ σ.c i := fun h' => hm (Or.inl h')
      have h2 : e.1.2 ∉ σ.c i := fun h' => hm (Or.inr h')
      exact Finset.disjoint_insert_right.2 ⟨h1, Finset.disjoint_insert_right.2 ⟨h2, h0⟩⟩
    · rw [step_c_of_not hj']
      exact h0

theorem Inv.run {B : Finset (Fin n)} (l : List (Edge n)) {σ : ConeSt n} (h : Inv B σ) : Inv B (run B σ l) := by
  induction l generalizing σ with
  | nil => exact h
  | cons e l ih => exact ih (h.step e)

end ConeSt

end StrongKDesign.UnifAdd

end
