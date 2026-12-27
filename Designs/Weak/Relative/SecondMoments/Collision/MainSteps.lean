import Designs.Weak.Relative.SecondMoments.Collision.BlockProducts
import Designs.Weak.Relative.SecondMoments.Collision.Cone
import Designs.Weak.Relative.SecondMoments.Collision.UnitAverage

/-!
# From mixtures of unit states to coefficients of sets

Step 7 of the plan, first half: everything between the expansion of a unit state along a path and a sum over sets of
sites.

* `runs_pairwise`, `runs_nonempty`, `exists_run`, `misfitTotal_runs`: the maximal runs of a coloured list of disjoint
  blocks are disjoint, not empty, cover the blocks and have the same number of misfits as the blocks.
* `abs_act_unitState_sub_le`: after any schedule, a unit state differs from the Haar density by at most
  `2 κⁿ ∑_B W(B) (e_B at plus)`, where `W(B)` is the weight of the colourings of the units, `κ = 1/(1 - q⁻²)`.
* `abs_act_unitState_sub_le_average`: the same with the average over the choice of one site per unit, `colourWeight`.
* `parity_of_mixture`: if a mixture of unit states vanishes on the labels of the other parity, every unit state with
  positive weight has the parity of the mixture.
* `abs_act_mixture_sub_le`: the bound for a mixture of unit states.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision.MainSteps

variable {n : ℕ} {q : ℝ}

/-! ## Runs -/

theorem runs_nil : runs ([] : List (Bool × Finset (Fin n))) = [] := rfl

theorem runs_cons_nil {p : Bool × Finset (Fin n)} {L : List (Bool × Finset (Fin n))} (h : runs L = []) :
    runs (p :: L) = [p] := by
  first
    | (simp only [runs, h]; done)
    | (rw [runs, h]; done)
    | simp [runs, h]

theorem runs_cons_same {p p' : Bool × Finset (Fin n)} {L L' : List (Bool × Finset (Fin n))} (h : runs L = p' :: L')
    (hc : p.1 = p'.1) : runs (p :: L) = (p.1, p.2 ∪ p'.2) :: L' := by
  first
    | (simp only [runs, h]; exact ite_eq_left hc)
    | (rw [runs, h]; exact ite_eq_left hc)
    | simp [runs, h, hc]

theorem runs_cons_ne {p p' : Bool × Finset (Fin n)} {L L' : List (Bool × Finset (Fin n))} (h : runs L = p' :: L')
    (hc : p.1 ≠ p'.1) : runs (p :: L) = p :: p' :: L' := by
  first
    | (simp only [runs, h]; exact ite_eq_right hc)
    | (rw [runs, h]; exact ite_eq_right hc)
    | simp [runs, h, hc]

/-- The three ways in which a block is added in front of a list. -/
theorem runs_cons_cases (p : Bool × Finset (Fin n)) (L : List (Bool × Finset (Fin n))) :
    (runs L = [] ∧ runs (p :: L) = [p]) ∨
      (∃ (p' : Bool × Finset (Fin n)) (L' : List (Bool × Finset (Fin n))), runs L = p' :: L' ∧ p.1 = p'.1 ∧
        runs (p :: L) = (p.1, p.2 ∪ p'.2) :: L') ∨
      ∃ (p' : Bool × Finset (Fin n)) (L' : List (Bool × Finset (Fin n))), runs L = p' :: L' ∧ p.1 ≠ p'.1 ∧
        runs (p :: L) = p :: p' :: L' := by
  have key : ∀ M : List (Bool × Finset (Fin n)), M = [] ∨ ∃ p' L', M = p' :: L' := by
    intro M
    cases M with
    | nil => exact Or.inl rfl
    | cons a b => exact Or.inr ⟨a, b, rfl⟩
  rcases key (runs L) with h | ⟨p', L', h⟩
  · exact Or.inl ⟨h, runs_cons_nil h⟩
  · by_cases hc : p.1 = p'.1
    · exact Or.inr (Or.inl ⟨p', L', h, hc, runs_cons_same h hc⟩)
    · exact Or.inr (Or.inr ⟨p', L', h, hc, runs_cons_ne h hc⟩)

/-- Every site of a run lies in one of the blocks. -/
theorem exists_block (L : List (Bool × Finset (Fin n))) : ∀ p ∈ runs L, ∀ i ∈ p.2, ∃ p' ∈ L, i ∈ p'.2 := by
  induction L with
  | nil =>
    intro p hp
    rw [runs_nil] at hp
    cases hp
  | cons r L ih =>
    intro p hp i hi
    have hr : r ∈ r :: L := List.mem_cons.2 (Or.inl rfl)
    have up : (∃ p' ∈ L, i ∈ p'.2) → ∃ p' ∈ r :: L, i ∈ p'.2 := fun ⟨p', h1, h2⟩ =>
      ⟨p', List.mem_cons.2 (Or.inr h1), h2⟩
    rcases runs_cons_cases r L with ⟨_, h⟩ | ⟨p', L', h0, _, h⟩ | ⟨p', L', h0, _, h⟩
    · rw [h] at hp
      rw [List.mem_singleton.1 hp] at hi
      exact ⟨r, hr, hi⟩
    · rw [h] at hp
      rcases List.mem_cons.1 hp with h1 | h1
      · rw [h1] at hi
        rcases Finset.mem_union.1 hi with h2 | h2
        · exact ⟨r, hr, h2⟩
        · exact up (ih p' (by rw [h0]; exact List.mem_cons.2 (Or.inl rfl)) i h2)
      · exact up (ih p (by rw [h0]; exact List.mem_cons.2 (Or.inr h1)) i hi)
    · rw [h] at hp
      rcases List.mem_cons.1 hp with h1 | h1
      · rw [h1] at hi
        exact ⟨r, hr, hi⟩
      · exact up (ih p (by rw [h0]; exact h1) i hi)

/-- Every block is contained in a run of its colour. -/
theorem exists_run (L : List (Bool × Finset (Fin n))) :
    ∀ p ∈ L, ∃ p' ∈ runs L, p'.1 = p.1 ∧ ∀ i ∈ p.2, i ∈ p'.2 := by
  induction L with
  | nil =>
    intro p hp
    cases hp
  | cons r L ih =>
    intro p hp
    rcases runs_cons_cases r L with ⟨h0, h⟩ | ⟨p', L', h0, hc, h⟩ | ⟨p', L', h0, _, h⟩
    · rcases List.mem_cons.1 hp with h1 | h1
      · exact ⟨r, by rw [h]; exact List.mem_cons.2 (Or.inl rfl), (congrArg Prod.fst h1).symm,
          fun i hi => by rw [h1] at hi; exact hi⟩
      · obtain ⟨s, hs, _⟩ := ih p h1
        rw [h0] at hs
        cases hs
    · have hmem : (r.1, r.2 ∪ p'.2) ∈ runs (r :: L) := by
        rw [h]
        exact List.mem_cons.2 (Or.inl rfl)
      rcases List.mem_cons.1 hp with h1 | h1
      · refine ⟨(r.1, r.2 ∪ p'.2), hmem, (congrArg Prod.fst h1).symm, fun i hi => ?_⟩
        rw [h1] at hi
        exact Finset.mem_union_left _ hi
      · obtain ⟨s, hs, hs1, hs2⟩ := ih p h1
        rw [h0] at hs
        rcases List.mem_cons.1 hs with h2 | h2
        · refine ⟨(r.1, r.2 ∪ p'.2), hmem, ?_, fun i hi => ?_⟩
          · rw [h2] at hs1
            exact hc.trans hs1
          · have h3 := hs2 i hi
            rw [h2] at h3
            exact Finset.mem_union_right _ h3
        · exact ⟨s, by rw [h]; exact List.mem_cons.2 (Or.inr h2), hs1, hs2⟩
    · rcases List.mem_cons.1 hp with h1 | h1
      · exact ⟨r, by rw [h]; exact List.mem_cons.2 (Or.inl rfl), (congrArg Prod.fst h1).symm,
          fun i hi => by rw [h1] at hi; exact hi⟩
      · obtain ⟨s, hs, hs1, hs2⟩ := ih p h1
        rw [h0] at hs
        exact ⟨s, by rw [h]; exact List.mem_cons.2 (Or.inr hs), hs1, hs2⟩

theorem runs_nonempty (L : List (Bool × Finset (Fin n))) (hL : ∀ p ∈ L, p.2.Nonempty) :
    ∀ p ∈ runs L, p.2.Nonempty := by
  induction L with
  | nil =>
    intro p hp
    rw [runs_nil] at hp
    cases hp
  | cons r L ih =>
    intro p hp
    have hr : r.2.Nonempty := hL r (List.mem_cons.2 (Or.inl rfl))
    have ih' := ih fun s hs => hL s (List.mem_cons.2 (Or.inr hs))
    rcases runs_cons_cases r L with ⟨_, h⟩ | ⟨p', L', h0, _, h⟩ | ⟨p', L', h0, _, h⟩
    · rw [h] at hp
      rw [List.mem_singleton.1 hp]
      exact hr
    · rw [h] at hp
      rcases List.mem_cons.1 hp with h1 | h1
      · rw [h1]
        obtain ⟨i, hi⟩ := hr
        exact ⟨i, Finset.mem_union_left _ hi⟩
      · exact ih' p (by rw [h0]; exact List.mem_cons.2 (Or.inr h1))
    · rw [h] at hp
      rcases List.mem_cons.1 hp with h1 | h1
      · rw [h1]
        exact hr
      · exact ih' p (by rw [h0]; exact h1)

/-- The blocks of a coloured list are disjoint. -/
def DisjointBlocks (L : List (Bool × Finset (Fin n))) : Prop := L.Pairwise fun p p' => Disjoint p.2 p'.2

theorem disjoint_runs {r : Bool × Finset (Fin n)} {L : List (Bool × Finset (Fin n))}
    (h : ∀ p ∈ L, Disjoint r.2 p.2) : ∀ s ∈ runs L, Disjoint r.2 s.2 := by
  intro s hs
  refine Finset.disjoint_left.2 fun i hi hi' => ?_
  obtain ⟨p, hp, hip⟩ := exists_block L s hs i hi'
  exact Finset.disjoint_left.1 (h p hp) hi hip

theorem runs_pairwise (L : List (Bool × Finset (Fin n))) (hL : DisjointBlocks L) : DisjointBlocks (runs L) := by
  induction L with
  | nil =>
    rw [runs_nil]
    exact List.Pairwise.nil
  | cons r L ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hL
    have h3 : DisjointBlocks (runs L) := ih h2
    have h4 := disjoint_runs h1
    rcases runs_cons_cases r L with ⟨_, h⟩ | ⟨p', L', h0, _, h⟩ | ⟨p', L', h0, _, h⟩
    · rw [h]
      exact List.pairwise_singleton _ _
    · rw [h]
      rw [h0] at h3 h4
      obtain ⟨h5, h6⟩ := List.pairwise_cons.1 h3
      refine List.pairwise_cons.2 ⟨fun s hs => ?_, h6⟩
      exact Finset.disjoint_union_left.2 ⟨h4 s (List.mem_cons.2 (Or.inr hs)), h5 s hs⟩
    · rw [h]
      rw [h0] at h3 h4
      exact List.pairwise_cons.2 ⟨h4, h3⟩

/-- The number of sites whose membership in `B` is not the colour of their block. -/
def misfitTotal (B : Finset (Fin n)) (L : List (Bool × Finset (Fin n))) : ℕ :=
  (L.map fun p => misfits B p.2 p.1).sum

theorem misfitTotal_cons (B : Finset (Fin n)) (p : Bool × Finset (Fin n)) (L : List (Bool × Finset (Fin n))) :
    misfitTotal B (p :: L) = misfits B p.2 p.1 + misfitTotal B L := by
  unfold misfitTotal
  rw [List.map_cons, List.sum_cons]

theorem misfits_union_eq (B : Finset (Fin n)) {R R' : Finset (Fin n)} (h : Disjoint R R') (c : Bool) :
    misfits B (R ∪ R') c = misfits B R c + misfits B R' c := by
  have h1 : Disjoint (R.filter fun i => ¬(i ∈ B ↔ c = true)) (R'.filter fun i => ¬(i ∈ B ↔ c = true)) :=
    Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) h)
  unfold misfits
  rw [Finset.filter_union, Finset.card_union_of_disjoint h1]

theorem misfitTotal_runs (B : Finset (Fin n)) (L : List (Bool × Finset (Fin n))) (hL : DisjointBlocks L) :
    misfitTotal B (runs L) = misfitTotal B L := by
  induction L with
  | nil => rw [runs_nil]
  | cons r L ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hL
    have ih' : misfitTotal B (runs L) = misfitTotal B L := ih h2
    rcases runs_cons_cases r L with ⟨h0, h⟩ | ⟨p', L', h0, hc, h⟩ | ⟨p', L', h0, _, h⟩
    · rw [h, misfitTotal_cons B r L, ← ih', h0, misfitTotal_cons B r []]
    · have h4 := disjoint_runs h1
      rw [h0] at h4
      have hd : Disjoint r.2 p'.2 := h4 p' (List.mem_cons.2 (Or.inl rfl))
      have e1 : misfitTotal B (runs (r :: L)) = misfits B (r.2 ∪ p'.2) r.1 + misfitTotal B L' := by
        rw [h]
        exact misfitTotal_cons B (r.1, r.2 ∪ p'.2) L'
      have e2 : misfitTotal B (r :: L) = misfits B r.2 r.1 + (misfits B p'.2 r.1 + misfitTotal B L') := by
        rw [misfitTotal_cons B r L, ← ih', h0, misfitTotal_cons B p' L', hc]
      rw [e1, e2, misfits_union_eq B hd, Nat.add_assoc]
    · rw [h, misfitTotal_cons B r L, misfitTotal_cons B r (p' :: L'), ← h0, ih']

/-! ## The units of a partition, coloured -/

theorem mem_coloured {U : List (Finset (Fin n))} (A : Fin U.length → Bool) (i : Fin U.length) :
    (A i, U.get i) ∈ coloured U A :=
  List.mem_ofFn.2 ⟨i, rfl⟩

theorem exists_of_mem_coloured {U : List (Finset (Fin n))} {A : Fin U.length → Bool} {p : Bool × Finset (Fin n)}
    (h : p ∈ coloured U A) : ∃ i, (A i, U.get i) = p := by
  have h1 : p ∈ List.ofFn fun i : Fin U.length => (A i, U.get i) := h
  obtain ⟨i, hi⟩ := List.mem_ofFn.1 h1
  exact ⟨i, hi⟩

theorem misfitTotal_coloured (B : Finset (Fin n)) (U : List (Finset (Fin n))) (A : Fin U.length → Bool) :
    misfitTotal B (coloured U A) = ∑ i, misfits B (U.get i) (A i) := by
  have h : (coloured U A).map (fun p => misfits B p.2 p.1) = List.ofFn fun i => misfits B (U.get i) (A i) := by
    unfold coloured
    rw [List.map_ofFn]
    rfl
  unfold misfitTotal
  rw [h, List.sum_ofFn]

section Units

variable {P : Finpartition (univ : Finset (Fin n))}

/-- Two parts with a common site are equal. -/
theorem part_eq {R R' : Finset (Fin n)} (hR : R ∈ P.parts) (hR' : R' ∈ P.parts) {i : Fin n} (hi : i ∈ R)
    (hi' : i ∈ R') : R = R' := by
  by_contra hne
  have h : Disjoint R R' := P.disjoint (Finset.mem_coe.2 hR) (Finset.mem_coe.2 hR') hne
  exact Finset.disjoint_left.1 h hi hi'

theorem part_nonempty {R : Finset (Fin n)} (hR : R ∈ P.parts) : R.Nonempty := by
  first
    | exact P.nonempty_of_mem_parts hR
    | exact Finset.nonempty_iff_ne_empty.2 (P.ne_bot hR)

theorem exists_part (P : Finpartition (univ : Finset (Fin n))) (i : Fin n) : ∃ R ∈ P.parts, i ∈ R := by
  first
    | exact P.exists_mem (Finset.mem_univ i)
    | (have h : i ∈ P.parts.sup id := by
         rw [P.sup_parts]
         exact Finset.mem_univ i
       simpa using h)

variable {U : List (Finset (Fin n))}

theorem coloured_disjoint (hU : U.Nodup) (hP : ∀ R, R ∈ U ↔ R ∈ P.parts) (A : Fin U.length → Bool) :
    DisjointBlocks (coloured U A) := by
  unfold DisjointBlocks coloured
  refine List.pairwise_ofFn.2 fun i j hij => ?_
  have hne : U.get i ≠ U.get j := fun h => (ne_of_lt hij) (List.nodup_iff_injective_get.1 hU h)
  have hi : U.get i ∈ P.parts := (hP _).1 (List.get_mem U i)
  have hj : U.get j ∈ P.parts := (hP _).1 (List.get_mem U j)
  have h : Disjoint (U.get i) (U.get j) :=
    Finset.disjoint_left.2 fun x hx hx' => hne (part_eq hi hj hx hx')
  exact h

theorem coloured_nonempty (hP : ∀ R, R ∈ U ↔ R ∈ P.parts) (A : Fin U.length → Bool) :
    ∀ p ∈ coloured U A, p.2.Nonempty := by
  intro p hp
  obtain ⟨i, hi⟩ := exists_of_mem_coloured hp
  rw [← hi]
  exact part_nonempty ((hP _).1 (List.get_mem U i))

theorem runs_cover (hP : ∀ R, R ∈ U ↔ R ∈ P.parts) (A : Fin U.length → Bool) (x : Fin n) :
    ∃ p ∈ runs (coloured U A), x ∈ p.2 := by
  obtain ⟨R, hR, hx⟩ := exists_part P x
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 ((hP R).2 hR)
  obtain ⟨p, hp, _, h⟩ := exists_run (coloured U A) _ (mem_coloured A i)
  refine ⟨p, hp, h x ?_⟩
  change x ∈ U.get i
  rw [hi]
  exact hx

end Units

/-- A colouring that is not constant has both colours. -/
theorem exists_colour {ι : Type*} {A : ι → Bool} (h : ∃ i j, A i ≠ A j) (c : Bool) : ∃ i, A i = c := by
  have key : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c := by decide
  obtain ⟨i, j, hij⟩ := h
  by_cases h1 : A i = c
  · exact ⟨i, h1⟩
  · exact ⟨j, key _ _ _ hij h1⟩

/-- A colouring that is not constant has a run without agreement with the empty set. -/
theorem not_agrees_empty {U : List (Finset (Fin n))} {A : Fin U.length → Bool} (h : ∃ i j, A i ≠ A j) :
    ¬Agrees (∅ : Finset (Fin n)) (runs (coloured U A)) := by
  intro hA
  obtain ⟨i, hi⟩ := exists_colour h true
  obtain ⟨p, hp, hp1, _⟩ := exists_run (coloured U A) _ (mem_coloured A i)
  obtain ⟨x, _, hx⟩ := hA p hp
  exact Finset.notMem_empty x (hx.2 (hp1.trans hi))

/-- A colouring that is not constant has a run without agreement with the set of all sites. -/
theorem not_agrees_univ {U : List (Finset (Fin n))} {A : Fin U.length → Bool} (h : ∃ i j, A i ≠ A j) :
    ¬Agrees (univ : Finset (Fin n)) (runs (coloured U A)) := by
  intro hA
  obtain ⟨i, hi⟩ := exists_colour h false
  obtain ⟨p, hp, hp1, _⟩ := exists_run (coloured U A) _ (mem_coloured A i)
  obtain ⟨x, _, hx⟩ := hA p hp
  have h1 : p.1 = true := hx.1 (Finset.mem_univ x)
  have h2 : p.1 = false := hp1.trans hi
  rw [h2] at h1
  exact Bool.false_ne_true h1

/-! ## The weight of the colourings of a list of units -/

open Classical in
/-- The weight of all colourings of the units `U` at the set `B`. -/
def pathWeight (q K : ℝ) (U : List (Finset (Fin n))) (B : Finset (Fin n)) : ℝ :=
  ∑ A : Fin U.length → Bool with (∃ i j, A i ≠ A j) ∧ Agrees B (runs (coloured U A)),
    K ^ (runs (coloured U A)).length * q⁻¹ ^ ∑ i, misfits B (U.get i) (A i)

open Classical in
/-- The weight of one colouring, zero if a run does not agree with `B` anywhere. -/
def pathTerm (q K : ℝ) (U : List (Finset (Fin n))) (B : Finset (Fin n)) (A : Fin U.length → Bool) : ℝ :=
  if Agrees B (runs (coloured U A)) then
    K ^ (runs (coloured U A)).length * q⁻¹ ^ ∑ i, misfits B (U.get i) (A i) else 0

theorem pathTerm_of {K : ℝ} {U : List (Finset (Fin n))} {B : Finset (Fin n)} {A : Fin U.length → Bool}
    (h : Agrees B (runs (coloured U A))) :
    pathTerm q K U B A = K ^ (runs (coloured U A)).length * q⁻¹ ^ ∑ i, misfits B (U.get i) (A i) :=
  ite_eq_left h

theorem pathTerm_of_not {K : ℝ} {U : List (Finset (Fin n))} {B : Finset (Fin n)} {A : Fin U.length → Bool}
    (h : ¬Agrees B (runs (coloured U A))) : pathTerm q K U B A = 0 :=
  ite_eq_right h

theorem pathWeight_eq (q K : ℝ) (U : List (Finset (Fin n))) (B : Finset (Fin n)) :
    pathWeight q K U B = ∑ A : Fin U.length → Bool with ∃ i j, A i ≠ A j, pathTerm q K U B A := by
  unfold pathWeight
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases h1 : ∃ i j, A i ≠ A j
  · by_cases h2 : Agrees B (runs (coloured U A))
    · rw [ite_eq_left (And.intro h1 h2), ite_eq_left h1, pathTerm_of h2]
    · have h3 : ¬((∃ i j, A i ≠ A j) ∧ Agrees B (runs (coloured U A))) := fun h => h2 h.2
      rw [ite_eq_right h3, ite_eq_left h1, pathTerm_of_not h2]
  · have h3 : ¬((∃ i j, A i ≠ A j) ∧ Agrees B (runs (coloured U A))) := fun h => h1 h.1
    rw [ite_eq_right h3, ite_eq_right h1]

theorem pathWeight_nonneg (hq : 1 < q) {K : ℝ} (hK : 0 ≤ K) (U : List (Finset (Fin n))) (B : Finset (Fin n)) :
    0 ≤ pathWeight q K U B := by
  have h0 : 0 ≤ q⁻¹ := inv_nonneg.2 (by linarith only [hq])
  unfold pathWeight
  exact Finset.sum_nonneg fun A _ => mul_nonneg (pow_nonneg hK _) (pow_nonneg h0 _)

theorem pathWeight_empty (q K : ℝ) (U : List (Finset (Fin n))) : pathWeight q K U ∅ = 0 := by
  rw [pathWeight_eq]
  exact Finset.sum_eq_zero fun A hA => pathTerm_of_not (not_agrees_empty (Finset.mem_filter.1 hA).2)

theorem pathWeight_univ (q K : ℝ) (U : List (Finset (Fin n))) : pathWeight q K U univ = 0 := by
  rw [pathWeight_eq]
  exact Finset.sum_eq_zero fun A hA => pathTerm_of_not (not_agrees_univ (Finset.mem_filter.1 hA).2)

open Classical in
theorem colourWeight_eq (q K : ℝ) (F : List (Fin n)) (P : Finpartition (univ : Finset (Fin n))) (B : Finset (Fin n)) :
    colourWeight q K F P B =
      (Fintype.card (Choice P) : ℝ)⁻¹ * ∑ s : Choice P, pathWeight q K (unitList F P s) B := rfl

theorem colourWeight_nonneg (hq : 1 < q) {K : ℝ} (hK : 0 ≤ K) (F : List (Fin n))
    (P : Finpartition (univ : Finset (Fin n))) (B : Finset (Fin n)) : 0 ≤ colourWeight q K F P B := by
  rw [colourWeight_eq]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun s _ => pathWeight_nonneg hq hK _ B)

theorem colourWeight_empty (q K : ℝ) (F : List (Fin n)) (P : Finpartition (univ : Finset (Fin n))) :
    colourWeight q K F P ∅ = 0 := by
  rw [colourWeight_eq]
  exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun s _ => pathWeight_empty q K (unitList F P s))

theorem colourWeight_univ (q K : ℝ) (F : List (Fin n)) (P : Finpartition (univ : Finset (Fin n))) :
    colourWeight q K F P univ = 0 := by
  rw [colourWeight_eq]
  exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun s _ => pathWeight_univ q K (unitList F P s))

/-! ## The list of the units of a partition -/

section UnitList

variable {P : Finpartition (univ : Finset (Fin n))}

/-- The part whose chosen site is `i`. -/
def pick (P : Finpartition (univ : Finset (Fin n))) (s : Choice P) (i : Fin n) : Option (Finset (Fin n)) :=
  if h : ∃ R : P.parts, (s R : Fin n) = i then some (h.choose : Finset (Fin n)) else none

theorem unitList_eq (F : List (Fin n)) (s : Choice P) : unitList F P s = F.filterMap (pick P s) := rfl

theorem of_pick {s : Choice P} {i : Fin n} {R : Finset (Fin n)} (h : pick P s i = some R) :
    ∃ hR : R ∈ P.parts, (s ⟨R, hR⟩ : Fin n) = i := by
  unfold pick at h
  by_cases h1 : ∃ R : P.parts, (s R : Fin n) = i
  · rw [dite_eq_left h1] at h
    have h2 : (h1.choose : Finset (Fin n)) = R := Option.some.inj h
    subst h2
    exact ⟨h1.choose.2, h1.choose_spec⟩
  · rw [dite_eq_right h1] at h
    cases h

theorem pick_choice (s : Choice P) (R : P.parts) : pick P s (s R : Fin n) = some (R : Finset (Fin n)) := by
  have h1 : ∃ R' : P.parts, (s R' : Fin n) = (s R : Fin n) := ⟨R, rfl⟩
  have h2 : pick P s (s R : Fin n) = some (h1.choose : Finset (Fin n)) := dite_eq_left h1
  have h3 : (s h1.choose : Fin n) ∈ (h1.choose : Finset (Fin n)) := (s h1.choose).2
  have h4 : (s R : Fin n) ∈ (R : Finset (Fin n)) := (s R).2
  have h6 : (s h1.choose : Fin n) = (s R : Fin n) := h1.choose_spec
  rw [h6] at h3
  have h5 : (h1.choose : Finset (Fin n)) = (R : Finset (Fin n)) := part_eq h1.choose.2 R.2 h3 h4
  rw [h2, h5]

theorem mem_unitList {F : List (Fin n)} (hF : IsOrder F) (s : Choice P) (R : Finset (Fin n)) :
    R ∈ unitList F P s ↔ R ∈ P.parts := by
  rw [unitList_eq, List.mem_filterMap]
  constructor
  · rintro ⟨i, _, h⟩
    obtain ⟨hR, _⟩ := of_pick h
    exact hR
  · intro hR
    exact ⟨(s ⟨R, hR⟩ : Fin n), hF.2 _, pick_choice s ⟨R, hR⟩⟩

theorem nodup_unitList {F : List (Fin n)} (hF : IsOrder F) (s : Choice P) : (unitList F P s).Nodup := by
  have h1 : List.Pairwise (fun i j : Fin n => i ≠ j) F := List.nodup_iff_pairwise_ne.1 hF.1
  have h2 : List.Pairwise (fun i j : Fin n => ∀ R, pick P s i = some R → ∀ R', pick P s j = some R' → R ≠ R') F := by
    refine List.Pairwise.imp (fun {i j} hij => ?_) h1
    intro R hR R' hR' hRR
    obtain ⟨h3, h4⟩ := of_pick hR
    obtain ⟨h5, h6⟩ := of_pick hR'
    subst hRR
    exact hij (h4.symm.trans h6)
  have h3 : List.Pairwise (fun R R' : Finset (Fin n) => R ≠ R') (F.filterMap (pick P s)) :=
    List.pairwise_filterMap.2 h2
  rw [unitList_eq]
  exact List.nodup_iff_pairwise_ne.2 h3

theorem nonempty_choice (P : Finpartition (univ : Finset (Fin n))) : Nonempty (Choice P) :=
  ⟨fun R => Classical.choice (by
    obtain ⟨i, hi⟩ := part_nonempty R.2
    exact ⟨⟨i, hi⟩⟩)⟩

end UnitList

/-! ## Constants -/

theorem one_le_signCost (hq : 1 < q) : 1 ≤ signCost q := by
  have h0 : 0 < q - 1 := by linarith only [hq]
  unfold signCost
  rw [one_le_div h0]
  linarith only [hq]

theorem one_le_cutCost (hq : 1 < q) : 1 ≤ cutCost q := by
  have h1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have h0 : 0 < q⁻¹ := inv_pos.2 (by linarith only [hq])
  have h2 : 0 < (1 - q⁻¹) ^ 2 := pow_pos (by linarith only [h1]) 2
  unfold cutCost
  rw [one_le_div h2]
  have h3 : (1 - q⁻¹) ^ 2 = 1 + q⁻¹ ^ 2 - 2 * q⁻¹ := by ring
  rw [h3]
  linarith only [h0]

/-- The cost of a run: `signCost` for its sign and `cutCost` for the cut that ends it. -/
def runCost (q : ℝ) : ℝ := signCost q * cutCost q

theorem one_le_runCost (hq : 1 < q) : 1 ≤ runCost q := by
  have h1 := one_le_signCost hq
  have h2 := one_le_cutCost hq
  calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
    _ ≤ signCost q * cutCost q := mul_le_mul h1 h2 zero_le_one (zero_le_one.trans h1)

/-- `κⁿ = (1 - q⁻²)⁻ⁿ`. -/
def kappaPow (n : ℕ) (q : ℝ) : ℝ := (1 - q⁻¹ ^ 2)⁻¹ ^ n

theorem kappaPow_nonneg (n : ℕ) (hq : 1 < q) : 0 ≤ kappaPow n q := by
  have h1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have h0 : 0 ≤ q⁻¹ := inv_nonneg.2 (by linarith only [hq])
  have h2 : q⁻¹ ^ 2 ≤ 1 := pow_le_one₀ h0 h1.le
  unfold kappaPow
  exact pow_nonneg (inv_nonneg.2 (sub_nonneg.2 h2)) n

/-! ## The value of a basis function at `plus` after a schedule -/

/-- The value at `plus` of the basis function of `B` after the schedule `T`. -/
def plusValue (q : ℝ) (T : List (Gate n)) (B : Finset (Fin n)) : ℝ := act q T (setBasis q B) plus

theorem plusValue_nonneg (hq : 1 < q) (T : List (Gate n)) (B : Finset (Fin n)) : 0 ≤ plusValue q T B :=
  act_setBasis_plus_nonneg hq T B

/-- A schedule applied to a combination of functions. -/
theorem act_sum_apply {ι : Type*} (T : List (Gate n)) (s : Finset ι) (c : ι → ℝ) (g : ι → Config n → ℝ)
    (x : Config n) : act q T (fun y => ∑ i ∈ s, c i * g i y) x = ∑ i ∈ s, c i * act q T (g i) x := by
  have h : (fun y => ∑ i ∈ s, c i * g i y) = ∑ i ∈ s, c i • g i := by
    funext y
    have h1 : (∑ i ∈ s, c i • g i) y = ∑ i ∈ s, (c i • g i) y := by rw [Finset.sum_apply]
    exact h1.symm
  have h2 : ∀ i, act q T (c i • g i) x = c i * act q T (g i) x := fun i =>
    congrFun (map_smul (act q T) (c i) (g i)) x
  rw [h, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => h2 i

theorem act_sub_apply (T : List (Gate n)) (f g : Config n → ℝ) (x : Config n) :
    act q T (f - g) x = act q T f x - act q T g x := congrFun (map_sub (act q T) f g) x

/-! ## One unit state -/

/-- The term of one colouring in the expansion of a unit state. -/
theorem abs_term_le (hq : 1 < q) (T : List (Gate n)) {P : Finpartition (univ : Finset (Fin n))}
    {U : List (Finset (Fin n))} (hU : U.Nodup) (hP : ∀ R, R ∈ U ↔ R ∈ P.parts) (A : Fin U.length → Bool) {t : ℝ}
    (ht : |t| ≤ 2 * cutCost q ^ ((runs (coloured U A)).length - 1)) (b : Config n) :
    |t * act q T (blockProd q (runs (coloured U A))) b| ≤
      ∑ B, 2 * kappaPow n q * pathTerm q (runCost q) U B A * plusValue q T B := by
  have hdis := coloured_disjoint hU hP A
  have hd : DisjointBlocks (runs (coloured U A)) := runs_pairwise _ hdis
  have hne := runs_nonempty _ (coloured_nonempty hP A)
  have hcov := runs_cover hP A
  obtain ⟨c, hc1, hc2, hc3, hc4⟩ := exists_coeff_blockProd hq (runs (coloured U A)) hd hne hcov
  have h5 := abs_act_blockProd_le hq T (runs (coloured U A)) hd b
  have h3 : act q T (blockProd q (runs (coloured U A))) plus = ∑ B, c B * plusValue q T B := by
    have e : blockProd q (runs (coloured U A)) = fun x => ∑ B, c B * setBasis q B x := funext hc1
    exact (congrArg (fun g : Config n → ℝ => act q T g plus) e).trans (act_sum_apply T univ c (setBasis q) plus)
  have hv0 : 0 ≤ ∑ B, c B * plusValue q T B :=
    Finset.sum_nonneg fun B _ => mul_nonneg (hc2 B) (plusValue_nonneg hq T B)
  rw [h3] at h5
  have hs0 : 0 ≤ signCost q := zero_le_one.trans (one_le_signCost hq)
  have hcut0 : 0 ≤ cutCost q := zero_le_one.trans (one_le_cutCost hq)
  have hK0 : 0 ≤ runCost q := zero_le_one.trans (one_le_runCost hq)
  have hmis : ∀ B : Finset (Fin n), misfitTotal B (runs (coloured U A)) = ∑ i, misfits B (U.get i) (A i) := fun B =>
    (misfitTotal_runs B _ hdis).trans (misfitTotal_coloured B U A)
  -- the coefficient of a set is at most the weight of the colouring
  have hcB : ∀ B, 2 * runCost q ^ (runs (coloured U A)).length * c B ≤
      2 * kappaPow n q * pathTerm q (runCost q) U B A := by
    intro B
    by_cases hA : Agrees B (runs (coloured U A))
    · have h6 : c B ≤ kappaPow n q * q⁻¹ ^ ∑ i, misfits B (U.get i) (A i) := by
        have h7 : c B ≤ kappaPow n q * q⁻¹ ^ misfitTotal B (runs (coloured U A)) := hc3 B
        rw [hmis B] at h7
        exact h7
      have h8 : 0 ≤ 2 * runCost q ^ (runs (coloured U A)).length := mul_nonneg zero_le_two (pow_nonneg hK0 _)
      rw [pathTerm_of hA]
      refine (mul_le_mul_of_nonneg_left h6 h8).trans (le_of_eq ?_)
      ring
    · have h6 : c B = 0 := by
        refine hc4 B ?_
        by_contra hno
        refine hA fun p hp => ?_
        by_contra hp2
        exact hno ⟨p, hp, fun i hi hiff => hp2 ⟨i, hi, hiff⟩⟩
      exact le_of_eq (by rw [h6, pathTerm_of_not hA, mul_zero, mul_zero])
  have ht' : |t| ≤ 2 * cutCost q ^ (runs (coloured U A)).length :=
    ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_cutCost hq) (Nat.sub_le _ _)) zero_le_two)
  have h9 : 0 ≤ 2 * cutCost q ^ (runs (coloured U A)).length := mul_nonneg zero_le_two (pow_nonneg hcut0 _)
  calc |t * act q T (blockProd q (runs (coloured U A))) b|
      = |t| * |act q T (blockProd q (runs (coloured U A))) b| := abs_mul _ _
    _ ≤ 2 * cutCost q ^ (runs (coloured U A)).length *
        (signCost q ^ (runs (coloured U A)).length * ∑ B, c B * plusValue q T B) :=
      mul_le_mul ht' h5 (abs_nonneg _) h9
    _ = 2 * runCost q ^ (runs (coloured U A)).length * ∑ B, c B * plusValue q T B := by
      unfold runCost
      rw [mul_pow]
      ring
    _ = ∑ B, 2 * runCost q ^ (runs (coloured U A)).length * c B * plusValue q T B := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun B _ => (mul_assoc _ _ _).symm
    _ ≤ ∑ B, 2 * kappaPow n q * pathTerm q (runCost q) U B A * plusValue q T B :=
      Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_right (hcB B) (plusValue_nonneg hq T B)

/-- After any schedule, a unit state is close to the Haar density, in terms of the weights of the colourings. -/
theorem abs_act_unitState_sub_le (hq : 2 ≤ q) (T : List (Gate n)) (P : Finpartition (univ : Finset (Fin n)))
    (ζ : Finset (Fin n) → Bool) (U : List (Finset (Fin n))) (hU : U.Nodup) (hP : ∀ R, R ∈ U ↔ R ∈ P.parts)
    (a : Config n) (ha : parity a = ∏ R ∈ P.parts, spin (ζ R)) (b : Config n) :
    |act q T (unitState q P ζ) b - act q T (haarDensity q a) b| ≤
      ∑ B, 2 * kappaPow n q * pathWeight q (runCost q) U B * plusValue q T B := by
  have hq1 : 1 < q := by linarith only [hq]
  obtain ⟨h, hh, hx⟩ := exists_path_expansion hq P ζ U hU hP a ha
  have e : unitState q P ζ - haarDensity q a = fun x => ∑ A : Fin U.length → Bool with ∃ i j, A i ≠ A j,
      h A * blockProd q (runs (coloured U A)) x := by
    funext x
    exact hx x
  have e1 : act q T (unitState q P ζ) b - act q T (haarDensity q a) b =
      ∑ A : Fin U.length → Bool with ∃ i j, A i ≠ A j, h A * act q T (blockProd q (runs (coloured U A))) b := by
    calc act q T (unitState q P ζ) b - act q T (haarDensity q a) b
        = act q T (unitState q P ζ - haarDensity q a) b := (act_sub_apply T _ _ b).symm
      _ = act q T (fun x => ∑ A : Fin U.length → Bool with ∃ i j, A i ≠ A j,
            h A * blockProd q (runs (coloured U A)) x) b := by rw [e]
      _ = ∑ A : Fin U.length → Bool with ∃ i j, A i ≠ A j, h A * act q T (blockProd q (runs (coloured U A))) b :=
        act_sum_apply T _ h (fun A => blockProd q (runs (coloured U A))) b
  rw [e1]
  calc |∑ A : Fin U.length → Bool with ∃ i j, A i ≠ A j, h A * act q T (blockProd q (runs (coloured U A))) b|
      ≤ ∑ A : Fin U.length → Bool with ∃ i j, A i ≠ A j,
          |h A * act q T (blockProd q (runs (coloured U A))) b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ A : Fin U.length → Bool with ∃ i j, A i ≠ A j,
          ∑ B, 2 * kappaPow n q * pathTerm q (runCost q) U B A * plusValue q T B :=
      Finset.sum_le_sum fun A _ => abs_term_le hq1 T hU hP A (hh A) b
    _ = ∑ B, ∑ A : Fin U.length → Bool with ∃ i j, A i ≠ A j,
          2 * kappaPow n q * pathTerm q (runCost q) U B A * plusValue q T B := Finset.sum_comm
    _ = ∑ B, 2 * kappaPow n q * pathWeight q (runCost q) U B * plusValue q T B := by
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [pathWeight_eq, Finset.mul_sum, Finset.sum_mul]

/-- Averages of the bounds. -/
theorem swap_sum {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (k : ℝ) (C : Ω → Finset (Fin n) → ℝ) (v : Finset (Fin n) → ℝ) :
    ∑ ω, w ω * ∑ B, k * C ω B * v B = ∑ B, k * (∑ ω, w ω * C ω B) * v B := by
  calc ∑ ω, w ω * ∑ B, k * C ω B * v B = ∑ ω, ∑ B, w ω * (k * C ω B * v B) :=
        Finset.sum_congr rfl fun ω _ => by rw [Finset.mul_sum]
    _ = ∑ B, ∑ ω, w ω * (k * C ω B * v B) := Finset.sum_comm
    _ = ∑ B, k * (∑ ω, w ω * C ω B) * v B := by
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ω _ => by ring

/-- An average of bounds of the same number. -/
theorem le_average {Ω : Type*} [Fintype Ω] [Nonempty Ω] {x : ℝ} {G : Ω → ℝ} (h : ∀ ω, x ≤ G ω) :
    x ≤ ∑ ω, (Fintype.card Ω : ℝ)⁻¹ * G ω := by
  have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h1 : ∑ _ω : Ω, x ≤ ∑ ω, G ω := Finset.sum_le_sum fun ω _ => h ω
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have h2 : (Fintype.card Ω : ℝ)⁻¹ * ((Fintype.card Ω : ℝ) * x) ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, G ω :=
    mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hN.le)
  rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul, Finset.mul_sum] at h2
  exact h2

open Classical in
/-- The bound for a unit state, averaged over the choice of one site per unit. -/
theorem abs_act_unitState_sub_le_average (hq : 2 ≤ q) (T : List (Gate n)) {F : List (Fin n)} (hF : IsOrder F)
    (P : Finpartition (univ : Finset (Fin n))) (ζ : Finset (Fin n) → Bool) (a : Config n)
    (ha : parity a = ∏ R ∈ P.parts, spin (ζ R)) (b : Config n) :
    |act q T (unitState q P ζ) b - act q T (haarDensity q a) b| ≤
      ∑ B, 2 * kappaPow n q * colourWeight q (runCost q) F P B * plusValue q T B := by
  have hne : Nonempty (Choice P) := nonempty_choice P
  have hs : ∀ s : Choice P, |act q T (unitState q P ζ) b - act q T (haarDensity q a) b| ≤
      ∑ B, 2 * kappaPow n q * pathWeight q (runCost q) (unitList F P s) B * plusValue q T B := fun s =>
    abs_act_unitState_sub_le hq T P ζ (unitList F P s) (nodup_unitList hF s) (mem_unitList hF s) a ha b
  refine (le_average hs).trans (le_of_eq ?_)
  refine (swap_sum (fun _ : Choice P => (Fintype.card (Choice P) : ℝ)⁻¹) (2 * kappaPow n q)
    (fun s B => pathWeight q (runCost q) (unitList F P s) B) (plusValue q T)).trans ?_
  refine Finset.sum_congr rfl fun B _ => ?_
  have h : ∑ s : Choice P, (Fintype.card (Choice P) : ℝ)⁻¹ * pathWeight q (runCost q) (unitList F P s) B =
      colourWeight q (runCost q) F P B := by rw [colourWeight_eq, Finset.mul_sum]
  exact congrArg (fun t : ℝ => 2 * kappaPow n q * t * plusValue q T B) h

/-! ## The parity of the unit states in a mixture -/

theorem spin_mul_self (b : Bool) : spin b * spin b = 1 := by
  rcases spin_cases b with h | h
  · rw [h, one_mul]
  · rw [h, neg_mul_neg, one_mul]

/-- The parity is the product of the characters of the parts. -/
theorem parity_eq_prod_parts (P : Finpartition (univ : Finset (Fin n))) (x : Config n) :
    parity x = ∏ R ∈ P.parts, charF R x := by
  have h1 : P.parts.biUnion id = (univ : Finset (Fin n)) := by
    refine Finset.eq_univ_iff_forall.2 fun i => ?_
    obtain ⟨R, hR, hi⟩ := exists_part P i
    exact Finset.mem_biUnion.2 ⟨R, hR, hi⟩
  have hd : (P.parts : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro R hR R' hR' hne
    exact Finset.disjoint_left.2 fun i hi hi' =>
      hne (part_eq (Finset.mem_coe.1 hR) (Finset.mem_coe.1 hR') hi hi')
  have h2 : ∏ i ∈ P.parts.biUnion id, spin (x i) = ∏ R ∈ P.parts, ∏ i ∈ id R, spin (x i) := Finset.prod_biUnion hd
  rw [h1] at h2
  exact h2

/-- Labels on which a given unit state is positive. -/
theorem exists_config (P : Finpartition (univ : Finset (Fin n))) (ζ : Finset (Fin n) → Bool) :
    ∃ x : Config n, ∀ R ∈ P.parts, charF R x = spin (ζ R) := by
  obtain ⟨s⟩ := nonempty_choice P
  refine ⟨fun i => (pick P s i).elim true ζ, fun R hR => ?_⟩
  have hmem : (s ⟨R, hR⟩ : Fin n) ∈ R := (s ⟨R, hR⟩).2
  have h1 : (pick P s (s ⟨R, hR⟩ : Fin n)).elim true ζ = ζ R :=
    congrArg (fun o : Option (Finset (Fin n)) => o.elim true ζ) (pick_choice s ⟨R, hR⟩)
  have h2 : ∀ i ∈ R, i ≠ (s ⟨R, hR⟩ : Fin n) → spin ((pick P s i).elim true ζ) = 1 := by
    intro i hi hne
    cases h : pick P s i with
    | none =>
      first
        | exact ite_eq_left rfl
        | simp [spin]
    | some R' =>
      obtain ⟨hR', h3⟩ := of_pick h
      have h4 : (s ⟨R', hR'⟩ : Fin n) ∈ R' := (s ⟨R', hR'⟩).2
      rw [h3] at h4
      have h5 : R' = R := part_eq hR' hR h4 hi
      subst h5
      exact absurd h3.symm hne
  have h3 : ∏ i ∈ R, spin ((pick P s i).elim true ζ) = spin ((pick P s (s ⟨R, hR⟩ : Fin n)).elim true ζ) :=
    Finset.prod_eq_single_of_mem (s ⟨R, hR⟩ : Fin n) hmem h2
  exact h3.trans (congrArg spin h1)

/-- A part has a positive denominator in a unit state. -/
theorem denominator_pos (hq : 1 < q) {P : Finpartition (univ : Finset (Fin n))} (ζ : Finset (Fin n) → Bool)
    {R : Finset (Fin n)} (hR : R ∈ P.parts) : 0 < 1 + spin (ζ R) * q⁻¹ ^ R.card := by
  have h1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have h0 : 0 ≤ q⁻¹ := inv_nonneg.2 (by linarith only [hq])
  have h2 : q⁻¹ ^ R.card ≤ q⁻¹ := pow_le_of_le_one h0 h1.le (Finset.card_pos.2 (part_nonempty hR)).ne'
  have h3 : 0 ≤ q⁻¹ ^ R.card := pow_nonneg h0 _
  rcases spin_cases (ζ R) with h | h
  · rw [h, one_mul]
    linarith only [h3]
  · rw [h, neg_mul, one_mul]
    linarith only [h1, h2]

theorem unitState_nonneg (hq : 1 < q) (P : Finpartition (univ : Finset (Fin n))) (ζ : Finset (Fin n) → Bool)
    (x : Config n) : 0 ≤ unitState q P ζ x := by
  unfold unitState
  refine Finset.prod_nonneg fun R hR => div_nonneg ?_ (denominator_pos hq ζ hR).le
  rcases spin_cases (ζ R) with h | h
  · rcases charF_cases R x with h' | h'
    · rw [h, h']
      norm_num
    · rw [h, h']
      norm_num
  · rcases charF_cases R x with h' | h'
    · rw [h, h']
      norm_num
    · rw [h, h']
      norm_num

/-- If a mixture of unit states vanishes on the labels of the other parity, every unit state with positive weight has
the parity of the mixture. -/
theorem parity_of_mixture (hq : 1 < q) {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    {P : Ω → Finpartition (univ : Finset (Fin n))} {ζ : Ω → Finset (Fin n) → Bool} (hw : ∀ ω, 0 ≤ w ω)
    {f : Config n → ℝ} (hf : ∀ x, f x = ∑ ω, w ω * unitState q (P ω) (ζ ω) x) {a : Config n}
    (hsupp : ∀ x, parity a ≠ parity x → f x = 0) {ω : Ω} (hω : 0 < w ω) :
    parity a = ∏ R ∈ (P ω).parts, spin (ζ ω R) := by
  obtain ⟨x, hx⟩ := exists_config (P ω) (ζ ω)
  have hpar : parity x = ∏ R ∈ (P ω).parts, spin (ζ ω R) :=
    (parity_eq_prod_parts (P ω) x).trans (Finset.prod_congr rfl hx)
  rw [← hpar]
  by_contra hne
  have h1 : 0 < unitState q (P ω) (ζ ω) x := by
    unfold unitState
    refine Finset.prod_pos fun R hR => div_pos ?_ (denominator_pos hq (ζ ω) hR)
    rw [hx R hR, spin_mul_self]
    norm_num
  have h2 : w ω * unitState q (P ω) (ζ ω) x ≤ ∑ ω', w ω' * unitState q (P ω') (ζ ω') x :=
    Finset.single_le_sum (f := fun ω' => w ω' * unitState q (P ω') (ζ ω') x)
      (fun ω' _ => mul_nonneg (hw ω') (unitState_nonneg hq (P ω') (ζ ω') x)) (Finset.mem_univ ω)
  rw [← hf x, hsupp x hne] at h2
  exact absurd (mul_pos hω h1) (not_lt.2 h2)

/-! ## Mixtures -/

/-- The bound for a mixture of unit states. -/
theorem abs_act_mixture_sub_le (hq : 2 ≤ q) (T : List (Gate n)) {F : List (Fin n)} (hF : IsOrder F) {Ω : Type*}
    [Fintype Ω] {w : Ω → ℝ} {P : Ω → Finpartition (univ : Finset (Fin n))} {ζ : Ω → Finset (Fin n) → Bool}
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {f : Config n → ℝ}
    (hf : ∀ x, f x = ∑ ω, w ω * unitState q (P ω) (ζ ω) x) {a : Config n}
    (hsupp : ∀ x, parity a ≠ parity x → f x = 0) (b : Config n) :
    |act q T f b - act q T (haarDensity q a) b| ≤
      ∑ B, 2 * kappaPow n q * (∑ ω, w ω * colourWeight q (runCost q) F (P ω) B) * plusValue q T B := by
  have hq1 : 1 < q := by linarith only [hq]
  have e : f = fun x => ∑ ω, w ω * unitState q (P ω) (ζ ω) x := funext hf
  have e1 : act q T f b = ∑ ω, w ω * act q T (unitState q (P ω) (ζ ω)) b :=
    (congrArg (fun g : Config n → ℝ => act q T g b) e).trans
      (act_sum_apply T univ w (fun ω => unitState q (P ω) (ζ ω)) b)
  have e2 : ∑ ω, w ω * act q T (haarDensity q a) b = act q T (haarDensity q a) b := by
    rw [← Finset.sum_mul, hw1, one_mul]
  have e3 : act q T f b - act q T (haarDensity q a) b =
      ∑ ω, w ω * (act q T (unitState q (P ω) (ζ ω)) b - act q T (haarDensity q a) b) := by
    calc act q T f b - act q T (haarDensity q a) b
        = ∑ ω, w ω * act q T (unitState q (P ω) (ζ ω)) b - ∑ ω, w ω * act q T (haarDensity q a) b := by
          rw [e1, e2]
      _ = ∑ ω, (w ω * act q T (unitState q (P ω) (ζ ω)) b - w ω * act q T (haarDensity q a) b) := by
          rw [Finset.sum_sub_distrib]
      _ = ∑ ω, w ω * (act q T (unitState q (P ω) (ζ ω)) b - act q T (haarDensity q a) b) :=
          Finset.sum_congr rfl fun ω _ => (mul_sub _ _ _).symm
  have hterm : ∀ ω, |w ω * (act q T (unitState q (P ω) (ζ ω)) b - act q T (haarDensity q a) b)| ≤
      w ω * ∑ B, 2 * kappaPow n q * colourWeight q (runCost q) F (P ω) B * plusValue q T B := by
    intro ω
    rcases (hw ω).eq_or_lt with h0 | h0
    · exact le_of_eq (by rw [← h0, zero_mul, zero_mul, abs_zero])
    · rw [abs_mul, abs_of_nonneg (hw ω)]
      exact mul_le_mul_of_nonneg_left (abs_act_unitState_sub_le_average hq T hF (P ω) (ζ ω) a
        (parity_of_mixture hq1 hw hf hsupp h0) b) (hw ω)
  rw [e3]
  calc |∑ ω, w ω * (act q T (unitState q (P ω) (ζ ω)) b - act q T (haarDensity q a) b)|
      ≤ ∑ ω, |w ω * (act q T (unitState q (P ω) (ζ ω)) b - act q T (haarDensity q a) b)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω, w ω * ∑ B, 2 * kappaPow n q * colourWeight q (runCost q) F (P ω) B * plusValue q T B :=
        Finset.sum_le_sum fun ω _ => hterm ω
    _ = ∑ B, 2 * kappaPow n q * (∑ ω, w ω * colourWeight q (runCost q) F (P ω) B) * plusValue q T B :=
        swap_sum w (2 * kappaPow n q) (fun ω B => colourWeight q (runCost q) F (P ω) B) (plusValue q T)

end BlockEquilibration.Collision.MainSteps

end
