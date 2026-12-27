import Designs.Weak.Relative.SecondMoments.Collision.PathExpansion

/-!
# The sum over the colourings of a path of units

Step 4 of the plan. The units `U` are listed in some order and `s i` is a site of the unit `i`. The colourings `A` are
compared with the set `E` through the sites `s i`, and every run of `A` must contain a site where `A` agrees with the
set `B`. The sum is controlled by the number of places where the membership of `s i` in `E` changes, and by the units on
which `E` is not constant or differs from `B` somewhere.

* `path_sum_le`: the bound for the colourings that are not constant.
* `colourSum_le`: the same bound for all colourings, for a list of pairs (unit, chosen site).

The proof reads the list of units from the left. `pathValue U c b` is the total weight of the colourings of the units
`U` that follow a run of colour `c`; `b` says whether this run already has a site where it agrees with `B`. Call the
colour of the last chosen site in `E` right and the other one wrong. With `w = 1/(1-x)`, the values `ρ` (right run), `g`
(wrong run with agreement) and `t` (wrong run without agreement) satisfy `ρ + K (w-1) t ≤ M` and `g ≤ K w M`, where `M`
is the claimed bound for the units that remain (`pathValue_le`). The auxiliary statements are in the namespace
`PathWeight`.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ}

/-- Every run of the colouring has a site where it agrees with `B`. -/
def Agrees (B : Finset (Fin n)) (L : List (Bool × Finset (Fin n))) : Prop := ∀ p ∈ L, ∃ i ∈ p.2, (i ∈ B ↔ p.1 = true)

/-- The number of sites of `R` whose membership in `E` is not the colour `c`. -/
def misfits (E R : Finset (Fin n)) (c : Bool) : ℕ := (R.filter fun i => ¬(i ∈ E ↔ c = true)).card

/-- The factor of a unit `R` with chosen site `s`. -/
def unitFactor (x Y : ℝ) (E B R : Finset (Fin n)) (s : Fin n) : ℝ :=
  if ∀ i ∈ R, (i ∈ E ↔ s ∈ E) ∧ (i ∈ E ↔ i ∈ B) then 1
  else x ^ misfits E R (decide (s ∈ E)) + Y * x ^ misfits E R (!decide (s ∈ E))

namespace PathWeight

/-! ## Runs of a coloured list -/

/-- One more block in front of a list of runs. -/
def addRun (p : Bool × Finset (Fin n)) : List (Bool × Finset (Fin n)) → List (Bool × Finset (Fin n))
  | [] => [p]
  | p' :: L => if p.1 = p'.1 then (p.1, p.2 ∪ p'.2) :: L else p :: p' :: L

theorem runs_cons (p : Bool × Finset (Fin n)) (L : List (Bool × Finset (Fin n))) :
    runs (p :: L) = addRun p (runs L) := by
  first
    | (rw [runs.eq_def (p :: L)]; cases runs L <;> rfl)
    | (cases h : runs L <;> simp [runs, addRun, h])
    | rfl

/-- The first run has the colour of the first block. -/
theorem exists_runs_cons (c : Bool) (R : Finset (Fin n)) (L : List (Bool × Finset (Fin n))) :
    ∃ (R' : Finset (Fin n)) (L' : List (Bool × Finset (Fin n))), runs ((c, R) :: L) = (c, R') :: L' := by
  rw [runs_cons (c, R) L]
  rcases runs L with _ | ⟨p', L'⟩
  · exact ⟨R, [], rfl⟩
  · by_cases hc : c = p'.1
    · exact ⟨R ∪ p'.2, L', ite_eq_left hc⟩
    · exact ⟨R, p' :: L', ite_eq_right hc⟩

/-- Two neighbouring blocks of the same colour can be united. -/
theorem runs_merge (c : Bool) (R₀ R : Finset (Fin n)) (L : List (Bool × Finset (Fin n))) :
    runs ((c, R₀) :: (c, R) :: L) = runs ((c, R₀ ∪ R) :: L) := by
  rw [runs_cons (c, R₀) ((c, R) :: L), runs_cons (c, R) L, runs_cons (c, R₀ ∪ R) L]
  rcases runs L with _ | ⟨p', L'⟩
  · have h1 : addRun (c, R₀) [(c, R)] = [(c, R₀ ∪ R)] := ite_eq_left (rfl : c = c)
    exact h1
  · by_cases hc : c = p'.1
    · have h1 : addRun (c, R) (p' :: L') = (c, R ∪ p'.2) :: L' := ite_eq_left hc
      have h2 : addRun (c, R₀) ((c, R ∪ p'.2) :: L') = (c, R₀ ∪ (R ∪ p'.2)) :: L' := ite_eq_left (rfl : c = c)
      have h3 : addRun (c, R₀ ∪ R) (p' :: L') = (c, (R₀ ∪ R) ∪ p'.2) :: L' := ite_eq_left hc
      rw [h1, h2, h3, Finset.union_assoc]
    · have h1 : addRun (c, R) (p' :: L') = (c, R) :: p' :: L' := ite_eq_right hc
      have h2 : addRun (c, R₀) ((c, R) :: p' :: L') = (c, R₀ ∪ R) :: p' :: L' := ite_eq_left (rfl : c = c)
      have h3 : addRun (c, R₀ ∪ R) (p' :: L') = (c, R₀ ∪ R) :: p' :: L' := ite_eq_right hc
      rw [h1, h2, h3]

/-- A block before a block of the other colour is a run. -/
theorem runs_change {c c' : Bool} (hc : c ≠ c') (R₀ R : Finset (Fin n)) (L : List (Bool × Finset (Fin n))) :
    runs ((c, R₀) :: (c', R) :: L) = (c, R₀) :: runs ((c', R) :: L) := by
  obtain ⟨R', L', h⟩ := exists_runs_cons c' R L
  rw [runs_cons (c, R₀) ((c', R) :: L), h]
  have h1 : addRun (c, R₀) ((c', R') :: L') = (c, R₀) :: (c', R') :: L' := ite_eq_right hc
  exact h1

/-- The set `R` with the colour `c` has a site where it agrees with `B`. -/
def HasAgreement (B R : Finset (Fin n)) (c : Bool) : Prop := ∃ i ∈ R, (i ∈ B ↔ c = true)

theorem hasAgreement_union (B R₀ R : Finset (Fin n)) (c : Bool) :
    HasAgreement B (R₀ ∪ R) c ↔ HasAgreement B R₀ c ∨ HasAgreement B R c := by
  unfold HasAgreement
  constructor
  · rintro ⟨i, hi, h⟩
    rcases Finset.mem_union.1 hi with hi | hi
    · exact Or.inl ⟨i, hi, h⟩
    · exact Or.inr ⟨i, hi, h⟩
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · exact ⟨i, Finset.mem_union_left _ hi, h⟩
    · exact ⟨i, Finset.mem_union_right _ hi, h⟩

theorem agrees_cons (B : Finset (Fin n)) (p : Bool × Finset (Fin n)) (L : List (Bool × Finset (Fin n))) :
    Agrees B (p :: L) ↔ HasAgreement B p.2 p.1 ∧ Agrees B L := by
  unfold Agrees HasAgreement
  constructor
  · intro h
    exact ⟨h p (List.mem_cons_self ..), fun r hr => h r (List.mem_cons_of_mem _ hr)⟩
  · rintro ⟨h1, h2⟩ r hr
    rcases List.mem_cons.1 hr with h | h
    · rw [h]
      exact h1
    · exact h2 r h

theorem agrees_nil (B : Finset (Fin n)) : Agrees B [] := by
  intro p hp
  cases hp

/-! ## Sums over colourings -/

theorem coloured_cons (R : Finset (Fin n)) (U : List (Finset (Fin n))) (A : Fin (U.length + 1) → Bool) :
    coloured (R :: U) A = (A 0, R) :: coloured U fun i => A i.succ := by
  have h : List.ofFn (fun i : Fin (U.length + 1) => (A i, (R :: U).get i)) =
      (A 0, R) :: List.ofFn (fun i : Fin U.length => (A i.succ, U.get i)) := by
    rw [List.ofFn_succ] <;> rfl
  exact h

theorem sum_coloured_nil (f : List (Bool × Finset (Fin n)) → ℝ) :
    ∑ A : Fin ([] : List (Finset (Fin n))).length → Bool, f (coloured [] A) = f [] := by
  have h : ∀ A : Fin 0 → Bool, f (coloured [] A) = f [] := fun A => congrArg f List.ofFn_zero
  have h2 : ∑ A : Fin 0 → Bool, f (coloured [] A) = f [] := by
    first
      | (rw [Finset.sum_congr rfl fun A _ => h A, Fintype.sum_unique]; done)
      | simp [h]
  exact h2

/-- The first unit has one of two colours. -/
theorem sum_coloured_cons (f : List (Bool × Finset (Fin n)) → ℝ) (R : Finset (Fin n)) (U : List (Finset (Fin n)))
    (c : Bool) :
    ∑ A : Fin (R :: U).length → Bool, f (coloured (R :: U) A) =
      ∑ A : Fin U.length → Bool, f ((c, R) :: coloured U A) +
        ∑ A : Fin U.length → Bool, f ((!c, R) :: coloured U A) := by
  have h : ∑ A : Fin (U.length + 1) → Bool, f (coloured (R :: U) A) =
      ∑ c' : Bool, ∑ A : Fin U.length → Bool, f ((c', R) :: coloured U A) := by
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (U.length + 1) => Bool), Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun A _ => congrArg f (coloured_cons R U _)
  refine h.trans ?_
  rw [Fintype.sum_bool]
  cases c
  · exact add_comm _ _
  · rfl

/-- The total number of misfits of a coloured list. -/
def misfitSum (E : Finset (Fin n)) (L : List (Bool × Finset (Fin n))) : ℕ := (L.map fun p => misfits E p.2 p.1).sum

theorem misfitSum_cons (E : Finset (Fin n)) (c : Bool) (R : Finset (Fin n)) (L : List (Bool × Finset (Fin n))) :
    misfitSum E ((c, R) :: L) = misfits E R c + misfitSum E L := rfl

theorem misfitSum_coloured (E : Finset (Fin n)) (U : List (Finset (Fin n))) (A : Fin U.length → Bool) :
    misfitSum E (coloured U A) = ∑ i, misfits E (U.get i) (A i) := by
  have h : (coloured U A).map (fun p => misfits E p.2 p.1) = List.ofFn fun i => misfits E (U.get i) (A i) := by
    unfold coloured
    rw [List.map_ofFn]
    rfl
  unfold misfitSum
  rw [h, List.sum_ofFn]

open Classical in
/-- The weight of a coloured list, zero if a run does not agree with `B` anywhere. -/
def colourTerm (x K : ℝ) (E B : Finset (Fin n)) (L : List (Bool × Finset (Fin n))) : ℝ :=
  if Agrees B (runs L) then K ^ (runs L).length * x ^ misfitSum E L else 0

/-- The total weight of all colourings of `U`. -/
def colourSum (x K : ℝ) (E B : Finset (Fin n)) (U : List (Finset (Fin n))) : ℝ :=
  ∑ A : Fin U.length → Bool, colourTerm x K E B (coloured U A)

theorem colourTerm_nonneg {x K : ℝ} (hx : 0 ≤ x) (hK : 0 ≤ K) (E B : Finset (Fin n))
    (L : List (Bool × Finset (Fin n))) : 0 ≤ colourTerm x K E B L := by
  unfold colourTerm
  split_ifs
  · exact mul_nonneg (pow_nonneg hK _) (pow_nonneg hx _)
  · exact le_rfl

open Classical in
/-- The weight of a coloured list after a block `(c, R₀)`, without the misfits of `R₀`. -/
def headTerm (x K : ℝ) (E B : Finset (Fin n)) (c : Bool) (R₀ : Finset (Fin n)) (L : List (Bool × Finset (Fin n))) :
    ℝ :=
  if Agrees B (runs ((c, R₀) :: L)) then K ^ (runs ((c, R₀) :: L)).length * x ^ misfitSum E L else 0

theorem colourTerm_cons (x K : ℝ) (E B : Finset (Fin n)) (c : Bool) (R : Finset (Fin n))
    (L : List (Bool × Finset (Fin n))) :
    colourTerm x K E B ((c, R) :: L) = x ^ misfits E R c * headTerm x K E B c R L := by
  unfold colourTerm headTerm
  by_cases h : Agrees B (runs ((c, R) :: L))
  · rw [ite_eq_left h, ite_eq_left h, misfitSum_cons, pow_add]
    ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

theorem headTerm_same (x K : ℝ) (E B : Finset (Fin n)) (c : Bool) (R₀ R : Finset (Fin n))
    (L : List (Bool × Finset (Fin n))) :
    headTerm x K E B c R₀ ((c, R) :: L) = x ^ misfits E R c * headTerm x K E B c (R₀ ∪ R) L := by
  unfold headTerm
  rw [runs_merge c R₀ R L]
  by_cases h : Agrees B (runs ((c, R₀ ∪ R) :: L))
  · rw [ite_eq_left h, ite_eq_left h, misfitSum_cons, pow_add]
    ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

theorem headTerm_change_of_agreement (x K : ℝ) (E B : Finset (Fin n)) {c c' : Bool} (hc : c ≠ c')
    (R₀ R : Finset (Fin n)) (L : List (Bool × Finset (Fin n))) (h₀ : HasAgreement B R₀ c) :
    headTerm x K E B c R₀ ((c', R) :: L) = K * (x ^ misfits E R c' * headTerm x K E B c' R L) := by
  have h1 : Agrees B ((c, R₀) :: runs ((c', R) :: L)) ↔ HasAgreement B R₀ c ∧ Agrees B (runs ((c', R) :: L)) :=
    agrees_cons B (c, R₀) (runs ((c', R) :: L))
  unfold headTerm
  rw [runs_change hc R₀ R L]
  by_cases h : Agrees B (runs ((c', R) :: L))
  · rw [ite_eq_left (h1.2 ⟨h₀, h⟩), ite_eq_left h, List.length_cons, pow_succ, misfitSum_cons, pow_add]
    ring
  · have h2 : ¬Agrees B ((c, R₀) :: runs ((c', R) :: L)) := fun h3 => h (h1.1 h3).2
    rw [ite_eq_right h2, ite_eq_right h, mul_zero, mul_zero]

theorem headTerm_change_of_not (x K : ℝ) (E B : Finset (Fin n)) {c c' : Bool} (hc : c ≠ c')
    (R₀ R : Finset (Fin n)) (L : List (Bool × Finset (Fin n))) (h₀ : ¬HasAgreement B R₀ c) :
    headTerm x K E B c R₀ ((c', R) :: L) = 0 := by
  have h1 : Agrees B ((c, R₀) :: runs ((c', R) :: L)) ↔ HasAgreement B R₀ c ∧ Agrees B (runs ((c', R) :: L)) :=
    agrees_cons B (c, R₀) (runs ((c', R) :: L))
  unfold headTerm
  rw [runs_change hc R₀ R L]
  have h2 : ¬Agrees B ((c, R₀) :: runs ((c', R) :: L)) := fun h3 => h₀ (h1.1 h3).1
  exact ite_eq_right h2

/-! ## The recursion -/

open Classical in
/-- The total weight of the colourings of `U` after a run of colour `c`. The proposition `b` says that this run already
has a site where it agrees with `B`. -/
def pathValue (x K : ℝ) (E B : Finset (Fin n)) : List (Finset (Fin n)) → Bool → Prop → ℝ
  | [], _, b => if b then 1 else 0
  | R :: U, c, b => x ^ misfits E R c * pathValue x K E B U c (b ∨ HasAgreement B R c) +
      if b then K * (x ^ misfits E R (!c) * pathValue x K E B U (!c) (HasAgreement B R (!c))) else 0

theorem pathValue_nil_true (x K : ℝ) (E B : Finset (Fin n)) (c : Bool) {b : Prop} (hb : b) :
    pathValue x K E B [] c b = 1 := by
  first
    | exact ite_eq_left hb
    | (rw [pathValue.eq_def]; exact ite_eq_left hb)

theorem pathValue_nil_false (x K : ℝ) (E B : Finset (Fin n)) (c : Bool) {b : Prop} (hb : ¬b) :
    pathValue x K E B [] c b = 0 := by
  first
    | exact ite_eq_right hb
    | (rw [pathValue.eq_def]; exact ite_eq_right hb)

open Classical in
theorem pathValue_cons (x K : ℝ) (E B R : Finset (Fin n)) (U : List (Finset (Fin n))) (c : Bool) (b : Prop) :
    pathValue x K E B (R :: U) c b = x ^ misfits E R c * pathValue x K E B U c (b ∨ HasAgreement B R c) +
      if b then K * (x ^ misfits E R (!c) * pathValue x K E B U (!c) (HasAgreement B R (!c))) else 0 := by
  first
    | rfl
    | (rw [pathValue.eq_def]; rfl)
    | simp only [pathValue]

theorem pathValue_cons_true (x K : ℝ) (E B R : Finset (Fin n)) (U : List (Finset (Fin n))) (c : Bool) {b : Prop}
    (hb : b) :
    pathValue x K E B (R :: U) c b = x ^ misfits E R c * pathValue x K E B U c True +
      K * (x ^ misfits E R (!c) * pathValue x K E B U (!c) (HasAgreement B R (!c))) := by
  have h : (b ∨ HasAgreement B R c) = True := eq_true (Or.inl hb)
  rw [pathValue_cons, ite_eq_left hb, h]

theorem pathValue_cons_false (x K : ℝ) (E B R : Finset (Fin n)) (U : List (Finset (Fin n))) (c : Bool) {b : Prop}
    (hb : ¬b) :
    pathValue x K E B (R :: U) c b = x ^ misfits E R c * pathValue x K E B U c (HasAgreement B R c) := by
  have h : (b ∨ HasAgreement B R c) = HasAgreement B R c :=
    propext ⟨fun h1 => h1.resolve_left hb, fun h1 => Or.inr h1⟩
  rw [pathValue_cons, ite_eq_right hb, h, add_zero]

theorem pathValue_nonneg {x K : ℝ} (hx : 0 ≤ x) (hK : 0 ≤ K) (E B : Finset (Fin n)) (U : List (Finset (Fin n))) :
    ∀ (c : Bool) (b : Prop), 0 ≤ pathValue x K E B U c b := by
  induction U with
  | nil =>
    intro c b
    by_cases hb : b
    · rw [pathValue_nil_true x K E B c hb]
      exact zero_le_one
    · exact (pathValue_nil_false x K E B c hb).ge
  | cons R U ih =>
    intro c b
    by_cases hb : b
    · rw [pathValue_cons_true x K E B R U c hb]
      exact add_nonneg (mul_nonneg (pow_nonneg hx _) (ih _ _))
        (mul_nonneg hK (mul_nonneg (pow_nonneg hx _) (ih _ _)))
    · rw [pathValue_cons_false x K E B R U c hb]
      exact mul_nonneg (pow_nonneg hx _) (ih _ _)

/-- The value is largest if the run already agrees with `B`. -/
theorem pathValue_le_true {x K : ℝ} (hx : 0 ≤ x) (hK : 0 ≤ K) (E B : Finset (Fin n)) (U : List (Finset (Fin n))) :
    ∀ (c : Bool) (b : Prop), pathValue x K E B U c b ≤ pathValue x K E B U c True := by
  induction U with
  | nil =>
    intro c b
    rw [pathValue_nil_true x K E B c trivial]
    by_cases hb : b
    · exact (pathValue_nil_true x K E B c hb).le
    · rw [pathValue_nil_false x K E B c hb]
      exact zero_le_one
  | cons R U ih =>
    intro c b
    rw [pathValue_cons_true x K E B R U c trivial]
    by_cases hb : b
    · exact (pathValue_cons_true x K E B R U c hb).le
    · rw [pathValue_cons_false x K E B R U c hb]
      have h1 : x ^ misfits E R c * pathValue x K E B U c (HasAgreement B R c) ≤
          x ^ misfits E R c * pathValue x K E B U c True := mul_le_mul_of_nonneg_left (ih _ _) (pow_nonneg hx _)
      have h2 : 0 ≤ K * (x ^ misfits E R (!c) * pathValue x K E B U (!c) (HasAgreement B R (!c))) :=
        mul_nonneg hK (mul_nonneg (pow_nonneg hx _) (pathValue_nonneg hx hK E B U _ _))
      linarith only [h1, h2]

/-- The recursion computes the sum over the colourings. -/
theorem sum_headTerm (x K : ℝ) (E B : Finset (Fin n)) (U : List (Finset (Fin n))) :
    ∀ (c : Bool) (R₀ : Finset (Fin n)), ∑ A : Fin U.length → Bool, headTerm x K E B c R₀ (coloured U A) =
      K * pathValue x K E B U c (HasAgreement B R₀ c) := by
  induction U with
  | nil =>
    intro c R₀
    refine (sum_coloured_nil (headTerm x K E B c R₀)).trans ?_
    have hr : runs [(c, R₀)] = [(c, R₀)] := (runs_cons (c, R₀) []).trans rfl
    have h1 : Agrees B [(c, R₀)] ↔ HasAgreement B R₀ c ∧ Agrees B [] := agrees_cons B (c, R₀) []
    unfold headTerm
    rw [hr]
    by_cases h : HasAgreement B R₀ c
    · rw [ite_eq_left (h1.2 ⟨h, agrees_nil B⟩), pathValue_nil_true x K E B c h]
      have h2 : misfitSum E ([] : List (Bool × Finset (Fin n))) = 0 := rfl
      have h3 : [(c, R₀)].length = 1 := rfl
      rw [h2, h3, pow_zero, pow_one]
    · have h2 : ¬Agrees B [(c, R₀)] := fun h3 => h (h1.1 h3).1
      rw [ite_eq_right h2, pathValue_nil_false x K E B c h, mul_zero]
  | cons R U ih =>
    intro c R₀
    refine (sum_coloured_cons (headTerm x K E B c R₀) R U c).trans ?_
    have hc : c ≠ !c := by cases c <;> decide
    have h1 : ∑ A : Fin U.length → Bool, headTerm x K E B c R₀ ((c, R) :: coloured U A) =
        x ^ misfits E R c * (K * pathValue x K E B U c (HasAgreement B (R₀ ∪ R) c)) := by
      rw [← ih c (R₀ ∪ R), Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ => headTerm_same x K E B c R₀ R (coloured U A)
    by_cases h : HasAgreement B R₀ c
    · have h2 : ∑ A : Fin U.length → Bool, headTerm x K E B c R₀ ((!c, R) :: coloured U A) =
          K * (x ^ misfits E R (!c) * (K * pathValue x K E B U (!c) (HasAgreement B R (!c)))) := by
        rw [← ih (!c) R, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun A _ => headTerm_change_of_agreement x K E B hc R₀ R (coloured U A) h
      have h3 : HasAgreement B (R₀ ∪ R) c = True := eq_true ((hasAgreement_union B R₀ R c).2 (Or.inl h))
      rw [h1, h2, h3, pathValue_cons_true x K E B R U c h]
      ring
    · have h2 : ∑ A : Fin U.length → Bool, headTerm x K E B c R₀ ((!c, R) :: coloured U A) = 0 :=
        Finset.sum_eq_zero fun A _ => headTerm_change_of_not x K E B hc R₀ R (coloured U A) h
      have h3 : HasAgreement B (R₀ ∪ R) c = HasAgreement B R c :=
        propext ((hasAgreement_union B R₀ R c).trans
          ⟨fun h4 => h4.resolve_left h, fun h4 => Or.inr h4⟩)
      rw [h1, h2, h3, pathValue_cons_false x K E B R U c h]
      ring

/-! ## Arithmetic of one step

The values after the unit are `a` (right run), `t`, `g`, `h` (wrong run without agreement, with agreement, with the
agreement given by the unit), `k` (right run with the agreement given by the unit). The weights of the two colours of
the unit are `p` (right) and `r` (wrong), and `f` is the factor of the unit. -/

theorem step_same_real {K w a t g h k p r f M Y : ℝ} (hK : 1 ≤ K) (hw : 1 ≤ w) (hY : Y = K ^ 2 * w ^ 2)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hka : k ≤ a) (hhg : h ≤ g) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (h1 : a + K * (w - 1) * t ≤ M) (h2 : g ≤ K * w * M)
    (hc : (p = 1 ∧ r * w ≤ w - 1 ∧ h = t ∧ f = 1) ∨ f = p + Y * r) :
    ((p * a + K * (r * h)) + K * (w - 1) * (r * h) ≤ M * f ∧ r * g + K * (p * k) ≤ K * w * (M * f)) ∧
      K * (p * k + r * h) ≤ K * (M * f) := by
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hw0 : 0 ≤ w := by linarith only [hw]
  have hw1 : 0 ≤ w - 1 := by linarith only [hw]
  have haM : a ≤ M := by
    have h3 : 0 ≤ K * (w - 1) * t := mul_nonneg (mul_nonneg hK0 hw1) ht
    linarith only [h3, h1]
  have hM : 0 ≤ M := ha.trans haM
  have hrg : r * g ≤ r * (K * w * M) := mul_le_mul_of_nonneg_left h2 hr
  rcases hc with ⟨hp1, hrw, hht, hf⟩ | hf
  · have e1 : K * t * (r * w) ≤ K * t * (w - 1) := mul_le_mul_of_nonneg_left hrw (mul_nonneg hK0 ht)
    have e2 : K * M * (r * w) ≤ K * M * (w - 1) := mul_le_mul_of_nonneg_left hrw (mul_nonneg hK0 hM)
    have e3 : K * k ≤ K * M := mul_le_mul_of_nonneg_left (hka.trans haM) hK0
    have e4 : r ≤ K * (w - 1) :=
      calc r ≤ r * w := le_mul_of_one_le_right hr hw
        _ ≤ w - 1 := hrw
        _ ≤ K * (w - 1) := le_mul_of_one_le_left hw1 hK
    have e5 : r * t ≤ K * (w - 1) * t := mul_le_mul_of_nonneg_right e4 ht
    rw [hp1, hht, hf]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · calc (1 * a + K * (r * t)) + K * (w - 1) * (r * t) = a + K * t * (r * w) := by ring
        _ ≤ a + K * t * (w - 1) := by linarith only [e1]
        _ = a + K * (w - 1) * t := by ring
        _ ≤ M * 1 := by linarith only [h1]
    · calc r * g + K * (1 * k) = r * g + K * k := by ring
        _ ≤ r * (K * w * M) + K * M := add_le_add hrg e3
        _ = K * M * (r * w) + K * M := by ring
        _ ≤ K * M * (w - 1) + K * M := by linarith only [e2]
        _ = K * w * (M * 1) := by ring
    · refine mul_le_mul_of_nonneg_left ?_ hK0
      linarith only [e5, h1, hka]
  · have hz1 : 1 ≤ K * w := one_le_mul_of_one_le_of_one_le hK hw
    have hz0 : 0 ≤ K * w := by linarith only [hz1]
    have hrM : 0 ≤ r * M := mul_nonneg hr hM
    have hpM : 0 ≤ p * M := mul_nonneg hp hM
    have hrh : r * h ≤ r * (K * w * M) := mul_le_mul_of_nonneg_left (hhg.trans h2) hr
    have hpa : p * a ≤ p * M := mul_le_mul_of_nonneg_left haM hp
    have hpk : p * k ≤ p * M := mul_le_mul_of_nonneg_left (hka.trans haM) hp
    have hzz : K * w * (r * M) ≤ K * w * (K * w * (r * M)) := le_mul_of_one_le_left (mul_nonneg hz0 hrM) hz1
    rw [hf, hY]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have e1 : K * w * (r * h) ≤ K * w * (r * (K * w * M)) := mul_le_mul_of_nonneg_left hrh hz0
      calc (p * a + K * (r * h)) + K * (w - 1) * (r * h) = p * a + K * w * (r * h) := by ring
        _ ≤ p * M + K * w * (r * (K * w * M)) := add_le_add hpa e1
        _ = M * (p + K ^ 2 * w ^ 2 * r) := by ring
    · have e1 : K * (p * k) ≤ K * (p * M) := mul_le_mul_of_nonneg_left hpk hK0
      have e2 : K * (p * M) ≤ w * (K * (p * M)) := le_mul_of_one_le_left (mul_nonneg hK0 hpM) hw
      have e3 : K * w * (K * w * (r * M)) ≤ K * w * (K * w * (K * w * (r * M))) := mul_le_mul_of_nonneg_left hzz hz0
      calc r * g + K * (p * k) ≤ r * (K * w * M) + K * (p * M) := add_le_add hrg e1
        _ = K * w * (r * M) + K * (p * M) := by ring
        _ ≤ K * w * (K * w * (K * w * (r * M))) + w * (K * (p * M)) := add_le_add (hzz.trans e3) e2
        _ = K * w * (M * (p + K ^ 2 * w ^ 2 * r)) := by ring
    · refine mul_le_mul_of_nonneg_left ?_ hK0
      calc p * k + r * h ≤ p * M + r * (K * w * M) := add_le_add hpk hrh
        _ = p * M + K * w * (r * M) := by ring
        _ ≤ p * M + K * w * (K * w * (r * M)) := add_le_add le_rfl hzz
        _ = M * (p + K ^ 2 * w ^ 2 * r) := by ring

theorem step_change_real {K w a t g h k p r f M Y : ℝ} (hK : 1 ≤ K) (hw : 1 ≤ w) (hY : Y = K ^ 2 * w ^ 2)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hka : k ≤ a) (hhg : h ≤ g) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (h1 : a + K * (w - 1) * t ≤ M) (h2 : g ≤ K * w * M)
    (hc : (p = 1 ∧ r * w ≤ w - 1 ∧ h = t ∧ f = 1) ∨ f = p + Y * r) :
    (r * g + K * (p * k)) + K * (w - 1) * (p * k) ≤ K * (1 + Y) ^ 2 * (M * f) ∧
      p * a + K * (r * h) ≤ K * w * (K * (1 + Y) ^ 2 * (M * f)) := by
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hw0 : 0 ≤ w := by linarith only [hw]
  have hw1 : 0 ≤ w - 1 := by linarith only [hw]
  have haM : a ≤ M := by
    have h3 : 0 ≤ K * (w - 1) * t := mul_nonneg (mul_nonneg hK0 hw1) ht
    linarith only [h3, h1]
  have hM : 0 ≤ M := ha.trans haM
  have hz1 : 1 ≤ K * w := one_le_mul_of_one_le_of_one_le hK hw
  have hz0 : 0 ≤ K * w := by linarith only [hz1]
  have hzY : K * w ≤ Y := by
    rw [hY]
    calc K * w ≤ K * w * (K * w) := le_mul_of_one_le_right hz0 hz1
      _ = K ^ 2 * w ^ 2 := by ring
  have hY1 : 1 ≤ Y := hz1.trans hzY
  have hY0 : 0 ≤ Y := by linarith only [hY1]
  have hwY : w ≤ 1 + Y := by
    have h3 : w ≤ K * w := le_mul_of_one_le_left hw0 hK
    linarith only [h3, hzY]
  have hf : 0 ≤ f ∧ p + Y * r ≤ (1 + Y) * f := by
    rcases hc with ⟨hp1, hrw, _, hf⟩ | hf
    · have hr1 : r ≤ 1 := by
        by_contra h4
        have h5 : 1 * w ≤ r * w := mul_le_mul_of_nonneg_right (le_of_lt (not_le.1 h4)) hw0
        linarith only [h5, hrw]
      have h3 : Y * r ≤ Y * 1 := mul_le_mul_of_nonneg_left hr1 hY0
      rw [hp1, hf]
      exact ⟨zero_le_one, by linarith only [h3]⟩
    · have hf0 : 0 ≤ f := by
        rw [hf]
        exact add_nonneg hp (mul_nonneg hY0 hr)
      refine ⟨hf0, ?_⟩
      rw [← hf]
      exact le_mul_of_one_le_left hf0 (by linarith only [hY0])
  obtain ⟨hf0, hpr⟩ := hf
  have hN : 0 ≤ M * f := mul_nonneg hM hf0
  have hprM : (p + Y * r) * M ≤ (1 + Y) * (M * f) :=
    calc (p + Y * r) * M ≤ (1 + Y) * f * M := mul_le_mul_of_nonneg_right hpr hM
      _ = (1 + Y) * (M * f) := by ring
  constructor
  · have b1 : r * g ≤ r * (K * w * M) := mul_le_mul_of_nonneg_left h2 hr
    have b2 : K * w * (p * k) ≤ K * w * (p * M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hka.trans haM) hp) hz0
    have b3 : r ≤ Y * r := le_mul_of_one_le_left hr hY1
    have b4 : (p + r) * M ≤ (p + Y * r) * M := mul_le_mul_of_nonneg_right (by linarith only [b3]) hM
    have b5 : K * w ≤ K * (1 + Y) := mul_le_mul_of_nonneg_left hwY hK0
    calc (r * g + K * (p * k)) + K * (w - 1) * (p * k) = r * g + K * w * (p * k) := by ring
      _ ≤ r * (K * w * M) + K * w * (p * M) := add_le_add b1 b2
      _ = K * w * ((p + r) * M) := by ring
      _ ≤ K * (1 + Y) * ((1 + Y) * (M * f)) :=
          mul_le_mul b5 (b4.trans hprM) (mul_nonneg (add_nonneg hp hr) hM)
            (mul_nonneg hK0 (by linarith only [hY0]))
      _ = K * (1 + Y) ^ 2 * (M * f) := by ring
  · have b1 : p * a ≤ p * M := mul_le_mul_of_nonneg_left haM hp
    have b2 : K * (r * h) ≤ K * (r * (K * w * M)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hhg.trans h2) hr) hK0
    have b3 : K * (r * (K * w * M)) ≤ w * (K * (r * (K * w * M))) :=
      le_mul_of_one_le_left (mul_nonneg hK0 (mul_nonneg hr (mul_nonneg hz0 hM))) hw
    have b4 : 1 ≤ K * w * (K * (1 + Y)) :=
      one_le_mul_of_one_le_of_one_le hz1 (one_le_mul_of_one_le_of_one_le hK (by linarith only [hY0]))
    have b5 : 0 ≤ (1 + Y) * (M * f) := mul_nonneg (by linarith only [hY0]) hN
    calc p * a + K * (r * h) ≤ p * M + w * (K * (r * (K * w * M))) := add_le_add b1 (b2.trans b3)
      _ = (p + Y * r) * M := by rw [hY]; ring
      _ ≤ (1 + Y) * (M * f) := hprM
      _ ≤ K * w * (K * (1 + Y)) * ((1 + Y) * (M * f)) := le_mul_of_one_le_left b5 b4
      _ = K * w * (K * (1 + Y) ^ 2 * (M * f)) := by ring

/-! ## The invariant -/

/-- The bound for the units `Q`, each with its chosen site, after a unit with chosen site `s`. -/
def pathBound (x K w : ℝ) (E B : Finset (Fin n)) (Q : List (Finset (Fin n) × Fin n)) (s : Fin n) : ℝ :=
  (K * (1 + K ^ 2 * w ^ 2) ^ 2) ^ cuts (s :: Q.map Prod.snd) E *
    (Q.map fun p => unitFactor x (K ^ 2 * w ^ 2) E B p.1 p.2).prod

theorem pathBound_nil (x K w : ℝ) (E B : Finset (Fin n)) (s : Fin n) : pathBound x K w E B [] s = 1 := by
  have h : cuts (s :: ([] : List (Finset (Fin n) × Fin n)).map Prod.snd) E = 0 := rfl
  unfold pathBound
  rw [h, pow_zero, List.map_nil, List.prod_nil, mul_one]

theorem cuts_cons_cons (a b : Fin n) (F : List (Fin n)) (E : Finset (Fin n)) :
    cuts (a :: b :: F) E = (if a ∈ E ↔ b ∈ E then 0 else 1) + cuts (b :: F) E := rfl

theorem pathBound_cons_same (x K w : ℝ) (E B : Finset (Fin n)) (u : Finset (Fin n) × Fin n)
    (Q : List (Finset (Fin n) × Fin n)) {s : Fin n} (h : s ∈ E ↔ u.2 ∈ E) :
    pathBound x K w E B (u :: Q) s = pathBound x K w E B Q u.2 * unitFactor x (K ^ 2 * w ^ 2) E B u.1 u.2 := by
  have h1 : cuts (s :: (u :: Q).map Prod.snd) E = cuts (u.2 :: Q.map Prod.snd) E := by
    rw [List.map_cons, cuts_cons_cons, ite_eq_left h, zero_add]
  unfold pathBound
  rw [h1, List.map_cons, List.prod_cons]
  have key : ∀ a b c : ℝ, a * (b * c) = a * c * b := fun a b c => by ring
  exact key _ _ _

theorem pathBound_cons_change (x K w : ℝ) (E B : Finset (Fin n)) (u : Finset (Fin n) × Fin n)
    (Q : List (Finset (Fin n) × Fin n)) {s : Fin n} (h : ¬(s ∈ E ↔ u.2 ∈ E)) :
    pathBound x K w E B (u :: Q) s = K * (1 + K ^ 2 * w ^ 2) ^ 2 *
      (pathBound x K w E B Q u.2 * unitFactor x (K ^ 2 * w ^ 2) E B u.1 u.2) := by
  have h1 : cuts (s :: (u :: Q).map Prod.snd) E = 1 + cuts (u.2 :: Q.map Prod.snd) E := by
    rw [List.map_cons, cuts_cons_cons, ite_eq_right h]
  unfold pathBound
  rw [h1, List.map_cons, List.prod_cons, pow_add, pow_one]
  have key : ∀ a b c d : ℝ, a * b * (c * d) = a * (b * d * c) := fun a b c d => by ring
  exact key _ _ _ _

theorem decide_eq_not_decide {a b : Prop} [Decidable a] [Decidable b] (h : ¬(a ↔ b)) : decide a = !decide b := by
  by_cases ha : a <;> by_cases hb : b <;> simp_all

theorem not_iff_not_decide (E : Finset (Fin n)) (s : Fin n) : ¬(s ∈ E ↔ (!decide (s ∈ E)) = true) := by
  by_cases h : s ∈ E <;> simp [h]

/-- The two kinds of units: ordinary ones, on which `E` is constant and equal to `B`, and special ones. -/
theorem unit_cases {x w : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hw : 1 ≤ w) (hxw : x * w = w - 1) (Y : ℝ)
    (E B R : Finset (Fin n)) {s : Fin n} (hs : s ∈ R) :
    (x ^ misfits E R (decide (s ∈ E)) = 1 ∧ x ^ misfits E R (!decide (s ∈ E)) * w ≤ w - 1 ∧
        ¬HasAgreement B R (!decide (s ∈ E)) ∧ unitFactor x Y E B R s = 1) ∨
      unitFactor x Y E B R s = x ^ misfits E R (decide (s ∈ E)) + Y * x ^ misfits E R (!decide (s ∈ E)) := by
  by_cases h : ∀ i ∈ R, (i ∈ E ↔ s ∈ E) ∧ (i ∈ E ↔ i ∈ B)
  · left
    have h0 : misfits E R (decide (s ∈ E)) = 0 := by
      unfold misfits
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi hn
      exact hn ((h i hi).1.trans decide_eq_true_iff.symm)
    have h1 : misfits E R (!decide (s ∈ E)) ≠ 0 := by
      unfold misfits
      intro h2
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h2
      exact h2 hs (not_iff_not_decide E s)
    refine ⟨by rw [h0, pow_zero], ?_, ?_, ?_⟩
    · have h2 : x ^ misfits E R (!decide (s ∈ E)) ≤ x := pow_le_of_le_one hx0.le hx1.le h1
      calc x ^ misfits E R (!decide (s ∈ E)) * w ≤ x * w := mul_le_mul_of_nonneg_right h2 (by linarith only [hw])
        _ = w - 1 := hxw
    · rintro ⟨i, hi, hib⟩
      exact not_iff_not_decide E s (((h i hi).1.symm.trans (h i hi).2).trans hib)
    · unfold unitFactor
      exact ite_eq_left h
  · right
    unfold unitFactor
    exact ite_eq_right h

/-- The hypothesis on the unit in the form used by the arithmetic of one step. -/
theorem unit_cases_value {x K w : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hw : 1 ≤ w) (hxw : x * w = w - 1) (Y : ℝ)
    (E B R : Finset (Fin n)) {s : Fin n} (hs : s ∈ R) (U : List (Finset (Fin n))) :
    (x ^ misfits E R (decide (s ∈ E)) = 1 ∧ x ^ misfits E R (!decide (s ∈ E)) * w ≤ w - 1 ∧
        pathValue x K E B U (!decide (s ∈ E)) (HasAgreement B R (!decide (s ∈ E))) =
          pathValue x K E B U (!decide (s ∈ E)) False ∧ unitFactor x Y E B R s = 1) ∨
      unitFactor x Y E B R s = x ^ misfits E R (decide (s ∈ E)) + Y * x ^ misfits E R (!decide (s ∈ E)) := by
  rcases unit_cases hx0 hx1 hw hxw Y E B R hs with ⟨h1, h2, h3, h4⟩ | h
  · refine Or.inl ⟨h1, h2, ?_, h4⟩
    rw [eq_false h3]
  · exact Or.inr h

/-- **Invariant of the recursion.** -/
theorem pathValue_le {x K w : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hK : 1 ≤ K) (hw : 1 ≤ w) (hxw : x * w = w - 1)
    (E B : Finset (Fin n)) (Q : List (Finset (Fin n) × Fin n)) :
    ∀ s : Fin n, (∀ u ∈ Q, u.2 ∈ u.1) →
      pathValue x K E B (Q.map Prod.fst) (decide (s ∈ E)) True +
          K * (w - 1) * pathValue x K E B (Q.map Prod.fst) (!decide (s ∈ E)) False ≤ pathBound x K w E B Q s ∧
        pathValue x K E B (Q.map Prod.fst) (!decide (s ∈ E)) True ≤ K * w * pathBound x K w E B Q s := by
  have hK0 : 0 ≤ K := by linarith only [hK]
  induction Q with
  | nil =>
    intro s _
    have h1 : 1 ≤ K * w := one_le_mul_of_one_le_of_one_le hK hw
    rw [pathBound_nil, List.map_nil, pathValue_nil_true x K E B (decide (s ∈ E)) trivial,
      pathValue_nil_true x K E B (!decide (s ∈ E)) trivial,
      pathValue_nil_false x K E B (!decide (s ∈ E)) not_false]
    constructor
    · have h2 : 1 + K * (w - 1) * 0 = (1 : ℝ) := by ring
      exact h2.le
    · linarith only [h1]
  | cons u Q ih =>
    intro s hQ
    have hs : u.2 ∈ u.1 := hQ u (List.mem_cons_self ..)
    obtain ⟨i1, i2⟩ := ih u.2 fun v hv => hQ v (List.mem_cons_of_mem _ hv)
    have hc := unit_cases_value (K := K) hx0 hx1 hw hxw (K ^ 2 * w ^ 2) E B u.1 hs (Q.map Prod.fst)
    obtain ⟨e, he⟩ : ∃ e : Bool, e = decide (u.2 ∈ E) := ⟨_, rfl⟩
    rw [← he] at i1 i2 hc
    have ha := pathValue_nonneg hx0.le hK0 E B (Q.map Prod.fst) e True
    have ht := pathValue_nonneg hx0.le hK0 E B (Q.map Prod.fst) (!e) False
    have hka := pathValue_le_true hx0.le hK0 E B (Q.map Prod.fst) e (HasAgreement B u.1 e)
    have hhg := pathValue_le_true hx0.le hK0 E B (Q.map Prod.fst) (!e) (HasAgreement B u.1 (!e))
    have hp : 0 ≤ x ^ misfits E u.1 e := pow_nonneg hx0.le _
    have hr : 0 ≤ x ^ misfits E u.1 (!e) := pow_nonneg hx0.le _
    have e1 := pathValue_cons_true x K E B u.1 (Q.map Prod.fst) e trivial
    have e2 := pathValue_cons_false x K E B u.1 (Q.map Prod.fst) (!e) not_false
    have e3 := pathValue_cons_true x K E B u.1 (Q.map Prod.fst) (!e) trivial
    have e4 := pathValue_cons_false x K E B u.1 (Q.map Prod.fst) e not_false
    rw [Bool.not_not] at e3
    by_cases h0 : s ∈ E ↔ u.2 ∈ E
    · have hd : decide (s ∈ E) = e := by
        rw [he]
        exact decide_eq_decide.2 h0
      have h3 := (step_same_real hK hw rfl ha ht hka hhg hp hr i1 i2 hc).1
      rw [hd, pathBound_cons_same x K w E B u Q h0, List.map_cons, e1, e2, e3]
      exact h3
    · have hd : decide (s ∈ E) = !e := by
        rw [he]
        exact decide_eq_not_decide h0
      have h3 := step_change_real hK hw rfl ha ht hka hhg hp hr i1 i2 hc
      rw [hd, Bool.not_not, pathBound_cons_change x K w E B u Q h0, List.map_cons, e1, e3, e4]
      exact h3

/-- **Sum over all colourings**, for a list of units with chosen sites. -/
theorem colourSum_le {x K w : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hK : 1 ≤ K) (hw : 1 ≤ w) (hxw : x * w = w - 1)
    (E B : Finset (Fin n)) (Q : List (Finset (Fin n) × Fin n)) (hQ : ∀ u ∈ Q, u.2 ∈ u.1) :
    colourSum x K E B (Q.map Prod.fst) ≤
      K * ((K * (1 + K ^ 2 * w ^ 2) ^ 2) ^ cuts (Q.map Prod.snd) E *
        (Q.map fun p => unitFactor x (K ^ 2 * w ^ 2) E B p.1 p.2).prod) := by
  have hK0 : 0 ≤ K := by linarith only [hK]
  rcases Q with _ | ⟨u, Q⟩
  · have h1 : colourSum x K E B (([] : List (Finset (Fin n) × Fin n)).map Prod.fst) = 1 := by
      refine (sum_coloured_nil (colourTerm x K E B)).trans ?_
      have h2 : Agrees B (runs ([] : List (Bool × Finset (Fin n)))) := agrees_nil B
      unfold colourTerm
      rw [ite_eq_left h2]
      have h3 : misfitSum E ([] : List (Bool × Finset (Fin n))) = 0 := rfl
      have h4 : (runs ([] : List (Bool × Finset (Fin n)))).length = 0 := rfl
      rw [h3, h4, pow_zero, pow_zero, mul_one]
    have h2 : cuts (([] : List (Finset (Fin n) × Fin n)).map Prod.snd) E = 0 := rfl
    rw [h1, h2, pow_zero, List.map_nil, List.prod_nil]
    linarith only [hK]
  · have hs : u.2 ∈ u.1 := hQ u (List.mem_cons_self ..)
    obtain ⟨i1, i2⟩ :=
      pathValue_le hx0 hx1 hK hw hxw E B Q u.2 fun v hv => hQ v (List.mem_cons_of_mem _ hv)
    have hc := unit_cases_value (K := K) hx0 hx1 hw hxw (K ^ 2 * w ^ 2) E B u.1 hs (Q.map Prod.fst)
    have hsum : colourSum x K E B ((u :: Q).map Prod.fst) =
        x ^ misfits E u.1 (decide (u.2 ∈ E)) *
            (K * pathValue x K E B (Q.map Prod.fst) (decide (u.2 ∈ E)) (HasAgreement B u.1 (decide (u.2 ∈ E)))) +
          x ^ misfits E u.1 (!decide (u.2 ∈ E)) * (K * pathValue x K E B (Q.map Prod.fst) (!decide (u.2 ∈ E))
            (HasAgreement B u.1 (!decide (u.2 ∈ E)))) := by
      rw [List.map_cons]
      unfold colourSum
      refine (sum_coloured_cons (colourTerm x K E B) u.1 (Q.map Prod.fst) (decide (u.2 ∈ E))).trans ?_
      rw [← sum_headTerm x K E B (Q.map Prod.fst) (decide (u.2 ∈ E)) u.1,
        ← sum_headTerm x K E B (Q.map Prod.fst) (!decide (u.2 ∈ E)) u.1, Finset.mul_sum, Finset.mul_sum]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun A _ => colourTerm_cons x K E B _ u.1 (coloured (Q.map Prod.fst) A))
        (Finset.sum_congr rfl fun A _ => colourTerm_cons x K E B _ u.1 (coloured (Q.map Prod.fst) A))
    have ha := pathValue_nonneg hx0.le hK0 E B (Q.map Prod.fst) (decide (u.2 ∈ E)) True
    have ht := pathValue_nonneg hx0.le hK0 E B (Q.map Prod.fst) (!decide (u.2 ∈ E)) False
    have hka := pathValue_le_true hx0.le hK0 E B (Q.map Prod.fst) (decide (u.2 ∈ E))
      (HasAgreement B u.1 (decide (u.2 ∈ E)))
    have hhg := pathValue_le_true hx0.le hK0 E B (Q.map Prod.fst) (!decide (u.2 ∈ E))
      (HasAgreement B u.1 (!decide (u.2 ∈ E)))
    have hp : 0 ≤ x ^ misfits E u.1 (decide (u.2 ∈ E)) := pow_nonneg hx0.le _
    have hr : 0 ≤ x ^ misfits E u.1 (!decide (u.2 ∈ E)) := pow_nonneg hx0.le _
    have h3 := (step_same_real hK hw rfl ha ht hka hhg hp hr i1 i2 hc).2
    have h4 : pathBound x K w E B Q u.2 * unitFactor x (K ^ 2 * w ^ 2) E B u.1 u.2 =
        (K * (1 + K ^ 2 * w ^ 2) ^ 2) ^ cuts ((u :: Q).map Prod.snd) E *
          ((u :: Q).map fun p => unitFactor x (K ^ 2 * w ^ 2) E B p.1 p.2).prod := by
      unfold pathBound
      rw [List.map_cons, List.map_cons, List.prod_cons]
      have key : ∀ a b c : ℝ, a * b * c = a * (c * b) := fun a b c => by ring
      exact key _ _ _
    rw [hsum, ← h4]
    refine le_trans (le_of_eq ?_) h3
    ring

theorem inv_one_sub_facts {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 ≤ (1 - x)⁻¹ ∧ x * (1 - x)⁻¹ = (1 - x)⁻¹ - 1 := by
  have h0 : 0 < 1 - x := by linarith only [hx1]
  have h1 : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  have h2 : x * (1 - x)⁻¹ = (1 - x)⁻¹ - 1 := by linear_combination (-1 : ℝ) * h1
  have h3 : 0 ≤ x * (1 - x)⁻¹ := mul_nonneg hx0.le (inv_nonneg.2 h0.le)
  exact ⟨by linarith only [h2, h3], h2⟩

end PathWeight

open PathWeight

open Classical in
/-- **Sum over the colourings of a path of units.** -/
theorem path_sum_le {x K : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hK : 1 ≤ K) (E B : Finset (Fin n))
    (U : List (Finset (Fin n))) (s : Fin U.length → Fin n) (hs : ∀ i, s i ∈ U.get i) :
    ∑ A : Fin U.length → Bool with (∃ i j, A i ≠ A j) ∧ Agrees B (runs (coloured U A)),
        K ^ (runs (coloured U A)).length * x ^ ∑ i, misfits E (U.get i) (A i) ≤
      K * (K * (1 + K ^ 2 / (1 - x) ^ 2) ^ 2) ^ cuts (List.ofFn s) E *
        ∏ i, unitFactor x (K ^ 2 / (1 - x) ^ 2) E B (U.get i) (s i) := by
  obtain ⟨hw, hxw⟩ := inv_one_sub_facts hx0 hx1
  have hY : K ^ 2 / (1 - x) ^ 2 = K ^ 2 * ((1 - x)⁻¹) ^ 2 := by rw [div_eq_mul_inv, inv_pow]
  obtain ⟨Q, hQdef⟩ : ∃ Q : List (Finset (Fin n) × Fin n), Q = List.ofFn fun i => (U.get i, s i) := ⟨_, rfl⟩
  have h1 : Q.map Prod.fst = U := by
    have h : Q.map Prod.fst = List.ofFn U.get := by
      rw [hQdef, List.map_ofFn]
      rfl
    rw [h, List.ofFn_get]
  have h2 : Q.map Prod.snd = List.ofFn s := by
    rw [hQdef, List.map_ofFn]
    rfl
  have h3 : (Q.map fun p => unitFactor x (K ^ 2 * ((1 - x)⁻¹) ^ 2) E B p.1 p.2).prod =
      ∏ i, unitFactor x (K ^ 2 * ((1 - x)⁻¹) ^ 2) E B (U.get i) (s i) := by
    rw [hQdef, List.map_ofFn, List.prod_ofFn]
    rfl
  have h4 : ∀ u ∈ Q, u.2 ∈ u.1 := by
    intro u hu
    rw [hQdef] at hu
    obtain ⟨i, hi⟩ := List.mem_ofFn.1 hu
    rw [← hi]
    exact hs i
  have core := colourSum_le hx0 hx1 hK hw hxw E B Q h4
  rw [h1, h2, h3] at core
  rw [hY]
  refine le_trans ?_ (core.trans (le_of_eq (mul_assoc _ _ _).symm))
  unfold colourSum
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun A _ => ?_
  split_ifs with h
  · have e : colourTerm x K E B (coloured U A) =
        K ^ (runs (coloured U A)).length * x ^ ∑ i, misfits E (U.get i) (A i) := by
      unfold colourTerm
      rw [ite_eq_left h.2, misfitSum_coloured]
    exact e.ge
  · exact colourTerm_nonneg hx0.le (by linarith only [hK]) E B _

end BlockEquilibration.Collision

end
