import Designs.Strong.Additive.HigherMoments.Matchings.SetAverages

/-!
# The set chain of a circuit and domination of functions of a set

One gate of the two-copy sign chain replaces a set of sites that it crosses by the set with both ends, with weight
`1/(q² + 1)`, or by the set with neither end. `setRun q φ S` is the function `φ` of the set averaged over this process.

`Dom f F` says that `f = ∑_S c_S up_S` and `F = ∑_S C_S up_S` with `|c_S| ≤ C_S`, where `up_S A = 1` if `S ⊆ A` and `0`
otherwise. It is stated as an inductive predicate, so that each use is an induction with three cases.

## Main results

* `setRun_append`, `setRun_mono`, `setRun_permAvg`, `setRun_matchAvg`: `setRun` is a monotone linear map, and circuits
  compose.
* `Dom.mul`, `Dom.setRun`, `Dom.permAvg`, `Dom.matchAvg`: products, circuits and averages preserve domination.
* `Dom.apply_empty_le`: a dominating function is nonnegative and least at the empty set.
-/

open Finset

noncomputable section

namespace StrongDesign

open StrongKDesign

variable {n : ℕ} {q : ℝ}

/-! ## The set chain -/

/-- One gate `e` applied to a function `φ` of a set of sites. If `e` has exactly one end in `A`, the set gets both ends
with weight `1/(q² + 1)` and loses both ends otherwise. -/
def setStep (q : ℝ) (e : Edge n) (φ : Finset (Fin n) → ℝ) (A : Finset (Fin n)) : ℝ :=
  if e.1.1 ∈ A ↔ e.1.2 ∈ A then φ A
  else 1 / (q ^ 2 + 1) * φ (insert e.1.1 (insert e.1.2 A)) +
    (1 - 1 / (q ^ 2 + 1)) * φ ((A.erase e.1.1).erase e.1.2)

/-- A circuit applied to a function `φ` of a set of sites. The head of the list acts first on the set. -/
def setRun (q : ℝ) (φ : Finset (Fin n) → ℝ) : List (Edge n) → Finset (Fin n) → ℝ
  | [], A => φ A
  | e :: S, A => setStep q e (setRun q φ S) A

private theorem setStep_same {e : Edge n} {φ : Finset (Fin n) → ℝ} {A : Finset (Fin n)}
    (h : e.1.1 ∈ A ↔ e.1.2 ∈ A) : setStep q e φ A = φ A := by
  unfold setStep
  rw [ite_eq_left h]

private theorem setStep_cross {e : Edge n} {φ : Finset (Fin n) → ℝ} {A : Finset (Fin n)}
    (h : ¬ (e.1.1 ∈ A ↔ e.1.2 ∈ A)) :
    setStep q e φ A = 1 / (q ^ 2 + 1) * φ (insert e.1.1 (insert e.1.2 A)) +
      (1 - 1 / (q ^ 2 + 1)) * φ ((A.erase e.1.1).erase e.1.2) := by
  unfold setStep
  rw [ite_eq_right h]

private theorem setRun_cons (q : ℝ) (φ : Finset (Fin n) → ℝ) (e : Edge n) (S : List (Edge n)) (A : Finset (Fin n)) :
    setRun q φ (e :: S) A = setStep q e (setRun q φ S) A := rfl

private theorem rate_mem (q : ℝ) : 0 ≤ 1 / (q ^ 2 + 1) ∧ 0 ≤ 1 - 1 / (q ^ 2 + 1) := by
  have h : 1 ≤ q ^ 2 + 1 := by linarith only [sq_nonneg q]
  exact ⟨by positivity, sub_nonneg.2 ((div_le_one (by positivity)).2 h)⟩

private theorem setStep_add (q : ℝ) (e : Edge n) (φ ψ : Finset (Fin n) → ℝ) (A : Finset (Fin n)) :
    setStep q e (fun B => φ B + ψ B) A = setStep q e φ A + setStep q e ψ A := by
  by_cases h : e.1.1 ∈ A ↔ e.1.2 ∈ A
  · rw [setStep_same h, setStep_same h, setStep_same h]
  · rw [setStep_cross h, setStep_cross h, setStep_cross h]
    ring

private theorem setStep_const_mul (q c : ℝ) (e : Edge n) (φ : Finset (Fin n) → ℝ) (A : Finset (Fin n)) :
    setStep q e (fun B => c * φ B) A = c * setStep q e φ A := by
  by_cases h : e.1.1 ∈ A ↔ e.1.2 ∈ A
  · rw [setStep_same h, setStep_same h]
  · rw [setStep_cross h, setStep_cross h]
    ring

theorem setRun_append (q : ℝ) (φ : Finset (Fin n) → ℝ) (S S' : List (Edge n)) (A : Finset (Fin n)) :
    setRun q φ (S ++ S') A = setRun q (setRun q φ S') S A := by
  induction S generalizing A with
  | nil => rfl
  | cons e S ih =>
    have h : setRun q φ (S ++ S') = setRun q (setRun q φ S') S := funext ih
    rw [List.cons_append, setRun_cons, setRun_cons, h]

theorem setRun_empty (q : ℝ) (φ : Finset (Fin n) → ℝ) (S : List (Edge n)) : setRun q φ S ∅ = φ ∅ := by
  induction S with
  | nil => rfl
  | cons e S ih =>
    have h : e.1.1 ∈ (∅ : Finset (Fin n)) ↔ e.1.2 ∈ (∅ : Finset (Fin n)) :=
      iff_of_false (notMem_empty _) (notMem_empty _)
    rw [setRun_cons, setStep_same h, ih]

theorem setRun_mono (q : ℝ) {φ ψ : Finset (Fin n) → ℝ} (h : ∀ A, φ A ≤ ψ A) (S : List (Edge n))
    (A : Finset (Fin n)) : setRun q φ S A ≤ setRun q ψ S A := by
  induction S generalizing A with
  | nil => exact h A
  | cons e S ih =>
    rw [setRun_cons, setRun_cons]
    by_cases hc : e.1.1 ∈ A ↔ e.1.2 ∈ A
    · rw [setStep_same hc, setStep_same hc]
      exact ih A
    · rw [setStep_cross hc, setStep_cross hc]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (rate_mem q).1)
        (mul_le_mul_of_nonneg_left (ih _) (rate_mem q).2)

theorem setRun_add (q : ℝ) (φ ψ : Finset (Fin n) → ℝ) (S : List (Edge n)) (A : Finset (Fin n)) :
    setRun q (fun B => φ B + ψ B) S A = setRun q φ S A + setRun q ψ S A := by
  induction S generalizing A with
  | nil => rfl
  | cons e S ih =>
    have h : setRun q (fun B => φ B + ψ B) S = fun B => setRun q φ S B + setRun q ψ S B := funext ih
    rw [setRun_cons, setRun_cons, setRun_cons, h, setStep_add]

theorem setRun_const_mul (q c : ℝ) (φ : Finset (Fin n) → ℝ) (S : List (Edge n)) (A : Finset (Fin n)) :
    setRun q (fun B => c * φ B) S A = c * setRun q φ S A := by
  induction S generalizing A with
  | nil => rfl
  | cons e S ih =>
    have h : setRun q (fun B => c * φ B) S = fun B => c * setRun q φ S B := funext ih
    rw [setRun_cons, setRun_cons, h, setStep_const_mul]

private theorem setRun_sum {ι : Type*} (q : ℝ) (s : Finset ι) (φ : ι → Finset (Fin n) → ℝ) (S : List (Edge n))
    (A : Finset (Fin n)) : setRun q (fun B => ∑ i ∈ s, φ i B) S A = ∑ i ∈ s, setRun q (φ i) S A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : (fun B : Finset (Fin n) => ∑ i ∈ (∅ : Finset ι), φ i B) = fun _ => (0 : ℝ) * 0 :=
      funext fun _ => by rw [sum_empty, zero_mul]
    exact (congrArg (fun ψ => setRun q ψ S A) h).trans
      ((setRun_const_mul q 0 (fun _ => 0) S A).trans ((zero_mul _).trans sum_empty.symm))
  | insert i s hi ih =>
    have h : (fun B : Finset (Fin n) => ∑ j ∈ insert i s, φ j B) = fun B => φ i B + ∑ j ∈ s, φ j B :=
      funext fun _ => sum_insert hi
    exact (congrArg (fun ψ => setRun q ψ S A) h).trans
      ((setRun_add q (φ i) (fun B => ∑ j ∈ s, φ j B) S A).trans (by rw [ih, sum_insert hi]))

theorem setRun_permAvg (q : ℝ) (φ : Equiv.Perm (Fin n) → Finset (Fin n) → ℝ) (S : List (Edge n))
    (A : Finset (Fin n)) :
    setRun q (fun B => permAvg n fun v => φ v B) S A = permAvg n fun v => setRun q (φ v) S A :=
  (setRun_const_mul q (n.factorial : ℝ)⁻¹ (fun B => ∑ v, φ v B) S A).trans
    (congrArg (fun x => (n.factorial : ℝ)⁻¹ * x) (setRun_sum q univ φ S A))

theorem setRun_matchAvg (q : ℝ) (t : ℕ) (φ : List (Edge n) → Finset (Fin n) → ℝ) (S : List (Edge n))
    (A : Finset (Fin n)) :
    setRun q (fun B => matchAvg n t fun S' => φ S' B) S A = matchAvg n t fun S' => setRun q (φ S') S A :=
  (setRun_sum q univ (fun (σ : Fin t → Equiv.Perm (Fin n)) B =>
      (Fintype.card (Fin t → Equiv.Perm (Fin n)) : ℝ)⁻¹ * φ (matchSched σ) B) S A).trans
    (sum_congr rfl fun σ _ => setRun_const_mul q _ (φ (matchSched σ)) S A)

/-! ## Domination -/

/-- `Dom f F`: `f = ∑_S c_S up_S` and `F = ∑_S C_S up_S` with `|c_S| ≤ C_S`, where `up_S A = 1` if `S ⊆ A`, else `0`. -/
inductive Dom : (Finset (Fin n) → ℝ) → (Finset (Fin n) → ℝ) → Prop
  | up (S : Finset (Fin n)) : Dom (fun A => if S ⊆ A then 1 else 0) fun A => if S ⊆ A then 1 else 0
  | add {f F g G : Finset (Fin n) → ℝ} : Dom f F → Dom g G → Dom (fun A => f A + g A) fun A => F A + G A
  | smul {f F : Finset (Fin n) → ℝ} {c C : ℝ} : |c| ≤ C → Dom f F → Dom (fun A => c * f A) fun A => C * F A

theorem Dom.congr {f f' F F' : Finset (Fin n) → ℝ} (h : Dom f F) (h1 : ∀ A, f' A = f A) (h2 : ∀ A, F' A = F A) :
    Dom f' F' := by
  rw [show f' = f from funext h1, show F' = F from funext h2]
  exact h

theorem Dom.one : Dom (fun _ : Finset (Fin n) => 1) fun _ => 1 :=
  (Dom.up ∅).congr (fun A => (ite_eq_left (empty_subset A)).symm) fun A => (ite_eq_left (empty_subset A)).symm

private theorem dom_sum {ι : Type*} (s : Finset ι) {f F : ι → Finset (Fin n) → ℝ} (h : ∀ i, Dom (f i) (F i)) :
    Dom (fun A => ∑ i ∈ s, f i A) fun A => ∑ i ∈ s, F i A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : |(0 : ℝ)| ≤ 0 := abs_zero.le
    exact (Dom.smul h0 Dom.one).congr (fun _ => sum_empty.trans (zero_mul _).symm)
      fun _ => sum_empty.trans (zero_mul _).symm
  | insert i s hi ih => exact (Dom.add (h i) ih).congr (fun _ => sum_insert hi) fun _ => sum_insert hi

theorem Dom.mul {f F g G : Finset (Fin n) → ℝ} (h : Dom f F) (h' : Dom g G) :
    Dom (fun A => f A * g A) fun A => F A * G A := by
  induction h with
  | up S =>
    induction h' with
    | up S' =>
      have key : ∀ A : Finset (Fin n), (if S ⊆ A then (1 : ℝ) else 0) * (if S' ⊆ A then (1 : ℝ) else 0) =
          if S ∪ S' ⊆ A then 1 else 0 := by
        intro A
        by_cases h1 : S ⊆ A
        · by_cases h2 : S' ⊆ A
          · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (union_subset h1 h2), one_mul]
          · rw [ite_eq_right h2, ite_eq_right fun h3 : S ∪ S' ⊆ A => h2 (union_subset_iff.1 h3).2, mul_zero]
        · rw [ite_eq_right h1, ite_eq_right fun h3 : S ∪ S' ⊆ A => h1 (union_subset_iff.1 h3).1, zero_mul]
      exact (Dom.up (S ∪ S')).congr key key
    | add _ _ ih1 ih2 => exact (Dom.add ih1 ih2).congr (fun _ => mul_add _ _ _) fun _ => mul_add _ _ _
    | smul hc _ ih => exact (Dom.smul hc ih).congr (fun _ => mul_left_comm _ _ _) fun _ => mul_left_comm _ _ _
  | add _ _ ih1 ih2 => exact (Dom.add ih1 ih2).congr (fun _ => add_mul _ _ _) fun _ => add_mul _ _ _
  | smul hc _ ih => exact (Dom.smul hc ih).congr (fun _ => mul_assoc _ _ _) fun _ => mul_assoc _ _ _

theorem Dom.apply_empty_le {f F : Finset (Fin n) → ℝ} (h : Dom f F) (A : Finset (Fin n)) :
    0 ≤ F ∅ ∧ F ∅ ≤ F A := by
  induction h with
  | up S =>
    have h0 : ∀ B : Finset (Fin n), 0 ≤ if S ⊆ B then (1 : ℝ) else 0 := fun B => by split_ifs <;> norm_num
    refine ⟨h0 ∅, ?_⟩
    by_cases h : S ⊆ ∅
    · exact le_of_eq ((ite_eq_left h).trans (ite_eq_left (Finset.Subset.trans h (empty_subset A))).symm)
    · exact le_of_eq_of_le (ite_eq_right h) (h0 A)
  | add _ _ ih1 ih2 => exact ⟨add_nonneg ih1.1 ih2.1, add_le_add ih1.2 ih2.2⟩
  | smul hc _ ih =>
    have hC := (abs_nonneg _).trans hc
    exact ⟨mul_nonneg hC ih.1, mul_le_mul_of_nonneg_left ih.2 hC⟩

/-- One gate does not change `up_S` if it has no end in `S`. -/
private theorem setStep_up_of_notMem (q : ℝ) (e : Edge n) {S : Finset (Fin n)} (h1 : e.1.1 ∉ S) (h2 : e.1.2 ∉ S)
    (A : Finset (Fin n)) :
    setStep q e (fun B => if S ⊆ B then 1 else 0) A = if S ⊆ A then 1 else 0 := by
  by_cases hc : e.1.1 ∈ A ↔ e.1.2 ∈ A
  · rw [setStep_same hc]
  have e2 : S ⊆ insert e.1.1 (insert e.1.2 A) ↔ S ⊆ A := by
    rw [subset_insert_iff, subset_insert_iff, erase_eq_of_notMem h1, erase_eq_of_notMem h2]
  have e3 : S ⊆ (A.erase e.1.1).erase e.1.2 ↔ S ⊆ A :=
    ⟨fun h x hx => mem_of_mem_erase (mem_of_mem_erase (h hx)), fun h x hx =>
      mem_erase.2 ⟨fun h' => h2 (h' ▸ hx), mem_erase.2 ⟨fun h' => h1 (h' ▸ hx), h hx⟩⟩⟩
  rw [setStep_cross hc]
  by_cases h : S ⊆ A <;> simp only [e2, e3, h, ↓reduceIte] <;> ring

/-- One gate on `up_S` if it has an end in `S`. Here `W` is `S` without the two ends. -/
private theorem setStep_up (q : ℝ) (e : Edge n) {S W : Finset (Fin n)} (hS : e.1.1 ∈ S ∨ e.1.2 ∈ S)
    (hW : W = (S.erase e.1.1).erase e.1.2) (A : Finset (Fin n)) :
    setStep q e (fun B => if S ⊆ B then 1 else 0) A =
      1 / (q ^ 2 + 1) * (if insert e.1.1 W ⊆ A then 1 else 0) +
        1 / (q ^ 2 + 1) * (if insert e.1.2 W ⊆ A then 1 else 0) +
        (1 - 2 * (1 / (q ^ 2 + 1))) * (if insert e.1.1 (insert e.1.2 W) ⊆ A then 1 else 0) := by
  have mW : ∀ x, x ∈ W ↔ x ≠ e.1.2 ∧ x ≠ e.1.1 ∧ x ∈ S := fun x => by rw [hW, mem_erase, mem_erase]
  have e0 : e.1.1 ∉ A → e.1.2 ∉ A → ¬ S ⊆ A := fun h1 h2 h => hS.elim (fun h' => h1 (h h')) fun h' => h2 (h h')
  have e1 : e.1.1 ∈ A → e.1.2 ∈ A → (S ⊆ A ↔ W ⊆ A) := fun h1 h2 =>
    ⟨fun h x hx => h ((mW x).1 hx).2.2, fun h x hx => by
      by_cases h3 : x = e.1.1
      · rw [h3]; exact h1
      · by_cases h4 : x = e.1.2
        · rw [h4]; exact h2
        · exact h ((mW x).2 ⟨h4, h3, hx⟩)⟩
  have e2 : S ⊆ insert e.1.1 (insert e.1.2 A) ↔ W ⊆ A := by rw [hW, subset_insert_iff, subset_insert_iff]
  have e3 : ¬ S ⊆ (A.erase e.1.1).erase e.1.2 := fun h =>
    hS.elim (fun h' => (mem_erase.1 (mem_erase.1 (h h')).2).1 rfl) fun h' => (mem_erase.1 (h h')).1 rfl
  by_cases hi : e.1.1 ∈ A <;> by_cases hj : e.1.2 ∈ A
  · rw [setStep_same (iff_of_true hi hj)]
    by_cases h : W ⊆ A <;> simp only [e1 hi hj, insert_subset_iff, hi, hj, h, true_and, ↓reduceIte] <;> ring
  · have hc : ¬ (e.1.1 ∈ A ↔ e.1.2 ∈ A) := fun h => hj (h.1 hi)
    rw [setStep_cross hc]
    by_cases h : W ⊆ A <;>
      simp only [e2, e3, insert_subset_iff, hi, hj, h, true_and, false_and, ↓reduceIte] <;> ring
  · have hc : ¬ (e.1.1 ∈ A ↔ e.1.2 ∈ A) := fun h => hi (h.2 hj)
    rw [setStep_cross hc]
    by_cases h : W ⊆ A <;>
      simp only [e2, e3, insert_subset_iff, hi, hj, h, true_and, false_and, ↓reduceIte] <;> ring
  · rw [setStep_same (iff_of_false hi hj)]
    simp only [e0 hi hj, insert_subset_iff, hi, hj, false_and, ↓reduceIte]
    ring

private theorem dom_setStep {f F : Finset (Fin n) → ℝ} (hq : 1 ≤ q) (e : Edge n) (h : Dom f F) :
    Dom (setStep q e f) (setStep q e F) := by
  induction h with
  | up S =>
    by_cases hS : e.1.1 ∈ S ∨ e.1.2 ∈ S
    · have h1 : |1 / (q ^ 2 + 1)| ≤ 1 / (q ^ 2 + 1) := (abs_of_nonneg (rate_mem q).1).le
      have h2 : 1 / (q ^ 2 + 1) ≤ 1 / 2 :=
        one_div_le_one_div_of_le two_pos (by nlinarith only [hq])
      have h3 : |1 - 2 * (1 / (q ^ 2 + 1))| ≤ 1 - 2 * (1 / (q ^ 2 + 1)) :=
        (abs_of_nonneg (by linarith only [h2])).le
      obtain ⟨W, hW⟩ : ∃ W, W = (S.erase e.1.1).erase e.1.2 := ⟨_, rfl⟩
      exact (Dom.add (Dom.add (Dom.smul h1 (Dom.up (insert e.1.1 W))) (Dom.smul h1 (Dom.up (insert e.1.2 W))))
        (Dom.smul h3 (Dom.up (insert e.1.1 (insert e.1.2 W))))).congr (setStep_up q e hS hW) (setStep_up q e hS hW)
    · have h1 := setStep_up_of_notMem q e (fun h => hS (Or.inl h)) fun h => hS (Or.inr h)
      exact (Dom.up S).congr h1 h1
  | add _ _ ih1 ih2 => exact (Dom.add ih1 ih2).congr (setStep_add q e _ _) (setStep_add q e _ _)
  | smul hc _ ih => exact (Dom.smul hc ih).congr (setStep_const_mul q _ e _) (setStep_const_mul q _ e _)

theorem Dom.setRun {f F : Finset (Fin n) → ℝ} (hq : 1 ≤ q) (h : Dom f F) (S : List (Edge n)) :
    Dom (setRun q f S) (StrongDesign.setRun q F S) := by
  induction S with
  | nil => exact h.congr (fun _ => rfl) fun _ => rfl
  | cons e S ih => exact (dom_setStep hq e ih).congr (fun _ => rfl) fun _ => rfl

theorem Dom.permAvg {f F : Equiv.Perm (Fin n) → Finset (Fin n) → ℝ} (h : ∀ v, Dom (f v) (F v)) :
    Dom (fun A => permAvg n fun v => f v A) fun A => StrongKDesign.permAvg n fun v => F v A := by
  have hw : |(n.factorial : ℝ)⁻¹| ≤ (n.factorial : ℝ)⁻¹ := (abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))).le
  exact (Dom.smul hw (dom_sum univ h)).congr (fun _ => rfl) fun _ => rfl

theorem Dom.matchAvg {T : ℕ} {f F : List (Edge n) → Finset (Fin n) → ℝ} (h : ∀ S, Dom (f S) (F S)) :
    Dom (fun A => matchAvg n T fun S => f S A) fun A => StrongKDesign.matchAvg n T fun S => F S A := by
  have hw : |(Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹| ≤ (Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹ :=
    (abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))).le
  exact (dom_sum univ fun σ : Fin T → Equiv.Perm (Fin n) => Dom.smul hw (h (matchSched σ))).congr
    (fun _ => rfl) fun _ => rfl

/-- The product of the numbers `z i` over the sites of a set. -/
def siteProd (z : Fin n → ℝ) (A : Finset (Fin n)) : ℝ := ∏ i ∈ A, z i

end StrongDesign

end
