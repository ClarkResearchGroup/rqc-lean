import Designs.LowerBounds.WeakRelative.Characters
import Designs.TwoCopies.ConflictCounts.WallCostStatement
import Designs.TwoCopies.FlipRatio.OneGate

/-!
# Row sums of the two-copy process

`schedAct q S F` is the action of a circuit `S` on a function `F` of a set of sites
(`Designs/LowerBounds/WeakRelative/Characters.lean`). A gate with exactly one end in the set `A` replaces `A` by `A ∪ e`
or by `A \ e`, each with the weight `eta q / 2 = q/(q² + 1)`; otherwise `A` stays. Here we bound the total weight of the
paths that do not end at the empty or at the full set.

## Main definitions

* `nontriv A`: `0` if `A` is empty or the set of all sites, `1` otherwise.
* `RowLe q S w`: from every start set, the paths through `S` that end at a nontrivial set have total weight at most `w`.

## Main results

* `gateAct_of_conflict`, `gateAct_of_not_conflict`: one gate, with the two sets written out.
* `schedAct_append`, `schedAct_mono`, `schedAct_sum`, `schedAct_compl_of`: composition, monotonicity, linearity and the
  symmetry under complements.
* `schedAct_pow_card`: `C ↦ q ^ |C|` is invariant.
* `abs_schedAct_le`: a function that vanishes at the two trivial sets decays with the row sums.
* `schedAct_le_minConf`: every conflict on the way costs at least one factor `eta q`.
* `RowLe.append`, `RowLe.append_right`: the bounds of consecutive circuits multiply.
-/

open Finset

noncomputable section

namespace StrongDesign.GridSharp

open BlockEquilibration
open WeakRelativeLower (gateAct schedAct schedAct_cons gateAct_mono gateAct_compl)

variable {n : ℕ}

/-- `0` at the empty set and at the set of all sites, `1` elsewhere. -/
def nontriv (A : Finset (Fin n)) : ℝ := if A = ∅ ∨ A = univ then 0 else 1

/-- The paths through `S` that end at a nontrivial set have total weight at most `w`, from every start set. -/
def RowLe (q : ℝ) (S : List (Edge n)) (w : ℝ) : Prop := ∀ A : Finset (Fin n), schedAct q S nontriv A ≤ w

theorem nontriv_of_trivial {A : Finset (Fin n)} (h : A = ∅ ∨ A = univ) : nontriv A = 0 := ite_eq_left h

theorem nontriv_of_not {A : Finset (Fin n)} (h : ¬ (A = ∅ ∨ A = univ)) : nontriv A = 1 := ite_eq_right h

theorem nontriv_nonneg (A : Finset (Fin n)) : 0 ≤ nontriv A := by
  by_cases h : A = ∅ ∨ A = univ
  · exact (nontriv_of_trivial h).symm.le
  · rw [nontriv_of_not h]
    exact zero_le_one

theorem nontriv_le_one (A : Finset (Fin n)) : nontriv A ≤ 1 := by
  by_cases h : A = ∅ ∨ A = univ
  · rw [nontriv_of_trivial h]
    exact zero_le_one
  · exact (nontriv_of_not h).le

/-! ## One gate -/

private theorem mem_pullback_iff (A : Finset (Fin n)) (u v x : Fin n) : x ∈ pullback A u v ↔ relabel u v x ∈ A :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))

private theorem pullback_of_mem {A : Finset (Fin n)} {u v : Fin n} (hv : v ∈ A) : pullback A u v = insert u A := by
  ext x
  rw [mem_pullback_iff, Finset.mem_insert, relabel]
  by_cases hx : x = u
  · rw [hx, Function.update_self]
    exact iff_of_true hv (Or.inl rfl)
  · rw [Function.update_of_ne hx, id]
    exact (or_iff_right hx).symm

private theorem pullback_of_notMem {A : Finset (Fin n)} {u v : Fin n} (hv : v ∉ A) : pullback A u v = A.erase u := by
  ext x
  rw [mem_pullback_iff, Finset.mem_erase, relabel]
  by_cases hx : x = u
  · rw [hx, Function.update_self]
    exact iff_of_false hv fun h => h.1 rfl
  · rw [Function.update_of_ne hx, id]
    exact (and_iff_right hx).symm

/-- One gate with exactly one end in `A`. -/
theorem gateAct_of_conflict (q : ℝ) {e : Edge n} {A : Finset (Fin n)} (h : IsConflict A e)
    (F : Finset (Fin n) → ℝ) :
    gateAct q e F A = eta q / 2 * (F (insert e.1.1 (insert e.1.2 A)) + F ((A.erase e.1.1).erase e.1.2)) := by
  rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · have hc : BlockEquilibration.Crosses A (e.1.1, e.1.2) := fun h' => hj (h'.1 hi)
    have h1 : insert e.1.1 (insert e.1.2 A) = insert e.1.2 A :=
      Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hi)
    have h2 : (A.erase e.1.1).erase e.1.2 = A.erase e.1.1 :=
      Finset.erase_eq_of_notMem fun h' => hj (Finset.mem_of_mem_erase h')
    rw [h1, h2, gateAct, ite_eq_left hc, pullback_of_notMem hj, pullback_of_mem hi]
    ring
  · have hc : BlockEquilibration.Crosses A (e.1.1, e.1.2) := fun h' => hi (h'.2 hj)
    have h1 : insert e.1.1 (insert e.1.2 A) = insert e.1.1 A := by rw [Finset.insert_eq_of_mem hj]
    have h2 : (A.erase e.1.1).erase e.1.2 = A.erase e.1.2 := by rw [Finset.erase_eq_of_notMem hi]
    rw [h1, h2, gateAct, ite_eq_left hc, pullback_of_mem hj, pullback_of_notMem hi]
    ring

/-- One gate with both ends or no end in `A`. -/
theorem gateAct_of_not_conflict (q : ℝ) {e : Edge n} {A : Finset (Fin n)} (h : ¬ IsConflict A e)
    (F : Finset (Fin n) → ℝ) : gateAct q e F A = F A := by
  by_cases hi : e.1.1 ∈ A <;> by_cases hj : e.1.2 ∈ A
  · have hc : ¬ BlockEquilibration.Crosses A (e.1.1, e.1.2) := fun h' => h' (iff_of_true hi hj)
    rw [gateAct, ite_eq_right hc, pullback_of_mem hj, pullback_of_mem hi, Finset.insert_eq_of_mem hi,
      Finset.insert_eq_of_mem hj]
    ring
  · exact (h (Or.inl ⟨hi, hj⟩)).elim
  · exact (h (Or.inr ⟨hi, hj⟩)).elim
  · have hc : ¬ BlockEquilibration.Crosses A (e.1.1, e.1.2) := fun h' => h' (iff_of_false hi hj)
    rw [gateAct, ite_eq_right hc, pullback_of_notMem hj, pullback_of_notMem hi, Finset.erase_eq_of_notMem hi,
      Finset.erase_eq_of_notMem hj]
    ring

/-- The sizes of the two outcomes of a conflict. -/
theorem card_of_conflict {e : Edge n} {A : Finset (Fin n)} (h : IsConflict A e) :
    (insert e.1.1 (insert e.1.2 A)).card = A.card + 1 ∧ ((A.erase e.1.1).erase e.1.2).card + 1 = A.card := by
  rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · have h1 : insert e.1.1 (insert e.1.2 A) = insert e.1.2 A :=
      Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hi)
    have h2 : (A.erase e.1.1).erase e.1.2 = A.erase e.1.1 :=
      Finset.erase_eq_of_notMem fun h' => hj (Finset.mem_of_mem_erase h')
    rw [h1, h2]
    exact ⟨Finset.card_insert_of_notMem hj, Finset.card_erase_add_one hi⟩
  · have h1 : insert e.1.1 (insert e.1.2 A) = insert e.1.1 A := by rw [Finset.insert_eq_of_mem hj]
    have h2 : (A.erase e.1.1).erase e.1.2 = A.erase e.1.2 := by rw [Finset.erase_eq_of_notMem hi]
    rw [h1, h2]
    exact ⟨Finset.card_insert_of_notMem hi, Finset.card_erase_add_one hj⟩

theorem gateAct_sum (q : ℝ) (e : Edge n) {ι : Type*} (J : Finset ι) (c : ι → ℝ) (F : ι → Finset (Fin n) → ℝ)
    (A : Finset (Fin n)) :
    gateAct q e (fun B => ∑ i ∈ J, c i * F i B) A = ∑ i ∈ J, c i * gateAct q e (F i) A := by
  by_cases h : IsConflict A e
  · simp only [gateAct_of_conflict q h]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [gateAct_of_not_conflict q h]

private theorem not_isConflict_empty (e : Edge n) : ¬ IsConflict (∅ : Finset (Fin n)) e := by
  rintro (⟨h, _⟩ | ⟨_, h⟩)
  · exact Finset.notMem_empty _ h
  · exact Finset.notMem_empty _ h

private theorem not_isConflict_univ (e : Edge n) : ¬ IsConflict (univ : Finset (Fin n)) e := by
  rintro (⟨_, h⟩ | ⟨h, _⟩)
  · exact h (Finset.mem_univ _)
  · exact h (Finset.mem_univ _)

/-! ## Circuits -/

theorem schedAct_append (q : ℝ) (S S' : List (Edge n)) (F : Finset (Fin n) → ℝ) :
    schedAct q (S ++ S') F = schedAct q S (schedAct q S' F) := by
  induction S with
  | nil => rfl
  | cons e S ih => rw [List.cons_append, schedAct_cons, schedAct_cons, ih]

theorem schedAct_mono {q : ℝ} (hq : 1 < q) (S : List (Edge n)) {F G : Finset (Fin n) → ℝ} (h : ∀ A, F A ≤ G A)
    (A : Finset (Fin n)) : schedAct q S F A ≤ schedAct q S G A := by
  induction S generalizing A with
  | nil => exact h A
  | cons e S ih => exact gateAct_mono hq e ih A

theorem schedAct_sum (q : ℝ) (S : List (Edge n)) {ι : Type*} (J : Finset ι) (c : ι → ℝ)
    (F : ι → Finset (Fin n) → ℝ) (A : Finset (Fin n)) :
    schedAct q S (fun B => ∑ i ∈ J, c i * F i B) A = ∑ i ∈ J, c i * schedAct q S (F i) A := by
  induction S generalizing A with
  | nil => rfl
  | cons e S ih =>
    have h : schedAct q S (fun B => ∑ i ∈ J, c i * F i B) = fun B => ∑ i ∈ J, c i * schedAct q S (F i) B := funext ih
    rw [schedAct_cons, h]
    exact gateAct_sum q e J c (fun i => schedAct q S (F i)) A

theorem schedAct_const_mul (q : ℝ) (S : List (Edge n)) (c : ℝ) (F : Finset (Fin n) → ℝ) (A : Finset (Fin n)) :
    schedAct q S (fun B => c * F B) A = c * schedAct q S F A := by
  induction S generalizing A with
  | nil => rfl
  | cons e S ih =>
    simp only [schedAct_cons, gateAct, ih]
    ring

theorem schedAct_sub (q : ℝ) (S : List (Edge n)) (F G : Finset (Fin n) → ℝ) (A : Finset (Fin n)) :
    schedAct q S (fun B => F B - G B) A = schedAct q S F A - schedAct q S G A := by
  induction S generalizing A with
  | nil => rfl
  | cons e S ih =>
    simp only [schedAct_cons, gateAct, ih]
    ring

theorem schedAct_empty (q : ℝ) (S : List (Edge n)) (F : Finset (Fin n) → ℝ) : schedAct q S F ∅ = F ∅ := by
  induction S with
  | nil => rfl
  | cons e S ih => exact (gateAct_of_not_conflict q (not_isConflict_empty e) (schedAct q S F)).trans ih

theorem schedAct_univ (q : ℝ) (S : List (Edge n)) (F : Finset (Fin n) → ℝ) : schedAct q S F univ = F univ := by
  induction S with
  | nil => rfl
  | cons e S ih => exact (gateAct_of_not_conflict q (not_isConflict_univ e) (schedAct q S F)).trans ih

/-- A circuit treats a set and its complement alike. -/
theorem schedAct_compl_of (q : ℝ) (S : List (Edge n)) {F : Finset (Fin n) → ℝ} (hF : ∀ A, F Aᶜ = F A)
    (A : Finset (Fin n)) : schedAct q S F Aᶜ = schedAct q S F A := by
  induction S generalizing A with
  | nil => exact hF A
  | cons e S ih => exact gateAct_compl q e ih A

/-- A function that vanishes at the two trivial sets decays with the row sums. -/
theorem abs_schedAct_le {q : ℝ} (hq : 1 < q) (S : List (Edge n)) {G : Finset (Fin n) → ℝ} {c : ℝ}
    (h : ∀ C, |G C| ≤ c * nontriv C) (A : Finset (Fin n)) : |schedAct q S G A| ≤ c * schedAct q S nontriv A := by
  have h1 : schedAct q S (fun C => -c * nontriv C) A ≤ schedAct q S G A :=
    schedAct_mono hq S (fun C => (neg_mul c (nontriv C)).le.trans (abs_le.1 (h C)).1) A
  have h2 : schedAct q S G A ≤ schedAct q S (fun C => c * nontriv C) A :=
    schedAct_mono hq S (fun C => (abs_le.1 (h C)).2) A
  rw [schedAct_const_mul q S (-c) nontriv A, neg_mul] at h1
  rw [schedAct_const_mul q S c nontriv A] at h2
  exact abs_le.2 ⟨h1, h2⟩

private theorem half_eta_pow (q : ℝ) (m : ℕ) : eta q / 2 * (q ^ (m + 1 + 1) + q ^ m) = q ^ (m + 1) := by
  have hD : q ^ 2 + 1 ≠ 0 := by positivity
  unfold eta
  rw [div_div, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hD two_ne_zero)]
  ring

/-- The function `C ↦ q ^ |C|` is invariant. -/
theorem schedAct_pow_card {q : ℝ} (_hq : 1 < q) (S : List (Edge n)) (A : Finset (Fin n)) :
    schedAct q S (fun C => q ^ C.card) A = q ^ A.card := by
  induction S generalizing A with
  | nil => rfl
  | cons e S ih =>
    have h : schedAct q S (fun C => q ^ C.card) = fun C : Finset (Fin n) => q ^ C.card := funext ih
    rw [schedAct_cons, h]
    by_cases hc : IsConflict A e
    · obtain ⟨h1, h2⟩ := card_of_conflict hc
      refine (gateAct_of_conflict q hc _).trans ?_
      change eta q / 2 * (q ^ (insert e.1.1 (insert e.1.2 A)).card + q ^ ((A.erase e.1.1).erase e.1.2).card) =
        q ^ A.card
      rw [h1, ← h2]
      exact half_eta_pow q _
    · exact gateAct_of_not_conflict q hc _

/-! ## Conflicts -/

theorem minConf_cons_pos {e : Edge n} {S : List (Edge n)} {D : Finset (Fin n)} (h : IsConflict D e) :
    minConf (e :: S) D =
      1 + min (minConf S (insert e.1.1 (insert e.1.2 D))) (minConf S ((D.erase e.1.1).erase e.1.2)) := by
  simp [minConf, h]

theorem minConf_cons_neg {e : Edge n} {S : List (Edge n)} {D : Finset (Fin n)} (h : ¬ IsConflict D e) :
    minConf (e :: S) D = minConf S D := by
  simp [minConf, h]

/-- Every conflict costs at least one factor `eta q`. -/
theorem schedAct_le_minConf {q : ℝ} (hq : 1 < q) (S : List (Edge n)) {F : Finset (Fin n) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ A, F A ≤ c) (A : Finset (Fin n)) : schedAct q S F A ≤ eta q ^ minConf S A * c := by
  induction S generalizing A with
  | nil =>
    have h0 : minConf ([] : List (Edge n)) A = 0 := by simp [minConf]
    rw [h0, pow_zero, one_mul]
    exact hF A
  | cons e S ih =>
    rw [schedAct_cons]
    by_cases hA : IsConflict A e
    · rw [gateAct_of_conflict q hA, minConf_cons_pos hA]
      have h0 := (zero_lt_eta hq).le
      have h1 := (ih (insert e.1.1 (insert e.1.2 A))).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one h0 (eta_le_one hq) (min_le_left _ (minConf S ((A.erase e.1.1).erase e.1.2)))) hc)
      have h2 := (ih ((A.erase e.1.1).erase e.1.2)).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one h0 (eta_le_one hq) (min_le_right (minConf S (insert e.1.1 (insert e.1.2 A))) _)) hc)
      have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (half_pos (zero_lt_eta hq)).le
      refine h3.trans (le_of_eq ?_)
      rw [pow_add, pow_one]
      ring
    · rw [gateAct_of_not_conflict q hA, minConf_cons_neg hA]
      exact ih A

/-! ## Row sums -/

theorem schedAct_nontriv_of_trivial (q : ℝ) (S : List (Edge n)) {A : Finset (Fin n)} (h : A = ∅ ∨ A = univ) :
    schedAct q S nontriv A = 0 := by
  rcases h with rfl | rfl
  · exact (schedAct_empty q S nontriv).trans (nontriv_of_trivial (Or.inl rfl))
  · exact (schedAct_univ q S nontriv).trans (nontriv_of_trivial (Or.inr rfl))

theorem schedAct_nontriv_le {q : ℝ} (hq : 1 < q) (S : List (Edge n)) (A : Finset (Fin n)) :
    schedAct q S nontriv A ≤ nontriv A := by
  by_cases hA : A = ∅ ∨ A = univ
  · exact ((schedAct_nontriv_of_trivial q S hA).trans (nontriv_of_trivial hA).symm).le
  · rw [nontriv_of_not hA]
    refine (schedAct_le_minConf hq S zero_le_one nontriv_le_one A).trans ?_
    rw [mul_one]
    exact pow_le_one₀ (zero_lt_eta hq).le (eta_le_one hq)

theorem RowLe.nonneg {q : ℝ} {S : List (Edge n)} {w : ℝ} (h : RowLe q S w) : 0 ≤ w :=
  (schedAct_nontriv_of_trivial q S (A := ∅) (Or.inl rfl)).symm.le.trans (h ∅)

/-- The bounds of two consecutive circuits multiply. -/
theorem RowLe.append {q : ℝ} (hq : 1 < q) {S S' : List (Edge n)} {w w' : ℝ} (h : RowLe q S w) (h' : RowLe q S' w')
    (hw' : 0 ≤ w') : RowLe q (S ++ S') (w * w') := by
  intro A
  have h1 : ∀ B, schedAct q S' nontriv B ≤ w' * nontriv B := by
    intro B
    by_cases hB : B = ∅ ∨ B = univ
    · have h2 : w' * nontriv B = 0 := by rw [nontriv_of_trivial hB, mul_zero]
      exact ((schedAct_nontriv_of_trivial q S' hB).trans h2.symm).le
    · rw [nontriv_of_not hB, mul_one]
      exact h' B
  calc schedAct q (S ++ S') nontriv A = schedAct q S (schedAct q S' nontriv) A := by rw [schedAct_append]
    _ ≤ schedAct q S (fun B => w' * nontriv B) A := schedAct_mono hq S h1 A
    _ = w' * schedAct q S nontriv A := schedAct_const_mul q S w' nontriv A
    _ ≤ w' * w := mul_le_mul_of_nonneg_left (h A) hw'
    _ = w * w' := mul_comm _ _

/-- More gates do not increase the row sums. -/
theorem RowLe.append_right {q : ℝ} (hq : 1 < q) {S : List (Edge n)} {w : ℝ} (h : RowLe q S w) (S' : List (Edge n)) :
    RowLe q (S ++ S') w := by
  intro A
  rw [schedAct_append]
  exact (schedAct_mono hq S (schedAct_nontriv_le hq S') A).trans (h A)

end StrongDesign.GridSharp

end
