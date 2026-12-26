import Designs.TwoCopies.ConflictCounts.WallCostStatement

/-!
# Conflict counts from pairwise averaging

A gate list acts on real functions on the sites: the gate `(u, v)` replaces the values at `u` and `v` by their mean
(`pairAvg`, `listAvg`). If this makes every function with values in `[0, 1]` constant up to `θ`, then the list has at
least `(1 - θ) min(|A|, n - |A|)` conflicts from every set `A` of sites. So blocks that equalise values quickly have a
large wall cost; blocks that average exactly, such as one layer for each dimension of a hypercube, have `θ = 0`.

Proof. For every `A` there is a set `B` such that the average of the indicator function of `B` differs from the
indicator function of `A` by at most `minConf S A`, summed over the sites (`exists_listAvg_close`; induction over the
gates, a conflict changes one site). A function with values in an interval of length `θ` inside `[0, 1]` differs from
the indicator function of `A` by at least `(1 - θ) min(|A|, n - |A|)`.

## Main results

* `mul_min_card_le_minConf`, `mul_min_card_le_wallCost`: `(1 - θ) min(|A|, n - |A|)` conflicts from every `A`.
* `listAvg_of_involution`: a layer of gates `(x, τ x)` that touches every site, for an involution `τ`, replaces `g` by
  `(g + g ∘ τ) / 2`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n : ℕ}

/-! ## The averaging process -/

/-- The gate `e` replaces the values of `g` at its two ends by their mean. -/
def pairAvg (e : Edge n) (g : Fin n → ℝ) (x : Fin n) : ℝ :=
  if x = e.1.1 ∨ x = e.1.2 then (g e.1.1 + g e.1.2) / 2 else g x

/-- Pairwise averaging along all gates of a list; the last gate of the list acts first. -/
def listAvg : List (Edge n) → (Fin n → ℝ) → Fin n → ℝ
  | [], g => g
  | e :: S, g => pairAvg e (listAvg S g)

/-- Averaging along the gates of `S` brings values in `[0, 1]` to within `θ` of each other. -/
def AveragesWithin (θ : ℝ) (S : List (Edge n)) : Prop :=
  ∀ g : Fin n → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) → ∀ x y, listAvg S g x - listAvg S g y ≤ θ

theorem pairAvg_of_mem {e : Edge n} (g : Fin n → ℝ) {x : Fin n} (h : x = e.1.1 ∨ x = e.1.2) :
    pairAvg e g x = (g e.1.1 + g e.1.2) / 2 := by
  unfold pairAvg
  exact ite_eq_left h

theorem pairAvg_of_not_mem {e : Edge n} (g : Fin n → ℝ) {x : Fin n} (h : ¬ (x = e.1.1 ∨ x = e.1.2)) :
    pairAvg e g x = g x := by
  unfold pairAvg
  exact ite_eq_right h

theorem listAvg_cons (e : Edge n) (S : List (Edge n)) (g : Fin n → ℝ) :
    listAvg (e :: S) g = pairAvg e (listAvg S g) := rfl

theorem listAvg_append (S T : List (Edge n)) (g : Fin n → ℝ) : listAvg (S ++ T) g = listAvg S (listAvg T g) := by
  induction S with
  | nil => rfl
  | cons e S ih => rw [List.cons_append, listAvg_cons, listAvg_cons, ih]

theorem listAvg_mem {g : Fin n → ℝ} (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (S : List (Edge n)) :
    ∀ x, 0 ≤ listAvg S g x ∧ listAvg S g x ≤ 1 := by
  induction S with
  | nil => exact hg
  | cons e S ih =>
    intro x
    have h1 := ih e.1.1
    have h2 := ih e.1.2
    rw [listAvg_cons]
    by_cases hx : x = e.1.1 ∨ x = e.1.2
    · rw [pairAvg_of_mem _ hx]
      constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
    · rw [pairAvg_of_not_mem _ hx]
      exact ih x

/-- A layer of gates `(x, τ x)` that touches every site, for an involution `τ`, averages over `τ`. -/
theorem listAvg_of_involution {τ : Fin n → Fin n} (hτ : ∀ x, τ (τ x) = x) {L : List (Edge n)}
    (hL : ∀ e ∈ L, e.1.2 = τ e.1.1) (hcov : ∀ x, ∃ e ∈ L, x = e.1.1 ∨ x = e.1.2) (g : Fin n → ℝ) (x : Fin n) :
    listAvg L g x = (g x + g (τ x)) / 2 := by
  have key : ∀ x, listAvg L g x + listAvg L g (τ x) = g x + g (τ x) ∧
      ((∃ e ∈ L, x = e.1.1 ∨ x = e.1.2) → listAvg L g x = listAvg L g (τ x)) := by
    clear hcov x
    induction L with
    | nil => exact fun x => ⟨rfl, fun ⟨e, he, _⟩ => absurd he List.not_mem_nil⟩
    | cons e L ih =>
      intro x
      have he : e.1.2 = τ e.1.1 := hL e List.mem_cons_self
      obtain ⟨i1, i2⟩ := ih (fun f hf => hL f (List.mem_cons_of_mem _ hf)) x
      rw [listAvg_cons]
      by_cases hx : x = e.1.1 ∨ x = e.1.2
      · have hy : τ x = e.1.1 ∨ τ x = e.1.2 := by
          rcases hx with hx | hx
          · exact Or.inr (by rw [hx, he])
          · exact Or.inl (by rw [hx, he, hτ])
        have hs : listAvg L g e.1.1 + listAvg L g e.1.2 = listAvg L g x + listAvg L g (τ x) := by
          rcases hx with hx | hx
          · rw [hx, he]
          · rw [hx, he, hτ, add_comm]
        rw [pairAvg_of_mem _ hx, pairAvg_of_mem _ hy]
        exact ⟨by linarith only [hs, i1], fun _ => rfl⟩
      · have hy : ¬ (τ x = e.1.1 ∨ τ x = e.1.2) := by
          rintro (h | h)
          · exact hx (Or.inr (by rw [he, ← h, hτ]))
          · have h' := congrArg τ h
            rw [hτ, he, hτ] at h'
            exact hx (Or.inl h')
        rw [pairAvg_of_not_mem _ hx, pairAvg_of_not_mem _ hy]
        refine ⟨i1, fun ⟨f, hf, hfx⟩ => ?_⟩
        rcases List.mem_cons.1 hf with hfe | hf
        · rw [hfe] at hfx
          exact absurd hfx hx
        · exact i2 ⟨f, hf, hfx⟩
  obtain ⟨h1, h2⟩ := key x
  have h3 := h2 (hcov x)
  linarith only [h1, h3]

/-! ## Comparison with the conflicts -/

/-- The indicator function of a set of sites. -/
private def setInd (A : Finset (Fin n)) (x : Fin n) : ℝ := if x ∈ A then 1 else 0

private theorem setInd_congr {A B : Finset (Fin n)} {x y : Fin n} (h : x ∈ A ↔ y ∈ B) : setInd A x = setInd B y := by
  unfold setInd
  exact if_congr h rfl rfl

/-- One gate. If `d'` takes one value on the gate and `d` equals `d'` away from it, averaging `h` over the gate brings
it no further from `d` than `h` is from `d'`, up to the difference of `d` and `d'`. -/
private theorem sum_abs_sub_pairAvg_le (e : Edge n) (d d' h : Fin n → ℝ) (κ : ℝ) (hc : d' e.1.1 = d' e.1.2)
    (hoff : ∀ x, x ≠ e.1.1 → x ≠ e.1.2 → d x = d' x)
    (hκ : |d e.1.1 - d' e.1.1| + |d e.1.2 - d' e.1.2| ≤ κ) :
    ∑ x, |d x - pairAvg e h x| ≤ κ + ∑ x, |d' x - h x| := by
  have hsplit : ∀ u : Fin n → ℝ,
      ∑ x, u x = u e.1.1 + (u e.1.2 + ∑ x ∈ (univ.erase e.1.1).erase e.1.2, u x) := by
    intro u
    rw [add_sum_erase _ u (mem_erase.2 ⟨e.2.symm, mem_univ _⟩), add_sum_erase _ u (mem_univ _)]
  have hr : ∑ x ∈ (univ.erase e.1.1).erase e.1.2, |d x - pairAvg e h x| =
      ∑ x ∈ (univ.erase e.1.1).erase e.1.2, |d' x - h x| := by
    refine sum_congr rfl fun x hx => ?_
    have h2 := ne_of_mem_erase hx
    have h1 := ne_of_mem_erase (mem_of_mem_erase hx)
    rw [hoff x h1 h2, pairAvg_of_not_mem (e := e) h (not_or.2 ⟨h1, h2⟩)]
  have e1 : ∑ x, |d x - pairAvg e h x| = |d e.1.1 - pairAvg e h e.1.1| +
      (|d e.1.2 - pairAvg e h e.1.2| + ∑ x ∈ (univ.erase e.1.1).erase e.1.2, |d x - pairAvg e h x|) :=
    hsplit fun x => |d x - pairAvg e h x|
  have e2 : ∑ x, |d' x - h x| = |d' e.1.1 - h e.1.1| +
      (|d' e.1.2 - h e.1.2| + ∑ x ∈ (univ.erase e.1.1).erase e.1.2, |d' x - h x|) :=
    hsplit fun x => |d' x - h x|
  have p1 : pairAvg e h e.1.1 = (h e.1.1 + h e.1.2) / 2 := pairAvg_of_mem h (Or.inl rfl)
  have p2 : pairAvg e h e.1.2 = (h e.1.1 + h e.1.2) / 2 := pairAvg_of_mem h (Or.inr rfl)
  rw [hr, p1, p2] at e1
  rw [← hc] at e2 hκ
  have t1 := abs_sub_le (d e.1.1) (d' e.1.1) ((h e.1.1 + h e.1.2) / 2)
  have t2 := abs_sub_le (d e.1.2) (d' e.1.1) ((h e.1.1 + h e.1.2) / 2)
  have t3 : |d' e.1.1 - (h e.1.1 + h e.1.2) / 2| ≤ (|d' e.1.1 - h e.1.1| + |d' e.1.1 - h e.1.2|) / 2 := by
    have a1 := neg_abs_le (d' e.1.1 - h e.1.1)
    have a2 := neg_abs_le (d' e.1.1 - h e.1.2)
    have b1 := le_abs_self (d' e.1.1 - h e.1.1)
    have b2 := le_abs_self (d' e.1.1 - h e.1.2)
    exact abs_le.2 ⟨by linarith only [a1, a2], by linarith only [b1, b2]⟩
  rw [e1, e2]
  linarith only [t1, t2, t3, hκ]

/-- Every indicator function is within `minConf S A` of the average of an indicator function, summed over the sites. -/
private theorem exists_listAvg_close (S : List (Edge n)) (A : Finset (Fin n)) :
    ∃ B : Finset (Fin n), ∑ x, |setInd A x - listAvg S (setInd B) x| ≤ (minConf S A : ℝ) := by
  induction S generalizing A with
  | nil => exact ⟨A, by simp [listAvg, minConf]⟩
  | cons e S ih =>
    by_cases h : IsConflict A e
    · have key : ∀ A' : Finset (Fin n), (e.1.1 ∈ A' ↔ e.1.2 ∈ A') →
          (∀ x, x ≠ e.1.1 → x ≠ e.1.2 → (x ∈ A ↔ x ∈ A')) →
          ∃ B : Finset (Fin n), ∑ x, |setInd A x - listAvg (e :: S) (setInd B) x| ≤ 1 + (minConf S A' : ℝ) := by
        intro A' h1 h2
        obtain ⟨B, hB⟩ := ih A'
        have hκ : |setInd A e.1.1 - setInd A' e.1.1| + |setInd A e.1.2 - setInd A' e.1.2| ≤ 1 := by
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> by_cases hc : e.1.2 ∈ A' <;> simp [setInd, h1, ha, hb, hc]
        have hs := sum_abs_sub_pairAvg_le e (setInd A) (setInd A') (listAvg S (setInd B)) 1 (setInd_congr h1)
          (fun x hx hy => setInd_congr (h2 x hx hy)) hκ
        refine ⟨B, ?_⟩
        rw [listAvg_cons]
        exact hs.trans (add_le_add le_rfl hB)
      have hm : minConf (e :: S) A = 1 + min (minConf S (insert e.1.1 (insert e.1.2 A)))
          (minConf S ((A.erase e.1.1).erase e.1.2)) := by
        simp [minConf, h]
      rw [hm, Nat.cast_add, Nat.cast_one]
      rcases le_total (minConf S (insert e.1.1 (insert e.1.2 A))) (minConf S ((A.erase e.1.1).erase e.1.2)) with hl | hl
      · rw [min_eq_left hl]
        exact key _ (by simp) fun x hx hy => by simp [hx, hy]
      · rw [min_eq_right hl]
        exact key _ (by simp) fun x hx hy => by simp [hx, hy]
    · obtain ⟨B, hB⟩ := ih A
      have hm : minConf (e :: S) A = minConf S A := by simp [minConf, h]
      have hA : e.1.1 ∈ A ↔ e.1.2 ∈ A := by
        unfold IsConflict at h
        tauto
      have hs := sum_abs_sub_pairAvg_le e (setInd A) (setInd A) (listAvg S (setInd B)) 0 (setInd_congr hA)
        (fun _ _ _ => rfl) (by simp)
      rw [zero_add] at hs
      refine ⟨B, ?_⟩
      rw [hm, listAvg_cons]
      exact hs.trans hB

/-- A function with values in `[0, 1]` that varies by at most `θ` is far from the indicator function of `A`. -/
private theorem mul_min_card_le_sum (A : Finset (Fin n)) {h : Fin n → ℝ} {θ : ℝ} (h01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hθ : ∀ x y, h x - h y ≤ θ) :
    (1 - θ) * ((min A.card (n - A.card) : ℕ) : ℝ) ≤ ∑ x, |setInd A x - h x| := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have h0 : min A.card (n - A.card) = 0 := by omega
    rw [h0, Nat.cast_zero, mul_zero]
    exact sum_nonneg fun x _ => abs_nonneg _
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨u, hu⟩ := Finite.exists_min h
  obtain ⟨v, hv⟩ := Finite.exists_max h
  have hc : Aᶜ.card = n - A.card := by rw [card_compl, Fintype.card_fin]
  have h1 : (A.card : ℝ) * (1 - h v) ≤ ∑ x ∈ A, |setInd A x - h x| := by
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum A _ _ fun x hx => ?_
    have e : setInd A x = 1 := ite_eq_left hx
    rw [e]
    exact le_trans (by linarith only [hv x]) (le_abs_self _)
  have h2 : ((n - A.card : ℕ) : ℝ) * h u ≤ ∑ x ∈ Aᶜ, |setInd A x - h x| := by
    rw [← hc, ← nsmul_eq_mul]
    refine card_nsmul_le_sum Aᶜ _ _ fun x hx => ?_
    have e : setInd A x = 0 := ite_eq_right (mem_compl.1 hx)
    rw [e, zero_sub, abs_neg]
    exact (hu x).trans (le_abs_self _)
  rw [← sum_add_sum_compl A]
  have m1 : ((min A.card (n - A.card) : ℕ) : ℝ) ≤ A.card := Nat.cast_le.2 (min_le_left _ _)
  have m2 : ((min A.card (n - A.card) : ℕ) : ℝ) ≤ ((n - A.card : ℕ) : ℝ) := Nat.cast_le.2 (min_le_right _ _)
  have h3 := mul_le_mul_of_nonneg_right m1 (sub_nonneg.2 (h01 v).2)
  have h4 := mul_le_mul_of_nonneg_right m2 (h01 u).1
  have h5 := mul_le_mul_of_nonneg_right (show 1 - θ ≤ (1 - h v) + h u by linarith only [hθ v u])
    (Nat.cast_nonneg (α := ℝ) (min A.card (n - A.card)))
  linarith only [h1, h2, h3, h4, h5]

/-- If averaging along `S` brings values in `[0, 1]` to within `θ` of each other, then every path of the voter model
through `S` from `A` has at least `(1 - θ) min(|A|, n - |A|)` conflicts. -/
theorem mul_min_card_le_minConf {S : List (Edge n)} {θ : ℝ} (hS : AveragesWithin θ S) (A : Finset (Fin n)) :
    (1 - θ) * ((min A.card (n - A.card) : ℕ) : ℝ) ≤ minConf S A := by
  obtain ⟨B, hB⟩ := exists_listAvg_close S A
  have h01 : ∀ x, 0 ≤ setInd B x ∧ setInd B x ≤ 1 := by
    intro x
    unfold setInd
    split_ifs <;> norm_num
  exact (mul_min_card_le_sum A (listAvg_mem h01 S) (hS _ h01)).trans hB

/-- If averaging along `S` and along the reversed list brings values in `[0, 1]` to within `θ` of each other, then `S`
has wall cost at least `(1 - θ) min(|A|, n - |A|)` at every `A`. -/
theorem mul_min_card_le_wallCost {S : List (Edge n)} {θ : ℝ} (h1 : AveragesWithin θ S)
    (h2 : AveragesWithin θ S.reverse) (A : Finset (Fin n)) :
    (1 - θ) * ((min A.card (n - A.card) : ℕ) : ℝ) ≤ wallCost S A := by
  unfold wallCost
  rcases min_choice (minConf S A) (minConf S.reverse A) with h | h
  · rw [h]
    exact mul_min_card_le_minConf h1 A
  · rw [h]
    exact mul_min_card_le_minConf h2 A

end StrongDesign
