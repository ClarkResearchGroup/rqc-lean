import Designs.TwoCopies.Criteria.ScheduleAverages

/-!
# The value `sameVal` of a schedule, one class at a time

A gate acts on a partition of the sites as in `sameVal`: it merges the classes of its two sites with probability `1 - θ`,
and with probability `θ` one of the two sites, chosen uniformly, moves to the class of the other. Here one class `A` is
followed through the schedule. Each of the two classes of a merge counts for `1/2` from then on. This gives a number
`oneClassVal θ S A` in `[0, 1]`, and the sum of these numbers over the classes bounds `sameVal`. So a contraction of
`sameVal` follows from a bound for every single set `A`.

## Main definitions

* `oneClassVal th S A`: the value of the class `A` after the gates of `S`.
* `labelClass l w`: the sites with the label `w`.

## Main results

* `sameVal_add_one_le_sum`: `sameVal th S t + 1 ≤ ∑ oneClassVal th S A`, over the classes `A` of `t`.
* `oneClassVal_le_of_crossed`: if a gate of `S` crosses `A`, the value of `A` is at most `1 - (1 - th)/2`.
* `mean_sameVal_le_of_oneClassVal`: if the mean value of every nonempty `A` is at most `ρ + (1 - ρ) |A|/n`, a random
  schedule contracts `sameVal` by the factor `ρ`.
-/

noncomputable section

namespace StrongDesign

open BlockEquilibration

variable {n : ℕ}

/-- The value of the class `A` after the gates of `S`. At a gate with exactly one site in `A`, the class is merged with
another one with probability `1 - th` and then counts for `1/2`; with probability `th/2` each, it loses its site of the gate
or gains the other one. At the end a nonempty class counts for one. -/
def oneClassVal (th : ℝ) : List (Edge n) → Finset (Fin n) → ℝ
  | [], A => if A = ∅ then 0 else 1
  | e :: S, A =>
    if IsConflict A e then
      (1 - th) / 2 + th / 2 * (oneClassVal th S ((A.erase e.1.1).erase e.1.2) +
        oneClassVal th S (insert e.1.1 (insert e.1.2 A)))
    else oneClassVal th S A

theorem oneClassVal_cons_pos {th : ℝ} {A : Finset (Fin n)} {e : Edge n} (S : List (Edge n)) (h : IsConflict A e) :
    oneClassVal th (e :: S) A = (1 - th) / 2 + th / 2 * (oneClassVal th S ((A.erase e.1.1).erase e.1.2) +
      oneClassVal th S (insert e.1.1 (insert e.1.2 A))) := by
  simp only [oneClassVal, h, ↓reduceIte]

theorem oneClassVal_cons_neg {th : ℝ} {A : Finset (Fin n)} {e : Edge n} (S : List (Edge n)) (h : ¬ IsConflict A e) :
    oneClassVal th (e :: S) A = oneClassVal th S A := by
  simp only [oneClassVal, h, ↓reduceIte]

theorem oneClassVal_bounds {th : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (S : List (Edge n)) (A : Finset (Fin n)) :
    0 ≤ oneClassVal th S A ∧ oneClassVal th S A ≤ 1 := by
  induction S generalizing A with
  | nil =>
    simp only [oneClassVal]
    split_ifs <;> norm_num
  | cons e S ih =>
    by_cases hc : IsConflict A e
    · rw [oneClassVal_cons_pos S hc]
      obtain ⟨a0, a1⟩ := ih ((A.erase e.1.1).erase e.1.2)
      obtain ⟨b0, b1⟩ := ih (insert e.1.1 (insert e.1.2 A))
      have m0 := mul_nonneg h0 (add_nonneg a0 b0)
      have m1 := mul_le_mul_of_nonneg_left (add_le_add a1 b1) h0
      constructor <;> linarith
    · rw [oneClassVal_cons_neg S hc]
      exact ih A

theorem oneClassVal_empty (th : ℝ) (S : List (Edge n)) : oneClassVal th S ∅ = 0 := by
  induction S with
  | nil => simp [oneClassVal]
  | cons e S ih =>
    have hc : ¬ IsConflict (∅ : Finset (Fin n)) e := by simp [IsConflict]
    rw [oneClassVal_cons_neg S hc, ih]

/-- A gate with exactly one site in `A` takes `(1 - th)/2` off the value. -/
theorem oneClassVal_le_of_crossed {th : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) {S : List (Edge n)} {A : Finset (Fin n)}
    (h : ∃ e ∈ S, IsConflict A e) : oneClassVal th S A ≤ 1 - (1 - th) / 2 := by
  induction S with
  | nil =>
    obtain ⟨e, he, -⟩ := h
    simp at he
  | cons e S ih =>
    by_cases hc : IsConflict A e
    · rw [oneClassVal_cons_pos S hc]
      have := mul_le_mul_of_nonneg_left (add_le_add (oneClassVal_bounds h0 h1 S ((A.erase e.1.1).erase e.1.2)).2
        (oneClassVal_bounds h0 h1 S (insert e.1.1 (insert e.1.2 A))).2) h0
      linarith
    · rw [oneClassVal_cons_neg S hc]
      obtain ⟨g, hg, hA⟩ := h
      rcases List.mem_cons.1 hg with rfl | hg
      · exact absurd hA hc
      · exact ih ⟨g, hg, hA⟩

/-! ## Labels -/

section Labels

variable {W : Type*} [DecidableEq W]

/-- The sites with the label `w`. -/
def labelClass (l : Fin n → W) (w : W) : Finset (Fin n) := Finset.univ.filter fun x => l x = w

theorem mem_labelClass {l : Fin n → W} {w : W} {x : Fin n} : x ∈ labelClass l w ↔ l x = w := by
  simp [labelClass]

private theorem relabel_fst (u v : Fin n) : relabel u v u = v := by simp [relabel]

private theorem relabel_ne {u v x : Fin n} (h : x ≠ u) : relabel u v x = x := by simp [relabel, h]

/-- The site `u` moves to the class of `v`: the class it leaves. -/
private theorem labelClass_move_fst {l : Fin n → W} {u v : Fin n} (h : l u ≠ l v) :
    labelClass (l ∘ relabel u v) (l u) = ((labelClass l (l u)).erase u).erase v := by
  ext x
  rw [mem_labelClass, Finset.mem_erase, Finset.mem_erase, mem_labelClass, Function.comp_apply]
  by_cases hx : x = u
  · rw [hx, relabel_fst]
    exact ⟨fun h' => absurd h'.symm h, fun h' => absurd rfl h'.2.1⟩
  · rw [relabel_ne hx]
    exact ⟨fun h' => ⟨fun hv => h (h'.symm.trans (congrArg l hv)), hx, h'⟩, fun h' => h'.2.2⟩

/-- The site `u` moves to the class of `v`: the class it joins. -/
private theorem labelClass_move_snd (l : Fin n → W) (u v : Fin n) :
    labelClass (l ∘ relabel u v) (l v) = insert u (insert v (labelClass l (l v))) := by
  ext x
  rw [mem_labelClass, Finset.mem_insert, Finset.mem_insert, mem_labelClass, Function.comp_apply]
  by_cases hx : x = u
  · rw [hx, relabel_fst]
    exact ⟨fun _ => .inl rfl, fun _ => rfl⟩
  · rw [relabel_ne hx]
    exact ⟨fun h' => .inr (.inr h'), fun h' => h'.elim (fun e => absurd e hx) fun h' => h'.elim (congrArg l) id⟩

private theorem labelClass_move_of_ne (l : Fin n → W) (u v : Fin n) {w : W} (hu : w ≠ l u) (hv : w ≠ l v) :
    labelClass (l ∘ relabel u v) w = labelClass l w := by
  ext x
  rw [mem_labelClass, mem_labelClass, Function.comp_apply]
  by_cases hx : x = u
  · rw [hx, relabel_fst]
    exact iff_of_false hv.symm hu.symm
  · rw [relabel_ne hx]

/-- The labels after the classes of `u` and `v` are merged. -/
private def mergeLabel (l : Fin n → W) (u v x : Fin n) : W := if l x = l u then l v else l x

private theorem sup_pairS_iff {t : Setoid (Fin n)} {l : Fin n → W} (h : ∀ x y, t x y ↔ l x = l y) (u v x y : Fin n) :
    (t ⊔ pairS u v) x y ↔ mergeLabel l u v x = mergeLabel l u v y := by
  rw [sup_pairS_rel]
  simp only [h, mergeLabel]
  by_cases hx : l x = l u <;> by_cases hy : l y = l u
  · rw [ite_eq_left hx, ite_eq_left hy]
    exact iff_of_true (.inl (hx.trans hy.symm)) rfl
  · rw [ite_eq_left hx, ite_eq_right hy]
    exact ⟨fun h' => h'.elim (fun h' => absurd (h'.symm.trans hx) hy) fun h' =>
      h'.elim (fun h' => h'.2) fun h' => absurd h'.2.symm hy, fun h' => .inr (.inl ⟨hx, h'⟩)⟩
  · rw [ite_eq_right hx, ite_eq_left hy]
    exact ⟨fun h' => h'.elim (fun h' => absurd (h'.trans hy) hx) fun h' =>
      h'.elim (fun h' => absurd h'.1 hx) fun h' => h'.1, fun h' => .inr (.inr ⟨h', hy.symm⟩)⟩
  · rw [ite_eq_right hx, ite_eq_right hy]
    exact ⟨fun h' => h'.elim id fun h' => h'.elim (fun h' => absurd h'.1 hx) fun h' => absurd h'.2.symm hy, Or.inl⟩

private theorem labelClass_merge_fst {l : Fin n → W} {u v : Fin n} (h : l u ≠ l v) :
    labelClass (mergeLabel l u v) (l u) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  have hx' : (if l x = l u then l v else l x) = l u := mem_labelClass.1 hx
  by_cases hu : l x = l u
  · rw [ite_eq_left hu] at hx'
    exact h hx'.symm
  · rw [ite_eq_right hu] at hx'
    exact hu hx'

private theorem labelClass_merge_of_ne (l : Fin n → W) (u v : Fin n) {w : W} (hu : w ≠ l u) (hv : w ≠ l v) :
    labelClass (mergeLabel l u v) w = labelClass l w := by
  ext x
  rw [mem_labelClass, mem_labelClass, mergeLabel]
  by_cases hx : l x = l u
  · rw [ite_eq_left hx]
    exact iff_of_false hv.symm fun e => hu (e.symm.trans hx)
  · rw [ite_eq_right hx]

variable [Fintype W]

private theorem sum_eq_two_add {a b : W} (hab : a ≠ b) (f : W → ℝ) :
    ∑ w, f w = f a + f b + ∑ w ∈ (Finset.univ.erase a).erase b, f w := by
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)
  have h2 := Finset.add_sum_erase (Finset.univ.erase a) f (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩)
  linarith

private theorem numClasses_le_card {t : Setoid (Fin n)} {l : Fin n → W} (h : ∀ x y, t x y ↔ l x = l y) :
    numClasses t ≤ (Finset.univ.filter fun w => labelClass l w ≠ ∅).card := by
  have hne : ∀ x, labelClass l (l x) ≠ ∅ := fun x e => by
    have hx : x ∈ labelClass l (l x) := mem_labelClass.2 rfl
    rw [e] at hx
    exact Finset.notMem_empty x hx
  let f : Quotient t → {w : W // labelClass l w ≠ ∅} :=
    Quotient.lift (fun x => (⟨l x, hne x⟩ : {w : W // labelClass l w ≠ ∅})) fun x y hxy => Subtype.ext ((h x y).1 hxy)
  have hf : Function.Injective f := fun p p' hp => by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep p
    obtain ⟨y, rfl⟩ := Quotient.exists_rep p'
    have hxy : l x = l y := congrArg Subtype.val hp
    exact Quotient.sound ((h x y).2 hxy)
  calc numClasses t ≤ Nat.card {w : W // labelClass l w ≠ ∅} := Nat.card_le_card_of_injective f hf
    _ = Fintype.card {w : W // labelClass l w ≠ ∅} := Nat.card_eq_fintype_card
    _ = _ := Fintype.card_subtype _

/-- **One class at a time.** If the classes of `t` are the sets of sites with equal label, `sameVal` plus one is at most
the sum of the values of the classes. Labels without a site contribute zero. -/
theorem sameVal_add_one_le_sum {th : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (S : List (Edge n)) (t : Setoid (Fin n))
    (l : Fin n → W) (h : ∀ x y, t x y ↔ l x = l y) :
    sameVal th S t + 1 ≤ ∑ w, oneClassVal th S (labelClass l w) := by
  induction S generalizing t l with
  | nil =>
    simp only [sameVal, oneClassVal, sub_add_cancel]
    have e : ∑ w, (if labelClass l w = ∅ then (0 : ℝ) else 1) =
        ((Finset.univ.filter fun w => labelClass l w ≠ ∅).card : ℝ) := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : labelClass l w = ∅ <;> simp [hw]
    refine le_trans ?_ (le_of_eq e.symm)
    exact_mod_cast numClasses_le_card h
  | cons e S ih =>
    simp only [sameVal]
    set u := e.1.1 with hu
    set v := e.1.2 with hv
    by_cases huv : l u = l v
    · -- both sites are in one class: nothing changes
      have ht : t u v := (h u v).2 huv
      have hc : ∀ w, ¬ IsConflict (labelClass l w) e := by
        rintro w (⟨h2, h3⟩ | ⟨h2, h3⟩)
        · exact h3 (mem_labelClass.2 (huv.symm.trans (mem_labelClass.1 h2)))
        · exact h2 (mem_labelClass.2 (huv.trans (mem_labelClass.1 h3)))
      have es : ∑ w, oneClassVal th (e :: S) (labelClass l w) = ∑ w, oneClassVal th S (labelClass l w) :=
        Finset.sum_congr rfl fun w _ => oneClassVal_cons_neg S (hc w)
      rw [es, sup_pairS_eq_self ht, moveS_eq_self ht, moveS_eq_self (t.symm' ht)]
      have := ih t l h
      linarith
    · set R : ℝ := ∑ w ∈ (Finset.univ.erase (l u)).erase (l v), oneClassVal th S (labelClass l w) with hR
      have hrest : ∀ l' : Fin n → W, (∀ w, w ≠ l u → w ≠ l v → labelClass l' w = labelClass l w) →
          ∑ w, oneClassVal th S (labelClass l' w) =
            oneClassVal th S (labelClass l' (l u)) + oneClassVal th S (labelClass l' (l v)) + R := by
        intro l' hl'
        rw [sum_eq_two_add huv, hR]
        refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun w hw => ?_)
        rw [hl' w (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)) (Finset.ne_of_mem_erase hw)]
      -- the merge
      have i0 := ih (t ⊔ pairS u v) (mergeLabel l u v) (sup_pairS_iff h u v)
      rw [hrest (mergeLabel l u v) fun w hw hw' => labelClass_merge_of_ne l u v hw hw', labelClass_merge_fst huv,
        oneClassVal_empty, zero_add] at i0
      have i0' := (oneClassVal_bounds h0 h1 S (labelClass (mergeLabel l u v) (l v))).2
      -- the site `u` moves
      have i1 := ih (moveS t u v) (l ∘ relabel u v) fun x y => h (relabel u v x) (relabel u v y)
      rw [hrest (l ∘ relabel u v) fun w hw hw' => labelClass_move_of_ne l u v hw hw', labelClass_move_fst huv,
        labelClass_move_snd] at i1
      -- the site `v` moves
      have i2 := ih (moveS t v u) (l ∘ relabel v u) fun x y => h (relabel v u x) (relabel v u y)
      rw [hrest (l ∘ relabel v u) fun w hw hw' => labelClass_move_of_ne l v u hw' hw, labelClass_move_snd,
        labelClass_move_fst (Ne.symm huv), Finset.insert_comm, Finset.erase_right_comm] at i2
      have hcu : IsConflict (labelClass l (l u)) e :=
        Or.inl ⟨mem_labelClass.2 rfl, fun h' => huv (mem_labelClass.1 h').symm⟩
      have hcv : IsConflict (labelClass l (l v)) e :=
        Or.inr ⟨fun h' => huv (mem_labelClass.1 h'), mem_labelClass.2 rfl⟩
      have hsum : ∑ w, oneClassVal th (e :: S) (labelClass l w) =
          oneClassVal th (e :: S) (labelClass l (l u)) + oneClassVal th (e :: S) (labelClass l (l v)) + R := by
        rw [sum_eq_two_add huv, hR]
        refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun w hw => oneClassVal_cons_neg S ?_)
        have hwu : w ≠ l u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
        have hwv : w ≠ l v := Finset.ne_of_mem_erase hw
        rintro (⟨h2, -⟩ | ⟨-, h2⟩)
        · exact hwu (mem_labelClass.1 h2).symm
        · exact hwv (mem_labelClass.1 h2).symm
      rw [hsum, oneClassVal_cons_pos S hcu, oneClassVal_cons_pos S hcv, ← hu, ← hv]
      have i0'' : sameVal th S (t ⊔ pairS u v) + 1 ≤ 1 + R := by linarith
      have m0 := mul_le_mul_of_nonneg_left i0'' (sub_nonneg.2 h1)
      have m1 := mul_le_mul_of_nonneg_left (add_le_add i1 i2) h0
      linarith

end Labels

/-! ## Contraction of a random schedule -/

/-- If for every nonempty set `A` the mean value of `A` is at most `ρ + (1 - ρ) |A|/n`, the random schedule contracts
the expected number of classes minus one by the factor `ρ`. -/
theorem mean_sameVal_le_of_oneClassVal (hn : 1 ≤ n) {th ρ : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) {B : RandomSchedule n}
    (hB : ∀ A : Finset (Fin n), A.Nonempty →
      B.mean (fun S => oneClassVal th S A) ≤ ρ + (1 - ρ) * ((A.card : ℝ) / n)) (t : Setoid (Fin n)) :
    B.mean (fun S => sameVal th S t) ≤ ρ * ((numClasses t : ℝ) - 1) := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have : Fintype (Quotient t) := Fintype.ofFinite _
  have hpt : ∀ S : List (Edge n),
      sameVal th S t ≤ (∑ p : Quotient t, oneClassVal th S (labelClass (Quotient.mk t) p)) + (-1) := fun S => by
    have := sameVal_add_one_le_sum h0 h1 S t (Quotient.mk t)
      fun x y => ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩
    linarith
  have hcard : ∑ p : Quotient t, ((labelClass (Quotient.mk t) p).card : ℝ) = n := by
    have h : ∑ p : Quotient t, (labelClass (Quotient.mk t) p).card = (Finset.univ : Finset (Fin n)).card := by
      unfold labelClass
      exact (Finset.card_eq_sum_card_fiberwise (f := Quotient.mk t) (t := Finset.univ) fun _ _ => Finset.mem_univ _).symm
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  refine (B.mean_mono hpt).trans ?_
  rw [B.mean_add, B.mean_const, B.mean_sum]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun (p : Quotient t) _ => hB (labelClass (Quotient.mk t) p) (by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep p
    exact ⟨x, mem_labelClass.2 rfl⟩)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, hcard, div_self hn0, Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul] at hsum
  change _ ≤ (numClasses t : ℝ) * ρ + _ at hsum
  linarith

end StrongDesign
