import Misc.Designs.Sharpenings.GridWeakAdditive.StripValues

/-!
# The second layer of a block on the strip

Bounds for `hval c θ i p l X`, the weight from `X` before the second layer `along i p` of a block. `K` is the number of
sites of `X` in conflict in this layer. An outcome consists of gates of this layer, so its weight is the square of the
weight of the set of the lower ends (`val_of_closed`).

* `hval_le_conflict`, `hval_le_inner`: the total weight with and without a conflict.
* **`hval_le_oneStep`**: with a conflict the total weight is at most the one of a single site.
* `hval_le_twin`: the total weight for a set that is closed under the layer across the strip.
* `hgap_le`, `hgap_line_le`: the weight of the nonempty sets, in general and for a set on one line.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Strip

open TorusWeak (cf mem_cf)

variable {D : ℕ} {c a z A B δ : ℝ} {i : Fin D} {p : Fin 2} {l : List (Fin D × Fin 2)} {X : Finset (Site D)}

/-- A set after a layer has the square of the weight of the set of its lower ends. -/
private theorem val_outcome (hθ : θ * θ = θ) (hi : Fresh i l) (S : Finset (Site D)) :
    val c θ l (outcome (along i p) X S) = val c θ l (lower i p (outcome (along i p) X S)) ^ 2 :=
  val_of_closed hθ hi (closed_outcome (along_along i p) X S)

/-- A nonempty set after a layer has at most the weight `a ^ 2`. -/
private theorem val_outcome_le (hc : 0 ≤ c) (hi : Fresh i l)
    (ha : ∀ Y : Finset (Site D), Y.Nonempty → val c 1 l Y ≤ a) {S : Finset (Site D)}
    (h : (outcome (along i p) X S).Nonempty) : val c 1 l (outcome (along i p) X S) ≤ a ^ 2 := by
  rw [val_outcome (one_mul 1) hi]
  exact pow_le_pow_left₀ (val_nonneg hc zero_le_one _ _)
    (ha _ (lower_nonempty (closed_outcome (along_along i p) X S) h)) 2

/-- The bound `c ^ K (1 + (2 ^ K - 1) a ^ 2)` decreases in the number `K` of conflicts. -/
private theorem pow_mul_le (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (ha' : 2 * a ^ 2 ≤ 1) {m K : ℕ} (h : m ≤ K) :
    c ^ K * (1 + (2 ^ K - 1) * a ^ 2) ≤ c ^ m * (1 + (2 ^ m - 1) * a ^ 2) := by
  have e : ∀ n : ℕ, c ^ n * (1 + (2 ^ n - 1) * a ^ 2) = c ^ n * (1 - a ^ 2) + (2 * c) ^ n * a ^ 2 := by
    intro n
    rw [mul_pow]
    ring
  rw [e, e]
  have h1 : c ^ K ≤ c ^ m := pow_le_pow_of_le_one hc (by linarith only [hc, h2]) h
  have h3 : (2 * c) ^ K ≤ (2 * c) ^ m := pow_le_pow_of_le_one (by linarith only [hc]) h2 h
  have h4 : 0 ≤ 1 - a ^ 2 := by linarith only [ha', sq_nonneg a]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 h4) (mul_le_mul_of_nonneg_right h3 (sq_nonneg a))

/-- With a conflict, exactly one outcome can be empty. -/
theorem hval_le_conflict (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (hi : Fresh i l)
    (ha : ∀ Y : Finset (Site D), Y.Nonempty → val c 1 l Y ≤ a)
    (hX : (cf (along i p) X).Nonempty) : hval c 1 i p l X ≤
      c ^ (cf (along i p) X).card * (1 + (2 ^ (cf (along i p) X).card - 1) * a ^ 2) := by
  -- the bound also holds without a conflict
  have _ := hX
  rw [hval_eq]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc _)
  have h0 : ∅ ∈ (cf (along i p) X).powerset := empty_mem_powerset _
  have hcard : (((cf (along i p) X).powerset.erase ∅).card : ℝ) = 2 ^ (cf (along i p) X).card - 1 := by
    rw [card_erase_of_mem h0, card_powerset, Nat.cast_sub Nat.one_le_two_pow]
    norm_num
  rw [← add_sum_erase _ _ h0, ← hcard, ← nsmul_eq_mul]
  refine add_le_add (val_le_one hc h2 _ _) (sum_le_card_nsmul _ _ _ fun S hS => ?_)
  obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 (mem_erase.1 hS).1
  exact val_outcome_le hc hi ha ⟨y, mem_outcome.2 (Or.inr (Or.inl hy))⟩

/-- Without a conflict the set stays. -/
theorem hval_le_inner (hc : 0 ≤ c) (hi : Fresh i l) (ha : ∀ Y : Finset (Site D), Y.Nonempty → val c 1 l Y ≤ a)
    (hX : X.Nonempty) (h : Closed (along i p) X) : hval c 1 i p l X ≤ a ^ 2 := by
  have e : outcome (along i p) X ∅ = X := by
    unfold outcome
    rw [cf_of_closed h]
    simp
  rw [hval_eq, cf_of_closed h, card_empty, pow_zero, one_mul, powerset_empty, sum_singleton]
  have h1 := val_outcome_le (p := p) (X := X) (S := ∅) hc hi ha (by rwa [e])
  rwa [e] at h1 ⊢

/-- **A set in conflict has at most the total weight of a single site in conflict.** -/
theorem hval_le_oneStep (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (hi : Fresh i l)
    (ha : ∀ Y : Finset (Site D), Y.Nonempty → val c 1 l Y ≤ a) (ha' : 2 * a ^ 2 ≤ 1)
    (hX : (cf (along i p) X).Nonempty) : hval c 1 i p l X ≤ oneStep c a := by
  refine (hval_le_conflict hc h2 hi ha hX).trans ?_
  refine (pow_mul_le hc h2 ha' (card_pos.2 hX)).trans_eq ?_
  unfold oneStep
  ring

/-- The total weight for a set that is closed under the layer across the strip: there is no conflict, or there are at
least two. -/
theorem hval_le_twin (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (hi : Fresh i l)
    (ha : ∀ Y : Finset (Site D), Y.Nonempty → val c 1 l Y ≤ a) (ha' : 2 * a ^ 2 ≤ 1) (hX : X.Nonempty)
    (h : Closed across X) : hval c 1 i p l X ≤ max (a ^ 2) (c ^ 2 * (1 + 3 * a ^ 2)) := by
  rcases (cf (along i p) X).eq_empty_or_nonempty with h0 | hne
  · have h1 : Closed (along i p) X := fun x hx => by
      by_contra h'
      exact filter_eq_empty_iff.1 h0 hx h'
    exact le_max_of_le_left (hval_le_inner hc hi ha hX h1)
  · have h2K : 1 < (cf (along i p) X).card := by
      obtain ⟨x, hx⟩ := hne
      obtain ⟨hxX, hx'⟩ := mem_cf.1 hx
      refine one_lt_card.2 ⟨across x, mem_cf.2 ⟨h x hxX, fun h' => hx' ?_⟩, x, hx, across_ne x⟩
      have h3 := h _ h'
      rwa [along_across, across_across] at h3
    refine le_max_of_le_right ((hval_le_conflict hc h2 hi ha hne).trans ?_)
    refine (pow_mul_le hc h2 ha' (m := 2) h2K).trans_eq ?_
    ring

/-- **The weight of the nonempty sets.** -/
theorem hgap_le (hc : 0 ≤ c) (hi : Fresh i l) (hδ : 0 ≤ δ)
    (h : ∀ Y : Finset (Site D), Y.Nonempty → val c 1 l Y ^ 2 - val c 0 l Y ^ 2 ≤ δ) :
    hval c 1 i p l X - hval c 0 i p l X ≤ (2 * c) ^ (cf (along i p) X).card * δ := by
  rw [hval_eq, hval_eq, ← mul_sub, ← sum_sub_distrib, mul_comm 2 c, mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc _)
  have hcard : (((cf (along i p) X).powerset.card : ℕ) : ℝ) = 2 ^ (cf (along i p) X).card := by
    rw [card_powerset]
    norm_num
  rw [← hcard, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun S _ => ?_
  rcases (outcome (along i p) X S).eq_empty_or_nonempty with h0 | hne
  · rw [h0, val_empty, val_empty, sub_self]
    exact hδ
  · rw [val_outcome (one_mul 1) hi, val_outcome (mul_zero 0) hi]
    exact h _ (lower_nonempty (closed_outcome (along_along i p) X S) hne)

/-- A nonempty set on one line: the difference of the squares is at most the one of a single site. -/
private theorem sq_sub_sq_line_le (hc : 0 ≤ c) (hi : Fresh i l) (hl : Level c a z A B δ l) (ha : 2 * a ^ 2 ≤ 1)
    {Y : Finset (Site D)} (hY : Y.Nonempty) (h : ∀ x ∈ Y, ∀ y ∈ Y, lineOf i x = lineOf i y) :
    val c 1 l Y ^ 2 - val c 0 l Y ^ 2 ≤ a ^ 2 - z ^ 2 := by
  induction hY using Finset.Nonempty.cons_induction with
  | singleton x => rw [hl.one_tot, hl.one_emp]
  | cons x Y hx hY ih =>
    have hR : ∀ y ∈ Y, ¬ y.2 i = x.2 i := fun y hy e => by
      have h1 : y = x := eq_of_lineOf (h y (mem_cons_of_mem hy) x (mem_cons_self x Y)) e
      exact hx (h1 ▸ hy)
    have hu : ∀ θ : ℝ, θ * θ = θ → val c θ l (cons x Y hx) = val c θ l {x} * val c θ l Y := by
      intro θ hθ
      rw [cons_eq_insert, insert_eq]
      exact val_union hθ hi (fun n => n = x.2 i) (fun y hy => by rw [mem_singleton.1 hy]) hR
    have h1 := ih fun u hu v hv => h u (mem_cons_of_mem hu) v (mem_cons_of_mem hv)
    rw [hu 1 (one_mul 1), hu 0 (mul_zero 0), hl.one_tot, hl.one_emp, mul_pow, mul_pow]
    have hz : 0 ≤ z := hl.one_emp x ▸ val_nonneg hc (le_refl 0) l {x}
    have hza : z ≤ a := by
      rw [← hl.one_emp x, ← hl.one_tot x]
      exact val_zero_le hc l {x}
    have hw : val c 0 l Y ^ 2 ≤ a ^ 2 :=
      pow_le_pow_left₀ (val_nonneg hc (le_refl 0) _ _) ((val_zero_le hc l Y).trans (hl.tot Y hY)) 2
    have hd : 0 ≤ a ^ 2 - z ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ hz hza 2)
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
    have h3 : (a ^ 2 - z ^ 2) * (a ^ 2 + val c 0 l Y ^ 2) ≤ (a ^ 2 - z ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith only [hw, ha]) hd
    linarith only [h2, h3]

/-- The weight of the nonempty sets, for a set on one line in direction `i`. -/
theorem hgap_line_le (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (hi : Fresh i l) (hl : Level c a z A B δ l) (ha : 2 * a ^ 2 ≤ 1)
    (h : ∀ x ∈ X, ∀ y ∈ X, lineOf i x = lineOf i y) : hval c 1 i p l X - hval c 0 i p l X ≤ a ^ 2 - z ^ 2 := by
  have hd : 0 ≤ a ^ 2 - z ^ 2 := by
    let x : Site D := (false, 0)
    have hz : 0 ≤ z := hl.one_emp x ▸ val_nonneg hc (le_refl 0) l {x}
    have hza : z ≤ a := by
      rw [← hl.one_emp x, ← hl.one_tot x]
      exact val_zero_le hc l {x}
    exact sub_nonneg.2 (pow_le_pow_left₀ hz hza 2)
  have key : hval c 1 i p l X - hval c 0 i p l X ≤ (2 * c) ^ (cf (along i p) X).card * (a ^ 2 - z ^ 2) := by
    rw [hval_eq, hval_eq, ← mul_sub, ← sum_sub_distrib, mul_comm 2 c, mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc _)
    have hcard : (((cf (along i p) X).powerset.card : ℕ) : ℝ) = 2 ^ (cf (along i p) X).card := by
      rw [card_powerset]
      norm_num
    rw [← hcard, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun S hS => ?_
    rcases (outcome (along i p) X S).eq_empty_or_nonempty with h0 | hne
    · rw [h0, val_empty, val_empty, sub_self]
      exact hd
    · have hsub : S ⊆ X := (mem_powerset.1 hS).trans (filter_subset _ _)
      have hline : ∀ u ∈ outcome (along i p) X S, ∃ x ∈ X, lineOf i u = lineOf i x := by
        intro u hu
        rcases mem_outcome.1 hu with ⟨h1, _⟩ | h1 | h1
        · exact ⟨u, h1, rfl⟩
        · exact ⟨u, hsub h1, rfl⟩
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 h1
          exact ⟨y, hsub hy, lineOf_along i p y⟩
      rw [val_outcome (one_mul 1) hi, val_outcome (mul_zero 0) hi]
      refine sq_sub_sq_line_le hc hi hl ha (lower_nonempty (closed_outcome (along_along i p) X S) hne) ?_
      intro u hu v hv
      obtain ⟨x, hx, e1⟩ := hline u (lower_subset _ _ _ hu)
      obtain ⟨y, hy, e2⟩ := hline v (lower_subset _ _ _ hv)
      rw [e1, e2]
      exact h x hx y hy
  exact key.trans (mul_le_of_le_one_left hd (pow_le_one₀ (by linarith only [hc]) h2))

end StrongDesign.GridAdditive.Strip

end
