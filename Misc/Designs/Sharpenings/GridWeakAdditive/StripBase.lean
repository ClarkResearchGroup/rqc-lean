import Misc.Designs.Sharpenings.GridWeakAdditive.StripTotal

/-!
# The first block on the strip

Before the layer across the strip every site without its partner in the other column costs the factor `2 c`
(`val_nil_eq`). So a set on the strip that is not closed under `across` has at most the total weight `2 c`.

* `hval_nil_le`: with `K ≥ 1` conflicts in the second layer of the block, at least half of the outcomes are not closed
  under `across`. Each of these has at least two sites without their partner and so at most the total weight `(2 c)²`,
  which gives the total weight `(2 c) ^ K (1 + (2 c)²) / 2`.
* `closed_nil_le`: the total weight of a set that is closed under the first layer and is not a single gate.
* **`level_nil`**: the bounds of `Level` after one block.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Strip

open TorusWeak (cf mem_cf)

variable {D : ℕ} {c δ : ℝ} {i : Fin D} {p : Fin 2} {X : Finset (Site D)}

/-- The total weight before the layer across the strip. -/
theorem val_nil_eq (c : ℝ) (X : Finset (Site D)) : val c 1 [] X = (2 * c) ^ (cf across X).card := by
  have h : ∀ S ∈ (cf across X).powerset, emptyOr 1 (outcome across X S) = 1 := fun S _ => ite_self _
  rw [val_nil, sum_congr rfl h, sum_const, card_powerset, nsmul_eq_mul, mul_one, mul_pow, mul_comm]
  push_cast
  rfl

/-- A set that is closed under a layer of direction `i` and not under `across` has at least two sites without their
partner in the other column. -/
private theorem val_nil_le_sq (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (hX : Closed (along i p) X) (h : ¬ Closed across X) :
    val c 1 [] X ≤ (2 * c) ^ 2 := by
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ X, across y ∉ X := by
    by_contra h'
    exact h fun x hx => by_contra fun hn => h' ⟨x, hx, hn⟩
  rw [val_nil_eq]
  refine pow_le_pow_of_le_one (by linarith only [hc]) h2 (one_lt_card.2
    ⟨y, mem_cf.2 ⟨hy, hy'⟩, along i p y, mem_cf.2 ⟨hX y hy, fun h' => hy' ?_⟩, (along_ne i p y).symm⟩)
  have h3 := hX _ h'
  rwa [along_across, along_along] at h3

/-- If the gate at `e` loses both ends or keeps both ends, at most one of the two outcomes is closed under `across`. -/
private theorem closed_pair {e : Site D} (he : e ∈ cf (along i p) X) {S : Finset (Site D)}
    (hS : S ⊆ (cf (along i p) X).erase e) (h : Closed across (outcome (along i p) X S)) :
    ¬ Closed across (outcome (along i p) X (insert e S)) := fun h' => by
  obtain ⟨_, he2⟩ := mem_cf.1 he
  have h1 := h' e (mem_outcome.2 (Or.inr (Or.inl (mem_insert_self e S))))
  have h3 : across e ∈ outcome (along i p) X S := by
    rw [mem_outcome] at h1 ⊢
    rcases h1 with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl ((mem_insert.1 h1).resolve_left (across_ne e)))
    · obtain ⟨s, hs, hse⟩ := mem_image.1 h1
      refine Or.inr (Or.inr (mem_image.2 ⟨s, (mem_insert.1 hs).resolve_left fun h4 => ?_, hse⟩))
      have h5 : e.1 = (!e.1) := by
        rw [h4] at hse
        exact congrArg Prod.fst hse
      exact absurd h5 (by cases e.1 <;> decide)
  have h4 := h _ h3
  rw [across_across, mem_outcome] at h4
  rcases h4 with h4 | h4 | h4
  · exact he2 h4.2
  · exact (mem_erase.1 (hS h4)).1 rfl
  · obtain ⟨s, hs, hse⟩ := mem_image.1 h4
    have h5 := (mem_cf.1 (mem_erase.1 (hS hs)).2).1
    rw [← hse, along_along] at he2
    exact he2 h5

private theorem pair_sum_le (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) {e : Site D} (he : e ∈ cf (along i p) X)
    {S : Finset (Site D)} (hS : S ⊆ (cf (along i p) X).erase e) :
    val c 1 [] (outcome (along i p) X S) + val c 1 [] (outcome (along i p) X (insert e S)) ≤ 1 + (2 * c) ^ 2 := by
  have h1 := val_le_one hc h2 [] (outcome (along i p) X S)
  have h1' := val_le_one hc h2 [] (outcome (along i p) X (insert e S))
  by_cases h : Closed across (outcome (along i p) X S)
  · have h3 := val_nil_le_sq hc h2 (closed_outcome (along_along i p) X (insert e S)) (closed_pair he hS h)
    linarith only [h1, h3]
  · have h3 := val_nil_le_sq hc h2 (closed_outcome (along_along i p) X S) h
    linarith only [h1', h3]

/-- **The total weight with a conflict in the second layer of the first block.** -/
theorem hval_nil_le (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (hX : (cf (along i p) X).Nonempty) :
    hval c 1 i p [] X ≤ (2 * c) ^ (cf (along i p) X).card * ((1 + (2 * c) ^ 2) / 2) := by
  obtain ⟨e, he⟩ := hX
  obtain ⟨k, hk⟩ : ∃ k, (cf (along i p) X).card = k + 1 := Nat.exists_eq_add_one.2 (card_pos.2 ⟨e, he⟩)
  have h1 : ∑ S ∈ (cf (along i p) X).powerset, val c 1 [] (outcome (along i p) X S) =
      ∑ S ∈ ((cf (along i p) X).erase e).powerset, (val c 1 [] (outcome (along i p) X S) +
        val c 1 [] (outcome (along i p) X (insert e S))) := by
    rw [sum_add_distrib, ← sum_powerset_insert (notMem_erase e _), insert_erase he]
  have h3 : ∑ S ∈ (cf (along i p) X).powerset, val c 1 [] (outcome (along i p) X S) ≤ 2 ^ k * (1 + (2 * c) ^ 2) := by
    rw [h1]
    refine (sum_le_card_nsmul _ _ _ fun S hS => pair_sum_le hc h2 he (mem_powerset.1 hS)).trans (le_of_eq ?_)
    rw [card_powerset, card_erase_of_mem he, hk, Nat.add_sub_cancel, nsmul_eq_mul]
    push_cast
    rfl
  rw [hval_eq, hk]
  refine (mul_le_mul_of_nonneg_left h3 (pow_nonneg hc (k + 1))).trans (le_of_eq ?_)
  rw [mul_pow 2 c (k + 1), pow_succ 2 k]
  ring

/-- With a conflict in the second layer the total weight is at most the one of a single site. -/
private theorem hval_nil_conflict_le (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (hX : (cf (along i p) X).Nonempty) :
    hval c 1 i p [] X ≤ oneStep c (2 * c) := by
  have h3 : (2 * c) ^ (cf (along i p) X).card ≤ 2 * c :=
    pow_le_of_le_one (by linarith only [hc]) h2 (card_pos.2 hX).ne'
  refine (hval_nil_le hc h2 hX).trans ((mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_))
  unfold oneStep
  ring

/-- A nonempty set on one line. -/
theorem hval_nil_line_le (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (hX : X.Nonempty)
    (h : ∀ x ∈ X, ∀ y ∈ X, lineOf i x = lineOf i y) : hval c 1 i p [] X ≤ oneStep c (2 * c) := by
  by_cases hK : (cf (along i p) X).Nonempty
  · exact hval_nil_conflict_le hc h2 hK
  have hX' : Closed (along i p) X := fun x hx => by_contra fun hn => hK ⟨x, mem_cf.2 ⟨hx, hn⟩⟩
  obtain ⟨x, hx⟩ := hX
  have h3 : ¬ Closed across X := fun h' => by
    have h4 : x.1 = (!x.1) := congrArg Prod.fst (h x hx _ (h' x hx))
    exact absurd h4 (by cases x.1 <;> decide)
  have e : outcome (along i p) X ∅ = X := by
    unfold outcome
    rw [cf_of_closed hX']
    simp
  rw [hval_eq, cf_of_closed hX', card_empty, pow_zero, one_mul, powerset_empty, sum_singleton, e]
  refine (val_nil_le_sq hc h2 hX' h3).trans ?_
  have h5 : 0 ≤ c * (1 - 2 * c) ^ 2 := by positivity
  unfold oneStep
  linarith only [h5]

/-- A set on one line that is closed under the first layer and has nothing between its ends is a single gate. -/
private theorem eq_gate (hX : Closed (along i p) X) (h : ∀ x ∈ X, ∀ y ∈ X, lineOf i x = lineOf i y) {m M : ℤ}
    (hE : Ends i p X m M) (h0 : middle i X m M = ∅) : ∃ x, X = {x, along i p x} := by
  obtain ⟨x, hx⟩ := hE.slice_left
  have h1 : slice i X m = {x} := by
    refine eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => ?_⟩
    obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    exact eq_of_lineOf (h y hy1 x hx1) (hy2.trans hx2.symm)
  refine ⟨x, ?_⟩
  have h3 := ends_union hE
  rw [← slice_image hX hE h0, h0, h1, image_singleton, union_empty] at h3
  exact h3.symm

/-- A set that is closed under the first layer and is not a single gate. -/
theorem closed_nil_le (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (hX : Closed (along i p) X) (hne : X.Nonempty)
    (h : ∀ x, X ≠ {x, along i p x}) : val c 1 [(i, p)] X ≤
      max (oneStep c (2 * c) ^ 3) ((2 * c) ^ 4 * ((1 + (2 * c) ^ 2) / 2)) := by
  have hf : Fresh i ([] : List (Fin D × Fin 2)) := fun a ha => absurd ha List.not_mem_nil
  have hr : 0 ≤ 2 * c := by linarith only [hc]
  have h4 := two_mul_card_lines_le hX
  by_cases hm : 2 ≤ (lines i X).card
  · refine le_max_of_le_right ?_
    have hK : 4 ≤ (cf (along i (p + 1)) X).card := by omega
    rw [val_closed c 1 i p [] hX]
    exact (hval_nil_le hc h2 (card_pos.1 (by omega))).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr h2 hK) (by positivity))
  refine le_max_of_le_left ?_
  have hl : ∀ x ∈ X, ∀ y ∈ X, lineOf i x = lineOf i y := fun x hx y hy =>
    card_le_one.1 (Nat.le_of_lt_succ (not_le.1 hm)) _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
  obtain ⟨m, M, hE⟩ := closed_ends hX hne
  have hmid : (middle i X m M).Nonempty := nonempty_iff_ne_empty.2 fun h0 => by
    obtain ⟨x, hx⟩ := eq_gate hX hl hE h0
    exact h x hx
  have hsub : ∀ Y ⊆ X, Y.Nonempty → hval c 1 i (p + 1) [] Y ≤ oneStep c (2 * c) := fun Y hY hYn =>
    hval_nil_line_le hc h2 hYn fun x hx y hy => hl x (hY hx) y (hY hy)
  have hnn := fun Y : Finset (Site D) => hval_nonneg hc zero_le_one i (p + 1) [] Y
  have ht : 0 ≤ oneStep c (2 * c) := (hnn _).trans (hsub X subset_rfl hne)
  rw [val_ends (mul_one 1) hf hX hE, pow_succ, sq]
  exact mul_le_mul (mul_le_mul (hsub _ (filter_subset _ _) hE.slice_left) (hsub _ (filter_subset _ _) hE.slice_right)
    (hnn _) ht) (hsub _ (filter_subset _ _) hmid) (hnn _) (mul_nonneg ht ht)

/-- `t = oneStep c (2 c)` satisfies the condition of `tot_le`, and `t ≤ 1`. -/
private theorem base_facts (hc : 0 < c) (hc' : c ≤ 2 / 5) :
    0 ≤ oneStep c (2 * c) ∧ oneStep c (2 * c) ≤ 1 ∧ (1 - c) * oneStep c (2 * c) ^ 2 ≤ c := by
  have h1 : c ^ 2 ≤ 4 / 25 := by nlinarith only [hc, hc']
  have h3 : (1 + (2 * c) ^ 2) ^ 2 ≤ 3 := by nlinarith only [h1, sq_nonneg c]
  have h4 : c * (1 - c) ≤ 1 / 4 := by nlinarith only [sq_nonneg (c - 1 / 2)]
  have h5 : 0 ≤ c * (1 - c) := mul_nonneg hc.le (by linarith only [hc'])
  have h6 : c * (1 - c) * (1 + (2 * c) ^ 2) ^ 2 ≤ 1 / 4 * 3 := mul_le_mul h4 h3 (sq_nonneg _) (by norm_num)
  unfold oneStep
  refine ⟨by positivity, by nlinarith only [h1, hc, hc'], ?_⟩
  calc (1 - c) * (c * (1 + (2 * c) ^ 2)) ^ 2 = c * (c * (1 - c) * (1 + (2 * c) ^ 2) ^ 2) := by ring
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left (by linarith only [h6]) hc.le
    _ = c := mul_one c

/-- The bound for sets without a gate of the first layer decreases with the number of conflicts. -/
private theorem open_mono (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) {k : ℕ} (hk : 2 ≤ k) :
    c ^ k * (1 + (2 ^ k - 1) * T) ≤ c ^ 2 * (1 + 3 * T) := by
  have h1 : c ^ k ≤ c ^ 2 := pow_le_pow_of_le_one hc (by linarith only [hc, h2]) hk
  have h3 : (2 * c) ^ k ≤ (2 * c) ^ 2 := pow_le_pow_of_le_one (by linarith only [hc]) h2 hk
  have h4 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hT1)
  have h5 := mul_le_mul_of_nonneg_right h3 hT
  calc c ^ k * (1 + (2 ^ k - 1) * T) = c ^ k * (1 - T) + (2 * c) ^ k * T := by
        rw [mul_pow]
        ring
    _ ≤ c ^ 2 * (1 - T) + (2 * c) ^ 2 * T := add_le_add h4 h5
    _ = c ^ 2 * (1 + 3 * T) := by ring

private theorem sq_sub_le {x y b : ℝ} (hx : 0 ≤ x) (h : x ≤ b) : x ^ 2 - y ^ 2 ≤ b ^ 2 := by
  have h1 := pow_le_pow_left₀ hx h 2
  linarith only [h1, sq_nonneg y]

/-- Sets that are closed under the first layer. -/
private theorem sq_closed (hn : BaseNum c δ) (hX : Closed (along i p) X) (hne : X.Nonempty) :
    val c 1 [(i, p)] X ^ 2 - val c 0 [(i, p)] X ^ 2 ≤ δ := by
  have hc := hn.c_pos.le
  have h2 : 2 * c ≤ 1 := by linarith only [hn.c_le]
  have hf : Fresh i ([] : List (Fin D × Fin 2)) := fun a ha => absurd ha List.not_mem_nil
  by_cases h : ∃ x, X = {x, along i p x}
  · obtain ⟨x, rfl⟩ := h
    have hl : (([] : List (Fin D × Fin 2)).map Prod.fst).Nodup := List.nodup_nil
    have h1 : val c 1 [] {x} = 2 * c := by
      rw [val_one (mul_one 1) hl x]
      change c * (1 + 1) = 2 * c
      ring
    have h0 : val c 0 [] {x} = c := by
      rw [val_one (mul_zero 0) hl x]
      change c * (1 + 0) = c
      ring
    rw [val_pair (mul_one 1) hf, val_pair (mul_zero 0) hf, h1, h0, ← pow_mul, ← pow_mul]
    exact hn.pair
  · have h1 := closed_nil_le hc h2 hX hne fun x hx => h ⟨x, hx⟩
    refine (sq_sub_le (val_nonneg hc zero_le_one _ _) h1).trans ?_
    rcases max_choice (oneStep c (2 * c) ^ 3) ((2 * c) ^ 4 * ((1 + (2 * c) ^ 2) / 2)) with h3 | h3
    · rw [h3]
      exact hn.line
    · rw [h3]
      exact hn.lines

/-- Sets with a conflict in the first layer. -/
private theorem sq_open (hn : BaseNum c δ) (hX : ¬ Closed (along i p) X) :
    val c 1 [(i, p)] X ^ 2 - val c 0 [(i, p)] X ^ 2 ≤ δ := by
  have hc := hn.c_pos.le
  have h2 : 2 * c ≤ 1 := by linarith only [hn.c_le]
  have hf : Fresh i ([] : List (Fin D × Fin 2)) := fun a ha => absurd ha List.not_mem_nil
  obtain ⟨ht0, ht1, _⟩ := base_facts hn.c_pos hn.c_le
  have hT : ∀ Y : Finset (Site D), Closed (along i p) Y → Y.Nonempty →
      val c 1 [(i, p)] Y ≤ oneStep c (2 * c) ^ 2 := fun Y hY hYn =>
    closed_tot_le hc h2 hf (fun Z hZ => hval_nil_conflict_le hc h2 hZ) hY hYn
  have hω : ∀ Y : Finset (Site D), Closed (along i p) Y → Y.Nonempty → gap c [(i, p)] Y ≤ 1 := fun Y _ _ => by
    unfold gap
    linarith only [val_le_one hc h2 [(i, p)] Y, val_nonneg hc (le_refl 0) [(i, p)] Y]
  obtain ⟨x, hx, hx'⟩ : ∃ x ∈ X, along i p x ∉ X := by
    by_contra h'
    exact hX fun x hx => by_contra fun hn => h' ⟨x, hx, hn⟩
  have hv := val_nonneg hc zero_le_one [(i, p)] X
  by_cases h : ∃ y ∈ X, along i p y ∈ X
  · have hK : (2 * c) ^ (cf (along i p) X).card ≤ 2 * c :=
      pow_le_of_le_one (by linarith only [hc]) h2 (card_pos.2 ⟨x, mem_cf.2 ⟨hx, hx'⟩⟩).ne'
    exact (sq_sub_le hv ((open_pair_le hc hT hω h).1.trans
      (mul_le_mul_of_nonneg_right hK (sq_nonneg _)))).trans hn.open_pair
  have h' : ∀ y ∈ X, along i p y ∉ X := fun y hy hy' => h ⟨y, hy, hy'⟩
  by_cases hK : 2 ≤ X.card
  · exact (sq_sub_le hv ((open_none_le hc hT hω h').1.trans
      (open_mono hc h2 (sq_nonneg _) (pow_le_one₀ ht0 ht1) hK))).trans hn.open_none
  have h1 : X = {x} := eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => card_le_one.1 (by omega) y hy x hx⟩
  have hl : (([(i, p)] : List (Fin D × Fin 2)).map Prod.fst).Nodup := List.nodup_singleton i
  have e1 : c * (1 + 1) = 2 * c := by ring
  have e0 : c * (1 + 0) = c := by ring
  rw [h1, val_one (mul_one 1) hl, val_one (mul_zero 0) hl, e1, e0]
  exact hn.site

/-- **The bounds after one block.** -/
theorem level_nil (hn : BaseNum c δ) (i : Fin D) (p : Fin 2) :
    Level c (siteSeq c (2 * c) 1) (siteSeq c c 1) (twinSeq c (2 * c) 1 1) (twinSeq c c 0 1) δ [(i, p)] := by
  have hc := hn.c_pos.le
  have h2 : 2 * c ≤ 1 := by linarith only [hn.c_le]
  have hf : Fresh i ([] : List (Fin D × Fin 2)) := fun a ha => absurd ha List.not_mem_nil
  have hl : (([(i, p)] : List (Fin D × Fin 2)).map Prod.fst).Nodup := List.nodup_singleton i
  have e1 : c * (1 + 1) = 2 * c := by ring
  have e0 : c * (1 + 0) = c := by ring
  refine ⟨fun Y hY => ?_, fun Y hY => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · exact tot_le hc h2 hf (fun Z hZ => hval_nil_conflict_le hc h2 hZ) (base_facts hn.c_pos hn.c_le).2.2 hY
  · by_cases h : Closed (along i p) Y
    exacts [sq_closed hn h hY, sq_open hn h]
  · rw [val_one (mul_one 1) hl, e1]
    rfl
  · rw [val_one (mul_zero 0) hl, e0]
    rfl
  · rw [val_two (mul_one 1) hl, e1]
    rfl
  · rw [val_two (mul_zero 0) hl, e0]
    rfl

end StrongDesign.GridAdditive.Strip

end
