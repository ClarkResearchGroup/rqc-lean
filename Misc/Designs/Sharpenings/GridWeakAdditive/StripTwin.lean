import Misc.Designs.Sharpenings.GridWeakAdditive.StripClosed

/-!
# One period on the strip, from a set that is closed under the layer across it

`X` is closed under `across`: it is the same set in both columns. The period consists of a block of direction `i`, the
blocks of `l` and the layer across the strip.

* `twin_line_le`: `X` is closed under the first layer and meets only one pair of lines.
* `twin_closed_le`: `X` is closed under the first layer. If it meets more than one pair of lines, it meets at least four
  lines (`four_le_lines`).
* `twin_open_two_le`, `twin_open_four_le`: there are two, or at least four, conflicts in the first layer.
* **`period_le`**: the bound `η` for every `X`.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Strip

open TorusWeak (cf mem_cf)
open private sum_powerset_two from Misc.Designs.Sharpenings.GridWeakAdditive.StripValues

variable {D : ℕ} {c a z A B δ δ' ω η γ : ℝ} {i : Fin D} {p : Fin 2} {l : List (Fin D × Fin 2)}
  {X : Finset (Site D)}

/-- `X` meets only one line and its mirror image. -/
def OneLine (i : Fin D) (X : Finset (Site D)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, lineOf i x = lineOf i y ∨ lineOf i x = lineOf i (across y)

/-- Two different sites that are not partners have, together with their partners, four different sites. -/
private theorem card_four {u v : Site D} (h1 : v ≠ u) (h2 : v ≠ across u) :
    ({u, across u, v, across v} : Finset (Site D)).card = 4 := by
  have h3 : across v ≠ u := fun e => h2 (by rw [← e, across_across])
  have h4 : across v ≠ across u := fun e => h1 (by rw [← across_across v, e, across_across])
  rw [card_insert_of_notMem, card_insert_of_notMem, card_pair (across_ne v).symm]
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨h2.symm, h4.symm⟩
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨(across_ne u).symm, h1.symm, h3.symm⟩

/-- A set that is closed under `across` and meets more than one pair of lines meets at least four lines. -/
theorem four_le_lines (hX : Closed across X) (h : ¬ OneLine i X) : 4 ≤ (lines i X).card := by
  unfold OneLine at h
  push Not at h
  obtain ⟨x, hx, y, hy, h1, h2⟩ := h
  have h3 : lineOf i y ≠ across (lineOf i x) := fun e => h2 (by
    rw [← across_across (lineOf i x), ← e]
    rfl)
  rw [← card_four h1.symm h3]
  refine card_le_card fun u hu => ?_
  simp only [mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl
  exacts [mem_image_of_mem _ hx, mem_image_of_mem _ (hX x hx), mem_image_of_mem _ hy, mem_image_of_mem _ (hX y hy)]

/-- A slice of a set on one pair of lines is a gate across the strip. -/
private theorem slice_pair (hX : Closed across X) (h : OneLine i X) {n : ℤ} (hn : (slice i X n).Nonempty) :
    ∃ x, slice i X n = {x, across x} := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
  refine ⟨x, ext fun y => ?_⟩
  rw [mem_insert, mem_singleton]
  constructor
  · intro hy
    obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
    rcases h y hy1 x hx1 with e | e
    · exact Or.inl (eq_of_lineOf e (hy2.trans hx2.symm))
    · exact Or.inr (eq_of_lineOf e (hy2.trans hx2.symm))
  · rintro (rfl | rfl)
    exacts [hx, mem_filter.2 ⟨hX x hx1, hx2⟩]

/-- The estimate for two ends with the weights `E`, `G` and a middle part with the weights `R`, `R'`. -/
private theorem ends_bound {E G R R' M : ℝ} (hG : 0 ≤ G) (hGE : G ≤ E) (hR : R ≤ M) (hd : R - R' ≤ δ) :
    E * E * R - G * G * R' ≤ (E ^ 2 - G ^ 2) * M + G ^ 2 * δ := by
  have h2 := mul_le_mul_of_nonneg_left hR (sub_nonneg.2 (pow_le_pow_left₀ hG hGE 2))
  have h3 := mul_le_mul_of_nonneg_left hd (sq_nonneg G)
  linarith only [h2, h3]

/-- **No conflict in the first layer, one pair of lines.** -/
theorem twin_line_le (hn : StepNum c a z δ δ' ω) (hp : PeriodNum c a z A B δ ω η γ) (hi : Fresh i l)
    (hl : Level c a z A B δ l) (hX : Closed (along i p) X) (hX' : Closed across X) (hne : X.Nonempty)
    (h : OneLine i X) : gap c ((i, p) :: l) X ≤ γ := by
  have hc := hn.c_pos.le
  have h2 : 2 * c ≤ 1 := by linarith only [hn.c_le]
  obtain ⟨m, M, hE⟩ := closed_ends hX hne
  obtain ⟨x, hx⟩ := slice_pair hX' h hE.slice_left
  obtain ⟨y, hy⟩ := slice_pair hX' h hE.slice_right
  have hG := hval_nonneg hc le_rfl i (p + 1) l {x, across x}
  have hGE := hval_zero_le hc i (p + 1) l {x, across x}
  rw [hval_two (mul_zero 0) hi, hl.one_emp, hl.two_emp] at hG hGE
  rw [hval_two (mul_one 1) hi, hl.one_tot, hl.two_tot] at hGE
  unfold gap
  rw [val_ends (mul_one 1) hi hX hE, val_ends (mul_zero 0) hi hX hE, hx, hy, hval_two (mul_one 1) hi,
    hval_two (mul_one 1) hi, hval_two (mul_zero 0) hi, hval_two (mul_zero 0) hi, hl.one_tot, hl.one_tot,
    hl.two_tot, hl.two_tot, hl.one_emp, hl.one_emp, hl.two_emp, hl.two_emp]
  rcases (middle i X m M).eq_empty_or_nonempty with h0 | h0
  · rw [h0, hval_empty, hval_empty, mul_one, mul_one, ← sq, ← sq]
    exact hp.pair
  · have hm : Closed across (middle i X m M) := fun u hu =>
      mem_filter.2 ⟨hX' u (mem_filter.1 hu).1, (mem_filter.1 hu).2⟩
    refine (ends_bound hG hGE (hval_le_twin hc h2 hi hl.tot hn.a_le h0 hm) ?_).trans hp.line
    exact (hgap_le hc hi hn.δ_nonneg hl.sq).trans
      (mul_le_of_le_one_left hn.δ_nonneg (pow_le_one₀ (by linarith only [hc]) h2))

/-- No conflict in the first layer. -/
theorem twin_closed_le (hn : StepNum c a z δ δ' ω) (hp : PeriodNum c a z A B δ ω η γ) (hi : Fresh i l)
    (hl : Level c a z A B δ l) (hX : Closed (along i p) X) (hX' : Closed across X) (hne : X.Nonempty) :
    gap c ((i, p) :: l) X ≤ η := by
  by_cases h : OneLine i X
  · exact (twin_line_le hn hp hi hl hX hX' hne h).trans hp.γ_le
  · have h2 : 2 * c ≤ 1 := by linarith only [hn.c_le]
    exact (closed_gap_lines hn.c_pos.le h2 hi hl hn.δ_nonneg hX (four_le_lines hX' h)).trans hp.lines

/-- The outcomes of the first layer are closed under it. So the first layer can be applied once more. -/
private theorem gap_cons_outcome (c : ℝ) (i : Fin D) (p : Fin 2) (l : List (Fin D × Fin 2)) (X : Finset (Site D)) :
    gap c ((i, p) :: l) X = c ^ (cf (along i p) X).card *
      ∑ S ∈ (cf (along i p) X).powerset, gap c ((i, p) :: l) (outcome (along i p) X S) := by
  have h : ∀ θ : ℝ, val c θ ((i, p) :: l) X = c ^ (cf (along i p) X).card *
      ∑ S ∈ (cf (along i p) X).powerset, val c θ ((i, p) :: l) (outcome (along i p) X S) := fun θ => by
    rw [val_cons]
    exact congrArg _ (sum_congr rfl fun S _ =>
      (val_closed c θ i p l (closed_outcome (along_along i p) X S)).symm)
  unfold gap
  rw [h 1, h 0, sum_sub_distrib, mul_sub]

/-- An outcome is closed under `across` if `X` and the set of the gates that keep both ends are. -/
private theorem across_outcome (hX : Closed across X) {S : Finset (Site D)} (hS : Closed across S) :
    Closed across (outcome (along i p) X S) := fun x hx => by
  rw [mem_outcome] at hx ⊢
  rcases hx with ⟨h1, h2⟩ | h | h
  · exact Or.inl ⟨hX x h1, hX _ h2⟩
  · exact Or.inr (Or.inl (hS x h))
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
    exact Or.inr (Or.inr (mem_image_of_mem (along i p) (hS y hy)))

private theorem outcome_mono (g : Site D → Site D) {S S' : Finset (Site D)} (h : S ⊆ S') :
    outcome g X S ⊆ outcome g X S' := union_subset_union (union_subset_union_right h) (image_subset_image h)

private theorem closed_gate (x : Site D) : Closed across {x, across x} := fun y hy => by
  rw [mem_insert, mem_singleton] at hy ⊢
  rcases hy with rfl | rfl
  exacts [Or.inr rfl, Or.inl (across_across x)]

/-- With `x` only, at most one line of the outcome with `x` and `y` is missing. -/
private theorem lines_le (g : Site D → Site D) (hg : ∀ x, lineOf i (g x) = lineOf i x) (x y : Site D) :
    (lines i (outcome g X {x, y})).card ≤ (lines i (outcome g X {x})).card + 1 := by
  refine (card_le_card fun u hu => ?_).trans (card_insert_le (lineOf i y) _)
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
  rw [mem_insert]
  have hv' : v ∈ outcome g X {x} ∨ v = y ∨ v = g y := by
    rw [mem_outcome] at hv ⊢
    simp only [mem_insert, mem_singleton, image_insert, image_singleton] at hv ⊢
    tauto
  rcases hv' with h | rfl | rfl
  exacts [Or.inr (mem_image_of_mem _ h), Or.inl rfl, Or.inl (hg y)]

/-- A nonempty set that is closed under `across` meets both columns. -/
private theorem two_le_lines (hX : Closed across X) (hne : X.Nonempty) : 2 ≤ (lines i X).card := by
  obtain ⟨x, hx⟩ := hne
  exact one_lt_card.2 ⟨_, mem_image_of_mem _ (hX x hx), _, mem_image_of_mem _ hx, across_ne (lineOf i x)⟩

/-- The sum of the bounds for the four outcomes. -/
private theorem four_terms {g0 g1 g2 g3 s t : ℝ} (hc : 0 ≤ c) (h0 : g0 ≤ s) (h3 : g3 ≤ s) (h1 : g1 ≤ t)
    (h2 : g2 ≤ t) (h : c ^ 2 * (2 * s + 2 * t) ≤ η) : c ^ 2 * (g0 + g1 + (g2 + g3)) ≤ η :=
  (mul_le_mul_of_nonneg_left (by linarith only [h0, h1, h2, h3]) (pow_nonneg hc 2)).trans h

/-- Two conflicts, and the two sites are the whole set. -/
private theorem twin_open_gate (hp : PeriodNum c a z A B δ ω η γ) (hi : Fresh i l) (hl : Level c a z A B δ l)
    (x : Site D) : gap c ((i, p) :: l) {x, across x} ≤ η := by
  have e : ∀ T Z E G : ℝ, twoStep c T E - twoStep c Z G = c ^ 2 * (2 * (T ^ 2 - Z ^ 2) + (E ^ 2 - G ^ 2)) :=
    fun T Z E G => by
      unfold twoStep
      ring
  unfold gap
  rw [val_two_cons (mul_one 1) hi, val_two_cons (mul_zero 0) hi, hl.one_tot, hl.one_emp, hl.two_tot, hl.two_emp, e]
  exact hp.open_two

/-- Two conflicts and at least one gate of the first layer in `X`. -/
private theorem twin_open_more (hn : StepNum c a z δ δ' ω) (hp : PeriodNum c a z A B δ ω η γ) (hi : Fresh i l)
    (hl : Level c a z A B δ l) (hX : Closed across X) {x : Site D}
    (hY : (outcome (along i p) X ∅).Nonempty) :
    c ^ 2 * (gap c ((i, p) :: l) (outcome (along i p) X ∅) + gap c ((i, p) :: l) (outcome (along i p) X {across x}) +
      (gap c ((i, p) :: l) (outcome (along i p) X {x}) +
        gap c ((i, p) :: l) (outcome (along i p) X {x, across x}))) ≤ η := by
  have hc := hn.c_pos.le
  have h2 : 2 * c ≤ 1 := by linarith only [hn.c_le]
  have hcl : ∀ S, Closed (along i p) (outcome (along i p) X S) := closed_outcome (along_along i p) X
  have hY' : Closed across (outcome (along i p) X ∅) := across_outcome hX fun y hy => absurd hy (notMem_empty y)
  have hZ' : Closed across (outcome (along i p) X {x, across x}) := across_outcome hX (closed_gate x)
  have hsub : ∀ S, outcome (along i p) X ∅ ⊆ outcome (along i p) X S := fun S =>
    outcome_mono _ (empty_subset S)
  have hZ : (outcome (along i p) X {x, across x}).Nonempty := hY.mono (hsub _)
  have hg : ∀ {m : ℕ} (S : Finset (Site D)), m ≤ (lines i (outcome (along i p) X S)).card →
      gap c ((i, p) :: l) (outcome (along i p) X S) ≤ (2 * c) ^ (2 * m) * δ := fun S hm =>
    closed_gap_lines hc h2 hi hl hn.δ_nonneg (hcl S) hm
  by_cases h1 : OneLine i (outcome (along i p) X {x, across x})
  · have h1' : OneLine i (outcome (along i p) X ∅) := fun u hu v hv => h1 u (hsub _ hu) v (hsub _ hv)
    have hm : ∀ S, 2 ≤ (lines i (outcome (along i p) X S)).card := fun S =>
      (two_le_lines hY' hY).trans (card_le_card (image_subset_image (hsub S)))
    exact four_terms hc (twin_line_le hn hp hi hl (hcl _) hY' hY h1') (twin_line_le hn hp hi hl (hcl _) hZ' hZ h1)
      (hg _ (hm _)) (hg _ (hm _)) hp.open_line
  · have h4 := four_le_lines hZ' h1
    have k1 := h4.trans (lines_le (X := X) (along i p) (lineOf_along i p) x (across x))
    have k2 := lines_le (X := X) (along i p) (lineOf_along i p) (across x) x
    rw [pair_comm] at k2
    have k3 := h4.trans k2
    exact four_terms hc (twin_closed_le hn hp hi hl (hcl _) hY' hY) (twin_closed_le hn hp hi hl (hcl _) hZ' hZ)
      (hg _ (Nat.le_of_succ_le_succ k3)) (hg _ (Nat.le_of_succ_le_succ k1)) hp.open_lines

/-- **Two conflicts in the first layer**, at the two ends `x`, `across x` of a gate across the strip. -/
theorem twin_open_two_le (hn : StepNum c a z δ δ' ω) (hp : PeriodNum c a z A B δ ω η γ) (hi : Fresh i l)
    (hl : Level c a z A B δ l) (hX : Closed across X) {x : Site D} (h : cf (along i p) X = {x, across x}) :
    gap c ((i, p) :: l) X ≤ η := by
  have e : outcome (along i p) X ∅ = X \ cf (along i p) X := by
    unfold outcome
    rw [image_empty, union_empty, union_empty]
  rcases (outcome (along i p) X ∅).eq_empty_or_nonempty with h0 | hY
  · rw [e, sdiff_eq_empty_iff_subset] at h0
    rw [h0.antisymm (filter_subset _ _), h]
    exact twin_open_gate hp hi hl x
  · rw [gap_cons_outcome, h, card_pair (across_ne x).symm, sum_powerset_two]
    exact twin_open_more hn hp hi hl hX hY

/-- At least four conflicts in the first layer. -/
theorem twin_open_four_le (hn : StepNum c a z δ δ' ω) (hp : PeriodNum c a z A B δ ω η γ) (hi : Fresh i l)
    (hl : Level c a z A B δ l) (h : 4 ≤ (cf (along i p) X).card) : gap c ((i, p) :: l) X ≤ η := by
  have hc := hn.c_pos.le
  have h2 : 2 * c ≤ 1 := by linarith only [hn.c_le]
  have h0 : 0 ≤ 2 * c := by linarith only [hc]
  have hω : 0 ≤ ω := (mul_nonneg (pow_nonneg h0 4) hn.δ_nonneg).trans hn.gap_lines
  have h1 : ∀ S ∈ (cf (along i p) X).powerset, gap c ((i, p) :: l) (outcome (along i p) X S) ≤ ω := fun S _ => by
    rcases (outcome (along i p) X S).eq_empty_or_nonempty with h3 | h3
    · unfold gap
      rw [h3, val_empty, val_empty, sub_self]
      exact hω
    · exact closed_gap_le hn hi hl (closed_outcome (along_along i p) X S) h3
  have h3 := sum_le_card_nsmul _ _ _ h1
  rw [card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h3
  rw [gap_cons_outcome]
  refine (mul_le_mul_of_nonneg_left h3 (pow_nonneg hc _)).trans ?_
  rw [← mul_assoc, ← mul_pow, mul_comm c 2]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0 h2 h) hω).trans hp.open_four

/-- **One period.** -/
theorem period_le (hn : StepNum c a z δ δ' ω) (hp : PeriodNum c a z A B δ ω η γ) (hi : Fresh i l)
    (hl : Level c a z A B δ l) (hX : Closed across X) (hne : X.Nonempty) : gap c ((i, p) :: l) X ≤ η := by
  have hcf : Closed across (cf (along i p) X) := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_cf.1 hx
    refine mem_cf.2 ⟨hX x h1, fun h3 => h2 ?_⟩
    have h4 := hX _ h3
    rwa [along_across, across_across] at h4
  rcases (cf (along i p) X).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · have hX' : Closed (along i p) X := fun x hx => by
      by_contra h'
      exact filter_eq_empty_iff.1 h hx h'
    exact twin_closed_le hn hp hi hl hX' hX hne
  · have hsub : ({x, across x} : Finset (Site D)) ⊆ cf (along i p) X := by
      rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨hx, hcf x hx⟩
    by_cases h : cf (along i p) X ⊆ {x, across x}
    · exact twin_open_two_le hn hp hi hl hX (h.antisymm hsub)
    · obtain ⟨y, hy, hy'⟩ := not_subset.1 h
      rw [mem_insert, mem_singleton, not_or] at hy'
      refine twin_open_four_le hn hp hi hl ?_
      rw [← card_four hy'.1 hy'.2]
      refine card_le_card fun u hu => ?_
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      exacts [hx, hcf _ hx, hy, hcf _ hy]

end StrongDesign.GridAdditive.Strip

end
