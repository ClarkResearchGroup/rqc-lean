import Misc.Designs.Sharpenings.GridWeakAdditive.StripEnds
import Misc.Designs.Sharpenings.GridWeakAdditive.StripHalf

/-!
# Sets on the strip that are closed under the first layer of a block

`X` is nonempty and closed under the first layer `along i p`. The bounds of `Level` hold after the blocks of `l`.

* **`closed_gap_lines`**: if `X` meets at least `m` lines of direction `i`, the nonempty sets keep at most the weight
  `(2 c) ^ (2 m) δ`, since there are at least `2 m` conflicts in the second layer.
* `closed_line`: a set on one line is a single gate, or it has the bounds of `StepNum` for longer sets.
* **`closed_gap_le`**: the bound `ω` for every `X`.
* **`closed_sq_le`**: the bound `δ'` for the difference of the squares.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Strip

open TorusWeak (cf mem_cf)

variable {D : ℕ} {c a z A B δ δ' ω : ℝ} {i : Fin D} {p : Fin 2} {l : List (Fin D × Fin 2)} {X : Finset (Site D)}

private theorem zero_mul_zero' : (0 : ℝ) * 0 = 0 := mul_zero 0

private theorem one_mul_one' : (1 : ℝ) * 1 = 1 := mul_one 1

/-- The weight of the nonempty sets, after the first layer of the block. -/
private theorem gap_closed (hX : Closed (along i p) X) :
    gap c ((i, p) :: l) X = hval c 1 i (p + 1) l X - hval c 0 i (p + 1) l X := by
  unfold gap
  rw [val_closed c 1 i p l hX, val_closed c 0 i p l hX]

/-- **The bound by the number of lines.** -/
theorem closed_gap_lines (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (hi : Fresh i l) (hl : Level c a z A B δ l) (hδ : 0 ≤ δ)
    (hX : Closed (along i p) X) {m : ℕ} (hm : m ≤ (lines i X).card) :
    gap c ((i, p) :: l) X ≤ (2 * c) ^ (2 * m) * δ := by
  rw [gap_closed hX]
  refine (hgap_le hc hi hδ hl.sq).trans (mul_le_mul_of_nonneg_right ?_ hδ)
  exact pow_le_pow_of_le_one (by linarith only [hc]) h2
    ((Nat.mul_le_mul_left 2 hm).trans (two_mul_card_lines_le hX))

/-- The total weight of a set that meets at least two lines. -/
theorem closed_tot_lines (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (hi : Fresh i l) (hl : Level c a z A B δ l)
    (ha : 2 * a ^ 2 ≤ 1) (hX : Closed (along i p) X) (hm : 2 ≤ (lines i X).card) :
    val c 1 ((i, p) :: l) X ≤ c ^ 4 * (1 + 15 * a ^ 2) := by
  have hK : 4 ≤ (cf (along i (p + 1)) X).card := (Nat.mul_le_mul_left 2 hm).trans (two_mul_card_lines_le hX)
  have hne : (cf (along i (p + 1)) X).Nonempty := card_pos.1 (by omega)
  rw [val_closed c 1 i p l hX]
  refine (hval_le_conflict hc h2 hi hl.tot hne).trans ?_
  have h3 : c ^ (cf (along i (p + 1)) X).card ≤ c ^ 4 := pow_le_pow_of_le_one hc (by linarith only [hc, h2]) hK
  have h4 : (2 * c) ^ (cf (along i (p + 1)) X).card ≤ (2 * c) ^ 4 :=
    pow_le_pow_of_le_one (by linarith only [hc]) h2 hK
  rw [mul_pow] at h4
  have h5 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 1 - a ^ 2 by linarith only [ha, sq_nonneg a])
  have h6 := mul_le_mul_of_nonneg_right h4 (sq_nonneg a)
  linarith only [h5, h6]

/-- The slices of a set on one line are single sites. -/
private theorem slice_single (h : ∀ x ∈ X, ∀ y ∈ X, lineOf i x = lineOf i y) {n : ℤ} (hn : (slice i X n).Nonempty) :
    ∃ x, slice i X n = {x} := by
  obtain ⟨x, hx⟩ := hn
  refine ⟨x, eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => ?_⟩⟩
  obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
  obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
  exact eq_of_lineOf (h y hy1 x hx1) (hy2.trans hx2.symm)

/-- The empty weight of a site is at most its total weight. -/
private theorem emp_le_tot (hc : 0 ≤ c) (hl : Level c a z A B δ l) (x : Site D) : 0 ≤ z ∧ z ≤ a := by
  rw [← hl.one_emp x, ← hl.one_tot x]
  exact ⟨val_nonneg hc le_rfl l _, val_zero_le hc l _⟩

private theorem oneStep_mono (hc : 0 ≤ c) (hz : 0 ≤ z) (hza : z ≤ a) : 0 ≤ oneStep c z ∧ oneStep c z ≤ oneStep c a := by
  unfold oneStep
  exact ⟨mul_nonneg hc (by linarith only [sq_nonneg z]),
    mul_le_mul_of_nonneg_left (by linarith only [pow_le_pow_left₀ hz hza 2]) hc⟩

/-- The middle part has at most the total weight of a single site in conflict. -/
private theorem middle_le (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (hi : Fresh i l) (hl : Level c a z A B δ l)
    (ha : 2 * a ^ 2 ≤ 1) (hτ : a ^ 2 ≤ oneStep c a) (hne : X.Nonempty) : hval c 1 i p l X ≤ oneStep c a := by
  rcases (cf (along i p) X).eq_empty_or_nonempty with h | h
  · refine (hval_le_inner hc hi hl.tot hne fun x hx => ?_).trans hτ
    by_contra h'
    exact filter_eq_empty_iff.1 h hx h'
  · exact hval_le_oneStep hc h2 hi hl.tot ha h

/-- The estimate for two single sites with the weights `T`, `Z` and a middle part with the weights `R`, `R'`. -/
private theorem ends_bound {T Z R R' e : ℝ} (hZ : 0 ≤ Z) (hZT : Z ≤ T) (hR : R ≤ T) (he : R - R' ≤ e) :
    T * T * R ≤ T ^ 3 ∧ T * T * R - Z * Z * R' ≤ (T ^ 2 - Z ^ 2) * T + Z ^ 2 * e := by
  have h1 := mul_le_mul_of_nonneg_left hR (mul_self_nonneg T)
  have h2 := mul_le_mul_of_nonneg_left hR (sub_nonneg.2 (pow_le_pow_left₀ hZ hZT 2))
  have h3 := mul_le_mul_of_nonneg_left he (sq_nonneg Z)
  exact ⟨by linarith only [h1], by linarith only [h2, h3]⟩

/-- **A set on one line** is a single gate of the first layer, or its total weight and the weight of its nonempty sets
have the bounds for a longer set. -/
theorem closed_line (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (hi : Fresh i l) (hl : Level c a z A B δ l) (ha : 2 * a ^ 2 ≤ 1)
    (hτ : a ^ 2 ≤ oneStep c a) (hX : Closed (along i p) X) (hne : X.Nonempty)
    (h : ∀ x ∈ X, ∀ y ∈ X, lineOf i x = lineOf i y) :
    (∃ x, X = {x, along i p x}) ∨ (val c 1 ((i, p) :: l) X ≤ oneStep c a ^ 3 ∧
      gap c ((i, p) :: l) X ≤ (oneStep c a ^ 2 - oneStep c z ^ 2) * oneStep c a +
        oneStep c z ^ 2 * (a ^ 2 - z ^ 2)) := by
  obtain ⟨m, M, hE⟩ := closed_ends hX hne
  obtain ⟨x, hx⟩ := slice_single h hE.slice_left
  obtain ⟨y, hy⟩ := slice_single h hE.slice_right
  rcases (middle i X m M).eq_empty_or_nonempty with h0 | h0
  · refine Or.inl ⟨x, ?_⟩
    have e := slice_image hX hE h0
    have e' := ends_union hE
    rw [h0, union_empty, ← e, hx, image_singleton] at e'
    exact e'.symm
  · refine Or.inr ?_
    obtain ⟨hz, hza⟩ := emp_le_tot hc hl x
    obtain ⟨hZ, hZT⟩ := oneStep_mono hc hz hza
    have h' : ∀ x ∈ middle i X m M, ∀ y ∈ middle i X m M, lineOf i x = lineOf i y := fun x hx y hy =>
      h x (mem_filter.1 hx).1 y (mem_filter.1 hy).1
    unfold gap
    rw [val_ends one_mul_one' hi hX hE, val_ends zero_mul_zero' hi hX hE, hx, hy, hval_one one_mul_one' hi,
      hval_one one_mul_one' hi, hval_one zero_mul_zero' hi, hval_one zero_mul_zero' hi, hl.one_tot, hl.one_tot,
      hl.one_emp, hl.one_emp]
    exact ends_bound hZ hZT (middle_le hc h2 hi hl ha hτ h0) (hgap_line_le hc h2 hi hl ha h')

/-- A set that meets at most one line. -/
private theorem one_line (h : ¬ 2 ≤ (lines i X).card) : ∀ x ∈ X, ∀ y ∈ X, lineOf i x = lineOf i y :=
  fun _ hx _ hy => card_le_one.1 (Nat.le_of_lt_succ (not_le.1 h)) _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)

private theorem two_mul_le (hn : StepNum c a z δ δ' ω) : 2 * c ≤ 1 := by linarith only [hn.c_le]

/-- **The weight of the nonempty sets.** -/
theorem closed_gap_le (hn : StepNum c a z δ δ' ω) (hi : Fresh i l) (hl : Level c a z A B δ l)
    (hX : Closed (along i p) X) (hne : X.Nonempty) : gap c ((i, p) :: l) X ≤ ω := by
  have hc := hn.c_pos.le
  have h2 := two_mul_le hn
  by_cases hm : 2 ≤ (lines i X).card
  · exact (closed_gap_lines hc h2 hi hl hn.δ_nonneg hX hm).trans hn.gap_lines
  · rcases closed_line hc h2 hi hl hn.a_le hn.sq_le hX hne (one_line hm) with ⟨x, rfl⟩ | h
    · unfold gap
      rw [val_pair one_mul_one' hi, val_pair zero_mul_zero' hi, hl.one_tot, hl.one_emp]
      exact hn.gap_pair
    · exact h.2.trans hn.gap_line

/-- The difference of two squares, from bounds for the larger number and for the difference. -/
private theorem sq_sub_sq_le {v w b : ℝ} (hw : 0 ≤ w) (hwv : w ≤ v) (hv : v ≤ b) (hg : v - w ≤ ω) :
    v ^ 2 - w ^ 2 ≤ 2 * b * ω := by
  have h0 : 0 ≤ v - w := sub_nonneg.2 hwv
  have h1 := mul_le_mul_of_nonneg_left (show v + w ≤ 2 * b by linarith only [hwv, hv]) h0
  have h2 := mul_le_mul_of_nonneg_left hg (show 0 ≤ 2 * b by linarith only [hw, hwv, hv])
  linarith only [h1, h2]

/-- **The difference of the squares.** -/
theorem closed_sq_le (hn : StepNum c a z δ δ' ω) (hi : Fresh i l) (hl : Level c a z A B δ l)
    (hX : Closed (along i p) X) (hne : X.Nonempty) :
    val c 1 ((i, p) :: l) X ^ 2 - val c 0 ((i, p) :: l) X ^ 2 ≤ δ' := by
  have hc := hn.c_pos.le
  have h2 := two_mul_le hn
  have hg : val c 1 ((i, p) :: l) X - val c 0 ((i, p) :: l) X ≤ ω := closed_gap_le hn hi hl hX hne
  have h0 := val_nonneg hc le_rfl ((i, p) :: l) X
  have h1 := val_zero_le hc ((i, p) :: l) X
  by_cases hm : 2 ≤ (lines i X).card
  · exact (sq_sub_sq_le h0 h1 (closed_tot_lines hc h2 hi hl hn.a_le hX hm) hg).trans hn.lines
  · rcases closed_line hc h2 hi hl hn.a_le hn.sq_le hX hne (one_line hm) with ⟨x, rfl⟩ | h
    · rw [val_pair one_mul_one' hi, val_pair zero_mul_zero' hi, hl.one_tot, hl.one_emp, ← pow_mul, ← pow_mul]
      exact hn.pair
    · exact (sq_sub_sq_le h0 h1 h.1 hg).trans hn.line

end StrongDesign.GridAdditive.Strip

end
