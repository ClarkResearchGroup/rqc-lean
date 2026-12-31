import Misc.Designs.Sharpenings.GridWeakAdditive.StripSplit

/-!
# The two ends of a set on the strip

Let `A` be closed under the first layer `along i p` of a block. The second layer `along i (p + 1)` joins neighbouring
pairs of the first one.

* `closed_ends`: the smallest value `m` and the largest value `M` of the coordinate `i` on `A` belong to different gates
  of the second layer, and no site of `A` at `m` or `M` has its partner in `A`.
* **`val_ends`**: the weight of `A` is the product of the weights of the part at `m`, the part at `M` and the part
  `middle` between them.
* `two_mul_card_lines_le`: the second layer has at least two conflicts on each line that meets `A`.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Strip

open TorusWeak (cf mem_cf)
open Side (lineStep lineStep_lineStep lineStep_ne)

variable {D : ℕ} {c θ : ℝ} {i : Fin D} {p : Fin 2} {l : List (Fin D × Fin 2)}

/-- The sites of `A` with coordinate `n` in direction `i`. -/
def slice (i : Fin D) (A : Finset (Site D)) (n : ℤ) : Finset (Site D) := A.filter fun x => x.2 i = n

/-- The sites of `A` with coordinate between `m` and `M`. -/
def middle (i : Fin D) (A : Finset (Site D)) (m M : ℤ) : Finset (Site D) := A.filter fun x => m < x.2 i ∧ x.2 i < M

/-- `m` and `M` are the smallest and the largest value of the coordinate `i` on `A`. The gates of the second layer lead
from there out of `A`. -/
structure Ends (i : Fin D) (p : Fin 2) (A : Finset (Site D)) (m M : ℤ) : Prop where
  lt : m < M
  left : lineStep (p + 1) m = m - 1
  right : lineStep (p + 1) M = M + 1
  mem : ∀ x ∈ A, m ≤ x.2 i ∧ x.2 i ≤ M
  slice_left : (slice i A m).Nonempty
  slice_right : (slice i A M).Nonempty

/-- The two parities exchange the values `0` and `1`. -/
private theorem parity_succ (p : Fin 2) : (((p + 1 : Fin 2).1 : ℕ) : ℤ) = 1 - (p.1 : ℤ) := by
  fin_cases p <;> rfl

/-- A step up in one parity is a step down in the other. -/
private theorem lineStep_up {p : Fin 2} {n : ℤ} (h : lineStep p n = n + 1) : lineStep (p + 1) n = n - 1 := by
  have h1 := parity_succ p
  have h2 := p.2
  unfold lineStep at h ⊢
  split_ifs at h ⊢ <;> omega

private theorem lineStep_down {p : Fin 2} {n : ℤ} (h : lineStep p n = n - 1) : lineStep (p + 1) n = n + 1 := by
  have h1 := parity_succ p
  have h2 := p.2
  unfold lineStep at h ⊢
  split_ifs at h ⊢ <;> omega

private theorem lineStep_cases (p : Fin 2) (n : ℤ) : lineStep p n = n + 1 ∨ lineStep p n = n - 1 := by
  unfold lineStep
  split_ifs
  exacts [Or.inl rfl, Or.inr rfl]

/-- The first layer steps up from the left end. -/
private theorem step_left {m : ℤ} (h : lineStep (p + 1) m = m - 1) : lineStep p m = m + 1 := by
  rcases lineStep_cases p m with h1 | h1
  · exact h1
  · have h2 := lineStep_down h1
    omega

private theorem step_right {M : ℤ} (h : lineStep (p + 1) M = M + 1) : lineStep p M = M - 1 := by
  rcases lineStep_cases p M with h1 | h1
  · have h2 := lineStep_up h1
    omega
  · exact h1

/-- A nonempty set that is closed under the first layer has two ends. -/
theorem closed_ends {A : Finset (Site D)} (hA : Closed (along i p) A) (h : A.Nonempty) : ∃ m M, Ends i p A m M := by
  have hne : (A.image fun x => x.2 i).Nonempty := h.image _
  set m := (A.image fun x => x.2 i).min' hne with hm
  set M := (A.image fun x => x.2 i).max' hne with hM
  have hmem : ∀ x ∈ A, m ≤ x.2 i ∧ x.2 i ≤ M := fun x hx =>
    ⟨min'_le _ _ (mem_image_of_mem (fun x : Site D => x.2 i) hx),
      le_max' _ _ (mem_image_of_mem (fun x : Site D => x.2 i) hx)⟩
  obtain ⟨x, hx, ex⟩ := mem_image.1 (min'_mem _ hne)
  obtain ⟨y, hy, ey⟩ := mem_image.1 (max'_mem _ hne)
  rw [← hm] at ex
  rw [← hM] at ey
  have hl : lineStep (p + 1) m = m - 1 := by
    refine lineStep_up ?_
    have h1 := (hmem _ (hA x hx)).1
    rw [along_self, ex] at h1
    rcases lineStep_cases p m with h2 | h2
    · exact h2
    · omega
  have hr : lineStep (p + 1) M = M + 1 := by
    refine lineStep_down ?_
    have h1 := (hmem _ (hA y hy)).2
    rw [along_self, ey] at h1
    rcases lineStep_cases p M with h2 | h2
    · omega
    · exact h2
  refine ⟨m, M, ⟨?_, hl, hr, hmem, ⟨x, mem_filter.2 ⟨hx, ex⟩⟩, ⟨y, mem_filter.2 ⟨hy, ey⟩⟩⟩⟩
  have h1 := (hmem x hx).2
  rw [ex] at h1
  refine lt_of_le_of_ne h1 fun e => ?_
  rw [e] at hl
  omega

/-- `A` is the union of the two ends and the middle. -/
theorem ends_union {A : Finset (Site D)} {m M : ℤ} (h : Ends i p A m M) :
    slice i A m ∪ slice i A M ∪ middle i A m M = A := by
  ext x
  unfold slice middle
  simp only [mem_union, mem_filter]
  constructor
  · rintro ((h1 | h1) | h1) <;> exact h1.1
  · intro hx
    have h1 := h.mem x hx
    have h2 : x.2 i = m ∨ x.2 i = M ∨ (m < x.2 i ∧ x.2 i < M) := by omega
    rcases h2 with h2 | h2 | h2
    exacts [Or.inl (Or.inl ⟨hx, h2⟩), Or.inl (Or.inr ⟨hx, h2⟩), Or.inr ⟨hx, h2⟩]

/-- **The parts at the ends and in the middle are independent.** -/
theorem val_ends (hθ : θ * θ = θ) (hi : Fresh i l) {A : Finset (Site D)} (hA : Closed (along i p) A) {m M : ℤ}
    (h : Ends i p A m M) : val c θ ((i, p) :: l) A =
      hval c θ i (p + 1) l (slice i A m) * hval c θ i (p + 1) l (slice i A M) *
        hval c θ i (p + 1) l (middle i A m M) := by
  have hlt := h.lt
  have hmid : ∀ y ∈ middle i A m M, m < y.2 i ∧ y.2 i < M := fun y hy => (mem_filter.1 hy).2
  have hR : ∀ a b : ℤ, lineStep (p + 1) a = b → ∀ n, n = a ∨ n = b →
      lineStep (p + 1) n = a ∨ lineStep (p + 1) n = b := by
    intro a b e n hn
    rcases hn with rfl | rfl
    · exact Or.inr e
    · refine Or.inl ?_
      rw [← e, lineStep_lineStep]
  have h1 : hval c θ i (p + 1) l (slice i A m ∪ (slice i A M ∪ middle i A m M)) =
      hval c θ i (p + 1) l (slice i A m) * hval c θ i (p + 1) l (slice i A M ∪ middle i A m M) := by
    refine hval_union hθ hi (fun n => n = m ∨ n = m - 1) (hR _ _ h.left)
      (fun x hx => Or.inl (mem_filter.1 hx).2) fun y hy => ?_
    rcases mem_union.1 hy with hy | hy
    · have e := (mem_filter.1 hy).2
      omega
    · have e := hmid y hy
      omega
  have h2 : hval c θ i (p + 1) l (slice i A M ∪ middle i A m M) =
      hval c θ i (p + 1) l (slice i A M) * hval c θ i (p + 1) l (middle i A m M) := by
    refine hval_union hθ hi (fun n => n = M ∨ n = M + 1) (hR _ _ h.right)
      (fun x hx => Or.inl (mem_filter.1 hx).2) fun y hy => ?_
    have e := hmid y hy
    omega
  rw [val_closed c θ i p l hA, mul_assoc, ← h2, ← h1, ← union_assoc, ends_union h]

/-- All sites of a slice are in conflict in the second layer. -/
theorem cf_slice (p : Fin 2) (A : Finset (Site D)) (n : ℤ) : cf (along i p) (slice i A n) = slice i A n := by
  refine filter_true_of_mem fun x hx h => ?_
  have h1 := (mem_filter.1 h).2
  rw [along_self, (mem_filter.1 hx).2] at h1
  exact lineStep_ne p n h1

/-- If the middle is empty, the first layer exchanges the two ends. -/
theorem slice_image {A : Finset (Site D)} (hA : Closed (along i p) A) {m M : ℤ} (h : Ends i p A m M)
    (h0 : middle i A m M = ∅) : (slice i A m).image (along i p) = slice i A M := by
  have hlt := h.lt
  have hl := step_left h.left
  have hr := step_right h.right
  have h1 : M = m + 1 := by
    obtain ⟨x, hx⟩ := h.slice_left
    obtain ⟨hxA, ex⟩ := mem_filter.1 hx
    have h2 := (h.mem _ (hA x hxA)).2
    rw [along_self, ex, hl] at h2
    by_contra hne
    have h3 : along i p x ∈ middle i A m M := by
      refine mem_filter.2 ⟨hA x hxA, ?_⟩
      rw [along_self, ex, hl]
      omega
    rw [h0] at h3
    exact notMem_empty _ h3
  ext y
  rw [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hxA, ex⟩ := mem_filter.1 hx
    refine mem_filter.2 ⟨hA x hxA, ?_⟩
    rw [along_self, ex, hl, h1]
  · intro hy
    obtain ⟨hyA, ey⟩ := mem_filter.1 hy
    refine ⟨along i p y, mem_filter.2 ⟨hA y hyA, ?_⟩, along_along i p y⟩
    rw [along_self, ey, hr]
    omega

/-- **Each line that meets `A` has at least two conflicts in the second layer.** -/
theorem two_mul_card_lines_le {A : Finset (Site D)} (hA : Closed (along i p) A) :
    2 * (lines i A).card ≤ (cf (along i (p + 1)) A).card := by
  have hmaps : ∀ x ∈ cf (along i (p + 1)) A, lineOf i x ∈ lines i A := fun x hx =>
    mem_image_of_mem _ (mem_cf.1 hx).1
  have htwo : ∀ a ∈ lines i A, 2 ≤ ((cf (along i (p + 1)) A).filter fun x => lineOf i x = a).card := by
    intro a ha
    set B := A.filter fun x => lineOf i x = a with hB
    have hBc : Closed (along i p) B := fun x hx => by
      obtain ⟨hxA, e⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨hA x hxA, (lineOf_along i p x).trans e⟩
    have hBne : B.Nonempty := by
      obtain ⟨x, hx, e⟩ := mem_image.1 ha
      exact ⟨x, mem_filter.2 ⟨hx, e⟩⟩
    obtain ⟨m, M, h⟩ := closed_ends hBc hBne
    have hlt := h.lt
    have hout : ∀ x ∈ B, (along i (p + 1) x).2 i < m ∨ M < (along i (p + 1) x).2 i →
        x ∈ (cf (along i (p + 1)) A).filter fun x => lineOf i x = a := by
      intro x hx hfar
      obtain ⟨hxA, e⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨mem_cf.2 ⟨hxA, fun hin => ?_⟩, e⟩
      have h1 := h.mem _ (mem_filter.2 ⟨hin, (lineOf_along i (p + 1) x).trans e⟩)
      omega
    obtain ⟨x, hx⟩ := h.slice_left
    obtain ⟨y, hy⟩ := h.slice_right
    obtain ⟨hxB, ex⟩ := mem_filter.1 hx
    obtain ⟨hyB, ey⟩ := mem_filter.1 hy
    refine one_lt_card.2 ⟨x, hout x hxB (Or.inl ?_), y, hout y hyB (Or.inr ?_), fun e => ?_⟩
    · rw [along_self, ex, h.left]
      omega
    · rw [along_self, ey, h.right]
      omega
    · rw [e] at ex
      omega
  rw [card_eq_sum_card_fiberwise hmaps, mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum htwo

end StrongDesign.GridAdditive.Strip

end
