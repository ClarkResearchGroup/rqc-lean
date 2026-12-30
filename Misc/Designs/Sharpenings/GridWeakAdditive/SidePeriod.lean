import Misc.Designs.Sharpenings.GridWeakAdditive.FreeBlock
import Misc.Designs.Sharpenings.GridWeakAdditive.LineAcross

/-!
# One period near a side of the two-dimensional grid

`side_period`: a set in the half plane whose rows are paired by the last layer along the side keeps at most the weight
`(2/(q² + 1))²` over one period, the block across the side first.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Side

open TorusWeak (run ne cf hop two_hop_le hop_pos)

/-! ## Rows -/

/-- `B` lies in the half plane, and its rows are rows of `A`. The layers across the side keep this. -/
private def Keeps (A B : Finset (ℤ × ℤ)) : Prop := ∀ z ∈ B, 0 ≤ z.1 ∧ ∃ w ∈ A, w.2 = z.2

private theorem keeps_step {A B S : Finset (ℤ × ℤ)} (p : Fin 2) (h : Keeps A B) (hS : S ⊆ cf (cutP p) B) :
    Keeps A ((B \ cf (cutP p) B) ∪ S ∪ S.image (cutP p)) := by
  have hB : ∀ z ∈ S, z ∈ B := fun z hz => (TorusWeak.mem_cf.1 (hS hz)).1
  intro z hz
  rcases mem_union.1 hz with h1 | h1
  · rcases mem_union.1 h1 with h2 | h2
    · exact h z (mem_sdiff.1 h2).1
    · exact h z (hB z h2)
  · obtain ⟨w, hw, rfl⟩ := mem_image.1 h1
    obtain ⟨h2, h3⟩ := h w (hB w hw)
    exact ⟨halfStep_nonneg p h2, h3⟩

private theorem rowPairs_le {A B : Finset (ℤ × ℤ)} (p' : Fin 2) (h : Keeps A B) : rowPairs p' B ≤ rowPairs p' A := by
  refine card_le_card fun a ha => ?_
  obtain ⟨z, hz, rfl⟩ := mem_image.1 ha
  obtain ⟨-, w, hw, e⟩ := h z hz
  refine mem_image.2 ⟨w, hw, ?_⟩
  simp only [e]

/-- To compare two functions after the block across the side, compare them on the sets that are closed under its second
layer and lie in the rows of `A`. -/
private theorem cut_compare {c : ℝ} (hc : 0 ≤ c) (p : Fin 2) {A : Finset (ℤ × ℤ)} (h0 : ∀ z ∈ A, 0 ≤ z.1)
    {f g : Finset (ℤ × ℤ) → ℝ} (h : ∀ B, Keeps A B → (∀ z ∈ B, cutP (p + 1) z ∈ B) → f B ≤ g B) :
    run c (cutBlock p) f A ≤ run c (cutBlock p) g A := by
  refine run_le_of_closed hc [cutP p] (cutP (p + 1)) (fun z => ?_) (Keeps A) ?_ h fun z hz => ⟨h0 z hz, z, hz, rfl⟩
  · exact Prod.ext (halfStep_halfStep (p + 1) z.1) rfl
  · intro g' hg B S hB hS
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact keeps_step p hB hS
    · exact keeps_step (p + 1) hB hS

/-- A set whose rows are paired has two rows for each pair. -/
private theorem card_rows (p' : Fin 2) {A : Finset (ℤ × ℤ)} (hA : ∀ z ∈ A, freeP (p' + 1) z ∈ A) :
    (A.image Prod.snd).card = 2 * rowPairs p' A := by
  have e : A.image (fun z => min z.2 (lineStep (p' + 1) z.2)) =
      (A.image Prod.snd).image fun y => min y (lineStep (p' + 1) y) := by
    rw [image_image]
    rfl
  have hY : ∀ y ∈ A.image Prod.snd, lineStep (p' + 1) y ∈ A.image Prod.snd := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    exact mem_image.2 ⟨_, hA z hz, rfl⟩
  unfold rowPairs
  rw [e]
  generalize A.image Prod.snd = Y at hY
  rw [card_eq_sum_card_image (fun y => min y (lineStep (p' + 1) y)) Y, mul_comm, ← smul_eq_mul]
  refine sum_const_nat fun b hb => ?_
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
  have e2 : Y.filter (fun a => min a (lineStep (p' + 1) a) = min y (lineStep (p' + 1) y)) =
      {y, lineStep (p' + 1) y} := by
    ext a
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨-, h⟩
      have h1 := lineStep_lineStep (p' + 1) a
      have h2 := lineStep_lineStep (p' + 1) y
      rcases min_choice a (lineStep (p' + 1) a) with h3 | h3 <;>
        rcases min_choice y (lineStep (p' + 1) y) with h4 | h4 <;> rw [h3, h4] at h
      · exact Or.inl h
      · exact Or.inr h
      · right
        rw [← h1, h]
      · left
        rw [← h1, h, h2]
    · rintro (rfl | rfl)
      · exact ⟨hy, rfl⟩
      · refine ⟨hY y hy, ?_⟩
        rw [lineStep_lineStep, min_comm]
  rw [e2]
  exact card_pair (lineStep_ne (p' + 1) y).symm

private theorem row_nonempty {A : Finset (ℤ × ℤ)} {y : ℤ} (hy : y ∈ A.image Prod.snd) : (row A y).Nonempty := by
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
  exact ⟨z.1, mem_row.2 hz⟩

private theorem row_nonneg {A : Finset (ℤ × ℤ)} (h0 : ∀ z ∈ A, 0 ≤ z.1) (y : ℤ) : ∀ x ∈ row A y, 0 ≤ x :=
  fun _ hx => h0 _ (mem_row.1 hx)

/-- The two rows of a pair are equal. -/
private theorem row_twin (p' : Fin 2) {A : Finset (ℤ × ℤ)} (hA : ∀ z ∈ A, freeP (p' + 1) z ∈ A) (y : ℤ) :
    row A (lineStep (p' + 1) y) = row A y := by
  ext x
  rw [mem_row, mem_row]
  constructor
  · intro h
    have h1 := hA _ h
    simp only [freeP, lineStep_lineStep] at h1
    exact h1
  · exact fun h => hA _ h

private theorem rowPairs_pos (p' : Fin 2) {A : Finset (ℤ × ℤ)} (hne : A.Nonempty) : 1 ≤ rowPairs p' A :=
  card_pos.2 (hne.image _)

/-- The rows are independent: the total weight is the product over the rows. -/
private theorem cut_total_eq (c : ℝ) (p : Fin 2) (A : Finset (ℤ × ℤ)) :
    run c (cutBlock p) (fun _ => 1) A = ∏ y ∈ A.image Prod.snd, tot c (cutL p) (row A y) := by
  have h := run_rows c (cutL p) (fun _ => 1) rfl A
  simp only [prod_const_one] at h
  exact h

private theorem prod_le_pow {Y : Finset ℤ} {f : ℤ → ℝ} {b : ℝ} (hf : ∀ y, 0 ≤ f y) (h : ∀ y ∈ Y, f y ≤ b) :
    ∏ y ∈ Y, f y ≤ b ^ Y.card :=
  (prod_le_prod₀ (fun y _ => hf y) h).trans_eq (prod_const b)

private theorem tot_nonneg {c : ℝ} (hc : 0 ≤ c) (ps : List (ℤ → ℤ)) (s : Finset ℤ) : 0 ≤ tot c ps s :=
  TorusWeak.run_nonneg hc ps (f := fun _ => 1) (fun _ => zero_le_one) s

private theorem hop_le {q : ℕ} (hq : 2 ≤ q) : hop q ≤ 2 / 5 := by
  linarith only [two_hop_le hq]

/-! ## The block across the side -/

private theorem cut_total_le' {c : ℝ} (hc : 0 ≤ c) (h2 : c ≤ 2 / 5) (p p' : Fin 2) {A : Finset (ℤ × ℤ)}
    (h0 : ∀ z ∈ A, 0 ≤ z.1) (hA : ∀ z ∈ A, freeP (p' + 1) z ∈ A) :
    run c (cutBlock p) (fun _ => 1) A ≤ (2 * c) ^ (2 * rowPairs p' A) := by
  rw [cut_total_eq, ← card_rows p' hA]
  refine prod_le_pow (fun _ => tot_nonneg hc _ _) fun y hy => ?_
  exact tot_cut_le hc h2 p (row_nonempty hy) (row_nonneg h0 y)

/-- The total weight: `2 c` for each nonempty row. -/
theorem cut_total_le {q : ℕ} (hq : 2 ≤ q) (p p' : Fin 2) {A : Finset (ℤ × ℤ)} (h0 : ∀ z ∈ A, 0 ≤ z.1)
    (hA : ∀ z ∈ A, freeP (p' + 1) z ∈ A) :
    run (hop q) (cutBlock p) (fun _ => 1) A ≤ (2 * hop q) ^ (2 * rowPairs p' A) :=
  cut_total_le' (hop_pos hq).le (hop_le hq) p p' h0 hA

/-- A constant bound after the block across the side. -/
private theorem period_le {c K : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K) (p p' : Fin 2) {A : Finset (ℤ × ℤ)}
    (h0 : ∀ z ∈ A, 0 ≤ z.1) (h : ∀ B, B.Nonempty → rowPairs p' B ≤ rowPairs p' A → (∀ z ∈ B, 0 ≤ z.1) →
      (∀ z ∈ B, cutP (p + 1) z ∈ B) → run c (freeBlock p') ne B ≤ K) :
    run c (cutBlock p ++ freeBlock p') ne A ≤ K * run c (cutBlock p) (fun _ => 1) A := by
  rw [TorusWeak.run_append, ← TorusWeak.run_mul]
  refine cut_compare hc p h0 fun B hB h1 => ?_
  rw [mul_one]
  rcases B.eq_empty_or_nonempty with rfl | hne
  · rw [TorusWeak.run_empty]
    exact (ite_eq_left rfl : ne (∅ : Finset (ℤ × ℤ)) = 0).trans_le hK
  · exact h B hne (rowPairs_le p' hB) (fun z hz => (hB z hz).1) h1

/-- Two columns that the last layer pairs are equal. -/
private theorem col_twin (p : Fin 2) {B : Finset (ℤ × ℤ)} (h : ∀ z ∈ B, cutP p z ∈ B) (x : ℤ) :
    col B x = col B (halfStep p x) := by
  ext y
  rw [mem_col, mem_col]
  constructor
  · exact fun h1 => h _ h1
  · intro h1
    have h2 := h _ h1
    simp only [cutP, halfStep_halfStep] at h2
    exact h2

/-! ## Qubits -/

/-- **The block of parities `1, 0`**: every outcome has two equal columns or is empty. -/
theorem side_period_one (p' : Fin 2) {A : Finset (ℤ × ℤ)} (hne : A.Nonempty) (h0 : ∀ z ∈ A, 0 ≤ z.1)
    (hA : ∀ z ∈ A, freeP (p' + 1) z ∈ A) : run (2 / 5) (cutBlock 1 ++ freeBlock p') ne A ≤ 4 / 25 := by
  have hm := rowPairs_pos p' hne
  have ht := cut_total_le' (c := 2 / 5) (by norm_num) le_rfl 1 p' h0 hA
  have h := period_le (c := 2 / 5)
    (K := if rowPairs p' A ≤ 1 then 672 / 3125 else if rowPairs p' A = 2 then 48 / 125 else 6724 / 15625)
    (by norm_num) (by split_ifs <;> norm_num) 1 p' h0 fun B hB h1 _ h3 => by
      obtain ⟨z, hz⟩ := hB
      have hx : z.1 ≠ halfStep 0 z.1 := by
        have h4 : halfStep 0 z.1 = lineStep 0 z.1 := ite_eq_right fun h => absurd h.1 (by decide)
        rw [h4]
        exact (lineStep_ne 0 z.1).symm
      exact free_two_twin_le p' hx ⟨z.2, mem_col.2 hz⟩ (col_twin 0 h3 z.1) h1
  refine h.trans ?_
  generalize run (2 / 5) (cutBlock 1) (fun _ => 1) A = t at ht
  generalize rowPairs p' A = m at hm ht
  rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | h3
  · norm_num at ht ⊢
    linarith only [ht]
  · norm_num at ht ⊢
    linarith only [ht]
  · rw [ite_eq_right (by omega : ¬m ≤ 1), ite_eq_right (by omega : ¬m = 2)]
    have h4 : (2 * (2 / 5) : ℝ) ^ (2 * m) ≤ (2 * (2 / 5)) ^ 6 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    norm_num at h4 ht
    linarith only [h4, ht]

/-- A row with a conflict in the first layer: its weight and the weight of its twin are at most `c + 2 c²`. -/
private theorem cut_total_conflict {c : ℝ} (hc : 0 ≤ c) (h2 : c ≤ 2 / 5) (p' : Fin 2) {A : Finset (ℤ × ℤ)}
    (h0 : ∀ z ∈ A, 0 ≤ z.1) (hA : ∀ z ∈ A, freeP (p' + 1) z ∈ A) {y : ℤ} (hy : (cf (halfStep 0) (row A y)).Nonempty) :
    run c (cutBlock 0) (fun _ => 1) A ≤ (c + 2 * c ^ 2) ^ 2 * (2 * c) ^ (2 * rowPairs p' A - 2) := by
  have h1 : y ∈ A.image Prod.snd := by
    obtain ⟨x, hx⟩ := hy
    exact mem_image.2 ⟨(x, y), mem_row.1 (TorusWeak.mem_cf.1 hx).1, rfl⟩
  have h3 : lineStep (p' + 1) y ∈ (A.image Prod.snd).erase y := by
    obtain ⟨z, hz, e⟩ := mem_image.1 h1
    refine mem_erase.2 ⟨lineStep_ne (p' + 1) y, mem_image.2 ⟨_, hA z hz, ?_⟩⟩
    rw [← e]
    rfl
  have h4 := cut_zero_conflict hc h2 (row_nonneg h0 y) hy
  have hn : ∀ s, 0 ≤ tot c (cutL 0) s := tot_nonneg hc (cutL 0)
  rw [cut_total_eq, ← mul_prod_erase _ _ h1, ← mul_prod_erase _ _ h3, row_twin p' hA, ← mul_assoc, ← pow_two]
  refine mul_le_mul (pow_le_pow_left₀ (hn _) h4 2) ?_ (prod_nonneg fun _ _ => hn _) (sq_nonneg _)
  have h5 : (((A.image Prod.snd).erase y).erase (lineStep (p' + 1) y)).card = 2 * rowPairs p' A - 2 := by
    rw [card_erase_of_mem h3, card_erase_of_mem h1, card_rows p' hA]
    omega
  rw [← h5]
  refine prod_le_pow (fun _ => hn _) fun w hw => ?_
  exact tot_cut_le hc h2 0 (row_nonempty (mem_of_mem_erase (mem_of_mem_erase hw))) (row_nonneg h0 w)

/-- The indicator of the sets inside the column `0`, as a product over the rows. -/
private def edge (B : Finset (ℤ × ℤ)) : ℝ := ∏ y ∈ B.image Prod.snd, if row B y ⊆ {0} then 1 else 0

private theorem edge_nonneg (B : Finset (ℤ × ℤ)) : 0 ≤ edge B :=
  prod_nonneg fun y _ => by split_ifs <;> norm_num

private theorem edge_eq_one {B : Finset (ℤ × ℤ)} (h : ∀ z ∈ B, z.1 = 0) : edge B = 1 := by
  refine prod_eq_one fun y _ => ite_eq_left fun x hx => ?_
  exact mem_singleton.2 (h _ (mem_row.1 hx))

/-- No conflict in the first layer: the outcomes inside the column `0` have the factor `c` for each row. -/
private theorem cut_edge_le {c : ℝ} (hc : 0 ≤ c) (h2 : c ≤ 2 / 5) (p' : Fin 2) {A : Finset (ℤ × ℤ)}
    (h0 : ∀ z ∈ A, 0 ≤ z.1) (hA : ∀ z ∈ A, freeP (p' + 1) z ∈ A) (h : ∀ y, cf (halfStep 0) (row A y) = ∅) :
    run c (cutBlock 0) edge A ≤ c ^ (2 * rowPairs p' A) := by
  have e : run c (cutBlock 0) edge A = ∏ y ∈ A.image Prod.snd, edg c (cutL 0) (row A y) :=
    run_rows c (cutL 0) (fun B => if B ⊆ {0} then 1 else 0) (ite_eq_left (empty_subset _)) A
  rw [e, ← card_rows p' hA]
  refine prod_le_pow (fun _ => edg_nonneg hc _ _) fun y hy => ?_
  exact cut_zero_free hc h2 (row_nonempty hy) (row_nonneg h0 y) (h y)

/-- An outcome of the block of parities `0, 1` with a site outside the column `0` has two equal columns. -/
private theorem twin_or_edge (p' : Fin 2) {B : Finset (ℤ × ℤ)} (h0 : ∀ z ∈ B, 0 ≤ z.1)
    (h : ∀ z ∈ B, cutP 1 z ∈ B) {m : ℕ} (hm : rowPairs p' B ≤ m) (he : ¬∀ z ∈ B, z.1 = 0) :
    run (2 / 5) (freeBlock p') ne B ≤ if m ≤ 1 then 672 / 3125 else if m = 2 then 48 / 125 else 6724 / 15625 := by
  push Not at he
  obtain ⟨z, hz, h1⟩ := he
  have h3 := h0 z hz
  have hx : z.1 ≠ halfStep 1 z.1 := by
    have h4 : halfStep 1 z.1 = lineStep 1 z.1 := ite_eq_right fun h => by omega
    rw [h4]
    exact (lineStep_ne 1 z.1).symm
  exact free_two_twin_le p' hx ⟨z.2, mem_col.2 hz⟩ (col_twin 1 h z.1) hm

/-- A bound `K'` for the outcomes with two equal columns and `K` for those inside the column `0`. -/
private theorem period_edge_le {K K' : ℝ} (hK' : 0 ≤ K') (hK : K' ≤ K) (p' : Fin 2) {A : Finset (ℤ × ℤ)}
    (h0 : ∀ z ∈ A, 0 ≤ z.1)
    (h1 : ∀ B : Finset (ℤ × ℤ), B.Nonempty → rowPairs p' B ≤ rowPairs p' A → run (2 / 5) (freeBlock p') ne B ≤ K)
    (h2 : ∀ B : Finset (ℤ × ℤ), rowPairs p' B ≤ rowPairs p' A → (∀ z ∈ B, 0 ≤ z.1) → (∀ z ∈ B, cutP 1 z ∈ B) →
      (¬∀ z ∈ B, z.1 = 0) → run (2 / 5) (freeBlock p') ne B ≤ K') :
    run (2 / 5) (cutBlock 0 ++ freeBlock p') ne A ≤
      K' * run (2 / 5) (cutBlock 0) (fun _ => 1) A + (K - K') * run (2 / 5) (cutBlock 0) edge A := by
  rw [TorusWeak.run_append, ← TorusWeak.run_mul, ← TorusWeak.run_mul, ← TorusWeak.run_add]
  refine cut_compare (by norm_num) 0 h0 fun B hB h3 => ?_
  have hr := rowPairs_le p' hB
  have hp : 0 ≤ (K - K') * edge B := mul_nonneg (sub_nonneg.2 hK) (edge_nonneg B)
  rcases B.eq_empty_or_nonempty with rfl | hne
  · rw [TorusWeak.run_empty]
    have e : ne (∅ : Finset (ℤ × ℤ)) = 0 := ite_eq_left rfl
    linarith only [e, hp, hK']
  by_cases he : ∀ z ∈ B, z.1 = 0
  · rw [edge_eq_one he]
    linarith only [h1 B hne hr]
  · linarith only [h2 B hr (fun z hz => (hB z hz).1) h3 he, hp]

/-- **The block of parities `0, 1`**: every outcome has two equal columns or lies in the column `0`. -/
theorem side_period_zero (p' : Fin 2) {A : Finset (ℤ × ℤ)} (hne : A.Nonempty) (h0 : ∀ z ∈ A, 0 ≤ z.1)
    (hA : ∀ z ∈ A, freeP (p' + 1) z ∈ A) : run (2 / 5) (cutBlock 0 ++ freeBlock p') ne A ≤ 4 / 25 := by
  have hm := rowPairs_pos p' hne
  by_cases hcf : ∃ y, (cf (halfStep 0) (row A y)).Nonempty
  · obtain ⟨y, hy⟩ := hcf
    have ht := cut_total_conflict (c := 2 / 5) (by norm_num) le_rfl p' h0 hA hy
    have h := period_le (c := 2 / 5)
      (K := if rowPairs p' A ≤ 1 then 32 / 125 else if rowPairs p' A = 2 then 12 / 25 else 82 / 125)
      (by norm_num) (by split_ifs <;> norm_num) 0 p' h0 fun B hB h1 _ _ => free_two_le p' hB h1
    refine h.trans ?_
    generalize run (2 / 5) (cutBlock 0) (fun _ => 1) A = t at ht
    generalize rowPairs p' A = m at hm ht
    rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | h3
    · norm_num at ht ⊢
      linarith only [ht]
    · norm_num at ht ⊢
      linarith only [ht]
    · rw [ite_eq_right (by omega : ¬m ≤ 1), ite_eq_right (by omega : ¬m = 2)]
      have h4 : (2 * (2 / 5) : ℝ) ^ (2 * m - 2) ≤ (2 * (2 / 5)) ^ 4 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      norm_num at h4 ht
      linarith only [h4, ht]
  · have hcf' : ∀ y, cf (halfStep 0) (row A y) = ∅ := fun y => not_nonempty_iff_eq_empty.1 fun h => hcf ⟨y, h⟩
    have ht := cut_total_le' (c := 2 / 5) (by norm_num) le_rfl 0 p' h0 hA
    have hs := cut_edge_le (c := 2 / 5) (by norm_num) le_rfl p' h0 hA hcf'
    have h := period_edge_le
      (K := if rowPairs p' A ≤ 1 then 32 / 125 else if rowPairs p' A = 2 then 12 / 25 else 82 / 125)
      (K' := if rowPairs p' A ≤ 1 then 672 / 3125 else if rowPairs p' A = 2 then 48 / 125 else 6724 / 15625)
      (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) p' h0 (fun B hB h1 => free_two_le p' hB h1)
      fun B h1 h2 h3 h4 => twin_or_edge p' h2 h3 h1 h4
    refine h.trans ?_
    generalize run (2 / 5) (cutBlock 0) (fun _ => 1) A = t at ht
    generalize run (2 / 5) (cutBlock 0) edge A = s at hs
    generalize rowPairs p' A = m at hm ht hs
    rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | h3
    · norm_num at ht hs ⊢
      linarith only [ht, hs]
    · norm_num at ht hs ⊢
      linarith only [ht, hs]
    · rw [ite_eq_right (by omega : ¬m ≤ 1), ite_eq_right (by omega : ¬m = 2), ite_eq_right (by omega : ¬m ≤ 1),
        ite_eq_right (by omega : ¬m = 2)]
      have h4 : (2 * (2 / 5) : ℝ) ^ (2 * m) ≤ (2 * (2 / 5)) ^ 6 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h5 : (2 / 5 : ℝ) ^ (2 * m) ≤ (2 / 5) ^ 6 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      norm_num at h4 h5 ht hs ⊢
      linarith only [h4, h5, ht, hs]

/-! ## Local dimension at least three -/

private theorem large_one {Q : ℝ} (hQ : 0 < Q) : 1 / Q ^ 2 * (2 * (Q / (Q ^ 2 + 1))) ^ 2 = (2 / (Q ^ 2 + 1)) ^ 2 := by
  field_simp

private theorem large_two {Q : ℝ} (hQ : 0 < Q) :
    (1 + 1 / Q ^ 2) ^ 2 / 4 * (2 * (Q / (Q ^ 2 + 1))) ^ 4 = (2 / (Q ^ 2 + 1)) ^ 2 := by
  field_simp
  ring

private theorem large_three {Q : ℝ} (hQ : 3 ≤ Q) :
    1 / 2 * (2 * (Q / (Q ^ 2 + 1))) ^ 6 ≤ (2 / (Q ^ 2 + 1)) ^ 2 := by
  have h9 : 9 ≤ Q ^ 2 := by nlinarith only [hQ]
  have hP : 0 < Q ^ 2 + 1 := by linarith only [h9]
  have e1 : 1 / 2 * (2 * (Q / (Q ^ 2 + 1))) ^ 6 = 32 * (Q ^ 2) ^ 3 / (Q ^ 2 + 1) ^ 6 := by
    field_simp
    ring
  have e2 : (2 / (Q ^ 2 + 1)) ^ 2 = 4 * (Q ^ 2 + 1) ^ 4 / (Q ^ 2 + 1) ^ 6 := by
    field_simp
    ring
  rw [e1, e2]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hP.le 6)
  have h1 : (Q ^ 2) ^ 4 ≤ (Q ^ 2 + 1) ^ 4 := pow_le_pow_left₀ (sq_nonneg Q) (by linarith only []) 4
  have h2 : 9 * (Q ^ 2) ^ 3 ≤ (Q ^ 2) ^ 4 := by
    rw [pow_succ' _ 3]
    exact mul_le_mul_of_nonneg_right h9 (pow_nonneg (sq_nonneg Q) 3)
  have h3 : 0 ≤ (Q ^ 2) ^ 3 := pow_nonneg (sq_nonneg Q) 3
  linarith only [h1, h2, h3]

/-- **Local dimension at least `3`**: one bound for every outcome, times the total weight. -/
theorem side_period_large {q : ℕ} (hq : 3 ≤ q) (p p' : Fin 2) {A : Finset (ℤ × ℤ)} (hne : A.Nonempty)
    (h0 : ∀ z ∈ A, 0 ≤ z.1) (hA : ∀ z ∈ A, freeP (p' + 1) z ∈ A) :
    run (hop q) (cutBlock p ++ freeBlock p') ne A ≤ (2 / ((q : ℝ) ^ 2 + 1)) ^ 2 := by
  have h2 : 2 ≤ q := by omega
  have hQ : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ0 : (0 : ℝ) < q := by linarith only [hQ]
  have hm := rowPairs_pos p' hne
  have ht := cut_total_le h2 p p' h0 hA
  have hK : (0 : ℝ) ≤ if rowPairs p' A ≤ 1 then 1 / (q : ℝ) ^ 2 else
      if rowPairs p' A = 2 then (1 + 1 / (q : ℝ) ^ 2) ^ 2 / 4 else 1 / 2 := by
    split_ifs <;> positivity
  refine (period_le (hop_pos h2).le hK p p' h0 fun B hB h1 _ _ => free_large_le hq p' hB h1).trans ?_
  refine (mul_le_mul_of_nonneg_left ht hK).trans ?_
  generalize rowPairs p' A = m at hm
  rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | h3
  · rw [ite_eq_left (le_refl 1)]
    exact (large_one hQ0).le
  · rw [ite_eq_right (by omega : ¬2 ≤ 1), ite_eq_left rfl]
    exact (large_two hQ0).le
  · rw [ite_eq_right (by omega : ¬m ≤ 1), ite_eq_right (by omega : ¬m = 2)]
    have h4 : (2 * hop q) ^ (2 * m) ≤ (2 * hop q) ^ 6 :=
      pow_le_pow_of_le_one (by linarith only [hop_pos h2]) (by linarith only [two_hop_le h2]) (by omega)
    exact (mul_le_mul_of_nonneg_left h4 (by norm_num)).trans (large_three hQ)

/-- **One period near a side.** -/
theorem side_period {q : ℕ} (hq : 2 ≤ q) (p p' : Fin 2) {A : Finset (ℤ × ℤ)} (h0 : ∀ z ∈ A, 0 ≤ z.1)
    (hA : ∀ z ∈ A, freeP (p' + 1) z ∈ A) :
    run (hop q) (cutBlock p ++ freeBlock p') ne A ≤ (2 / ((q : ℝ) ^ 2 + 1)) ^ 2 := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · rw [TorusWeak.run_empty]
    have h : ne (∅ : Finset (ℤ × ℤ)) = 0 := ite_eq_left rfl
    rw [h]
    positivity
  rcases (by omega : q = 2 ∨ 3 ≤ q) with rfl | h3
  · have e : (2 / (((2 : ℕ) : ℝ) ^ 2 + 1)) ^ 2 = 4 / 25 := by norm_num
    rw [e, hop_two]
    fin_cases p
    · exact side_period_zero p' hne h0 hA
    · exact side_period_one p' hne h0 hA
  · exact side_period_large h3 p p' hne h0 hA

end StrongDesign.GridAdditive.Side

end
