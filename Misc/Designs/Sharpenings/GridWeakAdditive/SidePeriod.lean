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

open TorusWeak (run ne hop two_hop_le hop_pos)

/-! ## The block across the side -/

/-- The total weight: `2 c` for each nonempty row. -/
theorem cut_total_le {q : ℕ} (hq : 2 ≤ q) (p p' : Fin 2) {A : Finset (ℤ × ℤ)} (h0 : ∀ z ∈ A, 0 ≤ z.1)
    (hA : ∀ z ∈ A, freeP (p' + 1) z ∈ A) :
    run (hop q) (cutBlock p) (fun _ => 1) A ≤ (2 * hop q) ^ (2 * rowPairs p' A) := by
  sorry

/-- **The block of parities `1, 0`**: every outcome has two equal columns or is empty. -/
theorem side_period_one (p' : Fin 2) {A : Finset (ℤ × ℤ)} (hne : A.Nonempty) (h0 : ∀ z ∈ A, 0 ≤ z.1)
    (hA : ∀ z ∈ A, freeP (p' + 1) z ∈ A) : run (2 / 5) (cutBlock 1 ++ freeBlock p') ne A ≤ 4 / 25 := by
  sorry

/-- **The block of parities `0, 1`**: every outcome has two equal columns or lies in the column `0`. -/
theorem side_period_zero (p' : Fin 2) {A : Finset (ℤ × ℤ)} (hne : A.Nonempty) (h0 : ∀ z ∈ A, 0 ≤ z.1)
    (hA : ∀ z ∈ A, freeP (p' + 1) z ∈ A) : run (2 / 5) (cutBlock 0 ++ freeBlock p') ne A ≤ 4 / 25 := by
  sorry

theorem side_period_large {q : ℕ} (hq : 3 ≤ q) (p p' : Fin 2) {A : Finset (ℤ × ℤ)} (hne : A.Nonempty)
    (h0 : ∀ z ∈ A, 0 ≤ z.1) (hA : ∀ z ∈ A, freeP (p' + 1) z ∈ A) :
    run (hop q) (cutBlock p ++ freeBlock p') ne A ≤ (2 / ((q : ℝ) ^ 2 + 1)) ^ 2 := by
  sorry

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
