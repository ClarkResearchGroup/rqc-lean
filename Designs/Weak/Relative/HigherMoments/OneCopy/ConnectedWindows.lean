import Designs.TwoCopies.VoterReduction.Coins
import Designs.Weak.Relative.HigherMoments.Merging.Iterate
import Designs.Weak.Relative.HigherMoments.Merging.Merge
import Designs.Weak.Relative.HigherMoments.OneCopy.GroupStates

/-!
# Small weights decay in connected windows

If every window connects all sites, then a small weight of the form `w (number of blocks - 1)` decreases exponentially
in the number of windows. No other property of the windows is used. This is the condition `FineDecay` of the criterion
for the size `extraBlocks`; it is applied to the star.

* **`fineDecay_of_isWindow`**, with explicit constants; `exists_fineDecay_of_isWindow` without them.
* `MergeRec.le_exp_windows`: the same for every function that satisfies the merge recursion, with the potential as
  weight.

**Proof idea.** Every nonempty block of a partition with at least two blocks is in conflict with a gate of the window.
By `window_claim` a window lowers the exponent `a potPhi P` by `a / 58` for every block, and `potPhi` is at most the
number of blocks (`potPhi_le`), so the weight `a` decreases by the factor `57 / 58`. The value for one block does not
increase. For at least two blocks `potPhi` is at most twice the number of blocks minus one, and it is at least a
quarter of the number of blocks (`nBlocks_le_potPhi`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Connected windows shrink the weight of the potential.** Let `K` satisfy the merge recursion, let its value without
gates be at most `exp (b + a Φ(P))` for all partitions, `Φ = potPhi`, and at most `exp b` for a partition with one
block. Every window lowers the weight `a` by the factor `57 / 58`. -/
theorem MergeRec.le_exp_windows {n : ℕ} {K : List (Edge n) → List (Finset (Fin n)) → ℝ} (hK : MergeRec K)
    (hn : 1 ≤ n) {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (h0 : ∀ P, ValidP P → K [] P ≤ Real.exp (b + a * potPhi P))
    (h1 : ∀ P, ValidP P → nBlocks P ≤ 1 → K [] P ≤ Real.exp b) (Ws : List (List (Edge n)))
    (hWs : ∀ B ∈ Ws, IsWindow B) :
    ∀ P, ValidP P → K Ws.flatten P ≤ Real.exp (b + a * (57 / 58) ^ Ws.length * potPhi P) ∧
      (nBlocks P ≤ 1 → K Ws.flatten P ≤ Real.exp b) := by
  -- the value for one block does not increase, because all gates are inside the block
  have hone : ∀ (l : List (Edge n)) (P : List (Finset (Fin n))), ValidP P → nBlocks P ≤ 1 → K l P ≤ Real.exp b := by
    intro l P hP hP1
    obtain ⟨A, hA, hxA⟩ := hP.2 ⟨0, hn⟩
    have hAu : ∀ x, x ∈ A := by
      intro x
      obtain ⟨B, hB, hxB⟩ := hP.2 x
      have h : B = A := Finset.card_le_one.1 (hP.card_blocks.trans_le hP1) B
        (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hB, Finset.ne_empty_of_mem hxB⟩) A
        (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hA, Finset.ne_empty_of_mem hxA⟩)
      rw [← h]
      exact hxB
    induction l using List.reverseRecOn with
    | nil => exact h1 P hP hP1
    | append_singleton l e ih => exact (hK.inside l P e A hP hA (hAu _) (hAu _)).trans ih
  induction Ws using List.reverseRecOn with
  | nil =>
    intro P hP
    refine ⟨?_, hone _ P hP⟩
    simpa using h0 P hP
  | append_singleton Ws B ih =>
    intro P hP
    refine ⟨?_, hone _ P hP⟩
    have hB : IsWindow B := hWs B (List.mem_append_right _ List.mem_cons_self)
    have ih' := ih fun C hC => hWs C (List.mem_append_left _ hC)
    have hz0 : (0 : ℝ) ≤ (57 / 58) ^ Ws.length := by positivity
    have hz1 : ((57 : ℝ) / 58) ^ Ws.length ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hs : 0 ≤ a * (57 / 58) ^ Ws.length := mul_nonneg ha hz0
    have hs' : a * (57 / 58) ^ Ws.length ≤ 1 := (mul_le_of_le_one_right ha hz1).trans ha'
    rw [List.length_append, List.length_singleton, pow_succ, ← mul_assoc a]
    generalize a * (57 / 58) ^ Ws.length = s at *
    have hΦ := potPhi_nonneg P
    by_cases h₂ : 2 ≤ nBlocks P
    · have h3 := window_claim hK hs hs' Ws.flatten (fun P hP => (ih' P hP).1) B P hP
        (P.toFinset.filter fun A => A ≠ ∅) fun A hA => by
          obtain ⟨hA, hA0⟩ := Finset.mem_filter.1 hA
          have hAP := List.mem_toFinset.1 hA
          have hne := Finset.nonempty_iff_ne_empty.2 hA0
          exact ⟨hAP, hne, Coins.exists_conflict_of_isWindow hB (hP.not_absorbed h₂ hAP hne)⟩
      rw [hP.card_blocks] at h3
      rw [List.flatten_append, List.flatten_singleton]
      refine h3.trans (Real.exp_le_exp.2 ?_)
      linarith only [mul_le_mul_of_nonneg_left (potPhi_le P) hs]
    · exact (hone _ P hP (by omega)).trans (Real.exp_le_exp.2 (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg hs (by norm_num)) hΦ)))

/-- **Small weights decay in connected windows**: `l` windows multiply a weight `w ≤ 1/4` by at most `8 (57/58)^l`. -/
theorem fineDecay_of_isWindow {n q : ℕ} {Ws : List (List (Edge n))} (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hWs : ∀ B ∈ Ws, IsWindow B) : FineDecay q extraBlocks (1 / 4) 8 (57 / 58) Ws := by
  intro t α _ _ Y b w hw hwa hY P hP
  have hK := mergeRec_procK t α hq Y
  have hz0 : (0 : ℝ) ≤ (57 / 58) ^ Ws.length := by positivity
  have h := hK.le_exp_windows hn (a := 4 * w) (b := b) (by linarith only [hw]) (by linarith only [hwa])
    (fun P hP => (hY P hP).trans (Real.exp_le_exp.2 (by
      have h1 : extraBlocks P ≤ 4 * potPhi P := by
        unfold extraBlocks
        linarith only [nBlocks_le_potPhi P]
      linarith only [mul_le_mul_of_nonneg_left h1 hw])))
    (fun P hP h1 => (hY P hP).trans (Real.exp_le_exp.2 (by
      have h2 : extraBlocks P ≤ 0 := by
        have h3 : (nBlocks P : ℝ) ≤ 1 := by exact_mod_cast h1
        unfold extraBlocks
        linarith only [h3]
      linarith only [mul_nonneg hw (neg_nonneg.2 h2)]))) Ws hWs P hP
  show procK t α Y Ws.flatten P ≤ _
  have hs : 0 ≤ (57 / 58) ^ Ws.length * w := mul_nonneg hz0 hw
  by_cases h₂ : 2 ≤ nBlocks P
  · refine h.1.trans (Real.exp_le_exp.2 ?_)
    have h3 : (2 : ℝ) ≤ nBlocks P := by exact_mod_cast h₂
    have h4 : potPhi P ≤ 2 * extraBlocks P := by
      unfold extraBlocks
      linarith only [potPhi_le P, h3]
    linarith only [mul_le_mul_of_nonneg_left h4 hs]
  · refine (h.2 (by omega)).trans (Real.exp_le_exp.2 ?_)
    have h5 := mul_nonneg hs (extraBlocks_nonneg hn hP)
    linarith only [h5]

/-- `fineDecay_of_isWindow` without the values of the constants. -/
theorem exists_fineDecay_of_isWindow : ∃ a₀ K ζ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ 1 ≤ K ∧ 0 ≤ ζ ∧ ζ < 1 ∧
    ∀ {n q : ℕ} {Ws : List (List (Edge n))}, 2 ≤ q → 1 ≤ n → (∀ B ∈ Ws, IsWindow B) →
      FineDecay q extraBlocks a₀ K ζ Ws :=
  ⟨1 / 4, 8, 57 / 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fineDecay_of_isWindow⟩

end StrongKDesign

end
