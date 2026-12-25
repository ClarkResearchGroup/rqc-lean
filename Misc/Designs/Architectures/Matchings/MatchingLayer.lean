import Designs.Strong.Additive.SecondMoments.Matchings.MatchingLayer
import Designs.TwoCopies.WeightFunction.WeightRandomBlocksStatement
import Misc.Designs.StrongDesign.TheoremVStatement

/-!
# Theorem V, Lemma C(c): the mean wall cost of a random perfect-matching layer (part not on the main line)

Split off from `Designs/Strong/Additive/SecondMoments/Matchings/MatchingLayer.lean`, which keeps what the main line
uses.

## Main results

* `matchingLayerMean`: `MatchingLayerMean`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n : ℕ}

theorem sum_wallCost_matchLayer (A : Finset (Fin n)) (hn : Even n) (h2 : 2 ≤ n) :
    (n - 1) * ∑ perm : Equiv.Perm (Fin n), wallCost (matchLayer perm) A =
      A.card * (n - A.card) * n.factorial := by
  classical
  simp only [wallCost_matchLayer, cnt_matchLayer]
  rw [Finset.sum_comm]
  have hi : ∀ i : Fin (n / 2), n * (n - 1) *
      ∑ perm : Equiv.Perm (Fin n), (if (decide (ptA perm i ∈ A) != decide (ptB perm i ∈ A)) = true then 1 else 0) =
      2 * (A.card * (n - A.card)) * n.factorial := by
    intro i
    rw [← Finset.card_filter]
    exact straddle_card (a := ⟨2 * i.val, by omega⟩) (b := ⟨2 * i.val + 1, by omega⟩)
      (fun h => by have := congrArg Fin.val h; simp at this) A
  have h3 : n * (n - 1) * ∑ i : Fin (n / 2), ∑ perm : Equiv.Perm (Fin n),
      (if (decide (ptA perm i ∈ A) != decide (ptB perm i ∈ A)) = true then 1 else 0) =
      (n / 2) * (2 * (A.card * (n - A.card)) * n.factorial) := by
    rw [Finset.mul_sum]
    simp_rw [hi]
    simp
  obtain ⟨m, hm⟩ := hn
  have hn0 : 0 < n := by omega
  have h4 : n * ((n - 1) * ∑ i : Fin (n / 2), ∑ perm : Equiv.Perm (Fin n),
      (if (decide (ptA perm i ∈ A) != decide (ptB perm i ∈ A)) = true then 1 else 0)) =
      n * (A.card * (n - A.card) * n.factorial) := by
    rw [← mul_assoc, h3]
    have : n / 2 = m := by omega
    rw [this, show m * (2 * (A.card * (n - A.card)) * n.factorial) =
      (m * 2) * (A.card * (n - A.card) * n.factorial) by ring, show m * 2 = n by omega]
  exact Nat.eq_of_mul_eq_mul_left hn0 h4

/-- Lemma C(c): the mean wall cost of a random perfect-matching layer is `≥ |A|(n − |A|)/(n − 1)`. -/
theorem matchingLayerMean : MatchingLayerMean := by
  intro n A h2 hn
  have h := sum_wallCost_matchLayer A hn h2
  have hs : A.card ≤ n := by simpa using Finset.card_le_univ A
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast h2
    linarith
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_div_iff₀ hpos hf]
  have h' : (((n - 1 : ℕ) : ℝ)) * (∑ perm : Equiv.Perm (Fin n), (wallCost (matchLayer perm) A : ℝ)) =
      (A.card : ℝ) * ((n : ℝ) - A.card) * n.factorial := by
    have := congrArg (fun k : ℕ => (k : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_sum] at this
    rw [Nat.cast_sub hs] at this
    exact this
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h'
  rw [Nat.cast_mul, Nat.cast_sub hs]
  linarith

end StrongDesign
