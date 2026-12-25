import Designs.TwoCopies.WeightFunction.WeightRandomBlocksUnit
import Designs.TwoCopies.WeightFunction.WeightRandomBlocks
import Designs.TwoCopies.ConflictCounts.WindowTools
import Designs.TwoCopies.VoterReduction.ConnectedBlocksBridge
import Designs.TwoCopies.ConflictCounts.WallCost
import Misc.Designs.StrongDesign.TheoremVStatement

/-!
# Theorem V at `λ = 1`: random matchings (part not on the main line)

Split off from `Designs/TwoCopies/WeightFunction/WeightRandomBlocksUnit.lean`, which keeps what the main line uses.

## Main results

* `randomMatchings_of : MatchingLayerMean → RandomMatchings` (averaged Theorem V; a layer's wall cost is at most
  `|A|`, `wallCost_le_card`). The results for blocks of wall expansion are in `Misc/Designs/Sharpenings/Expansion.lean`.
-/

open Finset

noncomputable section

namespace StrongDesign

open StrongDesign.Coins StrongDesign.WCharge StrongDesign.WProof StrongDesign.VProof

/-- Independent uniformly random perfect-matching layers (from Lemma C(c)). -/
theorem randomMatchings_of (hM : MatchingLayerMean) : RandomMatchings := by
  intro n q L V hq hn hev
  have hlq : (1 : ℝ) < (q : ℝ) ^ 2 := one_lt_qsq hq
  have hm0 := m0U_pos q 1 (by linarith)
  have hc := cU_pos q 1 (by linarith)
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  set ρ := cU q 1 / (4 * (1 + m0U q 1))
  have key := theoremVAvg n q ⊤ 1 n ρ (Equiv.Perm (Fin n)) (fun _ => 1 / (n.factorial : ℝ)) matchLayer L V hq hn
    (top_connected hn) le_rfl hlq (fun _ => by positivity)
    (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm]; field_simp)
    (fun h => absurd h (lt_irrefl _)) (fun o => (volW_one_eq ⊤ o).le) (fun o A hA _ => by
      obtain ⟨hs1, hsn⟩ := card_facts hA
      rw [ratioV_one, massW_one_eq]
      simp only [wallWt_one]
      have hsn' : ((A.card : ℕ) : ℝ) < n := by exact_mod_cast hsn
      have hs0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
      set s : ℝ := (A.card : ℝ)
      have hmin : ∀ perm : Equiv.Perm (Fin n),
          min (wallCost (matchLayer perm) A : ℝ) (m0U q 1 + s) = wallCost (matchLayer perm) A := fun perm => by
        refine min_eq_left ?_
        have : (wallCost (matchLayer perm) A : ℝ) ≤ s := by simp only [s]; exact_mod_cast wallCost_le_card _ A
        linarith
      simp only [hmin]
      have hmean := hM n A hn hev
      rw [Nat.cast_mul, Nat.cast_sub hsn.le] at hmean
      set g := ∑ perm : Equiv.Perm (Fin n), 1 / (n.factorial : ℝ) * (wallCost (matchLayer perm) A : ℝ)
      have hg : g = (∑ perm : Equiv.Perm (Fin n), (wallCost (matchLayer perm) A : ℝ)) / n.factorial := by
        simp only [g, ← Finset.mul_sum]; ring
      rw [← hg] at hmean
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hn1 : (1 : ℝ) < n := by linarith
      have hs1' : (1 : ℝ) ≤ s := by simp only [s]; exact_mod_cast hs1
      have hgs : s * (n - s) ≤ g * (n - 1) := by
        rw [div_le_iff₀ (by linarith)] at hmean; linarith
      have := ratio_one_ge (r := 1) hc.le hm0 hs0 (by linarith) (g := g) (nn := n) (by
        -- (m0 + s)(n − s) ≤ g (m0 + n)(1 + m0)
        have hns : 0 < (n : ℝ) - s := by linarith
        have hA : (m0U q 1 + s) * (n - 1) ≤ s * (m0U q 1 + n) * (1 + m0U q 1) := by
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith [mul_nonneg (mul_nonneg hm0.le hn0) (sub_nonneg.2 hs1'), mul_nonneg hs0 hm0.le,
            mul_nonneg hs0 (sq_nonneg (m0U q 1))]
        have hB : s * (n - s) * ((m0U q 1 + n) * (1 + m0U q 1)) ≤
            g * (n - 1) * ((m0U q 1 + n) * (1 + m0U q 1)) :=
          mul_le_mul_of_nonneg_right hgs (by positivity)
        have hC : (m0U q 1 + s) * (n - 1) * (n - s) ≤ s * (m0U q 1 + n) * (1 + m0U q 1) * (n - s) :=
          mul_le_mul_of_nonneg_right hA hns.le
        have hn1' : 0 < (n : ℝ) - 1 := by linarith
        have : (m0U q 1 + s) * (n - s) * (n - 1) ≤ g * (m0U q 1 + n) * (1 + m0U q 1) * (n - 1) := by
          nlinarith
        nlinarith)
      simpa [ρ] using this)
  have hsum : (∑ perm : Fin L → Equiv.Perm (Fin n),
      alphaFrom q (listSched (List.ofFn fun k => matchLayer (perm k)).flatten) V) / (n.factorial : ℝ) ^ L =
      ∑ f : Fin L → Equiv.Perm (Fin n), (∏ _k : Fin L, 1 / (n.factorial : ℝ)) *
        alphaFrom q (listSched (List.ofFn fun k => matchLayer (f k)).flatten) V := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp [Finset.prod_const, div_eq_inv_mul]
  rw [hsum]
  simpa using key

end StrongDesign
