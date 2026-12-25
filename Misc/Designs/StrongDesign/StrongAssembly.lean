import Designs.TwoCopies.ConflictCounts.WindowTools
import Designs.Model.TwoQueries.DesignStatement
import Designs.TwoCopies.WeightFunction.WeightWindows
import Misc.Designs.StrongDesign.Theorem3a
import Misc.Designs.StrongDesign.DepthStatement
import Misc.Designs.StrongDesign.StrongStatement
import Misc.Designs.StrongDesign.Theorem3b
import Misc.Designs.StrongDesign.WindowLists

/-!
# Strong additive-error 2-designs: assembly (part not on the main line)

Split off from `Designs/TwoCopies/ConflictCounts/WindowTools.lean`, which keeps what the main line uses.

Proof of `StrongDesignTheorem` (`Misc/Designs/StrongDesign/StrongStatement.lean`) from `SameTypeWindows` (the relative-error bound
for the experiments with two forward or two backward queries) and the mixed-type bound `theorem1Mixed`.

## Main results

* `StrongDesign.strongDesignTheorem_of : SameTypeWindows → StrongDesignTheorem`. The 2D-grid case `strongDesignGrid_of` is
  in `Misc/Designs/Architectures/Grid/StrongProof.lean`; `strongDesignBoundedDegree` is in
  `Designs/TwoCopies/WeightFunction/WindowDesigns.lean`.

For a mixed pair the advantage is at most `τ(S)` or `τ(S^rev)` (`theorem1Mixed`); Theorem 2 with
Corollary 3b bounds both by `ε` (`tau_le_3b`). Same-type pairs use `SameTypeWindows`, whose window
count is bounded by `18 (log n + log (1/ε))` (`sameTypeCount_le`).
-/

open Real

noncomputable section

namespace StrongDesign

/-! ## Windows: monotonicity and reversal -/

theorem matchingBound_reverse {n : ℕ} {f : ℕ → ℝ} {B : List (Edge n)} (h : MatchingBound n f B) :
    MatchingBound n f B.reverse := by
  intro A hA
  obtain ⟨Mt, h1, h2, h3, h4⟩ := h A hA
  exact ⟨Mt, fun e he => List.mem_reverse.2 (h1 e he), h2, h3, h4⟩

/-! ## Mixed pairs and `τ` -/

theorem tau_le_of_alphaAt {n q : ℕ} [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) {L : ℕ} (S : Fin L → Edge n)
    (hT : EveryTouched S) (ε : ℝ) (hα : ∀ y, alphaAt q S y ≤ ε / n) : tau (q := q) S ≤ ε := by
  refine (theorem2 n q hq hn L S hT).2.1.trans ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  calc ∑ y, alphaAt q S y ≤ ∑ _y : Fin n, ε / n := Finset.sum_le_sum fun y _ => hα y
    _ = ε := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

theorem one_le_of_ge_510 {R : ℕ} {a : ℝ} (ha : 0 ≤ a) (h : a + 510 ≤ R) : 1 ≤ R := by
  have : (1 : ℝ) ≤ R := by linarith
  exact_mod_cast this

/-! ## Theorem 3b route -/

theorem sigmaF_nonneg {n : ℕ} {f : ℕ → ℝ} (hf : AdmissibleF n f) : 0 ≤ sigmaF n f := by
  unfold sigmaF
  refine Finset.sum_nonneg fun s hs => ?_
  rw [Finset.mem_Icc] at hs
  have := hf.1 s hs.1 hs.2
  positivity

theorem tau_le_3b {n q L R : ℕ} [NeZero q] (S : Fin L → Edge n) (f : ℕ → ℝ) (ε : ℝ) (hn : 2 ≤ n) (hq : 2 ≤ q)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hf : AdmissibleF n f)
    (hW : HasWindows S R (fun B => IsWindow B ∧ MatchingBound n f B))
    (hR : 54 * sigmaF n f + 97 * Real.log ((n : ℝ) ^ 2 / ε) + 510 ≤ R) : tau (q := q) S ≤ ε := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog : 0 ≤ Real.log ((n : ℝ) ^ 2 / ε) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hε]
    nlinarith
  have hσ := sigmaF_nonneg hf
  have hR1 := one_le_of_ge_510 (a := 54 * sigmaF n f + 97 * Real.log ((n : ℝ) ^ 2 / ε)) (by positivity) hR
  have hT := Grid.everyTouched_of hn S hR1 (hasWindows_mono (fun B hB => hB.1) hW)
  refine tau_le_of_alphaAt hq hn S hT ε fun y => ?_
  rw [Grid.alphaAt_eq_alphaFrom]
  refine corollary3b n q L R S {y} f (ε / n) hq hn hf hW (by positivity) ?_ ?_
  · rw [div_le_one hn0]; linarith
  · have : (n : ℝ) / (ε / n) = (n : ℝ) ^ 2 / ε := by field_simp
    rw [this]; exact hR

theorem strongDesignTheorem_of (h : SameTypeWindows) : StrongDesignTheorem := by
  intro n q _ L R S f ε hn hq hε hε1 hf hW hR Q₁ Q₂ α _ _ x
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog : 0 ≤ Real.log ((n : ℝ) ^ 2 / ε) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hε]
    nlinarith
  have hσ := sigmaF_nonneg hf
  by_cases hfw : Q₁.forward = Q₂.forward
  · refine h n q L R S ε hn hq hε hε1 (hasWindows_mono (fun B hB => hB.1) hW) ?_ Q₁ Q₂ hfw α x
    refine (sameTypeCount_le n q ε (by omega) hq hε hε1).trans ?_
    have e : Real.log ((n : ℝ) ^ 2 / ε) = 2 * Real.log n + Real.log (1 / ε) := by
      rw [Real.log_div (by positivity) hε.ne', one_div, Real.log_inv, Real.log_pow]; push_cast; ring
    have a := Real.log_nonneg hn1
    have b : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    rw [e] at hR hlog
    linarith
  · have hR1 := one_le_of_ge_510 (a := 54 * sigmaF n f + 97 * Real.log ((n : ℝ) ^ 2 / ε)) (by positivity) hR
    have hT := Grid.everyTouched_of hn S hR1 (hasWindows_mono (fun B hB => hB.1) hW)
    refine mixed_le hq S hT ε (tau_le_3b S f ε hn hq hε hε1 hf hW hR) ?_ Q₁ Q₂ hfw α x
    refine tau_le_3b (rev S) f ε hn hq hε hε1 hf ?_ hR
    exact hasWindows_rev_of (fun B hB => ⟨isWindow_reverse hB.1, matchingBound_reverse hB.2⟩) hW

end StrongDesign
