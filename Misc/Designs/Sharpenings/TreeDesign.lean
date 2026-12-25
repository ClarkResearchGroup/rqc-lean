import Designs.Strong.Additive.SecondMoments.Trees.DesignProof
import Misc.Designs.Sharpenings.TreeDesignStatement
import Designs.TwoCopies.Criteria.RandomEdgePowers
import Misc.Designs.StrongDesign.RandomEdge.Restart

/-!
# Strong 2-designs from random edges of the complete `d`-ary tree, better constant

`strongDesignTreeSharp : StrongDesignTreeSharp`, from the fill time `treeVoterFill` and the restart theorem
`strongDesignRandomEdgeFill`.
-/

noncomputable section

namespace StrongDesign

namespace IsDaryTree

variable {n q d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-- **F2 (design).** Under the seed bound, `(treeTau q n d H + 1) (5/2 log(n/ε) + 1) ≤ T` gates give advantage at
most `ε` for every two-query experiment. -/
theorem treeDesign_strong [NeZero q] (T : IsDaryTree d H root par ht) (hq : 2 ≤ q) (hH : 1 ≤ H) (hd : 2 ≤ d)
    (hbig : 200 * ((q : ℝ) ^ 2 + 1) * H * Real.log d ≤ d)
    (hSeed : ∀ z, 1 ≤ ht z → (3 / 5 : ℝ) ≤ Rqc.wordProb (ownW q root par z) (treeBudget q d H (ht z))
      {γ | estBy root par d (ht z) z (pathOf root par z γ {z}) (treeBudget q d H (ht z))})
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {T' : ℕ}
    (hT' : (treeTau q n d H + 1) * (5 / 2 * Real.log (n / ε) + 1) ≤ T')
    (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    annAdvantage (q := q) (treeW root par) T' Q₁ Q₂ x ≤ ε := by
  have hS : TreeBigSize q d H := ⟨hq, hH, hd, hbig⟩
  have hn9 := T.treeDesign_n_ge hS
  have hn2 : 2 ≤ n := by omega
  have hn' : (9001 : ℝ) ≤ n := by exact_mod_cast hn9
  have hτ0 := T.treeDesign_tau_ge hS
  have hτpos : 0 < treeTau q n d H := by linarith
  have hℓ0 : 0 ≤ Real.log (n / ε) :=
    Real.log_nonneg ((one_le_div hε).2 (by linarith))
  have hτc : (⌈treeTau q n d H⌉₊ : ℝ) ≤ treeTau q n d H + 1 := (Nat.ceil_lt_add_one hτpos.le).le
  refine strongDesignRandomEdgeFill n q (treeW root par) (1 / ((n : ℝ) - 1)) (2 / 5) ε ⌈treeTau q n d H⌉₊
    hq hn2 treeW_nonneg (T.sum_treeW hn2) (by apply div_pos one_pos; linarith)
    (fun A hA => T.le_cutW_treeW hA) (by norm_num) (by norm_num) (Nat.ceil_pos.2 hτpos)
    (fun y => T.treeDesign_fill hq hH hd hbig hSeed _ (Nat.le_ceil _) y) hε hε1 T' ?_ ?_ Q₁ Q₂ α x
  · have e : Real.log (n / ε) / (2 / 5) + 1 = 5 / 2 * Real.log (n / ε) + 1 := by ring
    rw [e]
    exact (mul_le_mul_of_nonneg_right hτc (by linarith)).trans hT'
  · unfold randSameTimeCut
    rw [div_div_eq_mul_div, div_one]
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hX0 : 0 ≤ ((q : ℝ) + 1) / ((q : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
    have hX3 : ((q : ℝ) + 1) / ((q : ℝ) - 1) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hX9 : (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 ≤ 9 := by nlinarith
    have hlog : Real.log (35 * n / ε) = Real.log 35 + Real.log (n / ε) := by
      rw [mul_div_assoc, Real.log_mul (by norm_num) (div_pos (by linarith) hε).ne']
    have h35 : Real.log 35 ≤ 34 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 35); linarith
    have h35' : 0 ≤ Real.log 35 := Real.log_nonneg (by norm_num)
    rw [hlog]
    have hY0 : 0 ≤ (Real.log 35 + Real.log (n / ε)) * ((n : ℝ) - 1) :=
      mul_nonneg (by linarith) (by linarith)
    have h1 : 2 * (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 * (Real.log 35 + Real.log (n / ε)) * ((n : ℝ) - 1) ≤
        18 * ((34 + Real.log (n / ε)) * ((n : ℝ) - 1)) := by
      have h2 : (Real.log 35 + Real.log (n / ε)) * ((n : ℝ) - 1) ≤ (34 + Real.log (n / ε)) * ((n : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h3 := mul_le_mul_of_nonneg_right hX9 hY0
      nlinarith
    have h4 := mul_le_mul_of_nonneg_right hτ0 (by linarith : (0 : ℝ) ≤ 5 / 2 * Real.log (n / ε) + 1)
    have h5 : 0 ≤ (n : ℝ) * Real.log (n / ε) := mul_nonneg (by linarith) hℓ0
    have h6 : treeTau q n d H * (5 / 2 * Real.log (n / ε) + 1) ≤
        (treeTau q n d H + 1) * (5 / 2 * Real.log (n / ε) + 1) := by nlinarith
    nlinarith

end IsDaryTree

/-- Proof of `StrongDesignTreeSharp`. -/
theorem strongDesignTreeSharp : StrongDesignTreeSharp := by
  intro n q d H _ root par ht T hq hH hd hbig ε hε hε1 T' hT' Q₁ Q₂ α _ _ x
  exact T.treeDesign_strong hq hH hd hbig (treeDesignSeed n q d H root par ht T hq hH hd hbig) hε hε1 hT' Q₁ Q₂ α x

end StrongDesign

end
