import Designs.ApproxDesign.StrongMono
import Designs.LowerBounds.RelativeInK.BoundaryProof
import Designs.Weak.Relative.HigherMoments.RandomEdges.MatchedCut

/-!
# Random gates: the exact order of the number of gates

The statement `RelRandomEdgeOrder` is in `Results/Weak/Relative/HigherMomentsBoundary.lean`.

## Main results

* `log_div_le_of_isRelativeDesign`: if `T` random gates form a weak `2`-design with relative error `ε ≤ 1/2`, then
  `log (1/ε) / cutW w A ≤ 4 T`.
* **`relRandomEdgeOrder : RelRandomEdgeOrder`**.

**Proof idea.** The upper bound is `relRandomEdgeBoundary`; there `(log n) / h` is at most `k / h`. In the lower bound
the term `k / h` is `relRandomEdgeBoundaryLower` for the set that attains `h`. For `ε ≤ 1/2` the circuit is a weak
`2`-design with additive error `ε / 2`, and this gives the term `log (1/ε) / c`. For `ε > 1/2` this term is at most
`2 k / h`, because `h ≤ 2 c`.
-/

noncomputable section

namespace StrongKDesign.RelativeOrder

open StrongDesign

variable {n q : ℕ}

/-- If `T` random gates on `n ≥ 3` sites form a weak `2`-design with relative error `ε ≤ 1/2`, then
`log (1/ε) / cutW w A ≤ 4 T` for every nonempty proper set `A` with `cutW w A > 0`. -/
theorem log_div_le_of_isRelativeDesign (hq : 2 ≤ q) (hn : 3 ≤ n) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) {T : ℕ} {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (h : ApproxDesign.IsRelativeDesign (ApproxDesign.randomEdgeLaw q w T) 2 ε) {A : Finset (Fin n)} (hA : A.Nonempty)
    (hA' : A ≠ Finset.univ) (hc : 0 < cutW w A) : Real.log (1 / ε) / cutW w A ≤ 4 * T := by
  rw [div_le_iff₀ hc]
  refine le_trans ?_ (log_le_of_isWeakDesign hq hn hw0 hw1 (by linarith only [hε2]) h.isWeakDesign hA hA')
  exact Real.log_le_log (by positivity)
    (one_div_le_one_div_of_le (by positivity) (by linarith only [hε]))

/-- The proof of `RelRandomEdgeOrder`. -/
theorem relRandomEdgeOrder : RelRandomEdgeOrder := by
  obtain ⟨a, ha, k₀, hlow⟩ := relRandomEdgeBoundaryLower
  refine ⟨(3 / a + 4)⁻¹, by positivity, max k₀ 2, ?_⟩
  intro q hq
  have hq0 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  refine ⟨4 * 10 ^ 6 * Real.log q, by positivity, ?_⟩
  intro n k w c h ε hn hk hnk hkn hw0 hw1 hε hε1 hc hcmin hhmin
  obtain ⟨hk0, hk2⟩ := max_le_iff.1 hk
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hcap : ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → 1 / 2 ≤ cutCap k A :=
    fun A hA hA' => half_le_cutCap (by omega) hA hA'
  have hcA : ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → c ≤ cutW w A :=
    fun A hA hA' => hcmin.2 ⟨A, hA, hA', rfl⟩
  have hhA : ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → h * cutCap k A ≤ cutW w A := fun A hA hA' =>
    (le_div_iff₀ (by linarith only [hcap A hA hA'])).1 (hhmin.2 ⟨A, hA, hA', rfl⟩)
  obtain ⟨⟨S, hS, hS', hcS⟩, -⟩ := hcmin
  obtain ⟨⟨B, hB, hB', hhB⟩, -⟩ := hhmin
  have hB0 : 0 < cutCap k B := by linarith only [hcap B hB hB']
  have hh : 0 < h := hhB ▸ div_pos (hc.trans_le (hcA B hB hB')) hB0
  have hV0 : 0 ≤ Real.log (1 / ε) / c := div_nonneg (Real.log_nonneg (by rwa [one_le_div hε])) hc.le
  refine ⟨fun T hT => ?_, fun T hD => ?_⟩
  · refine relRandomEdgeBoundary q n k T w c h ε hq (by omega) (by omega) hkn hε hε1 hc
      (isCutBoundE_of_cutW hw0 hw1 hc.le hcA) hh hhA (le_trans ?_ hT)
    have h1 : (k + Real.log n) / h ≤ 2 * (k / h) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hnk]) hh.le
    have h2 := mul_le_mul_of_nonneg_left h1 hq0.le
    have h3 := mul_nonneg hq0.le hV0
    linarith only [h2, h3]
  · -- the term `k / h`
    have hU : k / h ≤ 1 / a * T := by
      have h1 := hlow n q k T w B ε hq hn hk0 ((Nat.pow_le_pow_right (by omega) (by norm_num)).trans hkn) hw0 hw1 hε
        hε1 hD
      have h2 : cutW w B = h * cutCap k B := by rw [hhB, div_mul_cancel₀ _ hB0.ne']
      rw [h2] at h1
      have h3 : a * k ≤ h * T := le_of_mul_le_mul_right (by linarith only [h1]) hB0
      rw [div_le_iff₀ hh, one_div, mul_assoc, inv_mul_eq_div, le_div_iff₀ ha]
      linarith only [h3]
    have hT0 : 0 ≤ 1 / a * (T : ℝ) := by positivity
    -- the term `log (1/ε) / c`
    have hV : Real.log (1 / ε) / c ≤ 2 * (1 / a * T) + 4 * T := by
      rcases le_or_gt ε (1 / 2) with hε2 | hε2
      · have h1 := log_div_le_of_isRelativeDesign hq hn hw0 hw1 hε hε2 (hD.of_le hk2) hS hS' (hcS ▸ hc)
        rw [← hcS] at h1
        linarith only [h1, hT0]
      · have h1 : Real.log (1 / ε) ≤ 1 := by
          have h2 : 1 / ε ≤ 2 := by
            rw [div_le_iff₀ hε]
            linarith only [hε2]
          have h3 := Real.log_le_sub_one_of_pos (one_div_pos.2 hε)
          linarith only [h2, h3]
        have h2 : h ≤ 2 * c := by
          have h3 := mul_le_mul_of_nonneg_left (hcap S hS hS') hh.le
          linarith only [h3, hhA S hS hS', hcS]
        have h3 : Real.log (1 / ε) / c ≤ 2 * (k / h) := by
          rw [← mul_div_assoc, div_le_div_iff₀ hc hh]
          calc Real.log (1 / ε) * h ≤ 1 * h := mul_le_mul_of_nonneg_right h1 hh.le
            _ ≤ 1 * (2 * c) := by linarith only [h2]
            _ ≤ k * (2 * c) := mul_le_mul_of_nonneg_right hkR (by positivity)
            _ = 2 * k * c := by ring
        have hT1 : (0 : ℝ) ≤ T := T.cast_nonneg
        linarith only [h3, hU, hT1]
    rw [inv_mul_le_iff₀ (by positivity)]
    have h1 : (3 / a + 4) * (T : ℝ) = 3 * (1 / a * T) + 4 * T := by ring
    linarith only [hU, hV, h1]

end StrongKDesign.RelativeOrder

end
