import Designs.CutBounds.ManyCuts
import Designs.KCopies.Step2GatesToRegion.PathGapValue
import Designs.Operational.Graph
import Designs.Strong.Additive.HigherMoments.RandomEdges.BoundedDegree
import Designs.Strong.Additive.HigherMoments.RandomEdges.Cascade
import Designs.Strong.Additive.HigherMoments.RandomEdges.Middle
import Results.Constants
import Results.Strong.Additive.HigherMoments.RandomEdges.AnyGraph

/-!
# Matched reduction for random edges through the cascade lift: proofs

Proofs of `RandomEdgeMatchedLogConstCasc` and `RandomEdgeMatchedDegAnyConstCasc`
(`Results/Strong/Additive/HigherMoments/RandomEdges/AnyGraph.lean`). The middle
`matchedLog_middleK` is run at the accuracy `β = θ² / (2 (4k + 2)²)` and `randomEdgeStrongOfParallel` with `j = 1`
turns two halves of it into strong error `θ`. The lower bound on the path gap is `pathGapGe_value`.

## Main results

* `casc_beta_facts`: `0 < β ≤ θ`, `log (1/β) ≤ maKCasc k · log (1/θ)` and `(4k + 2) √(2β) = θ`.
* `middleC_pos`, `ml_div_mul_log_le_of_aFwdLe`.
* `matchedLog_of_aFwdLe`, `matchedDegAny_of_aFwdLe`: the matched reductions from the parallel 2-error in every sector.
* **`randomEdgeMatchedLogConstCasc`**: `RandomEdgeMatchedLogConstCasc`.
* **`randomEdgeMatchedDegAnyConstCasc`**: `RandomEdgeMatchedDegAnyConstCasc`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The block accuracy `θ² / (2 (4k + 2)²)` of the cascade. -/
theorem casc_beta_facts {θ : ℝ} (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (k : ℕ) :
    0 < θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2) ∧ θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2) ≤ θ ∧
      Real.log (1 / (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2))) ≤ maKCasc k * Real.log (1 / θ) ∧
      (4 * (k : ℝ) + 2) * √((2 * (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2))) ^ 1) = θ := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set a : ℝ := 4 * (k : ℝ) + 2 with ha
  have ha2 : 2 ≤ a := by rw [ha]; linarith
  have ha0 : 0 < a := by linarith
  have hb : 1 ≤ 2 * a ^ 2 := by nlinarith only [ha2]
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have h1 : θ * θ ≤ θ * 1 := mul_le_mul_of_nonneg_left (by linarith) hθ.le
    have h2 : θ * 1 ≤ θ * (2 * a ^ 2) := mul_le_mul_of_nonneg_left hb hθ.le
    rw [sq]
    exact h1.trans h2
  · have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hX : Real.log 4 ≤ Real.log (1 / θ) := by
      refine Real.log_le_log (by norm_num) ?_
      rw [le_div_iff₀ hθ]; linarith
    have hL : 0 ≤ Real.log (2 * a ^ 2) := Real.log_nonneg hb
    have h1 : Real.log (2 * a ^ 2) ≤ Real.log (2 * a ^ 2) / Real.log 4 * Real.log (1 / θ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h4]
      exact mul_le_mul_of_nonneg_left hX hL
    have h2 : Real.log (1 / (θ ^ 2 / (2 * a ^ 2))) = Real.log (2 * a ^ 2) + 2 * Real.log (1 / θ) := by
      rw [one_div_div, Real.log_div (by positivity) (by positivity), Real.log_pow, one_div, Real.log_inv]
      push_cast; ring
    rw [h2]
    unfold maKCasc
    rw [← ha]
    linarith only [h1]
  · have h : (2 * (θ ^ 2 / (2 * a ^ 2))) ^ 1 = (θ / a) ^ 2 := by
      rw [pow_one, div_pow]; field_simp
    rw [h, Real.sqrt_sq (by positivity)]
    field_simp

theorem maKCasc_nonneg (k : ℕ) : 0 ≤ maKCasc k := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hb : (1 : ℝ) ≤ 2 * (4 * (k : ℝ) + 2) ^ 2 := by nlinarith only [hk0]
  unfold maKCasc
  have h1 := div_nonneg (Real.log_nonneg hb) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
  linarith

theorem middleC_pos {q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) : 0 < middleC q k := by
  have h := (matchedLog_middleK hq hk (pathGapGe_value_pos hq) (pathGapGe_value hq k)
    (maKCasc_nonneg k)).1
  unfold middleC
  linarith

/-- **The term `(E/c) log n` is at most a multiple of `T₂`** on graphs of maximum degree at most `D`,
from the parallel errors in the sectors `p + p' ≤ 2` alone. -/
theorem ml_div_mul_log_le_of_aFwdLe {n q : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hq : 2 ≤ q) (hn : 2 ≤ n) (hconn : G.Connected) {c D : ℕ} (hc : IsMinCut G c)
    (hD : MaxDegLe G D) {T₂ : ℕ} {θ : ℝ} (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4)
    (hA : AFwdLe (iidLawW n q (reW G) T₂) 2 θ) :
    (reE G : ℝ) / c * Real.log n ≤ (16 * ((D : ℝ) + 1) + 209) * T₂ := by
  have hE := reE_pos hn hconn
  have hE0 : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (hc.bounds hconn).1
  have hT0 : (0 : ℝ) ≤ T₂ := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hEc : (reE G : ℝ) / c ≤ reE G := div_le_self hE0.le hc1
  have hEc0 : 0 ≤ (reE G : ℝ) / c := by positivity
  have hDT : 0 ≤ (D : ℝ) * T₂ := mul_nonneg hD0 hT0
  rcases hn.eq_or_lt with h2 | h3
  · subst h2
    have hT1 : (1 : ℝ) ≤ T₂ := by
      exact_mod_cast one_le_of_parErrLe hq le_rfl (reW_nonneg G) (sum_reW hE) (by linarith) (hA 2 0 (by omega))
    have hE1 : (reE G : ℝ) ≤ 1 := by
      have h1 := G.card_edgeFinset_le_card_choose_two
      rw [Fintype.card_fin, Nat.choose_self] at h1
      rw [reE_eq_card_edgeFinset]
      exact_mod_cast h1
    have hl : Real.log ((2 : ℕ) : ℝ) ≤ 1 := by
      have := Real.log_two_lt_d9
      norm_num at this ⊢
      linarith
    have hl0 : 0 ≤ Real.log ((2 : ℕ) : ℝ) := Real.log_natCast_nonneg 2
    have h5 : (reE G : ℝ) / c * Real.log ((2 : ℕ) : ℝ) ≤ 1 * 1 := mul_le_mul (hEc.trans hE1) hl hl0 one_pos.le
    linarith
  · have hln0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    rcases le_or_gt 12 (Real.log n) with h12 | h12
    · have hD' : MaxDegLe G (D + 1) := fun v => (hD v).trans (Nat.le_succ D)
      have h1 := lowDegree_lower_maxDeg hq hn hθ4 (hA 2 0 (by omega)) hD'
      push_cast at h1
      have hDp : (0 : ℝ) < 4 * ((D : ℝ) + 1) := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hDp] at h1
      have h2 : (reE G : ℝ) * (Real.log n / 4) ≤ reE G * (Real.log n - 9) :=
        mul_le_mul_of_nonneg_left (by linarith) hE0.le
      have h3 : (reE G : ℝ) / c * Real.log n ≤ reE G * Real.log n := mul_le_mul_of_nonneg_right hEc hln0
      linarith
    · obtain ⟨-, S, hS, hS', hcard⟩ := hc
      have h1 := graph_log_lower_of_parErrLe hq h3 hS hS' hcard hθ4 (hA 2 0 (by omega))
      have hL : 69 / 50 ≤ Real.log (1 / θ) := by
        have h4 : Real.log 4 ≤ Real.log (1 / θ) := by
          refine Real.log_le_log (by norm_num) ?_
          rw [le_div_iff₀ hθ]
          linarith
        have h5 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          norm_num
        have h6 := Real.log_two_gt_d9
        norm_num at h6
        linarith
      have h7 : (reE G : ℝ) / c * (69 / 50) ≤ (reE G : ℝ) / c * Real.log (1 / θ) :=
        mul_le_mul_of_nonneg_left hL hEc0
      have h8 : (reE G : ℝ) / c * Real.log n ≤ (reE G : ℝ) / c * 12 :=
        mul_le_mul_of_nonneg_left h12.le hEc0
      linarith

/-- **Matched reduction from the parallel 2-error, additive `log n`.** If `T₂` random edges have parallel error at most
`θ ≤ 1/4` in every sector `p + p' ≤ 2`, then `T ≥ 50 · middleC q k · (T₂ + (E/c) log n)` have strong `k`-error at
most `θ`. -/
theorem matchedLog_of_aFwdLe (q k : ℕ) (hq : 2 ≤ q) (hk : 2 ≤ k) (n c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (T₂ T : ℕ) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hconn : G.Connected)
    (hc : IsMinCut G c) (hA2 : AFwdLe (iidLawW n q (reW G) T₂) 2 θ)
    (hT : 50 * middleC q k * ((T₂ : ℝ) + (reE G : ℝ) / c * Real.log n) ≤ T) :
    SErrLe (iidLawW n q (reW G) T) k θ := by
  obtain ⟨hC, hmid⟩ := matchedLog_middleK hq hk (pathGapGe_value_pos hq) (pathGapGe_value hq k)
    (maKCasc_nonneg k)
  unfold middleC at hT
  set C := mlMidCK q k (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) (maKCasc k)
  obtain ⟨hc1, hcE, -⟩ := hc.bounds hconn
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (G := G) (reE_pos hn hconn)
  have hX : 1 ≤ Real.log (1 / θ) := by linarith [ma_log_four_le hθ hθ4, ma_log_four.1]
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hW : 1 ≤ (reE G : ℝ) / c := by
    rw [le_div_iff₀ hc0, one_mul]
    exact_mod_cast hcE
  have hWΛ : 0 ≤ (reE G : ℝ) / c * Real.log n := mul_nonneg (by linarith) (ma_log_n_nonneg n)
  rcases hn.eq_or_lt with h2 | h3
  · -- two sites: one gate is Haar
    subst h2
    have hT2 : (1 : ℝ) ≤ T₂ := by
      exact_mod_cast one_le_of_parErrLe hq le_rfl hw0 hw1 (by linarith) (hA2 2 0 (by omega))
    have h5 : ((1 : ℕ) : ℝ) ≤ T := by
      refine le_trans ?_ hT
      rw [Nat.cast_one]
      exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    exact mc_two_sites hw0 hw1 hθ.le (by exact_mod_cast h5)
  · have hlow : 1 / 24 * ((reE G : ℝ) / c) * Real.log (1 / θ) ≤ T₂ := by
      obtain ⟨-, A, hA, hA', hcard⟩ := hc
      exact graph_log_lower_of_parErrLe hq h3 hA hA' hcard hθ4 (hA2 2 0 (by omega))
    obtain ⟨hβ0, hβθ, hβlog, hβ⟩ := casc_beta_facts hθ hθ4 k
    set β : ℝ := θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)
    set W : ℝ := (reE G : ℝ) / c with hWdef
    set S : ℝ := (T₂ : ℝ) + W * (Real.log n + Real.log (1 / θ)) with hSdef
    have hWX : 1 ≤ W * Real.log (1 / θ) := one_le_mul_of_one_le_of_one_le hW hX
    have hT₂0 : (0 : ℝ) ≤ T₂ := Nat.cast_nonneg _
    have hSe : S = T₂ + W * Real.log n + W * Real.log (1 / θ) := by rw [hSdef]; ring
    have hS1 : 1 ≤ S := by linarith
    have hS25 : S ≤ 25 * (T₂ + W * Real.log n) := by linarith
    have hM : AFwdLe (iidLawW n q (reW G) ⌈C * S⌉₊) k β :=
      hmid n c θ β G T₂ _ hn hθ hθ4 hβ0 hβθ hβlog hconn hc.1 hc1 hcE (hA2 1 1 (by omega)) (Nat.le_ceil _)
    have h2M : 2 * (1 * ⌈C * S⌉₊) ≤ T := by
      have h1 := ma_ceil_le (le_refl (C * S)) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hS25 (by linarith : 0 ≤ C + 1)
      have h4 : ((2 * (1 * ⌈C * S⌉₊) : ℕ) : ℝ) ≤ T := by
        refine le_trans ?_ hT
        push_cast
        linarith
      exact_mod_cast h4
    have h := randomEdgeStrongOfParallel n q k (reW G) hw0 hw1 _ 1 T β le_rfl hM h2M
    rwa [hβ] at h

/-- **Matched reduction from the parallel 2-error at any bounded degree.** -/
theorem matchedDegAny_of_aFwdLe (q k D : ℕ) (hq : 2 ≤ q) (hk : 2 ≤ k) (n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (T₂ T : ℕ) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hconn : G.Connected)
    (hD : MaxDegLe G D) (hA : AFwdLe (iidLawW n q (reW G) T₂) 2 θ)
    (hT : 50 * (16 * (D : ℝ) + 226) * middleC q k * (T₂ : ℝ) ≤ T) : SErrLe (iidLawW n q (reW G) T) k θ := by
  obtain ⟨c, hc⟩ := me_exists_minCut (G := G) hn
  refine matchedLog_of_aFwdLe q k hq hk n c θ G T₂ T hn hθ hθ4 hconn hc hA (le_trans ?_ hT)
  have h := mul_le_mul_of_nonneg_left (ml_div_mul_log_le_of_aFwdLe hq hn hconn hc hD hθ hθ4 hA) (middleC_pos hq hk).le
  linarith only [h]

/-- **Matched reduction through the cascade, additive `log n`.** -/
theorem randomEdgeMatchedLogConstCasc : RandomEdgeMatchedLogConstCasc := by
  intro q k hq hk n c θ G _ T₂ T hn hθ hθ4 hconn hc hS hT
  exact (ApproxDesign.isStrongDesign_reW_iff hn hconn T k _).2
    (matchedLog_of_aFwdLe q k hq hk n c θ G T₂ T hn hθ hθ4 hconn hc
      (ApproxDesign.aFwdLe_iidLawW_of_isStrongDesign (by omega) (reW_nonneg G) hS) hT)

/-- **Matched reduction through the cascade at any bounded degree.** -/
theorem randomEdgeMatchedDegAnyConstCasc : RandomEdgeMatchedDegAnyConstCasc := by
  intro q k D hq hk n θ G _ T₂ T hn hθ hθ4 hconn hD hS hT
  exact (ApproxDesign.isStrongDesign_reW_iff hn hconn T k _).2
    (matchedDegAny_of_aFwdLe q k D hq hk n θ G T₂ T hn hθ hθ4 hconn hD
      (ApproxDesign.aFwdLe_iidLawW_of_isStrongDesign (by omega) (reW_nonneg G) hS) hT)

end StrongKDesign

end
