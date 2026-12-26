import Designs.CutBounds.CutFacts
import Designs.KCopies.Averages.TwoSites
import Designs.Model.GraphWeightStatement
import Designs.Model.RandomEdgeStatement
import Designs.Operational.Graph
import Designs.Operational.Relative
import Designs.Operational.RelativeForms
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Links
import Designs.Weak.Relative.HigherMoments.RandomEdges.CutLevels
import Results.Definitions.DesignVariants
import Results.Definitions.Laws

/-!
# Matched weak reduction from `k` to `2` with relative error: proofs

This file proves the statements of `Results/Weak/Relative/HigherMoments.lean`.

## Main results

* `weakRelLe_of_parErrLe_two`: if the 2-fold channel of `T₂` random edges has error at most `ε ≤ 1/4`, then
  `C log (2 k) (k + log (1 + log n)) T₂` random edges have weak relative error `ε` of order `k`.
* `relRandomEdgeMatchedAdd`: the same from a weak `ε`-approximate 2-design.
* `relRandomEdgeMatched`: the same for relative 2-error `ε`.
* `relIidDesignLe_of_classes`: relative error from the bounds `E / c ≤ X` and `(E / κ) log |classes G κ| ≤ X`.

**Proof idea.** The 2-design gives the same bounds on the graph as in the proof of `RandomEdgeMatchedLogLog`: `E / c`
and all `(E / κ) log |classes G κ|` are at most `256 T₂` (`X_of_design`), and `(E / c) log (1/ε)` is at most `24 T₂`
(`graph_log_lower_of_parErrLe`). By `lawScales_reW` the edge law then has about `log log n` scales with the time bound
`16 · 256 T₂`, and `relIidDesignLe_of_scales` gives the relative error. The number of copies enters through the smallest
rate, which costs `(E / c) k log (2 k)` gates, and through the scales, which cost `log (2 k) log log n` times the time
bound. This is the sum `log (2 k) (k + log (1 + log n))`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign SetChain ScaleChain

/-- There is `J` with `2 ^ J` between `x` and `2 x` for `x = 1 + log n`, and `J + 1 ≤ 4 (1 + log x)`. -/
theorem exists_scale_count (n : ℕ) : ∃ J : ℕ, 1 + Real.log n ≤ 2 ^ J ∧ (2 : ℝ) ^ J ≤ 2 * (1 + Real.log n) ∧
    (J : ℝ) + 1 ≤ 4 * (1 + Real.log (1 + Real.log n)) := by
  have hx : 1 ≤ 1 + Real.log n := by linarith [Real.log_natCast_nonneg n]
  obtain ⟨m, h1, h2⟩ := exists_nat_pow_near hx one_lt_two
  refine ⟨m + 1, h2.le, by rw [pow_succ]; linarith, ?_⟩
  have h3 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h3
  have h4 := Real.log_two_gt_d9
  have h5 : (m : ℝ) * (1 / 2) ≤ m * Real.log 2 := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)
  have h6 := Real.log_nonneg hx
  push_cast
  linarith

/-- **Relative error from the edge cuts.** Let `c` be a lower bound on all cuts of `G`, and let `X` bound `E / c` and
`(E / κ) log |classes G κ|` for all `κ ≥ c`. Then `C (X log (2 k) (k + log (1 + log n)) + (E / c) log (1 / ε))` random
edges have relative error `ε` for every `t ≤ k`. The constant `C` depends on `q` only. The hypotheses on the graph are
those of `ScaleChain.engine_decay`. -/
theorem relIidDesignLe_of_classes {q : ℕ} (hq : 2 ≤ q) : ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℕ) (ε X : ℝ) (T : ℕ), 1 ≤ k → 2 ≤ n →
      G.Connected → 1 ≤ c →
      (∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → c ≤ (bd G A).card) → c * n ≤ 2 * G.edgeFinset.card →
      (∀ κ : ℕ, c ≤ κ → κ ≤ G.edgeFinset.card → (G.edgeFinset.card : ℝ) / κ * Real.log (classes G κ).card ≤ X) →
      (G.edgeFinset.card : ℝ) / c ≤ X → 0 < ε → ε ≤ 1 →
      C * (X * (Real.log (2 * k) * (k + Real.log (1 + Real.log n))) +
        (G.edgeFinset.card : ℝ) / c * Real.log (1 / ε)) ≤ T →
      ∀ t ≤ k, RelIidDesignLe q t (reW G) T ε := by
  have hlq0 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  refine ⟨11 * 10 ^ 10 * (4 * Real.log q + 64), mul_pos (by norm_num) (by linarith only [hlq0]),
    fun k n G _ c ε X T hk hn hconn hc1 hcut hcn hX hXc hε hε1 hT t ht => ?_⟩
  rw [← reE_eq_card_edgeFinset] at hcn hX hXc hT
  obtain ⟨J, hJ, hJ', hJ1⟩ := exists_scale_count n
  have hscales := lawScales_reW hn hconn hc1 hcut hcn hX hXc hJ hJ'
  refine relIidDesignLe_of_scales hq hk (by omega) hε hε1 hscales (le_trans ?_ hT) ht
  have hE0 : (0 : ℝ) ≤ (reE G : ℝ) / c := by positivity
  have hX0 : 0 ≤ X := hE0.trans hXc
  have h1 : ((J : ℝ) + 1) * (16 * X) ≤ 64 * (X * (1 + Real.log (1 + Real.log n))) := by
    have := mul_le_mul_of_nonneg_right hJ1 (by linarith : 0 ≤ 16 * X)
    linarith
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  have h2 : ∀ a : ℝ, a / (((2 ^ 0 * c : ℕ) : ℝ) / (4 * reE G)) = 4 * ((reE G : ℝ) / c * a) := by
    intro a
    rw [pow_zero, one_mul, div_div_eq_mul_div]
    ring
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL0 : 0 ≤ Real.log (2 * k) := (log_two_mul_pos hk).le
  have hy : 0 ≤ Real.log (1 + Real.log n) :=
    Real.log_nonneg (le_add_of_nonneg_right (Real.log_natCast_nonneg n))
  -- the three terms of the count
  have h3 : (reE G : ℝ) / c * (Real.log q * (k * min (Real.log (2 * k)) n)) ≤
      X * (Real.log q * (k * Real.log (2 * k))) :=
    mul_le_mul hXc (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hk0) hlq0)
      (mul_nonneg hlq0 (mul_min_log_nonneg k n)) hX0
  have h4 := mul_le_mul_of_nonneg_left h1 hL0
  have hW : 0 ≤ (reE G : ℝ) / c * Real.log (1 / ε) := mul_nonneg hE0 hl
  have h5 := mul_nonneg hlq0 hW
  have hXL : 0 ≤ X * Real.log (2 * k) := mul_nonneg hX0 hL0
  have h6 := mul_nonneg hlq0 (mul_nonneg hXL hy)
  have h7 := mul_nonneg hXL (sub_nonneg.2 hk1)
  rw [h2, h2]
  generalize (reE G : ℝ) / c * (Real.log q * (k * min (Real.log (2 * k)) n)) = A at *
  generalize (reE G : ℝ) / c * Real.log (1 / ε) = W at *
  generalize Real.log (2 * k) * (((J : ℝ) + 1) * (16 * X)) = B at *
  generalize Real.log (1 + Real.log n) = y at *
  have h8 : 4 * A + B + 4 * W ≤ (4 * Real.log q + 64) * (X * (Real.log (2 * k) * (k + y)) + W) := by
    linarith only [h3, h4, h5, h6, h7, hW]
  calc _ ≤ 11 * 10 ^ 10 * ((4 * Real.log q + 64) * (X * (Real.log (2 * k) * (k + y)) + W)) :=
        mul_le_mul_of_nonneg_left h8 (by norm_num)
    _ = _ := by ring

/-- On two sites every circuit with at least two gates has relative error `0`. -/
theorem relIidDesignLe_two {q t : ℕ} {w : Edge 2 → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T : ℕ} (hT : 2 ≤ T)
    {ε : ℝ} (hε : 0 ≤ ε) : RelIidDesignLe q t w T ε := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hT
  rw [show 2 + b = 1 + (b + 1) by omega]
  refine relIidDesignLe_of_hsN hw0 hw1 hε fun s hs Y _ => ?_
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨b, rfl⟩]
  have h : annChanW t 0 (Fin t → Reg 2 q) w (m + 1) Y = haarCE t 0 _ Y := by
    rw [annChanW_succ, avgGateCEw_apply]
    simp only [gateCE_two, ← Finset.sum_smul, ← Complex.ofReal_sum, hw1, Complex.ofReal_one, one_smul]
    exact haarCE_annChanW t 0 _ w hw1 m Y
  rw [h]
  exact le_mul_of_one_le_left (hsN_nonneg _) (by linarith)

/-- **From the error of the 2-fold channel to relative `k`-error.** If `T₂` random edges have parallel error at most
`ε ≤ 1/4` in the sector `(2, 0)`, then `T ≥ C log (2 k) (k + log (1 + log n)) T₂` have weak relative error `ε` of
order `k`. The constant `C` depends on `q` only. -/
theorem weakRelLe_of_parErrLe_two {q : ℕ} (hq : 2 ≤ q) : ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      1 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 / 4 → G.Connected → ParErrLe (iidLawW n q (reW G) T₂) 2 0 ε →
      C * (Real.log (2 * k) * (k + Real.log (1 + Real.log n))) * T₂ ≤ T →
      WeakRelLe (iidLawW n q (reW G) T) k ε := by
  obtain ⟨C, hC, H⟩ := relIidDesignLe_of_classes hq
  refine ⟨304 * C + 4, by positivity, fun k n ε G _ T₂ T hk hn hε hε4 hconn h₂ hT => ?_⟩
  refine (forall_relIidDesignLe_iff_weakRelLe (q := q) (reW G) T k ε).1 ?_
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (G := G) (reE_pos hn hconn)
  have hT2 : (1 : ℝ) ≤ T₂ := by exact_mod_cast one_le_of_parErrLe hq hn hw0 hw1 (by linarith) h₂
  have hℓ : 0 ≤ Real.log (1 + Real.log n) := Real.log_nonneg (by linarith [Real.log_natCast_nonneg n])
  have hz : 1 / 2 ≤ Real.log (2 * k) * (k + Real.log (1 + Real.log n)) := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 := mul_le_mul (log_two_le_log_two_mul hk) (by linarith only [hk1, hℓ] : 1 ≤ k + Real.log (1 + Real.log n))
      zero_le_one (log_two_mul_pos hk).le
    linarith only [h1, Real.log_two_gt_d9]
  have hCz : 2 ≤ (304 * C + 4) * (Real.log (2 * k) * (k + Real.log (1 + Real.log n))) := by
    have h1 := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 304 * C + 4)
    linarith only [h1, hC]
  rcases hn.eq_or_lt with rfl | h3
  · -- two sites: one gate is Haar
    intro t _
    refine relIidDesignLe_two hw0 hw1 ?_ hε.le
    have h2 : (2 : ℝ) ≤ T := (hCz.trans (le_mul_of_one_le_right (zero_le_two.trans hCz) hT2)).trans hT
    exact_mod_cast h2
  · obtain ⟨c, hc⟩ := me_exists_minCut (G := G) hn
    obtain ⟨hc1, hcut, hcn⟩ := cut_facts hn hconn hc
    obtain ⟨hXc, hX⟩ := X_of_design hq h3 hconn hc hc1 (parErrLe_mono h₂ hε4)
    obtain ⟨-, A, hA, hA', hcard⟩ := id hc
    have h4 := graph_log_lower_of_parErrLe hq h3 hA hA' hcard hε4 h₂
    rw [reE_eq_card_edgeFinset] at h4
    refine H k n G c ε (256 * T₂) T hk hn hconn hc1 hcut hcn hX hXc hε (by linarith) (le_trans ?_ hT)
    have h5 : (G.edgeFinset.card : ℝ) / c * Real.log (1 / ε) ≤ 24 * T₂ := by linarith
    generalize Real.log (2 * k) * (k + Real.log (1 + Real.log n)) = z at *
    have h6 : (T₂ : ℝ) ≤ 2 * (z * T₂) := by
      have h7 := mul_le_mul_of_nonneg_right hz (zero_le_one.trans hT2)
      linarith only [h7]
    have h7 : 256 * (T₂ : ℝ) * z + (G.edgeFinset.card : ℝ) / c * Real.log (1 / ε) ≤ 304 * (z * T₂) := by
      linarith only [h5, h6]
    have h8 := mul_le_mul_of_nonneg_left h7 hC.le
    linarith only [h8, h6, hT2]

/-- **From additive 2-error to relative `k`-error**: the proof of `RelRandomEdgeMatchedAdd`. -/
theorem relRandomEdgeMatchedAdd : RelRandomEdgeMatchedAdd := by
  intro q hq
  obtain ⟨C, hC, H⟩ := weakRelLe_of_parErrLe_two hq
  refine ⟨C, hC, fun k n ε G _ T₂ T hk hn hε hε4 hconn h₂ hT => ?_⟩
  exact (isRelativeDesign_randomEdgeLaw_iff (by omega) (reW_nonneg G) (sum_reW (reE_pos hn hconn)) T k ε).2
    (H k n ε G T₂ T hk hn hε hε4 hconn
      (ApproxDesign.parErrLe_iidLawW_of_isWeakDesign (by omega) (reW_nonneg G) h₂) hT)

/-- Relative `r`-error `ε` of random gates bounds the weak additive `r`-error. -/
theorem parErrLe_of_relIidDesignLe {n q r T : ℕ} (hq : 1 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) {ε : ℝ} (hε : 0 ≤ ε) (h : RelIidDesignLe q r w T ε) : ParErrLe (iidLawW n q w T) r 0 ε := by
  have := nonempty_reg (n := n) (q := q) hq
  refine parErrLe_of_wordErrLe (wordErrLe_iidLawW_of_choi_lower hw0 hw1 T true (parWord r 0) (fun j => ?_) hε h.1)
  have hj : parWord r 0 j = Query.fwd := Fin.append_left (fun _ : Fin r => Query.fwd) (fun _ : Fin 0 => Query.conj) j
  rw [hj]
  rfl

/-- **Matched weak reduction with relative error**: the proof of `RelRandomEdgeMatched`. -/
theorem relRandomEdgeMatched : RelRandomEdgeMatched := by
  intro q hq
  obtain ⟨C, hC, H⟩ := weakRelLe_of_parErrLe_two hq
  refine ⟨C, hC, fun k n ε G _ T₂ T hk hn hε hε4 hconn h₂ hT => ?_⟩
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (G := G) (reE_pos hn hconn)
  have h₂' := (isRelativeDesign_randomEdgeLaw_iff (by omega) hw0 hw1 T₂ 2 ε).1 h₂
  exact (isRelativeDesign_randomEdgeLaw_iff (by omega) hw0 hw1 T k ε).2
    (H k n ε G T₂ T hk hn hε hε4 hconn (parErrLe_of_relIidDesignLe (by omega) hw0 hw1 hε.le
      ((forall_relIidDesignLe_iff_weakRelLe (q := q) (reW G) T₂ 2 ε).2 h₂' 2 le_rfl)) hT)

end StrongKDesign

end
