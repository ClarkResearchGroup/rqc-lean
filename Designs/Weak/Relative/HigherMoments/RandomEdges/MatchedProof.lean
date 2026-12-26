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
  `C k log (2 k) (1 + log (1 + log n)) T₂` random edges have weak relative error `ε` of order `k`.
* `relRandomEdgeMatchedAdd`: the same from a weak `ε`-approximate 2-design.
* `relRandomEdgeMatched`: the same for relative 2-error `ε`.
* `relIidDesignLe_of_classes`: relative error from the bounds `E / c ≤ X` and `(E / κ) log |classes G κ| ≤ X`.

**Proof idea.** The 2-design gives the same bounds on the graph as in the proof of `RandomEdgeMatchedLogLog`: `E / c`
and all `(E / κ) log |classes G κ|` are at most `256 T₂` (`X_of_design`), and `(E / c) log (1/ε)` is at most `24 T₂`
(`graph_log_lower_of_parErrLe`). By `lawScales_reW` the edge law then has about `log log n` scales with the time bound
`16 · 256 T₂`, and `relIidDesignLe_of_scales` with the start constants `κ = relKappa q k`, `N₁ = n` gives the relative
error. The factor `k log (2 k)` is the order of `log κ`.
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
`(E / κ) log |classes G κ|` for all `κ ≥ c`. Then `C (k log (2 k) X (1 + log (1 + log n)) + (E / c) log (1 / ε))` random
edges have relative error `ε` for every `t ≤ k`. The constant `C` depends on `q` only. The hypotheses on the graph are
those of `ScaleChain.engine_decay_explicit`. -/
theorem relIidDesignLe_of_classes {q : ℕ} (hq : 2 ≤ q) : ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℕ) (ε X : ℝ) (T : ℕ), 1 ≤ k → 2 ≤ n →
      G.Connected → 1 ≤ c →
      (∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → c ≤ (bd G A).card) → c * n ≤ 2 * G.edgeFinset.card →
      (∀ κ : ℕ, c ≤ κ → κ ≤ G.edgeFinset.card → (G.edgeFinset.card : ℝ) / κ * Real.log (classes G κ).card ≤ X) →
      (G.edgeFinset.card : ℝ) / c ≤ X → 0 < ε → ε ≤ 1 →
      C * (k * Real.log (2 * k) * (X * (1 + Real.log (1 + Real.log n))) +
        (G.edgeFinset.card : ℝ) / c * Real.log (1 / ε)) ≤ T →
      ∀ t ≤ k, RelIidDesignLe q t (reW G) T ε := by
  obtain ⟨b, hb⟩ : ∃ b, b = 36 + 5 * (Real.log q / Real.log 2) := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by
    have : 0 ≤ Real.log q / Real.log 2 := div_nonneg (Real.log_natCast_nonneg q) (Real.log_nonneg one_le_two)
    linarith only [hb, this]
  refine ⟨64 * 3010000000 * b, by positivity, fun k n G _ c ε X T hk hn hconn hc1 hcut hcn hX hXc hε hε1 hT t ht => ?_⟩
  rw [← reE_eq_card_edgeFinset] at hcn hX hXc hT
  obtain ⟨J, hJ, hJ', hJ1⟩ := exists_scale_count n
  have hscales := lawScales_reW hn hconn hc1 hcut hcn hX hXc hJ hJ'
  refine relIidDesignLe_of_scales hq hk (by omega) hε hε1 (startConst_relKappa (by omega) k n) hscales.toRateScales
    (fun _ _ => rfl) hscales (le_trans ?_ hT) ht
  have hE0 : (0 : ℝ) ≤ (reE G : ℝ) / c := by positivity
  have hX0 : 0 ≤ X := hE0.trans hXc
  have h1 : ((J : ℝ) + 1) * (16 * X) ≤ 64 * (X * (1 + Real.log (1 + Real.log n))) := by
    have := mul_le_mul_of_nonneg_right hJ1 (by linarith : 0 ≤ 16 * X)
    linarith
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  have h2 : Real.log (1 / ε) / (((2 ^ 0 * c : ℕ) : ℝ) / (4 * reE G)) = 4 * ((reE G : ℝ) / c * Real.log (1 / ε)) := by
    rw [pow_zero, one_mul, div_div_eq_mul_div]
    ring
  -- `1 + log κ + (1 + log q) k ≤ b k log (2 k)`
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3 : 1 + Real.log (relKappa q k) + (1 + Real.log q) * k ≤ b * (k * Real.log (2 * k)) := by
    have h4 := relKappa_log_le hq hk
    have h5 := mul_le_mul_of_nonneg_left (log_two_le_log_two_mul hk) hk0
    have h6 := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hk0
    have h7 := mul_le_mul_of_nonneg_left h5 (div_nonneg (Real.log_natCast_nonneg q) (Real.log_nonneg one_le_two))
    have h8 : Real.log q / Real.log 2 * (k * Real.log 2) = Real.log q * k := by field_simp
    rw [hb]
    linarith only [h4, h5, h6, h7, h8, hk0]
  have hkL : 0 ≤ k * Real.log (2 * k) :=
    mul_nonneg hk0 ((Real.log_nonneg one_le_two).trans (log_two_le_log_two_mul hk))
  have h7 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ ((J : ℝ) + 1) * (16 * X))
  have h8 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (zero_le_one.trans hb1) hkL)
  have h9 : 4 * ((reE G : ℝ) / c * Real.log (1 / ε)) ≤ 64 * b * ((reE G : ℝ) / c * Real.log (1 / ε)) :=
    mul_le_mul_of_nonneg_right (by linarith only [hb1]) (mul_nonneg hE0 hl)
  rw [h2, show 64 * 3010000000 * b * (k * Real.log (2 * k) * (X * (1 + Real.log (1 + Real.log n))) +
    (reE G : ℝ) / c * Real.log (1 / ε)) =
    3010000000 * (b * (k * Real.log (2 * k)) * (64 * (X * (1 + Real.log (1 + Real.log n)))) +
      64 * b * ((reE G : ℝ) / c * Real.log (1 / ε))) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  linarith only [h7, h8, h9]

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
`ε ≤ 1/4` in the sector `(2, 0)`, then `T ≥ C k log (2 k) (1 + log (1 + log n)) T₂` have weak relative error `ε` of
order `k`. The constant `C` depends on `q` only. -/
theorem weakRelLe_of_parErrLe_two {q : ℕ} (hq : 2 ≤ q) : ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      1 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 / 4 → G.Connected → ParErrLe (iidLawW n q (reW G) T₂) 2 0 ε →
      C * (k * Real.log (2 * k)) * (1 + Real.log (1 + Real.log n)) * T₂ ≤ T →
      WeakRelLe (iidLawW n q (reW G) T) k ε := by
  obtain ⟨C, hC, H⟩ := relIidDesignLe_of_classes hq
  refine ⟨304 * C + 4, by positivity, fun k n ε G _ T₂ T hk hn hε hε4 hconn h₂ hT => ?_⟩
  refine (forall_relIidDesignLe_iff_weakRelLe (q := q) (reW G) T k ε).1 ?_
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (G := G) (reE_pos hn hconn)
  have hT2 : (1 : ℝ) ≤ T₂ := by exact_mod_cast one_le_of_parErrLe hq hn hw0 hw1 (by linarith) h₂
  have hℓ : 0 ≤ Real.log (1 + Real.log n) := Real.log_nonneg (by linarith [Real.log_natCast_nonneg n])
  have hkL : 1 / 2 ≤ k * Real.log (2 * k) := by
    have h1 := mul_le_mul (by exact_mod_cast hk : (1 : ℝ) ≤ k) (log_two_le_log_two_mul hk)
      (Real.log_nonneg one_le_two) (Nat.cast_nonneg k)
    linarith only [h1, Real.log_two_gt_d9]
  rcases hn.eq_or_lt with rfl | h3
  · -- two sites: one gate is Haar
    intro t _
    refine relIidDesignLe_two hw0 hw1 ?_ hε.le
    have h1 : 1 ≤ (1 + Real.log (1 + Real.log (2 : ℕ))) * T₂ := one_le_mul_of_one_le_of_one_le (by linarith) hT2
    have h2 : (2 : ℝ) ≤ T := by
      refine le_trans ?_ hT
      rw [mul_assoc]
      have h3 := mul_le_mul_of_nonneg_left hkL (by positivity : 0 ≤ 304 * C + 4)
      have h4 : 2 ≤ (304 * C + 4) * (k * Real.log (2 * k)) := by linarith only [h3, hC]
      exact h4.trans (le_mul_of_one_le_right (zero_le_two.trans h4) h1)
    exact_mod_cast h2
  · obtain ⟨c, hc⟩ := me_exists_minCut (G := G) hn
    obtain ⟨hc1, hcut, hcn⟩ := cut_facts hn hconn hc
    obtain ⟨hXc, hX⟩ := X_of_design hq h3 hconn hc hc1 (parErrLe_mono h₂ hε4)
    obtain ⟨-, A, hA, hA', hcard⟩ := id hc
    have h4 := graph_log_lower_of_parErrLe hq h3 hA hA' hcard hε4 h₂
    rw [reE_eq_card_edgeFinset] at h4
    refine H k n G c ε (256 * T₂) T hk hn hconn hc1 hcut hcn hX hXc hε (by linarith) (le_trans ?_ hT)
    have h5 : (G.edgeFinset.card : ℝ) / c * Real.log (1 / ε) ≤ 24 * T₂ := by linarith
    generalize k * Real.log (2 * k) = z at *
    generalize Real.log (1 + Real.log n) = y at *
    have h6 : (T₂ : ℝ) ≤ 2 * (z * ((1 + y) * T₂)) := by
      have h7 : (T₂ : ℝ) ≤ (1 + y) * T₂ := le_mul_of_one_le_left (by linarith only [hT2]) (by linarith only [hℓ])
      have h8 := mul_le_mul_of_nonneg_right hkL (by linarith only [h7, hT2] : 0 ≤ (1 + y) * (T₂ : ℝ))
      linarith only [h7, h8]
    have h7 : z * (256 * (T₂ : ℝ) * (1 + y)) + (G.edgeFinset.card : ℝ) / c * Real.log (1 / ε) ≤
        304 * (z * ((1 + y) * T₂)) := by linarith only [h5, h6]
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
