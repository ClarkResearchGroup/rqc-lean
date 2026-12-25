import Designs.Strong.Additive.SecondMoments.RandomEdges.CutBoundary
import Designs.Strong.Additive.SecondMoments.RandomEdges.Volume
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.PathConstants

/-!
# The case `k = 2` for random gates drawn from `w`

`T` gates on i.i.d. ordered pairs of distinct sites drawn from a probability vector `w`, each Haar on `U(q²)`, have
law `iidLawW n q w T`. `StrongDesign` bounds the measurable error of this ensemble. This file transfers such bounds to the
error notions of `Designs/Model/ErrorStatement.lean` at `k = 2`: the four arguments of `Designs/Model/TwoCopies.lean` only rewrite the outcome probabilities,
so they hold for any ensemble `μ` (`k2w_wordErrLe_two`, `k2w_sErrLe_two`, `k2w_parErrLe11`, with the measurable error of
`μ` as `K2wMeasErrLe`). The version with a sparsest-cut constant (`k2_iidLawW`) is in
`Misc/Designs/StrongKDesign/RandomEdge/Exp/IidK2W.lean`.

## Main results

* `k2_iidLawW_min`: `s_2(iidLawW n q w T) ≤ ε` and the `(1,1)` sector of `iidLawW n q w T` has error at most `ε` after
  `T ≥ (34/c) log (2n/ε)` gates, if `c > 0` and every non-absorbed `A` has `c min(|A|, n − |A|) ≤ cutW w A`
  (`StrongDesign.annAdvantage_le_of_cutW_min`).
* `k2_iidLawW_deg`: the same for `w` sampling the edges of a connected graph of maximum degree `d < q² + 1`, from
  the threshold of `StrongDesignRandomEdgeVol` with the volume bound `Ω = omegaDeg λ d` of `omegaDegree` (no sparsest
  cut).
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The measurable error of an ensemble: every two-query comb, of any query types, has error at most `ε`. -/
def K2wMeasErrLe (μ : Avg n q) (ε : ℝ) : Prop :=
  ∀ (Q₁ Q₂ : Query) (α κ Ω : Type) [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype Ω]
    (c : Comb n q α κ Ω),
    tv (fun o => μ fun U => combProb Q₁ Q₂ c U o) (fun o => haarLaw fun U => combProb Q₁ Q₂ c U o) ≤ ε

theorem k2w_wordErrLe_two {μ : Avg n q} {ε : ℝ} (h : K2wMeasErrLe μ ε) (w : Word 2) :
    WordErrLe μ w ε := by
  intro α κ Ω _ _ _ _ _ c
  have h1 := h (w 0) (w 1) α κ Ω (toComb c)
  simp_rw [combProb_toComb] at h1
  exact h1

theorem k2w_sErrLe_two {μ : Avg n q} (hμ : UnitarySupp μ) {ε : ℝ} (h : K2wMeasErrLe μ ε) :
    SErrLe μ 2 ε := by
  intro r hr w
  have h2 := k2w_wordErrLe_two h
  interval_cases r
  · exact wordErrLe_of_snoc hμ .fwd (wordErrLe_of_snoc hμ .fwd (h2 _))
  · exact wordErrLe_of_snoc hμ .fwd (h2 _)
  · exact h2 w

theorem k2w_parErrLe11 {μ : Avg n q} {ε : ℝ} (h : K2wMeasErrLe μ ε) : ParErrLe μ 1 1 ε := by
  intro α Ω _ _ _ t
  have h1 := h .fwd .conj (Reg n q × α) Unit Ω (parComb t)
  simp_rw [combProb_parComb] at h1
  exact h1

/-- **The case `k = 2` from the cut weights.** If `c min(|A|, n − |A|) ≤ cutW w A` on every non-absorbed `A`,
`c > 0`, then after `T ≥ (34/c) log (2n/ε)` gates the law has strong 2-error at most `ε` and `(1,1)`-sector error at
most `ε`. -/
theorem k2_iidLawW_min (hq : 2 ≤ q) (hn : 2 ≤ n) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {c : ℝ} (hc : 0 < c)
    (hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → c * (min A.card (n - A.card) : ℕ) ≤ cutW w A)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) {T : ℕ} (hT : 34 / c * Real.log (2 * n / ε) ≤ T) :
    SErrLe (iidLawW n q w T) 2 ε ∧ ParErrLe (iidLawW n q w T) 1 1 ε := by
  have : NeZero q := ⟨by omega⟩
  have hm : K2wMeasErrLe (iidLawW n q w T) ε := by
    intro Q₁ Q₂ α κ Ω _ _ _ _ _ c'
    exact annMeasErr_le_of_annAdvantage w T Q₁ Q₂
      (fun α _ _ x => annAdvantage_le_of_cutW_min hq hn w hw0 hw1 hc hcut h0 h1 T hT Q₁ Q₂ x) c'
  exact ⟨k2w_sErrLe_two (unitarySupp_iidLawW w T) hm, k2w_parErrLe11 hm⟩

/-- **The case `k = 2` for i.i.d. gates on the edges of a bounded-degree graph.** If `w` samples the edges of a
connected graph `G` of maximum degree `d` (`IsSampling`), with `w_min ≤ w(x, y) + w(y, x)` on every edge and
`d − 1 < λ < q²`, then after `T` gates, `T` at least the threshold of `StrongDesignRandomEdgeVol` at
`Ω = omegaDeg λ d` (a volume bound by `omegaDegree`), the law has
strong 2-error at most `ε` and `(1,1)`-sector error at most `ε`. -/
theorem k2_iidLawW_deg (hq : 2 ≤ q) (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) {w : Edge n → ℝ} (hw : IsSampling G w) {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d)
    {lam wmin : ℝ} (hl1 : 1 ≤ lam) (hl2 : (d : ℝ) - 1 < lam) (hl3 : lam < (q : ℝ) ^ 2) (hwm : 0 < wmin)
    (hwe : ∀ e : Edge n, G.Adj e.1.1 e.1.2 → wmin ≤ w e + w (edgeSwap e))
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) {T : ℕ}
    (hT : ⌈max (((G.diam : ℝ) * Real.log lam + 2 * Real.log (omegaDeg lam d) + Real.log ((n : ℝ) / ε)) /
        (cU q lam * kappaB q lam wmin (omegaDeg lam d))) (randSameTimeCut n q wmin ε)⌉₊ ≤ T) :
    SErrLe (iidLawW n q w T) 2 ε ∧ ParErrLe (iidLawW n q w T) 1 1 ε := by
  have : NeZero q := ⟨by omega⟩
  have hT0 : ((⌈max (((G.diam : ℝ) * Real.log lam + 2 * Real.log (omegaDeg lam d) + Real.log ((n : ℝ) / ε)) /
      (cU q lam * kappaB q lam wmin (omegaDeg lam d))) (randSameTimeCut n q wmin ε)⌉₊ : ℕ) : ℝ) ≤ T := by
    exact_mod_cast hT
  have hce := Nat.le_ceil (max (((G.diam : ℝ) * Real.log lam + 2 * Real.log (omegaDeg lam d) +
      Real.log ((n : ℝ) / ε)) / (cU q lam * kappaB q lam wmin (omegaDeg lam d))) (randSameTimeCut n q wmin ε))
  have hvol : ∀ o, volW G lam o ≤ omegaDeg lam d := fun o => omegaDegree n G d lam o hconn hdeg hl2 hl1
  have hm : K2wMeasErrLe (iidLawW n q w T) ε := by
    intro Q₁ Q₂ α κ Ω _ _ _ _ _ c
    have h := annMeasErr_le_of_annAdvantage w T Q₁ Q₂
      (strongDesignRandomEdgeVol n q G w lam (omegaDeg lam d) wmin ε hq hn hconn hw hl1 hl3 hvol hwm hwe h0 h1 T
        (le_trans (le_max_left _ _) (le_trans hce hT0)) (le_trans (le_max_right _ _) (le_trans hce hT0)) Q₁ Q₂) c
    exact h
  exact ⟨k2w_sErrLe_two (unitarySupp_iidLawW w T) hm, k2w_parErrLe11 hm⟩

end StrongKDesign
