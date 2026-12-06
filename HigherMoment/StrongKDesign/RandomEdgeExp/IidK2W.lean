import StrongKDesign.RandomEdgeExp.Base
import StrongDesign.ProofMeasurable
import StrongDesign.CompleteK1

/-!
# The case `k = 2` for random gates drawn from `w`

`T` gates on i.i.d. ordered pairs of distinct sites drawn from a probability vector `w`, each Haar on `U(q²)`, have
law `iidLawW n q w T`. `StrongDesign` bounds the measurable error of this ensemble (`strongDesignRandomEdgeMeas`)
for any sparsest-cut constant `ĉ` with `ĉ |A| (n − |A|) ≤ cutW w A` on every non-absorbed `A`. This file transfers
that bound to the error notions of `StrongKDesign/Defs.lean` at `k = 2`, as `Annealed/IidK2.lean` does for the
uniform weight: the four `Bridge2` arguments only rewrite the outcome probabilities, so they hold for any ensemble
`μ` (private copies `k2w_wordErrLe_two`, `k2w_sErrLe_two`, `k2w_parErrLe11`, with the measurable error of `μ` as
`K2wMeasErrLe`).

## Main results

* `k2_iidLawW`: for `T ≥ ⌈max (randMixedTime n q ĉ ε) (randSameTime n q ĉ ε)⌉₊`, `s_2(iidLawW n q w T) ≤ ε` and
  the `(1,1)` sector of `iidLawW n q w T` has error at most `ε`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The measurable error of an ensemble: every two-query comb, of any query types, has error at most `ε`. -/
private def K2wMeasErrLe (μ : Avg n q) (ε : ℝ) : Prop :=
  ∀ (Q₁ Q₂ : Query) (α κ Ω : Type) [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype Ω]
    (c : Comb n q α κ Ω),
    tv (fun o => μ fun U => combProb Q₁ Q₂ c U o) (fun o => haarLaw fun U => combProb Q₁ Q₂ c U o) ≤ ε

private theorem k2w_wordErrLe_two {μ : Avg n q} {ε : ℝ} (h : K2wMeasErrLe μ ε) (w : Word 2) :
    WordErrLe μ w ε := by
  intro α κ Ω _ _ _ _ _ c
  have h1 := h (w 0) (w 1) α κ Ω (toComb c)
  simp_rw [combProb_toComb] at h1
  exact h1

private theorem k2w_sErrLe_two {μ : Avg n q} (hμ : UnitarySupp μ) {ε : ℝ} (h : K2wMeasErrLe μ ε) :
    SErrLe μ 2 ε := by
  intro r hr w
  have h2 := k2w_wordErrLe_two h
  interval_cases r
  · exact wordErrLe_of_snoc hμ .fwd (wordErrLe_of_snoc hμ .fwd (h2 _))
  · exact wordErrLe_of_snoc hμ .fwd (h2 _)
  · exact h2 w

private theorem k2w_parErrLe11 {μ : Avg n q} {ε : ℝ} (h : K2wMeasErrLe μ ε) : ParErrLe μ 1 1 ε := by
  intro α Ω _ _ _ t
  have h1 := h .fwd .conj (Reg n q × α) Unit Ω (parComb t)
  simp_rw [combProb_parComb] at h1
  exact h1

/-- **The case `k = 2` for i.i.d. gates drawn from `w`.** If `ĉ |A| (n − |A|) ≤ cutW w A` on every non-absorbed
`A`, then after `T ≥ ⌈max (randMixedTime n q ĉ ε) (randSameTime n q ĉ ε)⌉₊` gates the law has strong 2-error at
most `ε` and `(1,1)`-sector error at most `ε`. -/
theorem k2_iidLawW (hq : 2 ≤ q) (hn : 2 ≤ n) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {chat : ℝ} (hc : 0 < chat)
    (hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → chat * (A.card * (n - A.card : ℝ)) ≤ cutW w A)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) {T : ℕ}
    (hT : ⌈max (randMixedTime n q chat ε) (randSameTime n q chat ε)⌉₊ ≤ T) :
    SErrLe (iidLawW n q w T) 2 ε ∧ ParErrLe (iidLawW n q w T) 1 1 ε := by
  have : NeZero q := ⟨by omega⟩
  have hT0 : ((⌈max (randMixedTime n q chat ε) (randSameTime n q chat ε)⌉₊ : ℕ) : ℝ) ≤ T := by
    exact_mod_cast hT
  have hce := Nat.le_ceil (max (randMixedTime n q chat ε) (randSameTime n q chat ε))
  have hm : K2wMeasErrLe (iidLawW n q w T) ε := by
    intro Q₁ Q₂ α κ Ω _ _ _ _ _ c
    exact strongDesignRandomEdgeMeas n q w chat ε hq hn hw0 hw1 hc hcut h0 h1 T
      (le_trans (le_max_left _ _) (le_trans hce hT0)) (le_trans (le_max_right _ _) (le_trans hce hT0))
      Q₁ Q₂ α κ Ω c
  exact ⟨k2w_sErrLe_two (unitarySupp_iidLawW w T) hm, k2w_parErrLe11 hm⟩

end StrongKDesign
