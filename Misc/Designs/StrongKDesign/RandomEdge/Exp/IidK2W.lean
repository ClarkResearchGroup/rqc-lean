import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.CountUpper
import Designs.Strong.Additive.SecondMoments.RandomEdges.CutBoundary
import Designs.Strong.Additive.SecondMoments.RandomEdges.Volume
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.PathConstants
import Misc.Designs.StrongDesign.ProofMeasurable
import Misc.Designs.StrongDesign.RandomEdge.StrongStatement

/-!
# The case `k = 2` for random gates drawn from `w` (part not on the main line)

Split off from `Designs/Strong/Additive/HigherMoments/RandomEdges/Law/CountUpper.lean`, which keeps what the main line
uses.

## Main results

* `k2_iidLawW`: for `T ≥ ⌈max (randMixedTime n q ĉ ε) (randSameTime n q ĉ ε)⌉₊`, `s_2(iidLawW n q w T) ≤ ε` and
  the `(1,1)` sector of `iidLawW n q w T` has error at most `ε`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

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
