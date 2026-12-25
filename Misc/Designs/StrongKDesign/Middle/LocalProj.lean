import StrongKDesign.Middle.LocalProj
import StrongKDesign.Middle.RegionBridge
import StrongKDesign.Middle.SectorInduction
import Misc.Designs.StrongKDesign.Brickwork.Middle.Snake
import Misc.Designs.StrongKDesign.Middle.SectorInduction
import Misc.Designs.StrongKDesign.MiddleConstStatement

/-!
# The local pairing projection `P_B` and the coherence bound `CohLe` (Eisert Lemma 6.2): superseded part

The part of `Designs/Lift/StrongKDesign/Middle/LocalProj.lean` that the main line does not use.

## Main declarations

* **`cohLe_of_pairWeightLe`**, `cohLe_of_pairWeightLe_sqrt`: `CohLe` from Lemma 5.2;
* **`coherence_of_pairWeightLe`**: the field `coherence` of `MixedInputs` from Lemma 5.2 with target
  `τ = midTmin² / 4` (so that `2√τ = midTmin`).
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick Rqc Rqc.Weingarten

/-! ## `CohLe` from Lemma 5.2 -/

section Coherence

variable {L D q : ℕ}

/-- **`CohLe` from Eisert Lemma 5.2** (Lemma 6.2 with the local pairing projection `P_B` of the block
`pathSites L D 0 b`). If the local pairing weight after the edge list `l` is at most `τ` for every `Q`-supported
input (`PairWeightLe`, Eisert (6.10)), `0 ≤ τ ≤ 1/2` and `h(τ) ≤ t`, then `CohLe L D q r r' b l t`. -/
theorem cohLe_of_pairWeightLe (hq : 0 < q) {r r' b : ℕ} {l : List (Edge (L ^ D))} {t τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ 1 / 2) (hτt : Real.binEntropy τ ≤ t) (hw : PairWeightLe (L ^ D) q r r' (pathSites L D 0 b) l τ) :
    CohLe L D q r r' b l t :=
  cohLe_of_localProj hτ hτt (fun α _ _ => localPairProj (pathSites L D 0 b) (r + 1) (r' + 1) α)
    (fun α _ _ => conjTranspose_localPairProj _ _ _ α) (fun α _ _ => localPairProj_mul_self _ _ _ α)
    (fun α _ _ => pairProj_mul_localPairProj _ α hq) (fun α _ _ X => regionCE_mul_localPairProj _ _ _ α X)
    (fun α _ _ _ hρ _ => weight_le_of_pairWeightLe hq hτ0 hw α hρ)

/-- **`CohLe` from Lemma 5.2, with `h(τ) ≤ 2√τ`** (Eisert, Step 2 of the proof of Theorem 2.2): `2√τ ≤ t`
suffices. -/
theorem cohLe_of_pairWeightLe_sqrt (hq : 0 < q) {r r' b : ℕ} {l : List (Edge (L ^ D))} {t τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ 1 / 2) (ht : 2 * Real.sqrt τ ≤ t) (hw : PairWeightLe (L ^ D) q r r' (pathSites L D 0 b) l τ) :
    CohLe L D q r r' b l t :=
  cohLe_of_pairWeightLe hq hτ0 hτ ((binEntropy_le_two_sqrt hτ0 (by linarith)).trans ht) hw

variable {k : ℕ} {Δ : ℝ}

/-- **The field `coherence` of `MixedInputs` from Eisert Lemma 5.2.** Suppose that, in the situation of
`MixedInputs.coherence` (large system, prefix `W` with `m(ν_W) ≤ η θ`, `s ≥ midNord` brickwork sweeps, mixed sector
`(r + 1, r' + 1)` with `r + r' + 2 ≤ k`), the local pairing weight of the block of the first `2 midEll` snake
positions is at most `τ = midTmin k θ ^ 2 / 4` (`PairWeightLe`). Then the coherence bound `CohLe … (midTmin k θ)`
holds: `h(τ) ≤ 2√τ = midTmin k θ`. -/
theorem coherence_of_pairWeightLe (η : ℝ → ℝ)
    (hw : 1 ≤ D → 2 ≤ L → 2 ≤ q → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → 2 * midEll L D q k θ ≤ L ^ D →
      ∀ σ : ℕ → Fin D × Fin 2, IsBrickOrder D σ → ∀ (a : ℕ) (W : Fin a → Edge (L ^ D)), MErrLe (q := q) W (η θ) →
      ∀ r r', r + r' + 2 ≤ k → ∀ s, midNord L D q k Δ θ ≤ s →
        PairWeightLe (L ^ D) q r r' (pathSites L D 0 (2 * midEll L D q k θ))
          (List.ofFn W ++ brickwork L D (2 * D * s) σ) (midTmin k θ ^ 2 / 4)) :
    1 ≤ D → 2 ≤ L → 2 ≤ q → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → 2 * midEll L D q k θ ≤ L ^ D →
      ∀ σ : ℕ → Fin D × Fin 2, IsBrickOrder D σ → ∀ (a : ℕ) (W : Fin a → Edge (L ^ D)), MErrLe (q := q) W (η θ) →
      ∀ r r', r + r' + 2 ≤ k → ∀ s, midNord L D q k Δ θ ≤ s →
        CohLe L D q r r' (2 * midEll L D q k θ) (List.ofFn W ++ brickwork L D (2 * D * s) σ) (midTmin k θ) := by
  intro hD hL hq θ hθ hθ2 hn σ hσ a W hW r r' hrk s hs
  have ht0 := (midTmin_pos (k := k) hθ).le
  have ht1 := midTmin_le_half (k := k) hθ hθ2
  refine cohLe_of_pairWeightLe_sqrt (by omega) (by positivity) (by nlinarith) (le_of_eq ?_)
    (hw hD hL hq θ hθ hθ2 hn σ hσ a W hW r r' hrk s hs)
  rw [show midTmin k θ ^ 2 / 4 = (midTmin k θ / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  ring

end Coherence

end StrongKDesign
