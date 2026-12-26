import Designs.KCopies.Pairs.PairBridge
import Designs.KCopies.Step4PairsAreRare.TwoDesign
import Designs.KCopies.Pairs.LocalPairs
import Misc.Designs.StrongKDesign.Brickwork.Middle.Cor45
import Misc.Designs.StrongKDesign.Brickwork.Middle.Snake
import Misc.Designs.StrongKDesign.Middle.Lemma52
import Misc.Designs.StrongKDesign.Middle.LocalProj
import Misc.Designs.StrongKDesign.Middle.SectorInduction
import Misc.Designs.StrongKDesign.MiddleConstStatement
import Misc.Designs.StrongKDesign.PairLevels.Coherence

/-!
# Lemma 5.2 for the local pairing projections of the region bridge: superseded part

The part of `Designs/KCopies/Pairs/PairBridge.lean` that the main line does not use.

## Main declarations

* `pairWeightLe_of_mErrLe`: `PairWeightLe` after `W ++ brickwork` from the error of the prefix `W`;
* **`pairWeightLe_coherence`**, **`mixedInputs_coherence_etaMid`**: the field `coherence` of
  `MixedInputs L D q k Δ (etaMid L D q k)` (with `coherence_of_pairWeightLe`, `LocalProj.lean`);
* **`qsector_weight_le_regions`**: the hypothesis `hw` of `Drel_brickState_le_qsector_regions` (`RegionBridge.lean`)
  for the input `chanList W ρ₀`, `ρ₀` supported on the global `Q`, with `w = (k²/2)(q^{-4ℓ} + η)`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick

/-! ## `PairWeightLe` and the weight hypothesis of Prop 5.4 -/

section Weight

variable {n q r r' : ℕ}

/-- **Eisert's Lemma 5.2 after the prefix `W` and `s` sweeps**, in the form `PairWeightLe` for the edge list
`List.ofFn W ++ brickwork L D (2 D s) σ` of `MixedInputs`. -/
theorem pairWeightLe_of_mErrLe {L D : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ L ^ D) (B : Finset (Fin (L ^ D))) {a : ℕ}
    (W : Fin a → Edge (L ^ D)) {η : ℝ} (hW : MErrLe (q := q) W η) (σ : ℕ → Fin D × Fin 2) (s : ℕ)
    (hα : 0 < pairAlpha (q ^ B.card) (r + 1) (r' + 1)) :
    PairWeightLe (L ^ D) q r r' B (List.ofFn W ++ brickwork L D (2 * D * s) σ)
      ((pairAlpha (q ^ B.card) (r + 1) (r' + 1))⁻¹ *
        (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η))) := by
  have e : List.ofFn W ++ brickwork L D (2 * D * s) σ =
      List.ofFn (cat W (brickwork L D (2 * D * s) σ).get) := by
    rw [List.ofFn_fin_append, List.ofFn_get]
  rw [e]
  exact pairWeightLe_of_parErrLe hq hn B _ (mErrLe_cat_right W _ hW).1 hα

variable {L D k : ℕ} {θ : ℝ} {α : Type} [Fintype α] [DecidableEq α]

/-- **The hypothesis `hw` of `Drel_brickState_le_qsector_regions` from Lemma 5.2.** For `(r + 1) + (r' + 1) ≤ k`,
a prefix `W` with `m(ν_W) ≤ η`, `η ≥ 0`, and a state `ρ₀` supported on the global `Q`: for every number `s` of
sweeps and every block `B_i = blockSites L D ℓ i` (`ℓ = midEll L D q k θ`),
`re tr((1 − Q_{B_i}) ρ_s) ≤ (k²/2)(q^{-4ℓ} + η)`, where `Q_{B_i} = regionPairKerProj (regionMixedEquiv B_i …)` and
`ρ_s = brickState … (chanList W ρ₀) s`. With `η ≤ eta2 L D q k θ` (e.g. `η = etaMid`) this `w` satisfies `hwt`
(`weight_const_le_midTmin`). -/
theorem qsector_weight_le_regions (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hpk : r + 1 + (r' + 1) ≤ k) {a : ℕ} (W : Fin a → Edge (L ^ D)) {η : ℝ} (hη0 : 0 ≤ η)
    (hW : MErrLe (q := q) W η) (σ : ℕ → Fin D × Fin 2)
    {ρ₀ : Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ}
    (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg (L ^ D) q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := L ^ D) (q := q) r r' α) * ρ₀ = ρ₀) (s : ℕ)
    (i : Fin (L ^ D / midEll L D q k θ - 1)) :
    ((1 - regionPairKerProj (regionMixedEquiv (q := q) (blockSites L D (midEll L D q k θ) i) (r + 1) (r' + 1) α)) *
      brickState (r + 1) (r' + 1) α σ (chanList (r + 1) (r' + 1) α (List.ofFn W) ρ₀) s).trace.re ≤
      (k : ℝ) ^ 2 / 2 * (1 / ((q : ℝ) ^ midEll L D q k θ) ^ 4 + η) := by
  refine qsector_weight_le (P := fun i' => 1 - regionPairKerProj
    (regionMixedEquiv (q := q) (blockSites L D (midEll L D q k θ) i') (r + 1) (r' + 1) α))
    hq hk hL hD hθ hθ2 hpk W hη0 hW σ (fun i' => ?_) hρ₀ hQ s i
  -- `α_h ≥ 1/2` on every block
  have hℓ : 1 ≤ midEll L D q k θ := one_le_midEll hq hk hL hD hθ hθ2
  have hi : (i' : ℕ) + 1 < L ^ D / midEll L D q k θ := by have := i'.2; omega
  have hcard := (card_blockSites (L := L) (D := D) hℓ hi).1
  have h2k : 2 * (k : ℝ) ^ 2 ≤ (q : ℝ) ^ midEll L D q k θ := two_mul_sq_le_pow_midEll hq hk hL hD hθ hθ2
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hpow : (q : ℝ) ^ midEll L D q k θ ≤ (q : ℝ) ^ (blockSites L D (midEll L D q k θ) i').card :=
    pow_le_pow_right₀ hq1 (by omega)
  have hhb : 2 * ((r + 1) + (r' + 1)) ≤ q ^ (blockSites L D (midEll L D q k θ) i').card := by
    have hk2 : (2 * ((r + 1) + (r' + 1)) : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by
      have : ((r + 1 + (r' + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast hpk
      have hk1 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      push_cast at this
      linarith
    exact_mod_cast hk2.trans (h2k.trans hpow)
  have hαh := pairAlpha_ge_half hhb
  have hα0 : 0 < pairAlpha (q ^ (blockSites L D (midEll L D q k θ) i').card) (r + 1) (r' + 1) := by
    linarith
  have hinv : (pairAlpha (q ^ (blockSites L D (midEll L D q k θ) i').card) (r + 1) (r' + 1))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hα0 (by norm_num)]; linarith
  exact (pairDominated_localPairProj (α := α) (by omega) _ hα0).mono (by omega) hinv

end Weight

/-! ## The field `coherence` of `MixedInputs` -/

section Coherence

variable {L D q k : ℕ} {Δ : ℝ}

/-- **Lemma 5.2 for the coherence block**, in the form required by `coherence_of_pairWeightLe`
(`LocalProj.lean`): for the prefix accuracy `η = etaMid L D q k`, the local pairing weight of the block of the first
`2 midEll` snake positions is at most `midTmin k θ² / 4` after `W ++ brickwork`. -/
theorem pairWeightLe_coherence :
    1 ≤ D → 2 ≤ L → 2 ≤ q → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → 2 * midEll L D q k θ ≤ L ^ D →
      ∀ σ : ℕ → Fin D × Fin 2, IsBrickOrder D σ → ∀ (a : ℕ) (W : Fin a → Edge (L ^ D)),
      MErrLe (q := q) W (etaMid L D q k θ) →
      ∀ r r', r + r' + 2 ≤ k → ∀ s, midNord L D q k Δ θ ≤ s →
        PairWeightLe (L ^ D) q r r' (pathSites L D 0 (2 * midEll L D q k θ))
          (List.ofFn W ++ brickwork L D (2 * D * s) σ) (midTmin k θ ^ 2 / 4) := by
  intro hD hL hq θ hθ hθ2 hn σ _ a W hW r r' hrk s _
  have hk : 1 ≤ k := by omega
  have hn1 : 1 ≤ L ^ D := Nat.one_le_pow _ _ (by omega)
  have hcard : (pathSites L D 0 (2 * midEll L D q k θ)).card = 2 * midEll L D q k θ := by
    rw [card_pathSites hn]; omega
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have h2k : 2 * (k : ℝ) ^ 2 ≤ (q : ℝ) ^ midEll L D q k θ := two_mul_sq_le_pow_midEll hq hk hL hD hθ hθ2
  have hpow : (q : ℝ) ^ midEll L D q k θ ≤ (q : ℝ) ^ (pathSites L D 0 (2 * midEll L D q k θ)).card := by
    rw [hcard]; exact pow_le_pow_right₀ hq1 (by omega)
  have hpk : r + 1 + (r' + 1) ≤ k := by omega
  have hhb : 2 * ((r + 1) + (r' + 1)) ≤ q ^ (pathSites L D 0 (2 * midEll L D q k θ)).card := by
    have hk2 : (2 * ((r + 1) + (r' + 1)) : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by
      have : ((r + 1 + (r' + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast hpk
      have hk1 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      push_cast at this
      linarith
    exact_mod_cast hk2.trans (h2k.trans hpow)
  have hαh := pairAlpha_ge_half hhb
  have hα0 : 0 < pairAlpha (q ^ (pathSites L D 0 (2 * midEll L D q k θ)).card) (r + 1) (r' + 1) := by
    linarith
  refine (pairWeightLe_of_mErrLe hq hn1 _ W hW σ s hα0).mono ?_
  have hinv : (pairAlpha (q ^ (pathSites L D 0 (2 * midEll L D q k θ)).card) (r + 1) (r' + 1))⁻¹
      ≤ 2 := by
    rw [inv_le_comm₀ hα0 (by norm_num)]; linarith
  have hη0 : 0 ≤ etaMid L D q k θ := (etaMid_pos hq hk hL hθ).le
  have hsq : ((q : ℝ) ^ (pathSites L D 0 (2 * midEll L D q k θ)).card) ^ 2 = ((q : ℝ) ^ midEll L D q k θ) ^ 4 := by
    rw [hcard, ← pow_mul, ← pow_mul]; ring_nf
  rw [hsq]
  have hpairs := two_mul_pairs_le (k := k) hpk
  have hnn : 0 ≤ ((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ midEll L D q k θ) ^ 4 + etaMid L D q k θ) := by
    positivity
  calc (pairAlpha (q ^ (pathSites L D 0 (2 * midEll L D q k θ)).card) (r + 1) (r' + 1))⁻¹ *
        (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ midEll L D q k θ) ^ 4 + etaMid L D q k θ))
      ≤ 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ midEll L D q k θ) ^ 4 + etaMid L D q k θ)) :=
        mul_le_mul_of_nonneg_right hinv hnn
    _ = 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * (1 / ((q : ℝ) ^ midEll L D q k θ) ^ 4 + etaMid L D q k θ) := by
        ring
    _ ≤ (k : ℝ) ^ 2 / 2 * (1 / ((q : ℝ) ^ midEll L D q k θ) ^ 4 + etaMid L D q k θ) :=
        mul_le_mul_of_nonneg_right hpairs (by positivity)
    _ ≤ midTmin k θ ^ 2 / 4 := coh_const_le hq hk hL hD hθ hθ2

/-- **The field `coherence` of `MixedInputs L D q k Δ (etaMid L D q k)`**, from Eisert Lemma 5.2
(`pairWeightLe_coherence`) and Lemma 6.2 (`coherence_of_pairWeightLe`). -/
theorem mixedInputs_coherence_etaMid :
    1 ≤ D → 2 ≤ L → 2 ≤ q → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → 2 * midEll L D q k θ ≤ L ^ D →
      ∀ σ : ℕ → Fin D × Fin 2, IsBrickOrder D σ → ∀ (a : ℕ) (W : Fin a → Edge (L ^ D)),
      MErrLe (q := q) W (etaMid L D q k θ) →
      ∀ r r', r + r' + 2 ≤ k → ∀ s, midNord L D q k Δ θ ≤ s →
        CohLe L D q r r' (2 * midEll L D q k θ) (List.ofFn W ++ brickwork L D (2 * D * s) σ) (midTmin k θ) :=
  coherence_of_pairWeightLe (etaMid L D q k) pairWeightLe_coherence

end Coherence

end StrongKDesign

end
