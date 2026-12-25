import Designs.Strong.Additive.HigherMoments.Criteria.StartValues
import Designs.KCopies.Averages.IndependentSplit
import Designs.KCopies.Pairs.PairBridge
import Designs.KCopies.Pairs.GlobalPairsCentral
import Misc.Designs.StrongKDesign.Brickwork.Middle.Cor45
import Misc.Designs.StrongKDesign.Brickwork.Middle.Snake
import Misc.Designs.StrongKDesign.Middle.Lemma52Bridge
import Misc.Designs.StrongKDesign.Middle.RegionIndep
import Misc.Designs.StrongKDesign.Middle.SectorInduction
import Misc.Designs.StrongKDesign.MiddleConstStatement

/-!
# Discharging `MixedInputs` under the path gap: superseded part

The part of `Designs/Strong/Additive/HigherMoments/Criteria/StartValues.lean` that the main line does not use.

## Main declarations

* **`qsecLe_of_mErrLe`**: `QSecLe … (midTmin k θ)` after a prefix `W` with `m(ν_W) ≤ etaMid` and `s ≥ midNord`
  sweeps (Eisert Prop 5.4 for `Q`-supported inputs);
* **`mixedInputs_of_pathGap`**: `0 < Δ → PathGapGe q k Δ → MixedInputs L D q k Δ (etaMid L D q k)`.
-/

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick

/-! ## Prop 5.4 for `Q`-supported inputs -/

section QSector

variable {L D q k : ℕ} {Δ θ : ℝ}

/-- **Eisert Prop 5.4 for `Q`-supported inputs (the field `qsector` of `MixedInputs`).** On a large system
(`2 midEll ≤ L^D`), with `PathGapGe q k Δ`, `Δ > 0` (`Δ` bounds the gap of paths of ALL lengths), after a prefix `W`
with `m(ν_W) ≤ etaMid L D q k θ` and `s ≥ midNord L D q k Δ θ` brickwork sweeps in a brick order `σ`, every state of
the sector `(r + 1, r' + 1)` (`r + r' + 2 ≤ k`) supported on `Q = 1 − pairProj` satisfies `D(Φρ‖EΦρ) ≤ midTmin k θ`.
Proof: Prop 5.4 for the positive definite states `(1 − δ) ρ + δ 1/N` with the weight bound of Lemma 5.2 plus `δ`,
and continuity as `δ → 0⁺`. The sweep constant `midPsweep` (inside `midNord`) is `4 (5 + (104/5) k ln q) g²`
(`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum Jensen–Shannon divergence, Virosztek's metric theorem and the
logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
theorem qsecLe_of_mErrLe (hq : 2 ≤ q) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hn : 2 * midEll L D q k θ ≤ L ^ D) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    {a : ℕ} (W : Fin a → Edge (L ^ D)) (hW : MErrLe (q := q) W (etaMid L D q k θ)) {r r' : ℕ}
    (hrk : r + r' + 2 ≤ k) {s : ℕ} (hs : midNord L D q k Δ θ ≤ s) :
    QSecLe (L ^ D) q r r' (List.ofFn W ++ brickwork L D (2 * D * s) σ) (midTmin k θ) := by
  intro α _ _ ρ₀ hρ₀ hQ
  have hk : 1 ≤ k := by omega
  have hpk : r + 1 + (r' + 1) ≤ k := by omega
  set η := etaMid L D q k θ with hηdef
  have hη : 0 < η := etaMid_pos hq hk hL hθ
  set X := (q : ℝ) ^ midEll L D q k θ with hXdef
  set w₀ := (k : ℝ) ^ 2 / 2 * (1 / X ^ 4 + η) with hw₀def
  have hX : 0 < X := by positivity
  have hw₀ : 0 ≤ w₀ := by positivity
  have hk0 : (0 : ℝ) < (k : ℝ) ^ 2 := by
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    positivity
  set δ₀ := min (1 / 2) ((k : ℝ) ^ 2 * η / 2) with hδ₀def
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have : Nonempty α := nonempty_of_trace_re_eq_one hρ₀.2
  have : NeZero q := ⟨by omega⟩
  have hN : (0 : ℝ) < Fintype.card (PReg (L ^ D) q (r + 1) (r' + 1) × α) := by
    exact_mod_cast Fintype.card_pos
  refine le_of_tendsto ((continuousWithinAt_Drel_chanList _ α hρ₀).tendsto.comp (Rqc.tendsto_mixId hρ₀)) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  have hδ1 : δ ≤ 1 / 2 := hδ.2.le.trans (min_le_left _ _)
  have hδη : δ ≤ (k : ℝ) ^ 2 * η / 2 := hδ.2.le.trans (min_le_right _ _)
  -- the positive definite input after the prefix
  set ρ := chanList (r + 1) (r' + 1) α (List.ofFn W) (Rqc.mixId δ ρ₀) with hρdef
  have hpd : ρ.PosDef := posDef_chanList _ _ α _ (Rqc.posDef_mixId hρ₀.1 hρ₀.2 hδ.1 (by linarith))
  have htr : ρ.trace.re = 1 := by rw [hρdef, trace_chanList]; exact Rqc.re_trace_mixId hρ₀.2 δ
  -- the weight bound for the mixture
  have hwt : 96 * (k : ℝ) * (L : ℝ) ^ D * Real.log q * (w₀ + δ) ≤ midTmin k θ := by
    have hη2 : η + 2 * δ / (k : ℝ) ^ 2 ≤ eta2 L D q k θ := by
      have h1 : 2 * δ / (k : ℝ) ^ 2 ≤ η := by
        rw [div_le_iff₀ hk0]; linarith
      linarith [two_mul_etaMid_le_eta2 (D := D) hq hk hL hθ hθ2]
    have e : w₀ + δ = (k : ℝ) ^ 2 / 2 * (1 / X ^ 4 + (η + 2 * δ / (k : ℝ) ^ 2)) := by
      rw [hw₀def]; field_simp; ring
    rw [e]
    exact weight_const_le_midTmin hq hk hL hD hθ hθ2 hη2
  have hw : ∀ t < s, ∀ i : Fin (L ^ D / midEll L D q k θ - 1),
      ((1 - regionPairKerProj (regionMixedEquiv (q := q) (blockSites L D (midEll L D q k θ) i) (r + 1) (r' + 1) α)) *
        brickState (r + 1) (r' + 1) α σ ρ (t + 1)).trace.re ≤ w₀ + δ := by
    intro t _ i
    set P := 1 - regionPairKerProj (regionMixedEquiv (q := q) (blockSites L D (midEll L D q k θ) i) (r + 1) (r' + 1) α)
    set Ψ := chanList (q := q) (r + 1) (r' + 1) α (List.ofFn W ++ brickwork L D (2 * D * (t + 1)) σ) with hΨ
    have hst : ∀ Y, brickState (r + 1) (r' + 1) α σ (chanList (r + 1) (r' + 1) α (List.ofFn W) Y) (t + 1) = Ψ Y :=
      fun Y => by rw [hΨ, chanList_append]; rfl
    have hsplit : Ψ (Rqc.mixId δ ρ₀) = (1 - δ) • Ψ ρ₀ +
        (δ / Fintype.card (PReg (L ^ D) q (r + 1) (r' + 1) × α)) • Ψ 1 := by
      rw [Rqc.mixId, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
    have hA : (P * Ψ ρ₀).trace.re ≤ w₀ := by
      rw [← hst]
      exact qsector_weight_le_regions hq hk hL hD hθ hθ2 hpk W hη.le hW σ hρ₀ hQ (t + 1) i
    have hB : (P * Ψ 1).trace.re ≤ Fintype.card (PReg (L ^ D) q (r + 1) (r' + 1) × α) := by
      refine (re_trace_one_sub_regionPairKerProj_mul_le _ (posSemidef_chanList _ _ α _ PosSemidef.one)).trans ?_
      rw [trace_chanList, trace_one, Complex.natCast_re]
    rw [hst, hsplit, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul,
      Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
    have h1 : (1 - δ) * (P * Ψ ρ₀).trace.re ≤ (1 - δ) * w₀ := mul_le_mul_of_nonneg_left hA (by linarith)
    have h2 : δ / Fintype.card (PReg (L ^ D) q (r + 1) (r' + 1) × α) * (P * Ψ 1).trace.re ≤ δ := by
      calc δ / Fintype.card (PReg (L ^ D) q (r + 1) (r' + 1) × α) * (P * Ψ 1).trace.re
          ≤ δ / Fintype.card (PReg (L ^ D) q (r + 1) (r' + 1) × α) *
            Fintype.card (PReg (L ^ D) q (r + 1) (r' + 1) × α) :=
            mul_le_mul_of_nonneg_left hB (div_nonneg hδ.1.le hN.le)
        _ = δ := div_mul_cancel₀ _ hN.ne'
    nlinarith [mul_nonneg hδ.1.le hw₀]
  have key := Drel_brickState_le_qsector_glued hq hk hL hD hθ hθ2 hΔ hgap hn (by omega) (by omega) hpk hσ
    (by linarith [hδ.1]) hwt hs hpd htr hw
  show Rqc.Drel (chanList (r + 1) (r' + 1) α (List.ofFn W ++ brickwork L D (2 * D * s) σ) (Rqc.mixId δ ρ₀))
    (haarCE (r + 1) (r' + 1) α
      (chanList (r + 1) (r' + 1) α (List.ofFn W ++ brickwork L D (2 * D * s) σ) (Rqc.mixId δ ρ₀))) ≤ _
  rw [chanList_append]
  exact key

end QSector

/-! ## `MixedInputs` from the path gap -/

section Inputs

variable {L D q k : ℕ} {Δ : ℝ}

/-- **The §5–6 inputs of the mixed sectors hold under the path gap**: for `0 < Δ` and `PathGapGe q k Δ` (`Δ` bounds
the gap of paths of ALL lengths), `MixedInputs L D q k Δ (etaMid L D q k)`. The fields are `pairCentral` (Eisert
(5.9), `Designs/KCopies/Pairs/GlobalPairsCentral.lean`), `qsecLe_of_mErrLe` (Prop 5.4 for `Q`-supported inputs) and
`mixedInputs_coherence_etaMid` (Lemmas 5.2 and 6.2, `Designs/KCopies/Pairs/PairBridge.lean`). The sweep constant
`midPsweep` (inside `midNord`) is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum
Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for
`ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
theorem mixedInputs_of_pathGap (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) :
    MixedInputs L D q k Δ (etaMid L D q k) where
  central r r' _ := pairCentral (L ^ D) q r r'
  qsector hD hL hq _ hθ hθ2 hn _ hσ _ W hW _ _ hrk _ hs :=
    qsecLe_of_mErrLe hq hL hD hθ hθ2 hΔ hgap hn hσ W hW hrk hs
  coherence := mixedInputs_coherence_etaMid

end Inputs

end StrongKDesign

end
