import Designs.KCopies.Averages.IndependentSplit
import Designs.KCopies.Averages.Independent
import Designs.KCopies.Averages.RegionSplit
import Misc.Designs.StrongKDesign.Brickwork.Middle.Cor45
import Misc.Designs.StrongKDesign.Brickwork.Middle.Snake
import Misc.Designs.StrongKDesign.Middle.IndepGlue
import Misc.Designs.StrongKDesign.Middle.QSector
import Misc.Designs.StrongKDesign.Middle.RegionBridge
import Misc.Designs.StrongKDesign.MiddleConstStatement

/-!
# The independent twirl of the region bridge: superseded part

The part of `Designs/KCopies/Averages/IndependentSplit.lean` that the main line does not use.

## Main declarations

* **`indepGlue_regions`**: `IndepGlue` for the concrete bridges `regionMixedEquiv`, error `midTmin k θ / 8`;
* **`Drel_brickState_le_qsector_glued`**: Eisert Prop 5.4 with explicit constants with the region bridges and the
  gluing discharged; the only remaining hypothesis is the trajectory weight bound (Lemma 5.2).
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## Prop 5.4 with the gluing discharged -/

section Explicit

variable {L D q k : ℕ} {Δ θ : ℝ} {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- **`IndepGlue` for the concrete region bridges** (`regionMixedEquiv`, whole lattice and blocks), on a large
system (`2 midEll ≤ L^D`) with `p + p' ≤ k`: error `midTmin k θ / 8`. -/
theorem indepGlue_regions (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hn : 2 * midEll L D q k θ ≤ L ^ D) (hpk : p + p' ≤ k) :
    IndepGlue p p' α L D q (midEll L D q k θ)
      (regionIndepCE (regionMixedEquiv (q := q) (Finset.univ : Finset (Fin (L ^ D))) p p' α))
      (fun i => regionIndepCE (regionMixedEquiv (q := q) (blockSites L D (midEll L D q k θ) i) p p' α))
      (midTmin k θ / 8) :=
  indepGlue_of_bridges hq hk hL hD hθ hθ2 hn hpk (indepBridge_regionMixedEquiv _ p p' α)
    (fun _ => indepBridge_regionMixedEquiv _ p p' α)

/-- **Eisert Prop 5.4 with explicit constants, bridges and gluing discharged.** On a large system
(`2 midEll ≤ L^D`), sector `(p, p')` with `p, p' ≥ 1`, `p + p' ≤ k`, `PathGapGe q k Δ`, `Δ > 0` (`Δ` bounds the
gap of paths of ALL lengths): if the pairing weights of the blocks along the trajectory satisfy
`re tr((1 − Q_{B_i}) ρ_{s+1}) ≤ w` (Eisert Lemma 5.2) with `96 k n log q · w ≤ midTmin k θ`, then
`D(ρ_N‖E ρ_N) ≤ midTmin k θ` for `N ≥ midNord L D q k Δ θ`. The sweep constant `midPsweep` (inside `midNord`) is
`4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum Jensen–Shannon divergence, Virosztek's
metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
theorem Drel_brickState_le_qsector_glued (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 * midEll L D q k θ ≤ L ^ D)
    (hp : 1 ≤ p) (hp' : 1 ≤ p') (hpk : p + p' ≤ k) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {w : ℝ}
    (hw0 : 0 ≤ w) (hwt : 96 * (k : ℝ) * (L : ℝ) ^ D * Real.log q * w ≤ midTmin k θ)
    {N : ℕ} (hN : midNord L D q k Δ θ ≤ N)
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1)
    (hw : ∀ s < N, ∀ i : Fin (L ^ D / midEll L D q k θ - 1),
      ((1 - regionPairKerProj (regionMixedEquiv (q := q) (blockSites L D (midEll L D q k θ) i) p p' α)) *
        brickState p p' α σ ρ (s + 1)).trace.re ≤ w) :
    Rqc.Drel (brickState p p' α σ ρ N) (haarCE p p' α (brickState p p' α σ ρ N)) ≤ midTmin k θ := by
  have ht := midTmin_pos (k := k) hθ
  exact Drel_brickState_le_qsector_regions hq hk hL hD hθ hθ2 hΔ hgap hp hp' hpk hσ
    (indepGlue_regions hq hk hL hD hθ hθ2 hn hpk) (by linarith) le_rfl hw0 hwt hN hρ htr hw

end Explicit

end StrongKDesign

end
