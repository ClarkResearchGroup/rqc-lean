import Designs.KCopies.Averages.RegionSplit
import RqcLean.Channel.PullTwirl
import Designs.Strong.Additive.HigherMoments.Criteria.LargeRegions
import Misc.Designs.StrongKDesign.Brickwork.Middle.Cor45
import Misc.Designs.StrongKDesign.Brickwork.Middle.Snake
import Misc.Designs.StrongKDesign.Middle.QSector
import Misc.Designs.StrongKDesign.MiddleConstStatement

/-!
# The region bridge: the region twirl as a mixed twirl: superseded part

The part of `Designs/KCopies/Averages/RegionSplit.lean` that the main line does not use.

## Main declarations

* **`Drel_brickState_le_qsector_regions`**: Eisert Prop 5.4 with explicit constants
  (`Drel_brickState_le_qsector_explicit`) with the region bridges discharged. It keeps the hypotheses `IndepGlue`
  and the trajectory weight bound (Lemma 5.2), now stated for the concrete maps `regionIndepCE (regionMixedEquiv …)`
  and projectors `regionPairKerProj (regionMixedEquiv …)`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## Prop 5.4 with the region bridges discharged -/

section Explicit

variable {L D q k : ℕ} {Δ θ : ℝ} {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- **Eisert Prop 5.4 with explicit constants, region bridges discharged.** As
`Drel_brickState_le_qsector_explicit`, with the region bridges `e₀ = regionMixedEquiv univ` (whole lattice) and
`e i = regionMixedEquiv (blockSites L D ℓ i)` (blocks, `h_i = q^{|B_i|}`), `ℓ = midEll L D q k θ`. Remaining
hypotheses: the gluing `IndepGlue` of the independent twirls `regionIndepCE (regionMixedEquiv …)` with error
`0 ≤ β ≤ midTmin/8`, and the pairing weights `re tr((1 − Q_{B_i}) ρ_{s+1}) ≤ w` along the trajectory (Eisert
Lemma 5.2), `Q_{B_i} = regionPairKerProj (regionMixedEquiv (blockSites L D ℓ i))`, with
`96 k n log q · w ≤ midTmin k θ`. Then `D(ρ_N‖E ρ_N) ≤ midTmin k θ` for `N ≥ midNord L D q k Δ θ`.
`Δ` bounds the path gap for paths of ALL lengths. The sweep constant `midPsweep` (inside `midNord`) is
`4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum Jensen–Shannon divergence, Virosztek's
metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
theorem Drel_brickState_le_qsector_regions (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hp : 1 ≤ p) (hp' : 1 ≤ p') (hpk : p + p' ≤ k)
    {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {β w : ℝ}
    (hglue : IndepGlue p p' α L D q (midEll L D q k θ)
      (regionIndepCE (regionMixedEquiv (q := q) (Finset.univ : Finset (Fin (L ^ D))) p p' α))
      (fun i => regionIndepCE (regionMixedEquiv (q := q) (blockSites L D (midEll L D q k θ) i) p p' α)) β)
    (hβ0 : 0 ≤ β) (hβ : β ≤ midTmin k θ / 8) (hw0 : 0 ≤ w)
    (hwt : 96 * (k : ℝ) * (L : ℝ) ^ D * Real.log q * w ≤ midTmin k θ)
    {N : ℕ} (hN : midNord L D q k Δ θ ≤ N)
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1)
    (hw : ∀ s < N, ∀ i : Fin (L ^ D / midEll L D q k θ - 1),
      ((1 - regionPairKerProj (regionMixedEquiv (q := q) (blockSites L D (midEll L D q k θ) i) p p' α)) *
        brickState p p' α σ ρ (s + 1)).trace.re ≤ w) :
    Rqc.Drel (brickState p p' α σ ρ N) (haarCE p p' α (brickState p p' α σ ρ N)) ≤ midTmin k θ := by
  have : Nonempty α := nonempty_of_trace_re_eq_one htr
  have : NeZero q := ⟨by omega⟩
  exact Drel_brickState_le_qsector_explicit hq hk hL hD hθ hθ2 hΔ hgap hp hp' hpk hσ
    (regionMixedBridge _ p p' α) (fun i => regionMixedBridge _ p p' α) hglue hβ0 hβ hw0 hwt hN hρ htr hw

end Explicit

end StrongKDesign

end
