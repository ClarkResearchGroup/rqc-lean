import Designs.Graphs.VirtualPathExists
import Designs.Strong.Additive.HigherMoments.Criteria.OneState
import Designs.Strong.Additive.HigherMoments.Criteria.Ordinary
import Misc.Designs.StrongKDesign.Middle.ArbSectors
import Designs.Strong.Additive.HigherMoments.Criteria.AdditiveGluing
import Designs.Strong.Additive.HigherMoments.Criteria.Coherence
import Designs.KCopies.Step2GatesToRegion.PathGapBasic
import Misc.Designs.StrongKDesign.Middle.ArbOrdinary
import Misc.Designs.StrongKDesign.Middle.ArbStatic
import Misc.Designs.StrongKDesign.Middle.PathGapSanity

/-!
# The middle theorem for arbitrary `g`-sweeps, given a lower bound on the path gap

For every `g`-sweep schedule (any connected gate window per sweep, the spanning tree free to change from window to
window), TEX Theorem 7 and its mirror hold with the explicit constants of
`Designs/Constants/AnyGraphStatement.lean` and `Results/ConstantsInternal.lean`: `Narb n q k g Δ` sweeps and the
target `etaArb n q k` for `m(ν_W)`.
The only hypothesis is a lower bound `Δ > 0` on the path gap (`PathGapGe q k Δ`), or `0 < pathGap q k`.

The proof assembles the parts of `Notes/plans/ARB_BRIEF.md`: the virtual Hamiltonian path of each window
(`vPath_exists`), the per-window bounds (`winBound_large`, `winBound_small`, `winBlk_arb`, `winCoh_arb`), the
gluing along the virtual path (`Drel_haarCE_le_sum_blocksV_arbEll`, `Drel_latIndepCE_le_sum_blocksV`), coherence
(`cohLeR_arb`), the mixed sectors (`entropyLe_mixed_arb`) and the skeleton `middleGSweep_of_parts`.

## Main results

* `middleGSweep_explicit`: `MiddleGSweep n q k g (Narb n q k g Δ) (etaArb n q k)` given `PathGapGe q k Δ`, `0 < Δ`;
* `middleGSweep_pathGap`: the same with `Δ = pathGap q k`, given `0 < pathGap q k`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k g : ℕ}

/-- **Middle theorem for arbitrary `g`-sweeps.** With `N θ = Narb n q k g Δ θ` sweeps and `m(ν_W) ≤ etaArb n q k θ`,
the forward and mirror errors are at most `θ`, for every `g`-sweep schedule, given a lower bound `Δ` on the path
gap. -/
theorem middleGSweep_explicit {Δ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) :
    MiddleGSweep n q k g (Narb n q k g Δ) (etaArb n q k) := by
  -- the ordinary sectors on a large system (per-window bound with gluing error `tmin/16`)
  have hlarge : 2 ≤ n → 2 ≤ q → 1 ≤ k → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → 2 * arbEll n q k θ ≤ n →
      ∀ p p', (p = 0 ∨ p' = 0) → p + p' ≤ k →
      WinBound n q g p p' (2 * arbA0 n q k g Δ θ) (midTmin k θ / 16) :=
    fun hn2 hq hk θ hθ hθ2 hn p p' hs hpk =>
      winBound_large (fun _ hB => vPath_exists hn2 hB) hq hk hn2 hθ hθ2 hΔ hgap hn hpk
        (fun v α _ _ _ hρ htr => Drel_haarCE_le_sum_blocksV_arbEll v hq hk hn2 hθ hθ2 hn p p' hs hpk α hρ htr)
  refine middleGSweep_of_parts hΔ hlarge ?_ ?_
  · -- all sectors on a small system
    intro hn2 hq hk θ hθ hθ2 hn p p' hpk
    exact winBound_small (fun _ hB => vPath_exists hn2 hB) hq hk hn2 hθ hθ2 hΔ hgap hn hpk
  · -- the mixed sectors on a large system
    intro hn2 hq θ hθ hθ2 hn a W hW S s hs p p' hp hp' hpk
    have hk : 1 ≤ k := by omega
    have hVP : ∀ B : List (Edge n), IsWindow B → Nonempty (VPath B) := fun _ hB => vPath_exists hn2 hB
    have hℓ := one_le_arbEll hq hk hn2 hθ hθ2
    exact entropyLe_mixed_arb hq hk hn2 hθ hθ2 hΔ hn W hW
      (fun p p' hs hpk S s hsN => secLe_ordinary_arb hq hk hn2 hθ hθ2 hΔ hpk
        (hlarge hn2 hq hk θ hθ hθ2 hn p p' hs hpk) (List.ofFn W) S hsN)
      (fun p p' hpk => winBlk_arb hVP hq hk hn2 hθ hθ2 hΔ hgap hpk)
      (fun p p' hpk => winCoh_arb hVP hq hk hn2 hθ hθ2 hΔ hgap hpk (b := 2 * arbEll n q k θ) (by omega)
        (by omega) hn)
      (fun p p' hpk v α _ _ _ hρ htr => Drel_latIndepCE_le_sum_blocksV v hq hk hn2 hθ hθ2 hn hpk hρ htr)
      (fun B hB l r r' hrk => cohLeR_arb hq hk hn2 hθ hθ2 hB W hW l hrk)
      S hp hp' hpk hs

/-- **Middle theorem for arbitrary `g`-sweeps, path-gap form.** If `0 < pathGap q k`, then `MiddleGSweep` holds with
`N θ = Narb n q k g (pathGap q k) θ` and `η = etaArb n q k`. -/
theorem middleGSweep_pathGap (h : 0 < pathGap q k) :
    MiddleGSweep n q k g (Narb n q k g (pathGap q k)) (etaArb n q k) :=
  middleGSweep_explicit h (pathGapGe_pathGap q k)

end StrongKDesign
