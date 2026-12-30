import Designs.Weak.Relative.HigherMoments.OneCopy.ConnectedWindows
import Designs.Weak.Relative.HigherMoments.OneCopy.Criterion
import Designs.Weak.Relative.HigherMoments.OneCopy.StarSweep
import Results.Weak.Relative.HigherMomentsWindows

/-!
# Weak relative-error `k`-designs from sweeps of a star in any order: proof

* **`relStarSweeps`**: the proof of `RelStarSweeps` (`Results/Weak/Relative/HigherMomentsWindows.lean`).

The sweeps of a star satisfy the two conditions of the criterion `isRelativeDesign_of_windowLaw`, with the number of
blocks minus one as the size of a partition: small weights decay because every sweep connects all sites
(`exists_fineDecay_of_isWindow`), and one sweep makes groups (`exists_makesGroups_starSweep`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Weak relative-error `k`-designs from sweeps of a star, in any order**: the proof of `RelStarSweeps`. -/
theorem relStarSweeps : RelStarSweeps := by
  intro q hq
  obtain ⟨a₀, K, ζ, ha₀, ha₁, hK, hζ, hζ1, hdecay⟩ := exists_fineDecay_of_isWindow
  obtain ⟨v, c, s₀, hv, hva, hc, hgroups⟩ := exists_makesGroups_starSweep hq ha₀
  obtain ⟨C, hC, h⟩ := isRelativeDesign_of_windowLaw hq ha₀ ha₁ hK hζ hζ1 hv hva hc s₀
  refine ⟨C, hC, fun n k x Ws ε hn hk hWs hε hε1 hlen => ?_⟩
  refine h (W := IsStarSweep x) hn hk (isSize_extraBlocks (by omega)) ?_ hWs hε hε1 hlen
  exact
    { reverse := fun B hB => hB.reverse
      touches := fun B hB => hB.touches hn
      makesGroups := fun B hB s hs => hgroups hn hB s hs
      fineDecay := fun Ws' hWs' => hdecay hq (by omega) fun B hB => (hWs' B hB).isWindow }

end StrongKDesign

end
