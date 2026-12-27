import Misc.Designs.Sharpenings.TorusWeakRel.Bound
import Misc.Designs.Sharpenings.TorusWeakRel.Lower
import Misc.Designs.Sharpenings.TorusWeakRel.Upper

/-!
# The sharp depth of weak relative-error 2-designs from brickwork on the periodic grid

`torusWeakRelSharp` proves `TorusWeakRelSharp`: the rate is `decayRate`, the upper bound is `torus_upper`, the lower
bound is `torus_lower`, and `two_div_le_decayRate` compares the rate with the lower bound for every circuit.
-/

noncomputable section

namespace StrongDesign.TorusWeak

/-- **The sharp depth of weak relative-error 2-designs from brickwork on the periodic grid.** -/
theorem torusWeakRelSharp : StrongKDesign.TorusWeakRelSharp := by
  intro q D σ hq hD hσ hpair
  have h : Paired D σ := ⟨hσ, hpair⟩
  refine ⟨decayRate q σ, isDecayRate_decayRate hq hD h, two_div_le_decayRate hq hD h, decayRate_lt_one hq hD h,
    fun η hη => ?_⟩
  obtain ⟨L₁, h1⟩ := torus_upper hq hD h hη
  obtain ⟨L₂, h2⟩ := torus_lower hq hD h hη
  exact ⟨max L₁ L₂, fun L T ε hL he hε hε1 hlog => ⟨h1 L T ε ((le_max_left _ _).trans hL) he hε hε1 hlog,
    fun k hk hdes => h2 L T ε ((le_max_right _ _).trans hL) he hε hε1 hlog (hdes.of_le hk)⟩⟩

end StrongDesign.TorusWeak

end
