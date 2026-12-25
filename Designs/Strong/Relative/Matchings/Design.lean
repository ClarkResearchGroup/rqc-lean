import Designs.Strong.Relative.MatchingDesign
import Designs.Strong.Relative.Matchings.LayerNorm

/-!
# Strong relative-error `k`-designs from random matchings, for many sites

`T ≥ (2 n k log q + log (1/ε)) / log (1/r)` independent random matching layers form a strong `k`-design with relative error
`ε`, for every `r > 2 / (q² + 1)` and all `n ≥ n₀(q, r)`: the averaged layer contracts by `r` (`exists_layerAvg_norm`), and
`isStrongRelativeDesign_of_layerFactor` gives the design.

## Main results

* **`matchingRelDesign : MatchingRelDesign`**.
-/

noncomputable section

namespace StrongKDesign

open ApproxDesign (IsStrongRelativeDesign scheduleLaw)

/-- **Strong relative-error `k`-designs from random matchings, for many sites.** -/
theorem matchingRelDesign : MatchingRelDesign := by
  intro q r hq hr hr1
  obtain ⟨n₀, h⟩ := exists_layerAvg_norm hq hr
  have hr0 : 0 < r := lt_of_le_of_lt (by positivity) hr
  exact ⟨n₀, fun n k ε hn hε T hT => isStrongRelativeDesign_of_layerFactor (by omega) hε hr0 hr1
    (fun p p' _ X => hsN_matchOut_sub_haarCE_le_of_layer (h n hn p p' _) T X) hT⟩

end StrongKDesign

end
