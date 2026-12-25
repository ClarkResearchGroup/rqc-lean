import Designs.Model.PathGapStatement

/-!
# The path gap `pathGap q k`

`PathGapGe q k Δ` (`Designs/Model/PathGapStatement.lean`) says that `Δ` is a lower bound on the gap of the path
Hamiltonian
for all orders `1 ≤ r ≤ k` and all lengths `b ≥ 2`. This file defines the largest such `Δ`. It states a definition only and
imports only Mathlib (through Statement files).

* `pathGap q k = sSup {Δ | PathGapGe q k Δ}`.

For `q ≥ 2`, `k ≥ 2` it equals `(q − 1)² / (q² + 1)`: `pathGap_eq` (`Misc/Designs/StrongKDesign/Middle/PathGapValue.lean`).
The main line writes this number and does not use `pathGap`; the inequality it needs is `pathGapGe_value`
(`Designs/KCopies/Step2GatesToRegion/PathGapValue.lean`). Several theorems in `Misc/` state their constants in terms of
`pathGap q k`.
-/

noncomputable section

namespace StrongKDesign

/-- **The path gap** of order `k` and local dimension `q`: the largest `Δ` such that `PathGapGe q k Δ` holds, i.e.
such that `∑_{i < b − 1} (id − E^{(r)}_{i,i+1}) ≥ Δ (id − E^{(r)}_{[b]})` for ALL orders `1 ≤ r ≤ k` and ALL path
lengths `b ≥ 2` (short paths included). It is the infimum over `r` and `b` of the spectral gaps of the path
Hamiltonians above their ground spaces.

For `q ≥ 2` and `k ≥ 1` the supremum is attained and `0 ≤ pathGap q k ≤ 1` (`Misc/Designs/StrongKDesign/Middle/PathGapSanity.lean`).
For `k = 0` the condition is vacuous, the set is all of `ℝ`, and `pathGap q 0 = 0` (Mathlib's `sSup` of a set that is
not bounded above). For `q ≤ 1` the value is whatever `sSup` gives; it is nonnegative in every case, and
`PathGapGe q k (pathGap q k)` holds for all `q, k`. -/
def pathGap (q k : ℕ) : ℝ := sSup {Δ : ℝ | PathGapGe q k Δ}

end StrongKDesign

end
