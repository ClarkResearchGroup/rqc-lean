import Designs.Strong.Relative.DegreeDecay.BlockForm

/-!
# From eigenvectors of the Casimir operator to all operators

Two consequences of the bound `IntervalDecay C a b` for eigenvectors of the Casimir operator of an interval.

## Main results

* **`hsRe_blockForm_sandwich_le`**: the hypothesis of `hsRe_chainLayerTwirl_le_of_blocks` for the maps `blockForm`;
* **`hsRe_chainLayerTwirl_le_short`**: the two layers of a whole chain on traceless operators, a bound that is useful
  for short chains.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open Rqc Rqc.Weingarten
open PathGap (Op)

theorem hsRe_blockForm_sandwich_le {C a b : ℝ} (hC : 0 ≤ C) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hdec : IntervalDecay C a b)
    {n j s m : ℕ} (hs : Even s) (hm : 2 ≤ m) (hsm : s + m ≤ n) (hj : 1 ≤ j) (hN : 32 * j ≤ 2 ^ m) (X : Op n 2 j) :
    hsRe X (blockForm 2 j n s (s + m) (intervalSandwich 2 j n s (s + m) X)) ≤
      (C * ((2 : ℝ) ^ m) ^ a * (1 + 3 * j) ^ (1 - b) + 2 * j ^ 2 / 2 ^ m) *
        hsRe X (X - PathGap.regionTwirl 2 j (chainInterval n s (s + m)) X) := by
  sorry

theorem hsRe_chainLayerTwirl_le_short {C a b : ℝ} (hC : 0 ≤ C) (hb0 : 0 ≤ b) (hdec : IntervalDecay C a b) {n j : ℕ}
    (hn : 2 ≤ n) (hj : 1 ≤ j) {X : Op n 2 j} (hX : IsTracelessR X) :
    hsRe (chainLayerTwirl 2 j n 0 (chainLayerTwirl 2 j n 1 X)) (chainLayerTwirl 2 j n 0 (chainLayerTwirl 2 j n 1 X)) ≤
      C * ((2 : ℝ) ^ n) ^ a * (1 + j) ^ (-b) * hsRe X X := by
  sorry

end StrongKDesign

end
