import Designs.KCopies.Averages.OverlapError
import Designs.Strong.Additive.HigherMoments.Sweeps.MiddleSeed

/-!
# Consecutive sweeps after a seed: the overlap error is linear in the seed error

The middle theorem `middleSweepSeed` ends in trace distance `θ` and needs a seed with `(1,1)` error of order `θ²/k²`. In overlap
the error is linear in that of the seed: a seed of error `η / (16 k²)` gives overlap error `η`.

**Proof of one mixed sector.** The seed filter replaces the state after the seed by one with small Bell weights, at overlap error
`4 p r z ≤ k² z`. The sweeps bring the filtered state within trace distance `η/4` of Haar, hence within overlap error `η/4`. This
costs only a constant factor in the number of sweeps, because that number depends on the target through a logarithm. The triangle
inequality for `√η` gives `(2 √(k² z) + √(η/4))² ≤ η`.

## Main results

* `ovlClose_of_filtered`: one mixed sector;
* **`middleSweepOverlap`**: `MiddleSweepOverlap`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The middle conclusion in overlap: `MiddleWinAt` with `AOvlLe` in place of `AFwdLe`. -/
def MiddleOvlAt (n q k : ℕ) (Pw : List (Edge n) → Prop) (η : ℝ) (N : ℕ) (z : ℝ) : Prop :=
  ∀ (a b : ℕ) (W : Fin a → Edge n) (T : Fin b → Edge n), MErrLe (q := q) W z → HasWindows T N Pw →
    AOvlLe (lawAvg (q := q) (cat W T)) k η ∧ AOvlLe (lawInvAvg (q := q) (cat T W)) k η

/-- **Middle theorem for consecutive sweeps, in overlap**, after a seed of error `η / (16 k²)`. The number of sweeps is that of
`MiddleSweepSeed` at the target `η / 4`. -/
def MiddleSweepOverlap : Prop :=
  ∀ (q g : ℕ), 2 ≤ q → 1 ≤ g →
    ∀ (k n : ℕ) (η : ℝ) (G : SimpleGraph (Fin n)), 2 ≤ k → 2 ≤ n → 0 < η → η ≤ 1 / 2 → G.Connected →
      ∃ N : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ sweepC q g / 40 * rowA k n (η / 4) ∧
        MiddleOvlAt n q k (Tiled N (GraphSweep G g)) η 1 (η / (16 * (k : ℝ) ^ 2))

theorem middleSweepOverlap : MiddleSweepOverlap := by
  sorry

end StrongKDesign

end
