import Misc.Designs.Sharpenings.GridWeakAdditive.Fold
import Misc.Designs.Sharpenings.GridWeakAdditive.Reverse
import Misc.Designs.Sharpenings.TorusWeakRel.Upper

/-!
# Brickwork on the open two-dimensional grid, weak additive error: the sharp upper bound from the weights near the sides

`openAdditive_upper`: depth `(1 + η) log n / (2 log (1/b))`, `b = decayRate q σ`, is enough for additive error
`ε ≥ L ^ (-δ)`, given two bounds on the weight of a set in a box:

* a box that stays away from all sides: at most `supWeight`, the bound of the infinite grid;
* a box that comes near at most one side: at most `(2/(q² + 1)) ^ (2 P)` over `P + 1` periods.

There are `L²` sites of the first kind, `O(L polylog L)` of the second kind and `O(polylog L)` near a corner. Since
`2/(q² + 1) ≤ b`, the sites near a side contribute less than those in the interior. Near a corner the count of conflicts
(`wt_grid_le`) is enough.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive

open GridWeak (wt box slab cuts)
open TorusWeak (Paired supWeight decayRate)
open ApproxDesign (IsWeakDesign circuitLaw)

theorem openAdditive_upper {q : ℕ} {σ : ℕ → Fin 2 × Fin 2} (hq : 2 ≤ q) (hσ : Paired 2 σ)
    (hint : ∀ (τ : ℕ → Fin 2 × Fin 2) (L : ℕ) (z : Fin (L ^ 2)) (ρ a s R : ℕ) (A : Finset (Fin (L ^ 2))), Paired 2 τ →
      ρ + s ≤ R → 2 * R + 2 ≤ L → cuts z R = ∅ → A ⊆ box z ρ →
        wt (q : ℝ) (slab L 2 τ (2 * 2 * a) s) A ≤ supWeight q τ s)
    (hside : ∀ (τ : ℕ → Fin 2 × Fin 2) (L : ℕ) (z : Fin (L ^ 2)) (ρ a P R : ℕ) (i : Fin 2) (A : Finset (Fin (L ^ 2))),
      Paired 2 τ → ρ + 2 * 2 * (P + 1) ≤ R → 2 * R + 2 ≤ L → cuts z R ⊆ {i} → A ⊆ box z ρ →
        wt (q : ℝ) (slab L 2 τ (2 * 2 * a) (2 * 2 * (P + 1))) A ≤ (2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * P))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ (L T : ℕ) (ε : ℝ), L₀ ≤ L → 0 < ε → ε ≤ 1 → Real.log (1 / ε) ≤ δ * Real.log L →
      (1 + η) * (Real.log ((L : ℝ) ^ 2) / (2 * Real.log (1 / decayRate q σ))) ≤ T →
      IsWeakDesign (circuitLaw q (brickwork L 2 T σ).get) 2 ε := by
  sorry

end StrongDesign.GridAdditive

end
