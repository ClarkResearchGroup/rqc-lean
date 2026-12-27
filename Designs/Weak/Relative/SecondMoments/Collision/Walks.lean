import Designs.Weak.Relative.SecondMoments.Collision.Defs

/-!
# Repeated steps win against the cuts

Step 6 of the plan. `iterate_le`: let `f` be a function on sets that vanishes at the empty set and the set of all sites
and satisfies `f B ≤ K R^(cuts F E) y^|E Δ B|` for every `E`. If one step satisfies `StepBound` with the factor `κ m` and
`R^m (κ m)^k ≤ 2^(-m)` for all `m ≥ 1`, then `k` steps bring `f` below `K`.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ}

theorem iterate_le (F : List (Fin n)) (hF : IsOrder F) {y K R : ℝ} {κ : ℕ → ℝ} (hy : 1 ≤ y) (hK : 0 ≤ K) (hR : 1 ≤ R)
    (hκ0 : ∀ m, 0 ≤ κ m) (hκ1 : ∀ m, κ m ≤ 1) {T : (Finset (Fin n) → ℝ) → Finset (Fin n) → ℝ}
    (hadd : ∀ f g, T (f + g) = T f + T g) (hsmul : ∀ (c : ℝ) f, T (c • f) = c • T f)
    (hT : StepBound F y κ T) (hT1 : StepBound F 1 κ T)
    (habs : ∀ f : Finset (Fin n) → ℝ, f ∅ = 0 → f univ = 0 → T f ∅ = 0 ∧ T f univ = 0)
    {f : Finset (Fin n) → ℝ} (h0 : ∀ B, 0 ≤ f B) (hemp : f ∅ = 0) (huniv : f univ = 0)
    (hf : ∀ E B, Transient B → f B ≤ K * R ^ cuts F E * y ^ (symmDiff E B).card)
    {k : ℕ} (hk : ∀ m, 1 ≤ m → R ^ m * κ m ^ k ≤ (1 / 2) ^ m) (A : Finset (Fin n)) : T^[k] f A ≤ K := by sorry

end BlockEquilibration.Collision

end
