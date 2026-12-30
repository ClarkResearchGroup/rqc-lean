import Misc.Designs.Sharpenings.GridWeakAdditive.AdditiveTest
import Misc.Designs.Sharpenings.GridWeakAdditive.Reverse
import Misc.Designs.Sharpenings.GridWeakAdditive.RoundTrip
import Misc.Designs.Sharpenings.TorusWeakRel.Lower

/-!
# The lower bound on the depth for weak additive error, for every grid with room for independent translates

* `HasTranslates`: translates of a finite set of the infinite grid behave independently under the gates `l`.
* `additive_lower`: a family of circuits with this property has constant error `ε < 1` against `k ≥ 2` parallel queries
  only at depth `(1 - η) log n / (2 log (1/b))` or more, `b` the decay rate.

Some set of diameter `O(T²)` keeps the weight `κ b ^ T`. There is room for `n / polylog n` translates of it, and
`additive_test` gives `n b ^ (2 T) ≤ polylog n`.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive

open TorusWeak (Paired decayRate dirs hop run)
open StrongKDesign (WeakErrLe lawAvg)
open StrongDesign.WeakRelativeLower (schedAct)

variable {q D : ℕ} {σ : ℕ → Fin D × Fin 2}

/-- For every finite set `A` of diameter `R` there are `M ^ D` disjoint sets of the same size on the grid of side `L` that
behave independently under the gates `l`, each like `A` under the layers `σ 0, …, σ (T - 1)` of the infinite grid, if there
is room for cells of side `d ≥ 2 (R + T) + 2`. -/
def HasTranslates (q : ℕ) {D : ℕ} (σ : ℕ → Fin D × Fin 2) (L T : ℕ) (l : List (Edge (L ^ D))) : Prop :=
  ∀ (A : Finset (Fin D → ℤ)) (R d M : ℕ), (∀ x ∈ A, ∀ y ∈ A, ∀ i, |x i - y i| ≤ R) → A.Nonempty → Even d →
    2 * (R + T) + 2 ≤ d → M * d ≤ L → ∃ B : (Fin D → Fin M) → Finset (Fin (L ^ D)),
      (Pairwise fun i j => Disjoint (B i) (B j)) ∧ (∀ i, (B i).card = A.card) ∧ ∀ I : Finset (Fin D → Fin M),
        schedAct (q : ℝ) l (fun _ => 1) (I.biUnion B) = run (hop q) (dirs σ 0 T) (fun _ => 1) A ^ I.card

theorem additive_lower (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) (good : ℕ → Prop)
    (C : ∀ L : ℕ, ℕ → List (Edge (L ^ D))) (hC : ∀ L T T', T ≤ T' → ∃ S, C L T' = C L T ++ S)
    (htr : ∀ L P, 1 ≤ L → good L → HasTranslates q (revOrder σ) L (2 * D * P) (C L (2 * D * P)).reverse)
    {η ε : ℝ} (hη : 0 < η) (hε : ε < 1) :
    ∃ L₀ : ℕ, ∀ L T k : ℕ, L₀ ≤ L → good L → 2 ≤ k → WeakErrLe (lawAvg (q := q) (C L T).get) k ε →
      (1 - η) * (Real.log ((L : ℝ) ^ D) / (2 * Real.log (1 / decayRate q σ))) ≤ T := by
  sorry

end StrongDesign.GridAdditive

end
