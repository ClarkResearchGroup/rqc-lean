import Misc.Designs.Sharpenings.GridWeak.Boxes

/-!
# Conflicts of a set of sites with the layers of the brickwork
-/

open Finset Matrix

noncomputable section

namespace StrongDesign.GridWeak

open BlockEquilibration
open StrongDesign (brickLayer IsBrickOrder GateDisjoint)
open private tilt from Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks

variable {n L D : ℕ}

theorem wt_layer_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {G W : List (Edge n)} (hG : G.Pairwise GateDisjoint)
    {A : Finset (Fin n)} (M : ℕ) (h : ∀ A', Succ G A A' → A'.Nonempty → wt r W A' ≤ r ^ (M - conf G A)) :
    wt r (G ++ W) A ≤ r ^ M := sorry

/-- One block in a direction in which the sets stay away from the sides. -/
theorem block_free {j₀ j : Fin D} (hj : j₀ ≠ j) {p₀ p p' : Fin 2} (hp : p ≠ p') {A A₁ A₂ : Finset (Fin (L ^ D))}
    (hA : ∀ e ∈ brickLayer L D j₀ p₀, (e.1.1 ∈ A ↔ e.1.2 ∈ A)) (h₁ : Succ (brickLayer L D j p) A A₁)
    (h₂ : Succ (brickLayer L D j p') A₁ A₂) (hne : A₂.Nonempty)
    (hs : ∀ x, x ∈ A ∨ x ∈ A₁ ∨ x ∈ A₂ → 1 ≤ dg x j ∧ dg x j + 2 ≤ L) :
    4 ≤ conf (brickLayer L D j p) A + conf (brickLayer L D j p') A₁ + idle j₀ p₀ A ∧ idle j p' A₂ = 0 := sorry

/-- One block in any direction. -/
theorem block_any (hL : 5 ≤ L) {j : Fin D} {p p' : Fin 2} (hp : p ≠ p') {A A₁ A₂ : Finset (Fin (L ^ D))}
    (h₁ : Succ (brickLayer L D j p) A A₁) (h₂ : Succ (brickLayer L D j p') A₁ A₂) (hne : A₂.Nonempty)
    {u : ℕ} (hu : u < L) (hs : ∀ x, x ∈ A ∨ x ∈ A₁ → dg x j ≠ u) :
    1 ≤ conf (brickLayer L D j p) A + conf (brickLayer L D j p') A₁ ∧
      idle j p' A₂ ≤ conf (brickLayer L D j p) A + conf (brickLayer L D j p') A₁ := sorry

theorem wt_grid_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hD : 2 ≤ D) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    (hpair : ∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) (z : Fin (L ^ D)) {ρ P a : ℕ}
    (hL : 2 * (ρ + 2 * D * (P + 1)) + 2 ≤ L) {A : Finset (Fin (L ^ D))} (hA : A.Nonempty) (hAb : A ⊆ box z ρ) :
    wt r (slab L D σ (2 * D * a) (2 * D * (P + 1))) A ≤
      r ^ (if (cuts z (ρ + 2 * D * (P + 1))).card = D then D * P
        else 4 * (D - (cuts z (ρ + 2 * D * (P + 1))).card) * P) := sorry

end StrongDesign.GridWeak

end
