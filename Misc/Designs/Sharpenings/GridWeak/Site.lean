import Misc.Designs.Sharpenings.GridWeak.Conflicts
import Misc.Designs.Sharpenings.GridWeak.Local
import Misc.Designs.Sharpenings.GridWeak.Shells

/-!
# The flip of one grid edge
-/

open Finset Matrix

noncomputable section

namespace StrongDesign.GridWeak

open BlockEquilibration
open StrongDesign (brickLayer IsBrickOrder GateDisjoint)
open private tilt from Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks

variable {n L D : ℕ}

/-- The bound for the flip of a grid edge. -/
theorem near_site {q B : ℝ} (hq : 2 ≤ q) (hD : 2 ≤ D) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    (hpair : ∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) {w₁ w₂ P m T₀ : ℕ} (hT : T₀ = 2 * D * (w₁ + w₂ + (P + 1)))
    (hB : 2 * (rad m T₀ : ℝ) + 3 ≤ B) (hBL : B ≤ L) (hw₁ : (1 - pPrime q) ^ w₁ * B ^ D ≤ 1 / 3)
    (hw₂ : 3 * B ^ D * (1 - pPrime q / 2) ^ w₂ ≤ 1) {x y : Fin (L ^ D)} (hxy : gridDAdj L D x y) {θ : ℝ}
    (hθ : eta q ^ (if (cuts x (rad m T₀)).card = D then D * P else 4 * (D - (cuts x (rad m T₀)).card) * P) ≤ θ)
    (hθ' : θ ≤ 1 / 6) (τ ς : Config (L ^ D)) :
    Near q ς ⟨x, y, GridD.gridDAdj_ne hxy⟩ (9 * θ + (1 / 3) ^ m) (slab L D σ 0 T₀) (SLab.init τ) := sorry

end StrongDesign.GridWeak

end
