import Designs.Operational.Relative
import Designs.Operational.RelativeForms
import Misc.Designs.Sharpenings.GridWeak.Site
import Misc.Designs.Sharpenings.GridWeak.Statement

/-!
# Grid brickwork, two copies, weak relative error: proof
-/

open Finset Matrix

noncomputable section

namespace StrongDesign.GridWeak

open BlockEquilibration
open StrongDesign (brickLayer IsBrickOrder GateDisjoint)
open private tilt from Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks

variable {n L D : ℕ}

theorem ratio_of_compare_col {q c : ℝ} (hq : 1 < q) (hc : 0 < c) {S : List (Gate n)} {σ : Config n}
    (h : ∀ τ τ', parity τ = parity σ → parity τ' = parity σ →
      c * (schedKernel q S σ τ / piWeight q τ) ≤ schedKernel q S σ τ' / piWeight q τ')
    (τ : Config n) (hτ : parity σ = parity τ) :
    c ≤ schedKernel q S σ τ / sectorWeight q τ ∧ schedKernel q S σ τ / sectorWeight q τ ≤ 1 / c := sorry

theorem flips_tree {f : Config n → ℝ} (hf : ∀ x, 0 ≤ f x) (par : Fin n → Fin n)
    (hpar : ∀ x : Fin n, x.1 ≠ 0 → (par x).1 < x.1) (w : Fin n → ℝ) (h0 : ∀ x, 0 ≤ w x) (h1 : ∀ x, w x ≤ 1)
    (h : ∀ (x : Fin n) (hx : x.1 ≠ 0), FlipLe f ⟨x, par x, fun he => (hpar x hx).ne (congrArg Fin.val he.symm)⟩ (w x))
    {x y : Config n} (hxy : parity x = parity y) : (∏ i, w i) * f x ≤ f y := sorry

/-- The parameters exist. -/
theorem exists_params {q ε : ℝ} (hq : 2 ≤ q) (hD : 2 ≤ D) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hL : 1000 * D * (1 + Real.log ((L : ℝ) ^ D / ε)) ^ 2 ≤ L) :
    ∃ (w₁ w₂ P m T₀ : ℕ) (B : ℝ), T₀ = 2 * D * (w₁ + w₂ + (P + 1)) ∧ 2 * (rad m T₀ : ℝ) + 3 ≤ B ∧ B ≤ L ∧
      (1 - pPrime q) ^ w₁ * B ^ D ≤ 1 / 3 ∧ 3 * B ^ D * (1 - pPrime q / 2) ^ w₂ ≤ 1 ∧
      (L : ℝ) * eta q ^ (4 * P) ≤ ε / (72 * B ^ D) ∧ eta q ^ (D * P) ≤ ε / (72 * B ^ D) ∧
      (L : ℝ) ^ D * (1 / 3) ^ m ≤ ε / 8 ∧
      (T₀ : ℝ) ≤ Real.log ((L : ℝ) ^ D) / (2 * Real.log ((q ^ 2 + 1) / (2 * q))) + 10 * D * Real.log (1 / ε) +
        500 * D ^ 3 * (1 + Real.log (1 + Real.log ((L : ℝ) ^ D / ε))) := sorry

/-- The target follows from its version for the kernel. -/
theorem gridWeakRel : StrongKDesign.GridWeakRel := sorry

end StrongDesign.GridWeak

end
