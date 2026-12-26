import Misc.Designs.Sharpenings.GridWeak.Defs

/-!
# Boxes of the grid
-/

open Finset Matrix

noncomputable section

namespace StrongDesign.GridWeak

open BlockEquilibration
open StrongDesign (brickLayer IsBrickOrder GateDisjoint)
open private tilt from Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks

variable {n L D : ℕ}

theorem box_mono (z : Fin (L ^ D)) {ρ ρ' : ℕ} (h : ρ ≤ ρ') : box z ρ ⊆ box z ρ' := sorry

theorem mem_box_of_adj {z x y : Fin (L ^ D)} {ρ : ℕ} (h : gridDAdj L D x y) (hx : x ∈ box z ρ) :
    y ∈ box z (ρ + 1) := sorry

theorem card_box_le (z : Fin (L ^ D)) (ρ : ℕ) : (box z ρ).card ≤ (2 * ρ + 1) ^ D := sorry

theorem exists_notMem_box (hD : 1 ≤ D) (z : Fin (L ^ D)) {ρ : ℕ} (h : 2 * ρ + 2 ≤ L) : ∃ x, x ∉ box z ρ := sorry

theorem cone_box {σ : ℕ → Fin D × Fin 2} (z : Fin (L ^ D)) (ρ a s : ℕ) :
    cone (box z ρ) (slab L D σ a s) ⊆ box z (ρ + s) := sorry

theorem cone_compl_box {σ : ℕ → Fin D × Fin 2} (z : Fin (L ^ D)) (ρ a s : ℕ) :
    Disjoint (cone (univ \ box z (ρ + s)) (slab L D σ a s)) (box z ρ) := sorry

theorem shell_connected (hD : 2 ≤ D) {z : Fin (L ^ D)} {a b : ℕ} (hab : a < b) (hb : 2 * b + 2 ≤ L)
    {α : Type} (f : Fin (L ^ D) → α)
    (hf : ∀ x ∈ box z b \ box z a, ∀ y ∈ box z b \ box z a, gridDAdj L D x y → f x = f y) :
    (box z b \ box z a).Nonempty ∧ ∀ x ∈ box z b \ box z a, ∀ y ∈ box z b \ box z a, f x = f y := sorry

theorem sum_sites_le {δ B : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hL : 1 ≤ L) (hD : 1 ≤ D) {ρ P : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (h1 : (L : ℝ) * r ^ (4 * P) ≤ δ) (h2 : r ^ (D * P) ≤ δ) (hB : 2 * (ρ : ℝ) + 3 ≤ B) :
    ∑ z : Fin (L ^ D), r ^ (if (cuts z ρ).card = D then D * P else 4 * (D - (cuts z ρ).card) * P) ≤ δ * B ^ D := sorry

end StrongDesign.GridWeak

end
