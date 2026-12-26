import Misc.Designs.Sharpenings.GridWeak.Defs

/-!
# Functions of the signs near one site
-/

open Finset Matrix

noncomputable section

namespace StrongDesign.GridWeak

open BlockEquilibration
open StrongDesign (brickLayer IsBrickOrder GateDisjoint)
open private tilt from Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks

variable {n L D : ℕ}

theorem app_charF_sub_le {q : ℝ} (hq : 1 < q) (R : List (Edge n)) (A : Finset (Fin n)) {σ σ' : Config n}
    (h : parity σ = parity σ') :
    |app q R (charF A) σ - app q R (charF A) σ'| ≤ 2 * wt (eta q) R A := sorry

theorem local_bound {q : ℝ} (hq : 2 ≤ q) {I : Finset (Fin n)} (hIne : I.Nonempty) {Bs : List (List (Edge n))}
    (hB : ∀ B ∈ Bs, IsWindow B) {R : List (Edge n)} {x₀ : Fin n} (hx : x₀ ∉ cone I Bs.flatten) {θ : ℝ}
    (hθ : ∀ A : Finset (Fin n), A.Nonempty → A ⊆ cone I Bs.flatten → wt (eta q) R A ≤ θ)
    (hδ : 3 * ((I.card : ℝ) + 1) * (1 - pPrime q / 2) ^ Bs.length ≤ 1)
    {h : Config n → ℝ} (h0 : ∀ y, 0 ≤ h y) (hI : DepOn h I) (σ : Config n) :
    |app q (Bs.flatten ++ R) h σ - avg q σ h| ≤ 3 * θ * avg q σ h := sorry

end StrongDesign.GridWeak

end
