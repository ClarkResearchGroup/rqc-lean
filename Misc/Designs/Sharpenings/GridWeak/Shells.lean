import Misc.Designs.Sharpenings.GridWeak.Process

/-!
# Decoupling by one shell, and the reordering of gates
-/

open Finset Matrix

noncomputable section

namespace StrongDesign.GridWeak

open BlockEquilibration
open StrongDesign (brickLayer IsBrickOrder GateDisjoint)
open private tilt from Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks

variable {n L D : ℕ}

theorem near_one {q : ℝ} (hq : 1 < q) (σ : Config n) (d : Gate n) (R : List (Edge n)) (X : SLab n) :
    Near q σ d 1 R X := sorry

theorem near_of_shell {q κ : ℝ} (hq : 1 < q) (hκ : κ ≤ 1 / 2) {I S O : Finset (Fin n)}
    (hcov : I ∪ S ∪ O = univ) (hIS : Disjoint I S) (hIO : Disjoint I O) (hSO : Disjoint S O) (hS : S.Nonempty)
    {d : Gate n} (hd1 : d.fst ∈ I) (hd2 : d.snd ∈ I) {R₁ R₂ : List (Edge n)}
    (h₁ : ∀ e ∈ R₁, (e.1.1 ∈ I ∧ e.1.2 ∈ I) ∨ (e.1.1 ∈ O ∧ e.1.2 ∈ O))
    (h₂ : Disjoint (cone I R₂) (cone O R₂))
    (hloc : ∀ h : Config n → ℝ, (∀ y, 0 ≤ h y) → DepOn h I → ∀ σ, |app q R₂ h σ - avg q σ h| ≤ κ * avg q σ h)
    {X : SLab n} (hX : Single d X) (hl : ∀ x ∈ S, ∀ y ∈ S, X.l x = X.l y) (σ : Config n) :
    Near q σ d (2 * κ) (R₁ ++ R₂) X := sorry

theorem near_step {q κ lam p : ℝ} (hq : 1 < q) (hκ : 0 ≤ κ) (hlam : 0 ≤ lam) {d : Gate n}
    (Q : ℕ → Finset (Fin n)) (W : ℕ → List (Edge n)) (w : ℕ)
    (hne : (Q w).Nonempty) (hsub : ∀ j < w, Q (j + 1) ⊆ Q j) (hW : ∀ j < w, ∀ e ∈ W j, e.1.1 ∈ Q j ∧ e.1.2 ∈ Q j)
    (hconn : ∀ j < w, ∀ f : Fin n → Fin n, (∀ e ∈ W j, f e.1.1 = f e.1.2) →
      ∀ x ∈ Q (j + 1), ∀ y ∈ Q (j + 1), f x = f y)
    (hd1 : d.fst ∉ Q 0) (hd2 : d.snd ∉ Q 0) (hp : (1 - pPrime q) ^ w * (Q 0).card ≤ p)
    {R : List (Edge n)} {σ : Config n} (hbad : ∀ Y, Single d Y → Near q σ d lam R Y)
    (hgood : ∀ Y, Single d Y → (∀ x ∈ Q w, ∀ y ∈ Q w, Y.l x = Y.l y) → Near q σ d κ R Y)
    {X : SLab n} (hX : Single d X) : Near q σ d (κ + p * lam) ((List.range w).flatMap W ++ R) X := sorry

theorem app_split {q : ℝ} (hq : 1 < q) (G C D : ℕ → List (Edge n)) (w : ℕ)
    (hG : ∀ t < w, (G t).Pairwise GateDisjoint) (hp : ∀ t < w, (G t).Perm (C t ++ D t))
    (hCD : ∀ t' < w, ∀ t < t', ∀ d ∈ D t, ∀ c ∈ C t', GateDisjoint d c) (h : Config n → ℝ) :
    app q ((List.range w).flatMap G) h = app q ((List.range w).flatMap C ++ (List.range w).flatMap D) h := sorry

theorem near_append {q lam : ℝ} (hq : 1 < q) {d : Gate n} {R : List (Edge n)} {X : SLab n}
    (h : ∀ σ, Near q σ d lam R X) (E : List (Edge n)) (σ : Config n) : Near q σ d lam (R ++ E) X := sorry

end StrongDesign.GridWeak

end
