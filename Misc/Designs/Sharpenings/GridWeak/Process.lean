import Misc.Designs.Sharpenings.GridWeak.Defs

/-!
# Labels on one shell: the number of labels decreases
-/

open Finset Matrix

noncomputable section

namespace StrongDesign.GridWeak

open BlockEquilibration
open StrongDesign (brickLayer IsBrickOrder GateDisjoint)
open private tilt from Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks

variable {n L D : ℕ}

theorem val_append {q : ℝ} (hq : 1 < q) (σ : Config n) (W R : List (Edge n)) (X : SLab n) :
    val q σ (W ++ R) X = tilt q (val q σ R) W X := sorry

theorem merge_g_comm (X : SLab n) {a b : Fin n} (h : a ≠ b) : (X.merge a b).g = (X.merge b a).g := sorry

theorem val_move_le_merge {q : ℝ} (hq : 1 < q) (σ : Config n) (R : List (Edge n)) (X : SLab n) {i j : Fin n}
    (h : X.l i ≠ X.l j) :
    val q σ R (X.move i (X.l j)) ≤ val q σ R (X.merge (X.l i) (X.l j)) := sorry

theorem tilt_mono_inv {q : ℝ} (hq : 1 < q) {G G' : SLab n → ℝ} (J : List (Edge n) → SLab n → Prop)
    (hsame : ∀ e S X, J (e :: S) X → X.l e.1.1 = X.l e.1.2 → J S X)
    (hstep : ∀ e S X, J (e :: S) X → X.l e.1.1 ≠ X.l e.1.2 →
      J S (X.merge (X.l e.1.1) (X.l e.1.2)) ∧ J S (X.move e.1.1 (X.l e.1.2)) ∧ J S (X.move e.1.2 (X.l e.1.1)))
    (hG : ∀ Y, J [] Y → G Y ≤ G' Y) (S : List (Edge n)) (X : SLab n) (hX : J S X) :
    tilt q G S X ≤ tilt q G' S X := sorry

theorem tilt_numLabels_le {q : ℝ} (hq : 1 < q) (hn : 1 ≤ n) (σ : Config n) (W R : List (Edge n)) (X : SLab n) :
    tilt q (fun Y => (numLabels Y.l : ℝ) * val q σ R Y) W X ≤
      ((numLabels X.l : ℝ) - pPrime q * merges X.l W) * val q σ (W ++ R) X := sorry

theorem period_le {q : ℝ} (hq : 1 < q) {Q Q' : Finset (Fin n)} (hne : Q'.Nonempty) (hsub : Q' ⊆ Q)
    {W : List (Edge n)} (hW : ∀ e ∈ W, e.1.1 ∈ Q ∧ e.1.2 ∈ Q)
    (hconn : ∀ f : Fin n → Fin n, (∀ e ∈ W, f e.1.1 = f e.1.2) → ∀ x ∈ Q', ∀ y ∈ Q', f x = f y)
    (σ : Config n) (R : List (Edge n)) (X : SLab n) :
    tilt q (fun Y => ((cnt Q' Y : ℝ) - 1) * val q σ R Y) W X ≤
      (1 - pPrime q) * ((cnt Q X : ℝ) - 1) * val q σ (W ++ R) X := sorry

theorem periods_le {q : ℝ} (hq : 1 < q) (Q : ℕ → Finset (Fin n)) (W : ℕ → List (Edge n)) (w : ℕ)
    (hne : (Q w).Nonempty) (hsub : ∀ j < w, Q (j + 1) ⊆ Q j) (hW : ∀ j < w, ∀ e ∈ W j, e.1.1 ∈ Q j ∧ e.1.2 ∈ Q j)
    (hconn : ∀ j < w, ∀ f : Fin n → Fin n, (∀ e ∈ W j, f e.1.1 = f e.1.2) →
      ∀ x ∈ Q (j + 1), ∀ y ∈ Q (j + 1), f x = f y)
    (σ : Config n) (R : List (Edge n)) (X : SLab n) :
    tilt q (fun Y => ((cnt (Q w) Y : ℝ) - 1) * val q σ R Y) ((List.range w).flatMap W) X ≤
      (1 - pPrime q) ^ w * (Q 0).card * val q σ ((List.range w).flatMap W ++ R) X := sorry

end StrongDesign.GridWeak

end
