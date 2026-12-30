import Misc.Designs.Sharpenings.GridWeak.Final
import Misc.Designs.Sharpenings.GridWeakAdditive.RoundTrip

/-!
# Additive error of a circuit from the weights of small sets in one half of the round trip

`K = N M` layers followed by the same layers in reversed order are again a circuit in which each window of `N` layers
contains every edge. So `isRelativeDesign_of_shells` applies to this round trip, although its layers are not periodic.

* `foldLay`, `ShellGeom.fold`: the layers `0, …, K - 1, K - 1, …, 0`. `revLay`, `ShellGeom.rev`: the layers
  `K - 1, …, 0`.
* `wt_append_le`: the weight over two pieces of a circuit is at most the product of the weights over the pieces.
* `isWeakDesign_of_shells`: additive error `ε` of the first `N M` layers of a `ShellGeom`, from bounds on the weights of
  the sets in a box, in both directions.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive

open BlockEquilibration (pPrime)
open GridWeak (ShellGeom wt cone rad)
open ApproxDesign (IsWeakDesign circuitLaw)

variable {n D R N q : ℕ}

/-- The layers `0, …, K - 1` followed by the same layers in reversed order. -/
def foldLay (lay : ℕ → List (Edge n)) (K t : ℕ) : List (Edge n) :=
  if t < K then lay t else if t < 2 * K then (lay (2 * K - 1 - t)).reverse else lay t

/-- The layers `K - 1, …, 0`. -/
def revLay (lay : ℕ → List (Edge n)) (K t : ℕ) : List (Edge n) :=
  if t < K then (lay (K - 1 - t)).reverse else lay t

theorem flatMap_foldLay (lay : ℕ → List (Edge n)) (K : ℕ) : (List.range (2 * K)).flatMap (foldLay lay K) =
    (List.range K).flatMap lay ++ ((List.range K).flatMap lay).reverse := by
  sorry

theorem flatMap_revLay (lay : ℕ → List (Edge n)) (K : ℕ) :
    (List.range K).flatMap (revLay lay K) = ((List.range K).flatMap lay).reverse := by
  sorry

/-- The round trip over `M` periods. -/
def fold (G : ShellGeom n D R N) (M : ℕ) : ShellGeom n D R N :=
  { G with
    lay := foldLay G.lay (N * M)
    lay_pairwise := by sorry
    lay_adj := by sorry
    adj_gate := by sorry }

/-- The first `M` periods in reversed order. -/
def rev (G : ShellGeom n D R N) (M : ℕ) : ShellGeom n D R N :=
  { G with
    lay := revLay G.lay (N * M)
    lay_pairwise := by sorry
    lay_adj := by sorry
    adj_gate := by sorry }

/-- **The weights of two pieces multiply.** -/
theorem wt_append_le {r θ : ℝ} (hr : 1 < r) (V W : List (Edge n)) (A : Finset (Fin n)) (hθ : 0 ≤ θ)
    (h : ∀ B : Finset (Fin n), B.Nonempty → B ⊆ cone V A → wt r W B ≤ θ) : wt r (V ++ W) A ≤ θ * wt r V A := by
  sorry

/-- **Additive error from the weights of small sets.** The circuit has `w₁ + w₂ + P` periods of `N` layers. `θ₁` bounds the
weight over `P` periods, the last ones forwards or the first ones backwards, and `θ₂` the weight over the whole circuit,
forwards or backwards. -/
theorem isWeakDesign_of_shells (G : ShellGeom n D R N) (hq : 2 ≤ q) (hn : 2 ≤ n) (hD : 1 ≤ D) (hN : 1 ≤ N)
    {w₁ w₂ P M m : ℕ} {B ε : ℝ} (hM : M = w₁ + w₂ + P) (hB : 2 * (rad m (2 * (N * M)) : ℝ) + 3 ≤ B) (hBR : B ≤ R)
    (hw₁ : (1 - pPrime q) ^ w₁ * B ^ D ≤ 1 / 3) (hw₂ : 3 * B ^ D * (1 - pPrime q / 2) ^ w₂ ≤ 1) (θ₁ θ₂ : Fin n → ℝ)
    (h₁ : ∀ x, ∀ A : Finset (Fin n), A.Nonempty → A ⊆ G.box x (rad m (2 * (N * M)) - N * P) →
      wt q ((List.range' (N * (w₁ + w₂)) (N * P)).flatMap G.lay) A ≤ θ₁ x)
    (h₁' : ∀ x, ∀ A : Finset (Fin n), A.Nonempty → A ⊆ G.box x (rad m (2 * (N * M)) - N * P) →
      wt q ((List.range (N * P)).flatMap G.lay).reverse A ≤ θ₁ x)
    (h₂ : ∀ x, ∀ A : Finset (Fin n), A.Nonempty → A ⊆ G.box x (rad m (2 * (N * M)) - N * M) →
      wt q ((List.range (N * M)).flatMap G.lay) A ≤ θ₂ x)
    (h₂' : ∀ x, ∀ A : Finset (Fin n), A.Nonempty → A ⊆ G.box x (rad m (2 * (N * M)) - N * M) →
      wt q ((List.range (N * M)).flatMap G.lay).reverse A ≤ θ₂ x)
    (hθ : ∀ x, θ₁ x * θ₂ x ≤ 1 / 6) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hsum : ∑ x, (9 * (θ₁ x * θ₂ x) + (1 / 3) ^ m) ≤ ε ^ 2 / 4) :
    IsWeakDesign (circuitLaw q ((List.range (N * M)).flatMap G.lay).get) 2 ε := by
  sorry

end StrongDesign.GridAdditive

end
