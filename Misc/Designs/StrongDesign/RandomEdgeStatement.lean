import Designs.Model.TwoQueries.RandomEdgeStatement
import Misc.Designs.StrongDesign.DepthStatement

/-!
# Gates on independently sampled edges: Propositions R1, R4 and K1 (statements)

Note: `Designs/TwoCopies/note/random_edges.md` (R1, R4, K1), 2026-11-22. This file imports only Mathlib (through
`StrongDesign.RandomEdgeStatement`). It holds the part of `Misc/Designs/StrongDesign/RandomEdgeStatement.lean` that was
superseded by Theorem U and the profile bound (`StrongDesignRandomEdgeProfile`). The model and the annealed voter
`abarFrom` are those of `StrongDesign.RandomEdgeStatement`. Proofs: `Misc/Designs/StrongDesign/PropR.lean`,
`Misc/Designs/StrongDesign/CompleteK1.lean`.

## Main definitions

* `drift q = 2p − 1`, `kappa0 n q = min((2/3)(2 drift − 1), (1 − p/2)(n − 1)/n)`.

## Main statements

* `PropR1`: `abar_y ≤ q^{n−2}(1 − (1 − η) c_G)^T`, `c_G` the minimum cut weight; `PropR4`:
  `abar_y ≤ (n − 1)² (1 − κ₀ n ĉ)^T`, `κ₀ = kappa0 n q`.
* `CompleteK1`: on the complete graph with uniform ordered pairs, `q = 2`, `n ≥ 107`:
  `abar_y ≤ 501 (n − 1)² (1 − 1/(n − 1))^T`; `CompleteK1Tau`: `T ≥ (n − 1)(3 log n + log(1/ε) + 6.3)` gives
  advantage `≤ ε`.
-/

open Real

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

/-- `drift = 2p − 1`. -/
def drift (q : ℕ) : ℝ := 2 * coefP q - 1

/-- `κ₀ = min((2/3)(2 drift − 1), (1 − p/2)(n − 1)/n)` of R4. -/
def kappa0 (n q : ℕ) : ℝ := min (2 / 3 * (2 * drift q - 1)) ((1 - coefP q / 2) * (n - 1) / n)

/-! ## Statements -/

/-- Proposition R1: with `c_G ≤ w(∂A)` for every non-absorbed `A`, `ᾱ_y(T) ≤ q^{n−2} (1 − (1 − η) c_G)^T`. -/
def PropR1 : Prop :=
  ∀ (n q : ℕ) (w : Edge n → ℝ) (cG : ℝ), 2 ≤ q → 2 ≤ n → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 →
    (∀ A : Finset (Fin n), ¬ Absorbed A → cG ≤ cutW w A) →
    ∀ (T : ℕ) (y : Fin n), abarFrom q w T {y} ≤ (q : ℝ) ^ (n - 2) * (1 - (1 - coefEta q) * cG) ^ T

/-- Proposition R4: with the sparsest cut `ĉ`, `ᾱ_y(T) ≤ (n − 1)² (1 − κ₀ n ĉ)^T`. -/
def PropR4 : Prop :=
  ∀ (n q : ℕ) (w : Edge n → ℝ) (chat : ℝ), 2 ≤ q → 2 ≤ n → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 → 0 ≤ chat →
    (∀ A : Finset (Fin n), ¬ Absorbed A → chat * (A.card * (n - A.card : ℝ)) ≤ cutW w A) →
    ∀ (T : ℕ) (y : Fin n), abarFrom q w T {y} ≤ ((n : ℝ) - 1) ^ 2 * (1 - kappa0 n q * n * chat) ^ T

/-- K1: complete graph, uniform ordered pairs, `q = 2`, `n ≥ 107`: `ᾱ_y(T) ≤ 501 (n − 1)² (1 − 1/(n − 1))^T`. -/
def CompleteK1 : Prop :=
  ∀ (n : ℕ), 107 ≤ n → ∀ (T : ℕ) (y : Fin n),
    abarFrom 2 (fun _ : Edge n => 1 / ((n : ℝ) * (n - 1))) T {y} ≤
      501 * ((n : ℝ) - 1) ^ 2 * (1 - 1 / ((n : ℝ) - 1)) ^ T

/-- K1, advantage form: `T ≥ (n − 1)(3 log n + log(1/ε) + 6.3)` uniform pairs give mixed-type advantage `≤ ε`. -/
def CompleteK1Tau : Prop :=
  ∀ (n : ℕ), 107 ≤ n → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ T : ℕ,
    ((n : ℝ) - 1) * (3 * Real.log n + Real.log (1 / ε) + 6.3) ≤ T →
    ∀ (Q₁ Q₂ : Query), Q₁.forward ≠ Q₂.forward →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n 2 α),
        annAdvantage (q := 2) (fun _ : Edge n => 1 / ((n : ℝ) * (n - 1))) T Q₁ Q₂ x ≤ ε

end StrongDesign
