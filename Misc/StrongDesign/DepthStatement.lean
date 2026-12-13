import StrongDesign.DepthStatement

/-!
# Depth bound for `G`-windows on graphs of bounded degree: statement of Theorem 4

Note: `StrongDesign/note/depth_proofs.md` (2026-11-22). This file imports only Mathlib (through
`StrongDesign.DepthStatement`). It holds the part of `SecondMoment/StrongDesign/DepthStatement.lean` that was
superseded: Theorem 4 is beaten by `TheoremW` / `StrongDesignBoundedDegree`. The proof is `StrongDesign.theorem4`
(`Misc/StrongDesign/Theorem4.lean`).

## Main definitions

* `IsGWindow G mult B`: a gate list of edges of `G` in which every edge of `G` occurs between `1` and `mult` times.
* `lam4 q Δ = (Δ − 1 + q²)/2`.

## Main statements

* `Theorem4`: for a connected graph of maximum degree `≤ Δ` with `Δ − 1 < q²` there is `c ∈ (0, 1)` depending only on
  `(q, Δ, mult)` with `alpha ≤ 2 λ^{diam} (1 − c)^R`, `λ = (Δ − 1 + q²)/2`, for `R` concatenated `G`-windows.
-/

open Real

noncomputable section

namespace StrongDesign

variable {n : ℕ}

/-- A `G`-window: every gate is an edge of `G`, and every edge of `G` occurs at least once and at most `mult` times. -/
def IsGWindow (G : SimpleGraph (Fin n)) (mult : ℕ) (B : List (Edge n)) : Prop :=
  (∀ e ∈ B, G.Adj e.1.1 e.1.2) ∧
    ∀ x y, G.Adj x y →
      1 ≤ (B.filter fun e => edgeSym e = s(x, y)).length ∧ (B.filter fun e => edgeSym e = s(x, y)).length ≤ mult

/-- `λ = (Δ − 1 + q²)/2`. -/
def lam4 (q Δ : ℕ) : ℝ := ((Δ : ℝ) - 1 + (q : ℝ) ^ 2) / 2

/-- Theorem 4: for `R` concatenated `G`-windows, `alpha(S, V) ≤ 2 λ^{diam G} (1 − c)^R`, with `c ∈ (0, 1)` depending
only on `(q, Δ, mult)`. -/
def Theorem4 : Prop :=
  ∀ (q Δ mult : ℕ), 2 ≤ q → 2 ≤ Δ → (Δ : ℝ) - 1 < (q : ℝ) ^ 2 → 1 ≤ mult →
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → (∀ v, G.degree v ≤ Δ) →
        ∀ (L R : ℕ) (S : Fin L → Edge n) (V : Finset (Fin n)),
          (∃ Bw : Fin R → List (Edge n), (∀ k, IsGWindow G mult (Bw k)) ∧ List.ofFn S = (List.ofFn Bw).flatten) →
          alphaFrom q S V ≤ 2 * lam4 q Δ ^ G.diam * (1 - c) ^ R

end StrongDesign
