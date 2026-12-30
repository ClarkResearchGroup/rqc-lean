import Designs.Weak.Relative.HigherMoments.OneCopy.RemoveCopy

/-!
# Every step gains or removes a copy

Part A of the plan, first half. `HasExcess q f u v D t X B` says that after the gates `X` the squared norm is at most
`exp (B + weight)` times that of the Haar average, for `t` copies. This file bounds `B` by a recursion in the number
of steps and in the number of copies.

## Main results

* `hasExcess_nil`: before the first step `B = 2 n k log q`.
* **`hasExcess_step_large`**, `hasExcess_step_small`: for every number `z > 0`, one step lowers `B` by `z / 2`, or by
  a large multiple of `z`, or removes a copy and raises `B` by at most `C D z`, or `B` is already of order
  `k^(1/4) log² k`. The number `z` is free, and in the solution it is a fixed fraction of `B`.
* **`hasExcess_flatten`**: after `l` steps `B ≤ C k^(1/4) log² k + 2 n k log q · exp (2 t - l / (C D))`. So `B` is of
  this first order after `C D (k + log n)` steps.

**Proof idea.** Let `Z` be the weight of a state. If `Z ≥ z`, the step halves it (`StepHalves.halve`). If `Z < z`,
there are at most `C z` blocks and `C D z / log (2 t)` groups, or one group and fewer than `log t` blocks. In the
first case `hsN_groupCE_le_or_exists_dropCopyAt` with `Λ = √t z` either gains `√t z` or removes a copy at the price
`C D z`; `StepHalves.regroup` makes the groups that are needed for the next step. In the second case the low degree of
the whole system bounds the norm directly (`hsN_lowDegree_partCE_le`). For fewer than `e^D` copies there are no
groups, and a copy is removed with `hsN_partCE_succ_le` at the price `(2 log t) · blocks ≤ C D z`.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The value of the excess that a state with one group and few blocks can have, up to a constant. -/
def excessFloor (k : ℕ) : ℝ := (k : ℝ) ^ (1 / 4 : ℝ) * (1 + Real.log k) ^ 2

section

variable {n q k : ℕ} {f : List (Finset (Fin n)) → ℝ} {u : ℕ → ℝ} {v D : ℝ}

theorem HasExcess.mono {t : ℕ} {X : List (Edge n)} {B B' : ℝ} (h : B ≤ B') (hX : HasExcess q f u v D t X B) :
    HasExcess q f u v D t X B' := by
  intro α _ _ Y hY hs b hb
  obtain ⟨h1, h2⟩ := hX α Y hY hs b hb
  refine ⟨fun hD S => (h1 hD S).trans (Real.exp_le_exp.2 ?_), fun hD P hP => (h2 hD P hP).trans (Real.exp_le_exp.2 ?_)⟩
  · linarith only [h]
  · linarith only [h]

/-- Before the first step. -/
theorem hasExcess_nil (hq : 1 ≤ q) (hn : 1 ≤ n) (hf : IsSize f) (hu : ∀ t, 0 ≤ u t) (hv : 0 ≤ v) {t : ℕ} (ht : t ≤ k) :
    HasExcess q f u v D t [] (2 * n * k * Real.log q) := by
  sorry

/-- Without copies there is no excess. -/
theorem hasExcess_zero (hn : 1 ≤ n) (hf : IsSize f) (hu : ∀ t, 0 ≤ u t) (hv : 0 ≤ v) (X : List (Edge n)) :
    HasExcess q f u v D 0 X 0 := by
  sorry

end

/-- **One step for fewer than `e^D` copies.** A state is a partition into blocks. The step halves its weight or
removes a copy. -/
theorem hasExcess_step_small {v : ℝ} (hv : 0 < v) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {n q k t : ℕ}
    {f : List (Finset (Fin n)) → ℝ} {u : ℕ → ℝ} {D : ℝ} {X M : List (Edge n)} {B B' z : ℝ}, 2 ≤ q → 1 ≤ n → 1 ≤ D →
    IsSize f → StepHalves q f u v D k M → t + 1 ≤ k → ((t : ℝ) + 1) < Real.exp D → 0 < z → 0 ≤ B' →
    HasExcess q f u v D (t + 1) X B → HasExcess q f u v D t X B' →
    HasExcess q f u v D (t + 1) (X ++ M) (max 0 (max (B - z / 2) (B' + C * D * z))) := by
  sorry

/-- **One step for at least `e^D` copies.** The step halves the weight of a state, or gains `(√(t+1) - C) z`, or
removes a copy, or the bound `C k^(1/4) (1 + log k)²` holds. A group must cost at least `log (2 (t+1)) / D`. -/
theorem hasExcess_step_large {v : ℝ} (hv : 0 < v) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {n q k t : ℕ}
    {f : List (Finset (Fin n)) → ℝ} {u : ℕ → ℝ} {D : ℝ} {X M : List (Edge n)} {B B' z : ℝ}, 2 ≤ q → 1 ≤ n → 1 ≤ D →
    IsSize f → (∀ t : ℕ, Real.exp D ≤ t → Real.log (2 * t) ≤ D * u t) → StepHalves q f u v D k M → t + 1 ≤ k →
    Real.exp D ≤ (t : ℝ) + 1 → 0 < z → 0 ≤ B' →
    HasExcess q f u v D (t + 1) X B → HasExcess q f u v D t X B' →
    HasExcess q f u v D (t + 1) (X ++ M) (max (C * excessFloor k)
      (max (B - z / 2) (max (B - (Real.sqrt ((t : ℝ) + 1) - C) * z) (B' + C * D * z)))) := by
  sorry

/-- **The solution of the recursion.** After `l` steps the excess on `t ≤ k` copies is at most
`C k^(1/4) (1 + log k)² + 2 n k log q · exp (2 t - l / (C D))`. -/
theorem hasExcess_flatten {v : ℝ} (hv : 0 < v) : ∃ C D₀ : ℝ, 1 ≤ C ∧ 1 ≤ D₀ ∧ ∀ {n q k : ℕ}
    {f : List (Finset (Fin n)) → ℝ} {u : ℕ → ℝ} {D : ℝ}, 2 ≤ q → 1 ≤ n → D₀ ≤ D → IsSize f → (∀ t, 0 ≤ u t) →
    (∀ t : ℕ, Real.exp D ≤ t → Real.log (2 * t) ≤ D * u t) → ∀ Ms : List (List (Edge n)),
    (∀ M ∈ Ms, StepHalves q f u v D k M) → ∀ t ≤ k,
      HasExcess q f u v D t Ms.flatten
        (C * excessFloor k + 2 * n * k * Real.log q * Real.exp (2 * t - Ms.length / (C * D))) := by
  sorry

end StrongKDesign

end
