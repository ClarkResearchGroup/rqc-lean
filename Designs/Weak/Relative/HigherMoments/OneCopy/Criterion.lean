import Designs.Weak.Relative.HigherMoments.Criteria.Proof
import Designs.Weak.Relative.HigherMoments.OneCopy.CopyRecursion

/-!
# The criterion: one window makes groups, and small weights decay

Part A of the plan, second half. This is the common part of `RelStarSweeps` and `RelGraphWindows`
(`Results/Weak/Relative/HigherMomentsWindows.lean`).

## Main results

* **`isRelativeDesign_of_stepHalves`**: if every step of a circuit, read forwards and backwards, satisfies
  `StepHalves` with a cost of at least `log (2 t) / D` per group, then `C (D (k + log n) + log (1/ε))` steps form a
  weak `k`-design with relative error `ε`. `C` depends on `q` and `v` only.
* `stepHalves_of_windowLaw`: for a class of windows with `WindowLaw`, a fixed number of consecutive windows is a step.
* **`isRelativeDesign_of_windowLaw`**: for such a class, `C (k + log n + log (1/ε))` windows form a weak `k`-design
  with relative error `ε`. `C` depends on `q` and on the constants of `WindowLaw` only.

**Proof idea.** By `hasExcess_flatten` the excess is of order `k^(1/4) log² k` after `C D (k + log n)` steps. As long
as it is positive it decreases by `v / 2` in every step, so after a further `C k` steps it is zero.
`StepHalves.regroup` then removes the groups, and `StepHalves.halveFine` halves the remaining exponent
`v f(blocks) ≤ v n²` in every step, until it is at most `ε / 2`. For the partition into single sites this bounds the
norm itself. The two halves of the circuit are combined by `relDesignLe_of_hsN`.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw)

/-- **The norm bound for a sequence of steps.** -/
theorem hsN_flatten_le_of_stepHalves {q : ℕ} (hq : 2 ≤ q) {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) : ∃ C D₀ : ℝ,
    0 < C ∧ 1 ≤ D₀ ∧ ∀ {n k : ℕ} {f : List (Finset (Fin n)) → ℝ} {u : ℕ → ℝ} {D ε : ℝ}
      {Ms : List (List (Edge n))}, 2 ≤ n → 1 ≤ k → D₀ ≤ D → IsSize f → (∀ t, 0 ≤ u t) →
      (∀ t : ℕ, Real.exp D ≤ t → Real.log (2 * t) ≤ D * u t) → (∀ M ∈ Ms, StepHalves q f u v D k M) →
      0 < ε → ε ≤ 1 → C * (D * (k + Real.log n) + Real.log (1 / ε)) ≤ Ms.length →
      ∀ t ≤ k, ∀ (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
        Y.PosSemidef → hsN (chanList t 0 α Ms.flatten Y) ≤ (1 + ε) * hsN (haarCE t 0 α Y) := by
  sorry

/-- **The criterion for steps.** `Ms` are the steps of the circuit, and any gates `rest` may follow. -/
theorem isRelativeDesign_of_stepHalves {q : ℕ} (hq : 2 ≤ q) {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) : ∃ C D₀ : ℝ,
    0 < C ∧ 1 ≤ D₀ ∧ ∀ {n k : ℕ} {f : List (Finset (Fin n)) → ℝ} {u : ℕ → ℝ} {D ε : ℝ}
      {Ms : List (List (Edge n))} {rest : List (Edge n)}, 2 ≤ n → 1 ≤ k → D₀ ≤ D → IsSize f → (∀ t, 0 ≤ u t) →
      (∀ t : ℕ, Real.exp D ≤ t → Real.log (2 * t) ≤ D * u t) →
      (∀ M ∈ Ms, StepHalves q f u v D k M ∧ StepHalves q f u v D k M.reverse) →
      0 < ε → ε ≤ 1 → C * (D * (k + Real.log n) + Real.log (1 / ε)) ≤ Ms.length →
      IsRelativeDesign (circuitLaw q (Ms.flatten ++ rest).get) k ε := by
  sorry

/-- The cost `c log (1 + s)` of a group with `s = copyThreshold t` is at least `log (2 t) / D` for `t ≥ e^D`, and then
`s ≥ s₀`, if `D` is large enough. -/
theorem exists_log_le_copyThreshold {c : ℝ} (hc : 0 < c) (s₀ : ℕ) : ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D → ∀ t : ℕ,
    Real.exp D ≤ t → s₀ ≤ copyThreshold t ∧ Real.log (2 * t) ≤ D * (c * Real.log (1 + copyThreshold t)) := by
  sorry

/-- **A bounded number of windows is a step.** The first window makes groups, and in the other `r` windows the weight of
the blocks decays. -/
theorem stepHalves_of_windowLaw {a₀ K ζ v c : ℝ} (ha₀ : 0 < a₀) (hK : 1 ≤ K) (hζ : 0 ≤ ζ) (hζ1 : ζ < 1) (hv : 0 < v)
    (hva : v ≤ a₀) (hc : 0 < c) (s₀ : ℕ) : ∃ (r : ℕ) (D₀ : ℝ), 1 ≤ D₀ ∧ ∀ {n q k : ℕ} {W : List (Edge n) → Prop}
      {f : List (Finset (Fin n)) → ℝ} {D : ℝ} {Ws : List (List (Edge n))}, 1 ≤ q → D₀ ≤ D → IsSize f →
      WindowLaw q W f a₀ K ζ v c s₀ → (∀ B ∈ Ws, W B) → Ws.length = r + 1 →
      StepHalves q f (fun t => c * Real.log (1 + copyThreshold t)) v D k Ws.flatten := by
  sorry

/-- **The criterion for windows.** Let every window of the circuit belong to a class `W` with `WindowLaw`: one window
makes groups of low degree out of the averages over blocks, and small weights decay exponentially in the number of
windows. Then `C (k + log n + log (1/ε))` windows form a weak `k`-design with relative error `ε`. -/
theorem isRelativeDesign_of_windowLaw {q : ℕ} (hq : 2 ≤ q) {a₀ K ζ v c : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ 1) (hK : 1 ≤ K)
    (hζ : 0 ≤ ζ) (hζ1 : ζ < 1) (hv : 0 < v) (hva : v ≤ a₀) (hc : 0 < c) (s₀ : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {n k : ℕ}
      {W : List (Edge n) → Prop} {f : List (Finset (Fin n)) → ℝ} {Ws : List (List (Edge n))} {ε : ℝ}, 2 ≤ n →
      1 ≤ k → IsSize f → WindowLaw q W f a₀ K ζ v c s₀ → (∀ B ∈ Ws, W B) → 0 < ε → ε ≤ 1 →
      C * (k + Real.log n + Real.log (1 / ε)) ≤ Ws.length →
      IsRelativeDesign (circuitLaw q Ws.flatten.get) k ε := by
  sorry

end StrongKDesign

end
