import Designs.Model.Sanity
import Designs.Operational.Coherent.Doubling
import Results.Strong.Additive.HigherMoments.Criteria

/-!
# The two-block lift for circuits

A circuit is cut into two halves. If the first half and the inverse of the second one have small parallel errors, the
circuit is a coherent design: the experiment may choose the type of each query in superposition. The proof is
`ApproxDesign.isCoherentDesign_of_measure` (`Designs/Operational/Coherent/Doubling.lean`) for the gate measures.

## Main results

* **`cascadeLift`**: the statement `CascadeLift` of `Results/Strong/Additive/HigherMoments/Criteria.lean`. The first half has
  at least one gate, so its law is invariant under a global phase.
* **`quadraticLift`**: the statement `QuadraticLift` of the same file. With parallel experiments of up to `2k` queries the
  error is of second order.
* **`isCoherentDesign_cat_of_aOvlLe`**: the lift with an error of second order, from the overlap errors `AOvlLe` of the two
  halves. The theorems on sweeps use it: they need a seed whose error is linear in the target `ε`. Where the depth depends on
  the error of the halves only through a logarithm, `cascadeLift` suffices.
* **`isCoherentDesign_cat_of_aFwdLe`**: for `k ≥ 2`, `q ≥ 2` and `n ≥ 1` the first half may be empty. Then its parallel error is
  at least `1 − q^{−n} ≥ 1/2`, and the bound is trivial.
* `circuitLaw_congr`: the law of a circuit depends only on its list of gates.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsCoherentDesign circuitLaw)

variable {n q k : ℕ}

/-- The law of a circuit depends only on its list of gates. -/
theorem circuitLaw_congr {L L' : ℕ} {S : Fin L → Edge n} {S' : Fin L' → Edge n} (h : List.ofFn S = List.ofFn S') :
    circuitLaw q S = circuitLaw q S' := by
  have hL : L = L' := by simpa using congrArg List.length h
  subst hL
  rw [List.ofFn_inj.1 h]

/-- **The two-block lift** (`CascadeLift`). -/
theorem cascadeLift : CascadeLift := by
  intro n q k a b S T η₁ η₂ ha h₁ h₂
  exact ApproxDesign.isCoherentDesign_of_measure (m₁ := gateMeasure q a) (m₂ := gateMeasure q b) (A := circU (q := q) S)
    (B := circU (q := q) T) (continuous_circU S).measurable (continuous_circU T).measurable
    (fun ζ hζ f _ => ApproxDesign.lawAvg_phase ha S hζ f) h₁ h₂
    (fun f hf => (ApproxDesign.integral_circuitLaw (q := q) (cat S T) hf).trans (lawAvg_cat S T f))

/-- **The two-block lift with an error of second order, from overlap errors.** The first half has at least one gate. -/
theorem isCoherentDesign_cat_of_aOvlLe {a b : ℕ} (ha : 1 ≤ a) (S : Fin a → Edge n) (T : Fin b → Edge n) {η₁ η₂ : ℝ}
    (h₁ : AOvlLe (lawAvg (q := q) S) (2 * k) η₁) (h₂ : AOvlLe (lawInvAvg (q := q) T) (2 * k) η₂) :
    IsCoherentDesign (circuitLaw q (cat S T)) k (3 * ((2 * k + 1) * (√(2 * η₁) + √(2 * η₂))) ^ 2) :=
  ApproxDesign.isCoherentDesign_of_measure_sq (m₁ := gateMeasure q a) (m₂ := gateMeasure q b)
    (A := circU (q := q) S) (B := circU (q := q) T) (continuous_circU S).measurable (continuous_circU T).measurable
    (fun _ hζ f _ => ApproxDesign.lawAvg_phase ha S hζ f) h₁ h₂
    (fun f hf => (ApproxDesign.integral_circuitLaw (q := q) (cat S T) hf).trans (lawAvg_cat S T f))

/-- **The two-block lift with an error of second order** (`QuadraticLift`). -/
theorem quadraticLift : QuadraticLift := by
  intro n q k a b S T η₁ η₂ ha h₁ h₂
  exact isCoherentDesign_cat_of_aOvlLe ha S T (aOvlLe_of_aFwdLe_lawAvg S h₁) (aOvlLe_of_aFwdLe_lawInvAvg T h₂)

/-- **The two-block lift without a condition on the number of gates**, for at least two queries. -/
theorem isCoherentDesign_cat_of_aFwdLe (hq : 2 ≤ q) (hn : 1 ≤ n) (hk : 2 ≤ k) {a b : ℕ} (S : Fin a → Edge n)
    (T : Fin b → Edge n) {η₁ η₂ : ℝ} (h₁ : AFwdLe (lawAvg (q := q) S) k η₁) (h₂ : AFwdLe (lawInvAvg (q := q) T) k η₂) :
    IsCoherentDesign (circuitLaw q (cat S T)) k ((2 * k + 1) * (√(2 * η₁) + √(2 * η₂))) := by
  rcases Nat.eq_zero_or_pos a with h0 | ha
  · subst h0
    have : NeZero q := ⟨by omega⟩
    have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hqn : (2 : ℝ) ≤ (q : ℝ) ^ n := h2.trans (le_self_pow₀ (by linarith only [h2]) (by omega))
    have h3 : 1 / (q : ℝ) ^ n ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hqn
    have hη : 1 / 2 ≤ η₁ := by
      by_contra h
      have h' : η₁ < 1 / 2 := not_le.1 h
      exact not_aFwdLe_empty S hk (by linarith only [h3, h']) h₁
    have h4 : 1 ≤ √(2 * η₁) := Real.one_le_sqrt.2 (by linarith only [hη])
    have h5 : 0 ≤ √(2 * η₂) := Real.sqrt_nonneg _
    have h6 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact ApproxDesign.isCoherentDesign_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith only [h6]) (by linarith only [h4, h5]))
  · exact cascadeLift n q k a b S T η₁ η₂ ha h₁ h₂

end StrongKDesign

end
