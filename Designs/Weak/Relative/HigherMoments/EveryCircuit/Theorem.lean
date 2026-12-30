import Designs.Weak.Relative.HigherMoments.EveryCircuit.Step
import Results.Weak.Relative.HigherMoments

/-!
# Every fixed circuit: `k + log n + log (1/ε)` windows

The target of this folder. It is `RelKDesign` (`Results/Weak/Relative/HigherMoments.lean`) with a smaller number of
windows: the factor `log (2k)` is absent. The constant is explicit and very large.

## Main definitions and results

* `linearConst q L a τ C m`: the constant that follows from a bound for one window with the constants `L a τ C m`.
* **`relKDesignLinear_of_oneWindowBound`**: the theorem follows from the bound for one window. 200 windows are a step
  (`stepPays_of_oneWindowBound`), and the recursion in the number of copies (`isRelativeDesign_of_stepPays`) needs
  nothing else on the windows but that they connect all sites.
* `everyCircuitConst q`: the constant of the theorem.
* `RelKDesignLinear`, **`relKDesignLinear`**: the statement and the theorem.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw)

/-- The constant that follows from a bound for one window with the constants `L a τ C m` (`OneWindowBound`). -/
def linearConst (q : ℕ) (L a τ C : ℝ) (m : ℕ) : ℝ :=
  10 ^ 24 * (q : ℝ) ^ 6 * (1 + Real.log q) ^ 2 * (1 + Real.log L) * (1 + m * (C + 1) / τ) / a ^ 2

/-- The constant of the criterion for the steps in `stepPays_of_oneWindowBound` is at most `linearConst`. -/
theorem stepsConst_le_linearConst {q : ℕ} (hq : 2 ≤ q) {L a τ C : ℝ} (m : ℕ) (hL : 1 ≤ L) (ha : 0 < a) (ha1 : a ≤ 1)
    (hτ : 0 < τ) (hC : 0 ≤ C) :
    2 * ((200 : ℕ) : ℝ) * (stepsConst q (a / 4) (stepPrice q L a τ C m) + 1) ≤ linearConst q L a τ C m := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
  have hlL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hX : 0 ≤ m * (C + 1) / τ := div_nonneg (mul_nonneg (Nat.cast_nonneg m) (by linarith only [hC])) hτ.le
  have hA : 1 ≤ 1 + Real.log q := by linarith only [half_le_log_q hq]
  have hi : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 ha1
  have e1 : (a / 4)⁻¹ = 4 * a⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have e2 : (16 : ℝ) / a = 16 * a⁻¹ := div_eq_mul_inv _ _
  unfold linearConst stepsConst stepPrice agreeConst walkConst
  rw [e1, e2, div_eq_mul_inv _ (a ^ 2), ← inv_pow]
  generalize a⁻¹ = i at hi
  obtain ⟨p, hp⟩ : ∃ p, p = (1 + Real.log q) ^ 2 * ((q : ℝ) ^ 6 * (1 + Real.log L) * (1 + m * (C + 1) / τ)) := ⟨_, rfl⟩
  have hp1 : 1 ≤ p := by
    rw [hp]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hq1 (by linarith only [hlL])) (by linarith only [hX]))
  have h1 : 1 ≤ p * i := one_le_mul_of_one_le_of_one_le hp1 hi
  have h2 : p * i ≤ p * i * i := le_mul_of_one_le_right (by linarith only [h1]) hi
  calc _ = 8 * 10 ^ 21 * (p * i) + 128 * 10 ^ 21 * (p * i * i) + 400 := by
        rw [hp]
        push_cast
        ring
    _ ≤ 10 ^ 24 * (p * i * i) := by linarith only [h1, h2]
    _ = _ := by
        rw [hp]
        ring

/-- **From one window to the theorem.** If the bound for one window holds with the constants `L a τ C m`, then every
fixed schedule with `linearConst q L a τ C m · (k + log n + log (1/ε))` disjoint windows is a weak `k`-design with
relative error `ε`. -/
theorem relKDesignLinear_of_oneWindowBound {q : ℕ} (hq : 2 ≤ q) {L a τ C : ℝ} {m : ℕ} (hL : 1 ≤ L)
    (hb : GateAverageBound q (1 / 10) L 0 1) (ha : 0 < a) (ha1 : a ≤ 1) (hτ : 0 < τ) (hC : 0 ≤ C)
    (h : OneWindowBound q L a τ C m) {k n G K : ℕ} (S : Fin G → Edge n) {ε : ℝ} (hk : 1 ≤ k) (hn : 2 ≤ n) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hS : HasWindows S K IsWindow)
    (hK : linearConst q L a τ C m * (k + Real.log n + Real.log (1 / ε)) ≤ K) :
    IsRelativeDesign (circuitLaw q S) k ε := by
  have h1 : 0 ≤ k + Real.log n + Real.log (1 / ε) :=
    add_nonneg (add_nonneg (Nat.cast_nonneg k) (Real.log_natCast_nonneg n)) (Real.log_nonneg ((one_le_div hε).2 hε1))
  exact isRelativeDesign_of_stepPays hq (by linarith only [ha]) (by linarith only [ha1])
    (one_le_stepPrice hq m hL ha hτ hC) (by norm_num) hn hk
    (fun _ hWs hlen => stepPays_of_oneWindowBound hq hL hb ha ha1 hτ hC h hn hWs hlen) hS hε hε1
    ((mul_le_mul_of_nonneg_right (stepsConst_le_linearConst hq m hL ha ha1 hτ hC) h1).trans hK)

/-- The constant of the theorem for all fixed circuits. -/
def everyCircuitConst (q : ℕ) : ℝ :=
  linearConst q (windowL q) (windowA q) (windowTau q) (windowC q) (windowClasses q)

/-- **Weak relative-error `k`-designs on every architecture, linear in `k`.** For `q ≥ 2` every fixed schedule on `n ≥
2` sites that contains `K ≥ everyCircuitConst q · (k + log n + log (1/ε))` disjoint windows is a weak `k`-design with
relative error `ε ≤ 1`. A window is a block of consecutive gates that connects all `n` sites; the gates between the
windows are arbitrary. -/
def RelKDesignLinear : Prop :=
  ∀ (q k n L K : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ q → 1 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → HasWindows S K IsWindow →
    everyCircuitConst q * (k + Real.log n + Real.log (1 / ε)) ≤ K → IsRelativeDesign (circuitLaw q S) k ε

/-- **Every fixed circuit with `everyCircuitConst q · (k + log n + log (1/ε))` windows is a weak `k`-design with
relative error `ε`.** -/
theorem relKDesignLinear : RelKDesignLinear := fun _ _ _ _ _ S _ hq hk hn hε hε1 hS hK => by
  obtain ⟨hL, hb, ha, ha1, hτ, -, hC, h⟩ := oneWindowBound hq
  exact relKDesignLinear_of_oneWindowBound hq hL hb ha ha1 hτ hC h S hk hn hε hε1 hS hK

end StrongKDesign

end
