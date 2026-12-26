import RqcLean.Haar.GateRoot
import RqcLean.Haar.Weingarten.SiteCasimir
import RqcLean.Matrix.Projections.WeightedChain

/-!
# The average of a negative power of a Casimir operator over one gate

`P` is a unitary representation of the unitary group of `α × (Fin 2 × Fin 2)` with its infinitesimal version
(`LieAction`): `α` stands for the configurations of the first `i - 1` qubits and `Fin 2 × Fin 2` for the qubits `i` and
`i + 1`. `V_{i-1}`, `V_i` and `V_{i+1}` are the Casimir operators of the first `i - 1`, `i` and `i + 1` qubits, divided
by the dimension.

## Main result

* **`LieAction.exists_integral_conj_le`**: with `t = 1/512`, the average of `R(g) (L + V_i)^(-t) R(g)*` over a Haar
  random gate `g` on the qubits `i` and `i + 1` is at most `κ^(-t) (L + V_{i-1})^(-t/9) (L + V_{i+1})^(-8t/9)`, with
  absolute constants `κ > 2^(-7/9)` and `L`. This is Lemma 26 of Li (arXiv 2612.28380).
-/

open Matrix MeasureTheory
open scoped Kronecker InnerProductSpace

noncomputable section

namespace Rqc.Weingarten

/-- **The average over one gate.** -/
theorem LieAction.exists_integral_conj_le : ∃ κ L : ℝ, (2 : ℝ) ^ (-(7 / 9) : ℝ) < κ ∧ κ < 1 ∧ 1 ≤ L ∧
    ∀ {α H : Type} [Fintype α] [DecidableEq α] [Nonempty α] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] [CompleteSpace H] (P : LieAction (α × (Fin 2 × Fin 2)) H),
      ∫ g, (P.R (embSndU (Equiv.refl (α × (Fin 2 × Fin 2))) g) : H →L[ℂ] H) *
          shiftRpow L (P.V (Equiv.prodAssoc α (Fin 2) (Fin 2)).symm) (-(1 / 512)) *
          star (P.R (embSndU (Equiv.refl (α × (Fin 2 × Fin 2))) g) : H →L[ℂ] H) ∂haarι (Fin 2 × Fin 2) ≤
        κ ^ (-(1 / 512) : ℝ) •
          (shiftRpow L (P.V (Equiv.refl (α × (Fin 2 × Fin 2)))) (-(1 / 9 * (1 / 512))) *
            shiftRpow L ((((Fintype.card (α × (Fin 2 × Fin 2)) : ℝ)⁻¹ : ℝ) : ℂ) • P.cas) (-(8 / 9 * (1 / 512)))) := by
  sorry

end Rqc.Weingarten

end
