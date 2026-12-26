import RqcLean.Haar.Weingarten.GluingRegion
import RqcLean.Haar.Weingarten.InvariantForm
import RqcLean.Matrix.Functions.SquareRoot

/-!
# Twirling one of `t + 1` copies

Let `Y ⪰ 0` commute with all `U^{⊗(t+1)} ⊗ 1`. The Haar twirl of the first copy alone replaces the first tensor factor
by the maximally mixed state, and `(t+1)²` times the result dominates `Y`. The constant does not depend on the dimension
of the copies.

## Main results

* `firstCopyE e`: the decomposition of `I ≃ (Fin (t+1) → κ) × S` with the first copy as the region and everything else
  as the spectator. `regionTwirl κ 1 (firstCopyE e)` is the twirl of the first copy.
* **`posSemidef_sq_smul_firstCopyTwirl_sub`**: `Y ≤ (t+1)² · E₀ Y` for `Y ⪰ 0` in the commutant of `U^{⊗(t+1)} ⊗ 1`,
  where `E₀` is the twirl of the first copy.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace Rqc.Weingarten

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {t : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {I : Type*} [Fintype I] [DecidableEq I]

/-- The decomposition of `I ≃ (Fin (t+1) → κ) × S` with the first copy as the region. The other `t` copies belong to the
spectator. -/
def firstCopyE (e : I ≃ (Fin (t + 1) → κ) × S) : I ≃ (Fin 1 → κ) × ((Fin t → κ) × S) where
  toFun i := (fun _ => (e i).1 0, (fun j => (e i).1 j.succ, (e i).2))
  invFun p := e.symm (Fin.cons (p.1 0) p.2.1, p.2.2)
  left_inv i := by
    sorry
  right_inv p := by
    sorry

/-- **Twirling one copy costs at most the square of the number of copies.** If `Y ⪰ 0` commutes with all
`U^{⊗(t+1)} ⊗ 1`, then `Y ≤ (t+1)² · E₀ Y`, where `E₀` is the Haar twirl of the first copy. -/
theorem posSemidef_sq_smul_firstCopyTwirl_sub (e : I ≃ (Fin (t + 1) → κ) × S) {Y : Matrix I I ℂ} (hY : Y.PosSemidef)
    (hcomm : InRepCommutant (regionRep κ (t + 1) e) Y) :
    ((((t + 1 : ℕ) : ℝ) ^ 2) • regionTwirl κ 1 (firstCopyE e) Y - Y).PosSemidef := by
  sorry

end Rqc.Weingarten

end
