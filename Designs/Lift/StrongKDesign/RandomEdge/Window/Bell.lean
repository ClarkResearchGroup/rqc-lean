import StrongKDesign.RandomEdge.Window.Defs
import StrongKDesign.Witness.PairWeight

/-!
# Two facts on weights and convex combinations

The theorem on two cliques joined by few edges, for which these tools were written, is in
`Misc/StrongKDesign/RandomEdge/Window/`.

## Main results

* `win_bellU_pos`: the pair weight `bellU q S = q^(−2|S|)` is positive.
* `win_re_trace_combo`: the real trace against a convex combination.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc hiding Reg UG embedGate

variable {n q k r r' : ℕ}

section Bell

variable {α : Type} [Fintype α] [DecidableEq α]

/-! ## B1: the region twirl of a pair projector -/

theorem win_bellU_pos (hq : 1 ≤ q) (S : Finset (Fin n)) : 0 < bellU q S := by
  have : (0 : ℝ) < q := by exact_mod_cast hq
  unfold bellU
  positivity

/-! ## B2: mixtures of gates and region twirls preserve `BellCap` -/

/-- `tr((a X + b Y) σ) = a tr(X σ) + b tr(Y σ)` for real `a`, `b`. -/
theorem win_re_trace_combo {ι : Type*} [Fintype ι] (a b : ℝ) (X Y σ : Matrix ι ι ℂ) :
    ((((a : ℂ) • X + (b : ℂ) • Y) * σ).trace).re = a * (X * σ).trace.re + b * (Y * σ).trace.re := by
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, trace_add, trace_smul, trace_smul, Complex.add_re,
    smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

end Bell

end StrongKDesign

end
