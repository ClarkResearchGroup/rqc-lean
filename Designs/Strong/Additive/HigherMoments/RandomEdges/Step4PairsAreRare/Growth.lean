import Designs.Graphs.GraphPacking
import Designs.KCopies.Pairs.PairWeightOperator
import Designs.KCopies.Step6DefectShrinks.Scaled

/-!
# The averaged channel of one random edge: elementary facts

Gates are Haar on a uniformly random edge of a connected `c`-edge-connected graph `G` with `E = reE G` edges, and
`Φ = Σ_e w_e E_e` is the averaged channel of one gate. The growth of the weights of pairs under `Φ` is in
`PolynomialInK/Growth.lean`.

## Main results

* `rcSigma_div_reE_le_one`: `rcSigma c / E ≤ 1`;
* `re_trace_mul_avgGateCEw`: `re tr(X Φσ) = Σ_e w_e re tr(X E_e σ)`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc hiding Reg UG embedGate

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- `rcSigma c / E ≤ 1` on a connected `c`-edge-connected graph with at least two sites. -/
theorem rcSigma_div_reE_le_one {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hn : 2 ≤ n) (hconn : G.Connected)
    {c : ℕ} (hc : G.IsEdgeConnected c) : rcSigma c / (reE G : ℝ) ≤ 1 := by
  have h1 := rcSigma_le_card_bd hconn hc ({⟨0, by omega⟩} : Finset (Fin n)) (by simp) (by simp; omega)
  have h2 : ((SetChain.bd G ({⟨0, by omega⟩} : Finset (Fin n))).card : ℝ) ≤ (reE G : ℝ) := by
    rw [reE_eq_card_edgeFinset]
    exact_mod_cast SetChain.card_bd_le G _
  exact div_le_one_of_le₀ (h1.trans h2) (Nat.cast_nonneg _)

/-- `re tr(X Φσ) = Σ_e w_e re tr(X E_e σ)`. -/
theorem re_trace_mul_avgGateCEw (w : Edge n → ℝ) (X σ : LatM) :
    (X * avgGateCEw (r + 1) (r' + 1) α w σ).trace.re =
      ∑ e, w e * (X * gateCE (r + 1) (r' + 1) α e σ).trace.re := by
  rw [avgGateCEw_apply, Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

end StrongKDesign

end
