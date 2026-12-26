import Designs.KCopies.Step3RegionsToAll.Chain
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.InstanceMixed
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.InstanceOrdinary
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.Data
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.GateStep
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.ParameterDefs
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.BlockCost

/-!
# The random-edge circuit satisfies the input of the recursion

For a positive definite state `ρ` of trace one and the record `llDC q k D₀`, the relative entropy of the circuit output
to the Haar average is the sequence `y` of a `TreeData`.

## Main results

* `Drel_regionCE_le_index`: the relative entropy to the Haar average on a set of sites, for every set.
* `exists_treeData_mixed`: sectors with both kinds of copies, for a state with pair weights at most `D₀ α^|A|`.
* `exists_treeData_oneKind`: sectors with one kind of copy; no condition on the state.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign ScaleChain SweepColour

variable {n q k : ℕ}

/-- **Index bound for the Haar average on a set of sites.** The set need not be connected. -/
theorem Drel_regionCE_le_index (p p' : ℕ) (α : Type) [Fintype α] [DecidableEq α] (hq : 1 ≤ q) (A : Finset (Fin n))
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (regionCE p p' α A ρ) ≤ 2 * ((p + p' : ℕ) : ℝ) * A.card * Real.log q := by
  sorry

/-- **Both kinds of copies.** -/
theorem exists_treeData_mixed (hq : 2 ≤ q) (hk : 2 ≤ k) {D₀ : ℝ} (hD : 1 ≤ D₀) {r r' : ℕ}
    (hrk : (r + 1) + (r' + 1) ≤ k) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hconn : G.Connected) (hn : 2 ≤ n)
    (hMn : 9 * llM q k + 1 ≤ n) (α : Type) [Fintype α] [DecidableEq α]
    (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1)
    (hw : ∀ (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
      (latPair α A i j * ρ).trace.re ≤ D₀ * colourAlpha q k ^ A.card) :
    ∃ Y : TreeData (llDC q k D₀) (llM q k) G, ∀ s, Y.y s =
      Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) s ρ) (haarCE (r + 1) (r' + 1) α ρ) := by
  sorry

/-- **One kind of copy.** -/
theorem exists_treeData_oneKind (hq : 2 ≤ q) (hk : 2 ≤ k) {D₀ : ℝ} (hD : 1 ≤ D₀) {p p' : ℕ} (h0 : p = 0 ∨ p' = 0)
    (h1 : 1 ≤ p + p') (hpk : p + p' ≤ k) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hconn : G.Connected)
    (hn : 2 ≤ n) (hMn : 9 * llM q k + 1 ≤ n) (α : Type) [Fintype α] [DecidableEq α]
    (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    ∃ Y : TreeData (llDC q k D₀) (llM q k) G, ∀ s, Y.y s =
      Rqc.Drel (annChanW p p' α (reW G) s ρ) (haarCE p p' α ρ) := by
  sorry

end StrongKDesign

end
