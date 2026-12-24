import StrongKDesign.Tools.BellDefect.SweepWindow
import StrongKDesign.Graph.Cells.GraphWindow
import StrongKDesign.SweepStatement
import StrongKDesign.Tools.BellDefect.SingleStatic
import StrongKDesign.Tools.SweepPrefix
import Misc.StrongKDesign.Middle.SweepBrickwork
import Misc.StrongKDesign.Tools.SweepProductionJS

/-!
# Edge terms along one graph sweep: superseded part

Declarations moved from `Designs/Lift/StrongKDesign/Tools/BellDefect/SweepWindow.lean`; what the main line still uses is there.

## Main declarations

* `sum_edgeDE_le_production`: the edge terms `D(ρ‖E_z ρ)` at the end of the sweep.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc hiding Reg UG embedGate

variable {n g : ℕ}

/-! ## Edge terms at the end of a sweep -/

/-- **Estimate (26)**: the edge terms at the end of a graph sweep are bounded by the entropy produced in it. -/
theorem sum_edgeDE_le_production {q k p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (hq : 1 ≤ q)
    (hpk : p + p' ≤ k) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {B : List (Edge n)} (hB : GraphWin G g B)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    ∑ z ∈ G.edgeFinset, edgeDE p p' α (chanList p p' α B ρ) z ≤
      arbPsweep q k g * (Rqc.vnEntropy (chanList p p' α B ρ) - Rqc.vnEntropy ρ) := by
  classical
  have hpd := posDef_chanList p p' α B hρ
  have htr' : (chanList p p' α B ρ).trace.re = 1 := by rw [trace_chanList]; exact htr
  have h1 := sum_Drel_gateSweep_le_vnEntropy p p' α hq hpk hB.1 hρ htr
  rw [sweepConstJSLog_pow] at h1
  refine le_trans ?_ h1
  set σ := chanList p p' α B ρ
  have hex : ∀ z ∈ G.edgeFinset, ∃ i, ∃ hi : i < B.length, edgeSym (B[i]'hi) = z := by
    intro z hz
    induction z using Sym2.ind with
    | _ a b =>
      obtain ⟨f, hf, hfe⟩ := hB.2 a b (by simpa using hz)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
      exact ⟨i, hi, hfe⟩
  choose! idx hlt hsym using hex
  have hnn : ∀ i, 0 ≤ Rqc.Drel σ (gateSeq p p' α B i σ) := fun i =>
    (isCondExp_gateSeq p p' α B i).Drel_nonneg_of_posDef hpd
  calc ∑ z ∈ G.edgeFinset, edgeDE p p' α σ z
      = ∑ z ∈ G.edgeFinset, Rqc.Drel σ (gateSeq p p' α B (idx z) σ) := by
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [gateSeq_of_lt p p' α (hlt z hz), ← edgeDE_edgeSym, hsym z hz]
    _ = ∑ i ∈ G.edgeFinset.image idx, Rqc.Drel σ (gateSeq p p' α B i σ) := by
        rw [Finset.sum_image fun z hz z' hz' h => by
          have h1 := hsym z hz
          have h2 := hsym z' hz'
          rw [← h1, ← h2]
          simp only [h]]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hi
        exact Finset.mem_range.2 (hlt z hz)) fun i _ _ => hnn i

end StrongKDesign

end
