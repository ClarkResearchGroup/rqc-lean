import StrongKDesign.LadderLemmas
import StrongKDesign.MiddleArbConst

/-!
# The 2-design accuracy at `κ = 136`

* `kEpsL_136_arb`: at `κ = 136` the 2-design target `kEpsL` is `etaArb θ`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ θ ε : ℝ}

/-- At `κ = 136` the accuracy of the strong 2-design blocks is `etaArb θ` (`kEpsL_136` at `L = n`, `D = 1`). -/
theorem kEpsL_136_arb (hq : 2 ≤ q) (hn : 2 ≤ n) (hk : 3 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    kEpsL 136 ε k (etaArb n q k) = etaArb n q k (kTheta 136 ε k) := by
  have h : etaArb n q k = etaMid n 1 q k := funext fun _ => etaArb_eq
  rw [h]
  exact kEpsL_136 (L := n) (D := 1) le_rfl hn hq hk hε0 hε1

end StrongKDesign
