import Designs.Weak.Relative.HigherMoments.Criteria.Proof
import Misc.Designs.StrongKDesign.RelDesignStatement

/-!
# Weak additive `k`-error on every architecture

* `relKDesignWeak : RelKDesignWeak`, from `relKDesignAdaptive`
  (`Designs/Weak/Relative/HigherMoments/Criteria/Proof.lean`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Weak additive error**: the proof of `RelKDesignWeak`. A parallel test is an adaptive experiment with the word
`U, …, U`. -/
theorem relKDesignWeak : RelKDesignWeak := by
  intro q hq
  obtain ⟨C, hC, H⟩ := relKDesignAdaptive q hq
  refine ⟨C, hC, fun k n L K S ε hk hn hε hε1 hS hK p hp => ?_⟩
  have := nonempty_reg (n := n) (q := q) (by omega)
  refine parErrLe_of_wordErrLe ((H k n L K S ε hk hn hε hε1 hS hK).1 p hp (parWord p 0) fun j => ?_)
  have hj : parWord p 0 j = Query.fwd := Fin.append_left (fun _ : Fin p => Query.fwd) (fun _ : Fin 0 => Query.conj) j
  rw [hj]
  rfl

end StrongKDesign

end
