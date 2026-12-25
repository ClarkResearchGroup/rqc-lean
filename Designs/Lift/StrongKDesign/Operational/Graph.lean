import StrongKDesign.Operational.Strong
import StrongKDesign.RandomEdge.Cuts
import StrongKDesign.RandomEdge.Exp.Graph
import StrongKDesign.RandomEdge.Matched.Convert

/-!
# Random edges of a graph: the operational definitions and the additive errors

The equivalences of `StrongKDesign/Operational/Strong.lean` for uniformly random edges of a connected graph
(`reW G`) and for uniformly random pairs of sites (`unifW n`), whose weights are probability vectors, and the
implications that lower bounds use, for any nonnegative weights.

* `isStrongDesign_reW_iff`: random edges of a connected graph on at least two sites.
* `isStrongDesign_unifW_iff`: random pairs of sites; `randomEdgeLaw_reW_top`: they are the random edges of the complete
  graph.
* `sErrLe_iidLawW_of_isStrongDesign`, `aFwdLe_iidLawW_of_isStrongDesign`: a strong design has small strong error and
  small parallel error in every sector.
* `parErrLe_iidLawW_of_isWeakDesign`: a weak design for `k` queries has small parallel error in the sector `(k, 0)`.
* `weakErrLe_matchLaw_of_isWeakDesign`: the weak error of independent random matchings.
-/

noncomputable section

namespace ApproxDesign

open StrongDesign hiding Experiment
open StrongKDesign

variable {n q : ℕ}

section Graph

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- Uniformly random edges of a connected graph. -/
theorem isStrongDesign_reW_iff (hn : 2 ≤ n) (hconn : G.Connected) (T k : ℕ) (ε : ℝ) :
    IsStrongDesign (randomEdgeLaw q (reW G) T) k ε ↔ SErrLe (iidLawW n q (reW G) T) k ε :=
  isStrongDesign_randomEdgeLaw_iff (reW_nonneg G) (sum_reW (reE_pos hn hconn)) T k ε

end Graph

theorem unifW_nonneg (hn : 2 ≤ n) (e : Edge n) : 0 ≤ unifW n e := by
  rw [← me_reW_top hn]
  exact reW_nonneg _ e

/-- Uniformly random pairs of sites. -/
theorem isStrongDesign_unifW_iff (hn : 2 ≤ n) (T k : ℕ) (ε : ℝ) :
    IsStrongDesign (randomEdgeLaw q (unifW n) T) k ε ↔ SErrLe (iidLawW n q (unifW n) T) k ε :=
  isStrongDesign_randomEdgeLaw_iff (unifW_nonneg hn) (sum_unifW hn) T k ε

/-- Uniformly random pairs of sites are uniformly random edges of the complete graph. -/
theorem randomEdgeLaw_reW_top (hn : 2 ≤ n) (T : ℕ) :
    randomEdgeLaw q (reW (⊤ : SimpleGraph (Fin n))) T = randomEdgeLaw q (unifW n) T := by
  rw [me_reW_top hn]

section Forward

variable {w : Edge n → ℝ} {T k : ℕ} {ε : ℝ}

/-- For nonnegative weights a strong design has small strong error. The hypothesis contains that the law of the circuit
is a probability measure. -/
theorem sErrLe_iidLawW_of_isStrongDesign (hw : ∀ e, 0 ≤ w e) (h : IsStrongDesign (randomEdgeLaw q w T) k ε) :
    SErrLe (iidLawW n q w T) k ε := by
  have := h.1
  exact (IidMeas.sErrLe_congr fun _ hf => measureLaw_randomEdgeLaw hw T hf).1 ((isStrongDesign_iff_sErrLe _ k ε).1 h)

/-- A strong design has small parallel error in every sector. -/
theorem aFwdLe_iidLawW_of_isStrongDesign (hq : 1 ≤ q) (hw : ∀ e, 0 ≤ w e)
    (h : IsStrongDesign (randomEdgeLaw q w T) k ε) : AFwdLe (iidLawW n q w T) k ε :=
  aFwdLe_iidLawW_of_sErrLe hq (sErrLe_iidLawW_of_isStrongDesign hw h)

/-- A weak design for `k` queries has small parallel error in the sector `(k, 0)`. -/
theorem parErrLe_iidLawW_of_isWeakDesign (hq : 1 ≤ q) (hw : ∀ e, 0 ≤ w e)
    (h : IsWeakDesign (randomEdgeLaw q w T) k ε) : ParErrLe (iidLawW n q w T) k 0 ε :=
  weakErrLe_iidLawW_of_isWeakDesign hq hw h k le_rfl

end Forward

/-- Independent random matchings of the complete graph. -/
theorem weakErrLe_matchLaw_of_isWeakDesign (hq : 1 ≤ q) {T k : ℕ} {ε : ℝ}
    (h : IsWeakDesign (scheduleLaw q (matchingSchedule n T)) k ε) : WeakErrLe (matchLaw n q T) k ε := by
  rw [← randLaw_matchingSchedule]
  exact weakErrLe_randLaw_of_isWeakDesign hq h

end ApproxDesign
