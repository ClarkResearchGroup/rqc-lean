import Designs.Weak.Relative.SecondMoments.Collision.CollisionProbability

/-!
# The mean collision probability of independent random gates

`meanCollision_randomEdgeLaw`: for `T` independent gates on random edges and every input, the mean collision probability
is the mean over the layouts `S` of `((q + 1)/2)^u (1 + d) 2/(q^n + 1)`. Here `u` is the number of sites that `S` leaves
untouched, and `d = relDev q S plus plus` is the relative deviation of the label chain of `S` at the labels that are all
`plus`. The value for one layout is `Probability.meanCollision_circuitLaw`.
-/

open Matrix MeasureTheory

noncomputable section

namespace BlockEquilibration.Collision.RandomEdges

open StrongDesign BlockEquilibration.Collision.Probability

variable {n q : ℕ}

/-- **Mean collision probability of independent random gates.** -/
theorem meanCollision_randomEdgeLaw (hq : 2 ≤ q) {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) (T : ℕ) (x : Reg n q) :
    ApproxDesign.meanCollision (ApproxDesign.randomEdgeLaw q w T) x =
      (∑ S : Fin T → Edge n, schedWeight w S * ((((q : ℝ) + 1) / 2) ^ (untouched (List.ofFn S)).card *
        (1 + relDev (q : ℝ) (gateList (List.ofFn S)) plus plus))) * (2 / ((q : ℝ) ^ n + 1)) := by
  have hc : ∀ y : Reg n q, Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => ‖U y x‖ ^ 4 := by
    intro y
    have hid : Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => U y x := continuous_id.matrix_elem y x
    exact hid.norm.pow 4
  have hs : Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => ∑ y, ‖U y x‖ ^ 4 :=
    continuous_finsetSum _ fun y _ => hc y
  have h1 : ApproxDesign.meanCollision (ApproxDesign.randomEdgeLaw q w T) x =
      ∑ S : Fin T → Edge n, schedWeight w S *
        ∫ g, ∑ y, ‖StrongDesign.circuit S g y x‖ ^ 4 ∂StrongDesign.gateMeasure q T :=
    ApproxDesign.integral_randomEdgeLaw hw T hs
  have h2 : ∀ S : Fin T → Edge n, ApproxDesign.meanCollision (ApproxDesign.circuitLaw q S) x =
      ∫ g, ∑ y, ‖StrongDesign.circuit S g y x‖ ^ 4 ∂StrongDesign.gateMeasure q T :=
    fun S => ApproxDesign.integral_circuitLaw S hs
  rw [h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← h2 S, meanCollision_circuitLaw hq S x, mul_assoc (schedWeight w S)]

end BlockEquilibration.Collision.RandomEdges

end
