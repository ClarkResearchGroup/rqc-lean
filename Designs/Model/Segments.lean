import RqcLean.Matrix.Adjoint
import RqcLean.Probability.Path
import Designs.Model.TwoQueries.CircuitMeasure
import Designs.Model.TwoQueries.CircuitTwirl
import Designs.Model.ErrorStatement

/-!
# Strong `k`-designs: segments of a schedule

The algebra of concatenated and inverted schedules (`ErrorStatement.lean`).

## Main results

* `circuit_cat`: `circuit (cat S T) (Fin.append g h) = circuit T h * circuit S g`: the segment `S` fires first.
* `lawAvg_cat`: the law of `cat S T` is the law of `V_T V_S` with independent `V_S ~ ν_S`, `V_T ~ ν_T`, as an
  integral over the product of the two gate measures.
* `lawAvg_comp_cast`, `lawAvg_get_ofFn`: the law under a change of the length index and for a schedule given as a list.
* `circuit_rev_adjGates`: `circuit (rev S) (adjGates g) = (circuit S g)ᴴ`: the inverse circuit is the reversed
  schedule with adjoint gates.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The circuit of `cat S T` is the circuit of `T` after the circuit of `S`. -/
theorem circuit_cat {a b : ℕ} (S : Fin a → Edge n) (T : Fin b → Edge n) (g : Fin a → UG (Fin q × Fin q))
    (h : Fin b → UG (Fin q × Fin q)) : circuit (cat S T) (Fin.append g h) = circuit T h * circuit S g := by
  unfold circuit
  have : (fun k => embedGate (cat S T k) (↑(Fin.append g h k) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) =
      Fin.append (fun k => embedGate (S k) (g k : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ))
        (fun k => embedGate (T k) (h k : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [cat]
  rw [this, List.ofFn_fin_append, List.reverse_append, List.prod_append]

/-- The law of `cat S T`, as an integral over the product of the gate measures of `S` and `T`. -/
theorem lawAvg_cat {a b : ℕ} (S : Fin a → Edge n) (T : Fin b → Edge n)
    (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ) :
    lawAvg (q := q) (cat S T) f =
      ∫ p, f (circuit T p.2 * circuit S p.1) ∂(gateMeasure q a).prod (gateMeasure q b) := by
  let e := (MeasurableEquiv.piCongrLeft (fun _ : Fin (a + b) => UG (Fin q × Fin q)) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin a ⊕ Fin b => UG (Fin q × Fin q))
  have he : ⇑e = Rqc.splitPath a b := by
    funext V
    rfl
  have hmp : MeasurePreserving e (gateMeasure q (a + b)) ((gateMeasure q a).prod (gateMeasure q b)) := by
    rw [he]
    exact Rqc.measurePreserving_splitPath _ a b
  unfold lawAvg
  rw [← hmp.integral_comp e.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun G => ?_)
  have hG : G = Fin.append (e G).1 (e G).2 := by
    rw [he]
    exact (Fin.append_castAdd_natAdd).symm
  simp only
  conv_lhs => rw [hG]
  rw [circuit_cat]

/-- The inverse circuit is the circuit of the reversed schedule with the adjoint gates. -/
theorem circuit_rev_adjGates {L : ℕ} (S : Fin L → Edge n) (g : Fin L → UG (Fin q × Fin q)) :
    circuit (rev S) (adjGates g) = (circuit S g)ᴴ := by
  unfold circuit
  rw [conjTranspose_list_prod, List.map_reverse, List.reverse_reverse]
  have h1 : (fun k => embedGate (rev S k) (adjGates g k : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) =
      fun k => (fun i => (embedGate (S i) (g i : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ))ᴴ) (Fin.rev k) := by
    funext k
    simp only [rev, adjGates, Function.comp_apply, Rqc.coe_star_unitaryGroup, conjTranspose_embedGate]
  rw [h1, ofFn_comp_rev' (fun i => (embedGate (S i) (g i : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ))ᴴ),
    List.reverse_reverse, List.map_ofFn]
  rfl

section Relabel

theorem lawAvg_comp_cast {L L' : ℕ} (h : L = L') (S : Fin L' → Edge n) :
    lawAvg (q := q) (S ∘ Fin.cast h) = lawAvg S := by
  subst h
  rfl

theorem lawAvg_get_ofFn {L : ℕ} (S : Fin L → Edge n) : lawAvg (q := q) (List.ofFn S).get = lawAvg S := by
  have h : (List.ofFn S).get = S ∘ Fin.cast (List.length_ofFn) := by
    funext i
    exact List.get_ofFn _ _
  rw [h, lawAvg_comp_cast]

end Relabel

end StrongKDesign
