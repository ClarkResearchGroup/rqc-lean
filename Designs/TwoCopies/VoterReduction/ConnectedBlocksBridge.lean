import Designs.TwoCopies.ConnectedBlocks.CircuitDesign
import RqcLean.Haar.Index
import Designs.Model.TwoQueries.CircuitMeasure
import Designs.TwoCopies.VoterReduction.ConnectedBlocksWindows
import Designs.TwoCopies.VoterReduction.SameTypes
import Designs.Model.TwoQueries.DesignStatement

/-!
# Bridge to `BlockEquilibration`: relative error from windows, and `SameTypeWindows`

The circuit of a schedule `S : Fin L → Edge n` is the circuit of `BlockEquilibration` of the gate list
`toGateList S` (`ConnectedBlocksWindows.lean`), with the gates reindexed by `finProdFinEquiv` and taken in reversed
order
(`gateEquiv`, a measure-preserving equivalence between the gate laws). The Choi matrix `choi2` of `RelErr` is the
second moment `circuitMoment` (resp. `haarMoment`) of `BlockEquilibration` applied to the maximally entangled
projector `Xchoi = Ω Ω†` with ancilla a copy of the two-copy register. So `BlockEquilibration.designCorollary`
gives `RelErr S ε`, and `theorem1Same` turns it into the bound on the advantage.

## Main results

* `circuit_gateEquiv`, `gateEquiv_measurePreserving`: the circuits and the gate laws agree;
* `circuitMoment_Xchoi`, `haarMoment_Xchoi`: the moments at `Xchoi` are the Choi matrices of `RelErr`;
* `relErr_of_momentBetween`: `MomentBetween (toGateList S) (1 − ε) (1 + ε)` gives `RelErr S ε`;
* `relErr_of_windows`: `R ≥ log (2n/ε) / log ((q+1)²/(4q))` windows give `RelErr S ε`;
* `sameTypeWindows : SameTypeWindows`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

/-! ## Gates and circuits -/

theorem twoSiteGate_toGate (e : Edge n) (v : UG (Fin q × Fin q)) :
    BlockEquilibration.twoSiteGate (q := q) (toGate e) (Rqc.reindexUG finProdFinEquiv v) =
      embedGate e (v : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) := by
  ext x y
  simp [BlockEquilibration.twoSiteGate, embedGate, toGate, Rqc.coe_reindexUG, Matrix.reindex_apply]

/-- Gate `k` of `S` is gate `L − 1 − k` of `toGateList S`. -/
def gateIdx {L : ℕ} (S : Fin L → Edge n) : Fin L ≃ Fin (toGateList S).length :=
  Fin.revPerm.trans (finCongr (length_toGateList S).symm)

/-- The gates of `S` as gates of `toGateList S`: reversed and reindexed by `finProdFinEquiv`. -/
def gateEquiv {L : ℕ} (S : Fin L → Edge n) :
    (Fin L → UG (Fin q × Fin q)) ≃ᵐ (Fin (toGateList S).length → ExactEntropyStatement.U (q * q)) :=
  MeasurableEquiv.arrowCongr' (gateIdx S) (Rqc.reindexHomeo finProdFinEquiv).toMeasurableEquiv

theorem gateEquiv_apply {L : ℕ} (S : Fin L → Edge n) (g : Fin L → UG (Fin q × Fin q))
    (i : Fin (toGateList S).length) :
    gateEquiv S g i = Rqc.reindexUG finProdFinEquiv (g ((gateIdx S).symm i)) := rfl

theorem circuit_gateEquiv {L : ℕ} (S : Fin L → Edge n) (g : Fin L → UG (Fin q × Fin q)) :
    BlockEquilibration.circuit (toGateList S) (gateEquiv S g) = circuit S g := by
  unfold BlockEquilibration.circuit circuit
  congr 1
  apply List.ext_getElem (by simp [length_toGateList])
  intro i h1 h2
  have h1' : i < (toGateList S).length := by simpa using h1
  simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn, List.get_eq_getElem,
    gateEquiv_apply, getElem_toGateList, twoSiteGate_toGate]
  have hL : i < L := by simpa using h2
  have e1 : (⟨L - 1 - i, by omega⟩ : Fin L) = (gateIdx S).symm ⟨i, h1'⟩ := by
    ext; simp [gateIdx]; omega
  rw [← e1]

/-- `ExactEntropyStatement.haar` is `Rqc.haarι (Fin d)`, a probability measure. -/
instance instIsProbabilityMeasureEEHaar (d : ℕ) : IsProbabilityMeasure (ExactEntropyStatement.haar (d := d)) :=
  inferInstanceAs (IsProbabilityMeasure (Rqc.haarι (Fin d)))

theorem gateEquiv_measurePreserving {L : ℕ} (S : Fin L → Edge n) :
    MeasurePreserving (gateEquiv (q := q) S) (gateMeasure q L)
      (Measure.pi fun _ => (ExactEntropyStatement.haar : Measure (ExactEntropyStatement.U (q * q)))) :=
  measurePreserving_arrowCongr' _ _ _ _ fun _ => Rqc.reindexUG_measurePreserving finProdFinEquiv

/-- Integrals over the gates of `toGateList S` are integrals over the gates of `S`. -/
theorem integral_circuit_toGateList {L : ℕ} (S : Fin L → Edge n) (F : Matrix (Reg n q) (Reg n q) ℂ → ℂ) :
    ∫ u, F (BlockEquilibration.circuit (toGateList S) u)
        ∂(Measure.pi fun _ => (ExactEntropyStatement.haar : Measure (ExactEntropyStatement.U (q * q)))) =
      ∫ g, F (circuit S g) ∂gateMeasure q L := by
  rw [← (gateEquiv_measurePreserving S).integral_comp']
  simp_rw [circuit_gateEquiv]

/-- Integrals over `U(qⁿ)` through `globalUnitary` are integrals over `U(Reg n q)`. -/
theorem integral_globalUnitary (F : Matrix (Reg n q) (Reg n q) ℂ → ℂ) :
    ∫ u, F (BlockEquilibration.globalUnitary (n := n) (q := q) u)
        ∂(ExactEntropyStatement.haar : Measure (ExactEntropyStatement.U (q ^ n))) =
      ∫ U, F (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) := by
  have h : ∀ u : ExactEntropyStatement.U (q ^ n), BlockEquilibration.globalUnitary (n := n) (q := q) u =
      ((Rqc.reindexUG (finFunctionFinEquiv (m := q) (n := n)).symm u : UG (Reg n q)) :
        Matrix (Reg n q) (Reg n q) ℂ) := by
    intro u
    ext x y
    simp [BlockEquilibration.globalUnitary, Rqc.coe_reindexUG, Matrix.reindex_apply]
  simp_rw [h]
  exact Rqc.integral_reindexUG _ (fun V : UG (Reg n q) => F (V : Matrix (Reg n q) (Reg n q) ℂ))

/-! ## The Choi matrix as a second moment -/

/-- The unnormalized maximally entangled vector between the two-copy register and its copy. -/
def omegaVec : (Reg n q × Reg n q) × (Reg n q × Reg n q) → ℂ := fun a => if a.1 = a.2 then 1 else 0

/-- `Ω Ω†`, the input whose second moment is the Choi matrix. -/
def Xchoi : Matrix ((Reg n q × Reg n q) × (Reg n q × Reg n q)) ((Reg n q × Reg n q) × (Reg n q × Reg n q)) ℂ :=
  vecMulVec omegaVec (star omegaVec)

theorem Xchoi_posSemidef : (Xchoi (n := n) (q := q)).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

theorem kron_one_mulVec_omegaVec (M : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ)
    (a : (Reg n q × Reg n q) × (Reg n q × Reg n q)) :
    ((M ⊗ₖ (1 : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ)) *ᵥ omegaVec) a = M a.1 a.2 := by
  simp [omegaVec, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]

theorem twoCopyConj_Xchoi (C : Matrix (Reg n q) (Reg n q) ℂ) (a b : (Reg n q × Reg n q) × (Reg n q × Reg n q)) :
    BlockEquilibration.twoCopyConj (n := n) (q := q) C Xchoi a b =
      (C ⊗ₖ C) a.1 a.2 * star ((C ⊗ₖ C) b.1 b.2) := by
  unfold BlockEquilibration.twoCopyConj Xchoi
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
    kron_one_mulVec_omegaVec, kron_one_mulVec_omegaVec]

theorem circuitMoment_Xchoi {L : ℕ} (S : Fin L → Edge n) :
    BlockEquilibration.circuitMoment (q := q) (toGateList S) Xchoi =
      choi2 (n := n) (q := q) fun F => ∫ g, F (circuit S g) ∂gateMeasure q L := by
  ext a b
  simp only [BlockEquilibration.circuitMoment, choi2, Matrix.of_apply, twoCopyConj_Xchoi]
  exact integral_circuit_toGateList S fun C => (C ⊗ₖ C) a.1 a.2 * star ((C ⊗ₖ C) b.1 b.2)

theorem haarMoment_Xchoi :
    BlockEquilibration.haarMoment (n := n) (q := q) Xchoi =
      choi2 (n := n) (q := q) fun F => ∫ U, F (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) := by
  ext a b
  simp only [BlockEquilibration.haarMoment, choi2, Matrix.of_apply, twoCopyConj_Xchoi]
  exact integral_globalUnitary fun C => (C ⊗ₖ C) a.1 a.2 * star ((C ⊗ₖ C) b.1 b.2)

/-! ## Relative error -/

/-- The completely positive bounds of `BlockEquilibration` give the Choi-matrix bounds of `RelErr`. -/
theorem relErr_of_momentBetween {L : ℕ} {S : Fin L → Edge n} {ε : ℝ}
    (h : BlockEquilibration.MomentBetween (q := q) (toGateList S) (1 - ε) (1 + ε)) : RelErr (q := q) S ε := by
  obtain ⟨h1, h2⟩ := h (Reg n q × Reg n q) Xchoi Xchoi_posSemidef
  rw [circuitMoment_Xchoi, haarMoment_Xchoi] at h1 h2
  exact ⟨h1, h2⟩

/-- **The bridge**: `R ≥ log (2n/ε) / log ((q+1)²/(4q))` windows give relative error `ε`. -/
theorem relErr_of_windows {L R : ℕ} {S : Fin L → Edge n} {ε : ℝ} (hn : 2 ≤ n) (hq : 2 ≤ q) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hW : HasWindows S R IsWindow)
    (hR : Real.log (2 * n / ε) / Real.log (((q : ℝ) + 1) ^ 2 / (4 * q)) ≤ R) : RelErr (q := q) S ε := by
  refine relErr_of_momentBetween (BlockEquilibration.designCorollary n q ε (toGateList S) hn hq hε hε1 ?_)
  have hK : (R : ℝ) ≤ BlockEquilibration.windowNumber (toGateList S) := by
    exact_mod_cast le_windowNumber_of_hasWindows hn hW
  exact hR.trans hK

/-- `sameTypeCount n q ε` is at least the number of windows that `relErr_of_windows` needs. -/
private theorem windows_le_sameTypeCount {ε : ℝ} (hn : 2 ≤ n) (hq : 2 ≤ q) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.log (2 * n / ε) / Real.log (((q : ℝ) + 1) ^ 2 / (4 * q)) ≤ sameTypeCount n q ε := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : 0 ≤ Real.log (((q : ℝ) + 1) ^ 2 / (4 * q)) := by
    refine Real.log_nonneg ?_
    rw [one_le_div (by linarith)]
    nlinarith only [sq_nonneg ((q : ℝ) - 1)]
  have h1 : Real.log (2 * n / ε) = Real.log 2 + Real.log n + Real.log (1 / ε) := by
    rw [Real.log_div (mul_pos two_pos hn0).ne' hε.ne', Real.log_mul two_ne_zero hn0.ne', one_div, Real.log_inv]
    ring
  have h2 := Real.log_le_log two_pos hn2
  have h3 := Real.log_nonneg ((one_le_div hε).2 hε1)
  rw [sameTypeCount, div_mul_eq_mul_div, h1]
  exact div_le_div_of_nonneg_right (by linarith) hL

/-- Same-type experiments: `R ≥ sameTypeCount n q ε` windows give advantage `≤ ε`. -/
theorem sameTypeWindows : SameTypeWindows := by
  intro n q _ L R S ε hn hq hε hε1 hW hR Q₁ Q₂ hQ α _ _ x
  have h := relErr_of_windows hn hq hε hε1 hW ((windows_le_sameTypeCount hn hq hε hε1).trans hR)
  exact theorem1Same n q L S ε hε.le h Q₁ Q₂ hQ α x

end StrongDesign
