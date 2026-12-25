import Designs.TwoCopies.VoterReduction.MixedTwirl

/-!
# Strong designs, mixed types: the four twirl ensembles

* `covCirc1`, `covCirc2`: `Cov` for the circuit ensemble with `Uᴴ P_s U` (kernel `K_S`) and `U P_s Uᴴ`
  (kernel `K_{S^rev}`), from `CircuitPauliTwirl`;
* `covHaar1`, `covHaar2`: `Cov` for Haar measure on `U(q^n)` with the kernel `K_H`, from `HaarPauliTwirl`
  (the second via the inversion invariance of Haar measure).
-/

open MeasureTheory Matrix
open scoped Kronecker

noncomputable section

namespace StrongDesign

variable {n q : ℕ} [NeZero q]

instance instIsInvInvariantHaar (ι : Type*) [Fintype ι] [DecidableEq ι] : (haar ι).IsInvInvariant := by
  rw [haar_eq_haarι]; infer_instance

theorem covCirc1 (hC : CircuitPauliTwirl) (hq : 2 ≤ q) {L : ℕ} (S : Fin L → Edge n) (hS : EveryTouched S) :
    Cov (gateMeasure q L) (fun s g => tw1 s (circuit S g)) (circuitKernel S) :=
  cov_of_twirl _ _ _ fun s t X => (hC n q hq L S hS s t X).1

theorem covCirc2 (hC : CircuitPauliTwirl) (hq : 2 ≤ q) {L : ℕ} (S : Fin L → Edge n) (hS : EveryTouched S) :
    Cov (gateMeasure q L) (fun s g => tw2 s (circuit S g)) (circuitKernel (rev S)) :=
  cov_of_twirl _ _ _ fun s t X => (hC n q hq L S hS s t X).2

theorem covHaar1 (hH : HaarPauliTwirl) (hq : 2 ≤ q) (hn : 1 ≤ n) :
    Cov (haar (Reg n q)) (fun s (U : UG (Reg n q)) => tw1 s (U : Matrix (Reg n q) (Reg n q) ℂ)) haarKernel :=
  cov_of_twirl _ _ _ fun s t X => hH n q hq hn s t X

theorem covHaar2 (hH : HaarPauliTwirl) (hq : 2 ≤ q) (hn : 1 ≤ n) :
    Cov (haar (Reg n q)) (fun s (U : UG (Reg n q)) => tw2 s (U : Matrix (Reg n q) (Reg n q) ℂ)) haarKernel := by
  intro s t i k j l
  have h := covHaar1 hH hq hn s t i k j l
  rw [← h, ← integral_inv_eq_self (fun U : UG (Reg n q) =>
    tw1 s (U : Matrix (Reg n q) (Reg n q) ℂ) i k * star (tw1 t (U : Matrix (Reg n q) (Reg n q) ℂ) j l))
    (haar (Reg n q))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  have e : ((U⁻¹ : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ) = (U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ := rfl
  simp only [e, tw1, tw2, Matrix.conjTranspose_conjTranspose]

end StrongDesign
