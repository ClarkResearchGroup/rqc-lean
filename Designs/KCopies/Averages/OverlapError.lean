import Designs.KCopies.Averages.EntropyToError
import Designs.Model.Compose
import RqcLean.Channel.OverlapDistance

/-!
# The overlap error of parallel experiments

`AOvlLe μ k η`: for every input state of at most `k` parallel queries, the output state averaged over `μ` and the one
averaged over Haar have purifications with overlap at least `1 − η` (`OvlClose`). A trace-distance error `η` (`AFwdLe`)
gives overlap error `η`; the two-block lift needs only the overlap error.

## Main results

* `parOvlLe_of_parErrLe`: from the trace-distance error, without loss, for the law of a random unitary;
* `parOvlLe_lawAvg_of_chan`: from the closeness of the output states of the circuit channel;
* `aOvlLe_cat_left`, `aOvlLe_inv_cat_right`: more gates do not increase the overlap error.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- `X` is the output state of the parallel queries `R_{p,p'}(U) ⊗ 1` on the input `ρ`, averaged over `μ`. -/
def IsAvgState (μ : Avg n q) (p p' : ℕ) {α : Type} [Fintype α] [DecidableEq α]
    (ρ X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) : Prop :=
  X.PosSemidef ∧ ∀ M : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ, M.PosSemidef →
    (M * X).trace.re = μ fun U =>
      (M * ((parRep p p' U ⊗ₖ (1 : Matrix α α ℂ)) * ρ * (parRep p p' U ⊗ₖ (1 : Matrix α α ℂ))ᴴ)).trace.re

/-- Every input state of the `(p, p')` sector has averaged outputs under `μ` and under Haar with overlap error `η`. -/
def ParOvlLe (μ : Avg n q) (p p' : ℕ) (η : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
    ρ.PosSemidef → ρ.trace = 1 →
      ∃ X Y, IsAvgState μ p p' ρ X ∧ IsAvgState (haarLaw (n := n) (q := q)) p p' ρ Y ∧ OvlClose X Y η

/-- The overlap error of all sectors with `p + p' ≤ k`. -/
def AOvlLe (μ : Avg n q) (k : ℕ) (η : ℝ) : Prop :=
  ∀ p p', p + p' ≤ k → ParOvlLe μ p p' η

/-- **From the trace-distance error, without loss.** `μ` is the law of a random unitary matrix. -/
theorem parOvlLe_of_parErrLe {X : Type*} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
    (A : X → UG (Reg n q)) (hA : Measurable A) {p p' : ℕ} {η : ℝ}
    (h : ParErrLe (fun f => ∫ x, f (A x : Matrix (Reg n q) (Reg n q) ℂ) ∂m) p p' η) :
    ParOvlLe (fun f => ∫ x, f (A x : Matrix (Reg n q) (Reg n q) ℂ) ∂m) p p' η := by
  sorry

/-- From the closeness of the output states of the circuit channel. -/
theorem parOvlLe_lawAvg_of_chan (l : List (Edge n)) {p p' : ℕ} {η : ℝ}
    (h : ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
      ρ ∈ Rqc.stateSet (PReg n q p p' × α) → OvlClose (chanList p p' α l ρ) (haarCE p p' α ρ) η) :
    ParOvlLe (lawAvg (q := q) l.get) p p' η := by
  sorry

/-- Gates before `S` do not increase the overlap error. -/
theorem aOvlLe_cat_left {a b : ℕ} (B : Fin b → Edge n) (S : Fin a → Edge n) {k : ℕ} {η : ℝ}
    (h : AOvlLe (lawAvg (q := q) S) k η) : AOvlLe (lawAvg (q := q) (cat B S)) k η := by
  sorry

/-- For the inverse law, gates after `S` do not increase the overlap error. -/
theorem aOvlLe_inv_cat_right {a b : ℕ} (S : Fin a → Edge n) (B : Fin b → Edge n) {k : ℕ} {η : ℝ}
    (h : AOvlLe (lawInvAvg (q := q) S) k η) : AOvlLe (lawInvAvg (q := q) (cat S B)) k η := by
  sorry

end StrongKDesign

end
