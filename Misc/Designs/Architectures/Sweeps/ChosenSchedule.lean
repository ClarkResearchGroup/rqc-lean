import Designs.Strong.Additive.SecondMoments.Sweeps.Chosen.Proof
import Designs.Operational.Strong

/-!
# Two copies with a predetermined schedule: strong 2-error and `(1,1)` error together

`ChosenSchedule` is `TwoDesignChosen` (`Designs/Strong/Additive/SecondMoments/Sweeps/Chosen/Statement.lean`) with the
additional conclusion `MErrLe S z`, the bound on the `(1,1)` error of the circuit and of its inverse. That bound follows
from the strong 2-error (`mErrLe_of_sErrLe_two`, `Designs/Operational/TwoQuery.lean`), so the main line states only
`TwoDesignChosen`.

## Main results

* `chosenSchedule : ChosenSchedule`, from `twoDesignChosen`.
* `sErrLe_and_mErrLe`: a bound on the advantage of every two-query experiment bounds both errors.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Two-copy mixing with a predetermined schedule** at any bounded degree, in depth `O (diam G + log (n / z))`. -/
def ChosenSchedule : Prop :=
  ∀ q Δ : ℕ, 2 ≤ q →
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) →
      ∀ z : ℝ, 0 < z → z ≤ 1 →
        ∃ (L R : ℕ) (S : Fin L → Edge n), IsLayered S R ∧
          (R : ℝ) ≤ C * ((G.diam : ℝ) + Real.log ((n : ℝ) / z)) ∧
          (∀ i, G.Adj (S i).1.1 (S i).1.2) ∧
          SErrLe (lawAvg (q := q) S) 2 z ∧ MErrLe (q := q) S z

/-- **`ChosenSchedule` holds.** -/
theorem chosenSchedule : ChosenSchedule := by
  intro q Δ hq
  obtain ⟨C, hC, H⟩ := twoDesignChosen q Δ hq
  refine ⟨C, hC, fun n G _ hn hG hdeg z hz hz1 => ?_⟩
  obtain ⟨L, R, S, hlay, hR, hadj, hS⟩ := H n G hn hG hdeg z hz hz1
  have hS' := (ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe S 2 z).1 hS
  exact ⟨L, R, S, hlay, hR, hadj, hS', mErrLe_of_sErrLe_two hS'⟩

/-- A strong 2-design for every experiment gives the strong 2-error and the `(1,1)` error. -/
theorem sErrLe_and_mErrLe {n q M : ℕ} [NeZero q] {S : Fin M → Edge n} {ε : ℝ}
    (h : ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      StrongDesign.advantage S Q₁ Q₂ x ≤ ε) : SErrLe (lawAvg (q := q) S) 2 ε ∧ MErrLe (q := q) S ε :=
  ⟨sErrLe_lawAvg_two_iff.2 h, mErrLe_of_sErrLe_two (sErrLe_lawAvg_two_iff.2 h)⟩

end StrongKDesign

end
