import Designs.TwoCopies.Criteria.RandomEdgeLyapunov
import Designs.Model.TwoQueries.RandomEdgeStatement
import Designs.TwoCopies.VoterReduction.Coins

/-!
# Lyapunov bounds for the annealed voter model (part not on the main line)

Split off from `Designs/TwoCopies/Criteria/RandomEdgeLyapunov.lean`, which keeps what the main line uses.

## Main results

* `annVoter_apply_sum_card`: `∑_D annVoter q w V D * G |D| = G s + cutW w V * (p G(s+1) + (1-p) G(s-1) - G s)`,
  `s = |V|`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n : ℕ} {q : ℕ} {w : Edge n → ℝ}

/-- One step of the annealed voter applied to a function of the cardinality. -/
theorem annVoter_apply_sum_card (hw : ∑ e, w e = 1) (V : Finset (Fin n)) (G : ℕ → ℝ) :
    ∑ D, annVoter q w V D * G D.card = G V.card +
      cutW w V * (coefP q * G (V.card + 1) + (1 - coefP q) * G (V.card - 1) - G V.card) := by
  rw [annVoter_apply_sum]
  have key : ∀ e, w e * (if IsConflict V e then
        coefP q * G (insert e.1.1 (insert e.1.2 V)).card +
          (1 - coefP q) * G ((V.erase e.1.1).erase e.1.2).card
       else G V.card) = w e * G V.card + w e * (if IsConflict V e then
        coefP q * G (V.card + 1) + (1 - coefP q) * G (V.card - 1) - G V.card else 0) := by
    intro e
    by_cases h : IsConflict V e
    · obtain ⟨h1, h2⟩ := card_conflict h
      have : ((V.erase e.1.1).erase e.1.2).card = V.card - 1 := by omega
      simp only [h, ↓reduceIte, h1, this]
      ring
    · simp [h]
  simp_rw [key]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul, cutW, Finset.sum_mul, Finset.sum_filter]
  simp_rw [mul_ite, mul_zero]

end StrongDesign
