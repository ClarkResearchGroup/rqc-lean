import Designs.Strong.Additive.SecondMoments.Matchings.TwoQuery
import RqcLean.Probability.RandomPairing

/-!
# The gates of a random matching that join two parts of a partition

A partition of the sites is given by labels `l : Fin n → β`. This file applies the bound on random
pairings of `RqcLean/Probability/RandomPairing.lean` to one random matching layer, the block
`matchingBlock n`.

## Main results

* `exists_edge_of_mem_hitLabels`: a joined label is the label of an end of a gate whose ends have
  different labels.
* **`mean_matchingBlock_le`**: let `A` be a set of labels in use and `0 ≤ x ≤ 1`. If `f` is at most
  `x ^ G` on every matching, where `G` is the number of labels in `A` that a gate joins to a
  different label, then the mean of `f` is at most `((1 + x) / 2) ^ (|A| - 1)`.
-/

open Finset

noncomputable section

namespace StrongDesign

open StrongKDesign

variable {n : ℕ} {β : Type*} [DecidableEq β]

/-- A joined label is the label of an end of a gate whose ends have different labels. -/
theorem exists_edge_of_mem_hitLabels (l : Fin n → β) (σ : Equiv.Perm (Fin n)) (A : Finset β) {a : β}
    (ha : a ∈ Rqc.hitLabels n (l ∘ σ) A) :
    ∃ e ∈ matchLayer σ, l e.1.1 ≠ l e.1.2 ∧ (a = l e.1.1 ∨ a = l e.1.2) := by
  obtain ⟨i, h0, h1, h2, h3⟩ := Rqc.exists_of_mem_hitLabels n (l ∘ σ) A ha
  have hi : i < n / 2 := by omega
  refine ⟨matchGate σ ⟨i, hi⟩, ?_, h2, h3⟩
  rw [matchLayer_eq_ofFn]
  exact List.mem_ofFn.2 ⟨⟨i, hi⟩, rfl⟩

/-- **One random matching and a partition of the sites.** -/
theorem mean_matchingBlock_le (l : Fin n → β) {A : Finset β} (hA : A ⊆ univ.image l) {x : ℝ}
    (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (f : List (Edge n) → ℝ)
    (hf : ∀ σ : Equiv.Perm (Fin n), f (matchLayer σ) ≤ x ^ (Rqc.hitLabels n (l ∘ σ) A).card) :
    (matchingBlock n).mean f ≤ ((1 + x) / 2) ^ (A.card - 1) := by
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h : ∑ σ : Equiv.Perm (Fin n), f (matchLayer σ) ≤
      n.factorial * ((1 + x) / 2) ^ (A.card - 1) :=
    (sum_le_sum fun σ _ => hf σ).trans (Rqc.sum_perm_pow_hitLabels_le hx0 hx1 n l A hA)
  show ∑ σ : Equiv.Perm (Fin n), 1 / (n.factorial : ℝ) * f (matchLayer σ) ≤ _
  rw [← mul_sum, one_div, inv_mul_le_iff₀ hfac]
  exact h

end StrongDesign

end
