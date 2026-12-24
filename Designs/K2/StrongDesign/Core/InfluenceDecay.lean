import StrongDesign.Core.Proof

/-!
# Decay of the influence deficit over independent blocks

The influence criterion `influenceUpper` bounds the advantage of one forward and one backward query by the total
deficit `∑_{x,y} (haarInfluence - influence)`. If every pair influence of each of `R` independent blocks is at least
`c`, this deficit is at most `n (n - 1) (1 - c (1 - q⁻²))^R`.

## Main results (namespace `StrongDesign`)

* **`influence_deficit_concat_le`**: the bound on the deficit, a statement about influences only.
* `advantage_mixed_le_of_influences`: `influenceUpper` applied to it.
-/

noncomputable section

namespace StrongDesign

open RandomSchedule

variable {n q : ℕ}

/-- **Decay of the influence deficit.** The blocks of `Bs` without a lower bound on the influences are arbitrary. -/
theorem influence_deficit_concat_le [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (Bs : List (RandomSchedule n)) (R : ℕ)
    {c : ℝ} (hc : 0 ≤ c) {a : Matrix (Fin q) (Fin q) ℂ} (ha : NotScalar a)
    (hR : R ≤ countBlocks (RandomSchedule.Influences c a) Bs) :
    ∑ u, ∑ v, (haarInfluence n q - (concat Bs).influence a u v) ≤
      n * (((n : ℝ) - 1) * (1 - c * (1 - 1 / (q : ℝ) ^ 2)) ^ R) := by
  have hvot : ∀ B : RandomSchedule n, B.Influences c a → ∀ s t, s ≠ t → c ≤ B.voterInfluence q s t := by
    intro B hB s t hst
    rw [← B.influence_eq_voterInfluence hq ha]
    exact hB s t hst
  rw [Finset.sum_comm]
  simp only [fun u v => (concat Bs).influence_eq_voterInfluence hq ha u v]
  refine (Finset.sum_le_sum fun y _ =>
    voter_deficit_concat_le hq hn Bs R hc (hR.trans (countBlocks_mono hvot Bs)) y).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- One forward and one backward query after `R` blocks with all pair influences at least `c`, through
`influenceUpper`. -/
theorem advantage_mixed_le_of_influences [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (Bs : List (RandomSchedule n)) (R : ℕ)
    {c : ℝ} (hc : 0 ≤ c) {a : Matrix (Fin q) (Fin q) ℂ} (ha : NotScalar a)
    (hR : R ≤ countBlocks (RandomSchedule.Influences c a) Bs) (Q₁ Q₂ : Query) (hQ : Q₁.forward ≠ Q₂.forward)
    {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    (concat Bs).advantage Q₁ Q₂ x ≤ ((q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1) *
      (n * (((n : ℝ) - 1) * (1 - c * (1 - 1 / (q : ℝ) ^ 2)) ^ R)) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  refine (influenceUpper n q hq hn (concat Bs) a ha Q₁ Q₂ hQ α x).trans ?_
  exact mul_le_mul_of_nonneg_left (influence_deficit_concat_le hq hn Bs R hc ha hR)
    (div_nonneg (by positivity) (by nlinarith only [hq']))

end StrongDesign

end
