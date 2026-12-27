import Misc.Designs.Sharpenings.SlowestGraphWeak.Potential

/-!
# The number of gates that leaves one block

`(1 + δ) E log (n/ε) / (1 - eta q)` gates on random edges bring the mean of `(1 + b)^(N - 1)`, `N` the number of blocks,
below `1 + ε`, for every edge law with `IsEdgeLaw w E` and `n ≥ n₀(q, δ, b)`, from every signed partition.

## Main results

* `iterate_powParts_le_one_add`: an explicit count, for every `n ≥ 2`.
* `exists_iterate_powParts_le_one_add`: the leading term.

In the docstrings "upper note" is `Notes/wip/lollipop/weak_lean_upper.md` (not in git).
-/

open Finset

noncomputable section

namespace StrongDesign.SlowestGraphWeak

open BlockEquilibration StrongKDesign

variable {n : ℕ} {q : ℝ}

/-- **An explicit number of gates.** Upper note, Proposition 11. `Function.iterate_add_apply`: the last `S` gates lower
`b` to `b (1 - p₀/E)^S ≤ b exp (-p₀ S/E) ≤ expC q d` (`iterate_powParts_le`), and `(1 + x)^(N - 1) ≤ exp (x (N - 1))`
(`Real.add_one_le_exp`, `Real.exp_nat_mul`, `SLab.one_le_parts`). For the first `T₁` gates use
`edgeMean_iterate_exp_le`. From `log (1 + t) ≥ t/(1 + t)` (`Real.one_sub_inv_le_log_of_pos`) with `t = θ/E` one has
`(1 + θ/E)^(-T₁) ≤ ε / (2 sizeC n)`, so with `expC ≤ 1` the exponent is at most `ε/2`, and `exp y ≤ 1 + 2 y` for
`0 ≤ y ≤ 1`. -/
theorem iterate_powParts_le_one_add (hn : 2 ≤ n) (hq : 2 ≤ q) {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) {w : Edge n → ℝ}
    {E : ℝ} (h : IsEdgeLaw w E) {b ε : ℝ} (hb : 1 ≤ b) (hε0 : 0 < ε) (hε1 : ε ≤ 1) {T₁ S : ℕ}
    (hT : (E + 1) / rateC q d * Real.log (2 * sizeC q d * n / ε) ≤ T₁)
    (hS : E / pPrime q * Real.log (b / expC q d) ≤ S) (X : SLab n) :
    (edgeMean q w)^[T₁ + S] (powParts q b) X ≤ (1 + ε) * X.h q := by
  sorry

/-- **The leading term.** Upper note, Theorem 12, with `d = δ / (2 + δ)`, so `1 / rateC q d = (1 + δ/2) / (1 - eta q)`.
Take `S = ⌈E log (b/expC) / p₀⌉₊` and `T₁ = T - S`. With `Λ = log (n/ε) ≥ log n`, `E ≥ n - 1 ≥ 1`
(`IsEdgeLaw.sub_one_le`) the hypotheses of `iterate_powParts_le_one_add` hold if
`δ Λ / (2 (1 - eta q)) ≥ Λ / (rateC q d E) + K`, where `K` depends on `q`, `δ`, `b` only. -/
theorem exists_iterate_powParts_le_one_add (hq : 2 ≤ q) {δ b : ℝ} (hδ : 0 < δ) (hb : 1 ≤ b) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (w : Edge n → ℝ) (E : ℝ), IsEdgeLaw w E → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ T : ℕ, (1 + δ) * (E * Real.log (n / ε) / (1 - eta q)) ≤ T →
        ∀ X : SLab n, (edgeMean q w)^[T] (powParts q b) X ≤ (1 + ε) * X.h q := by
  sorry

end StrongDesign.SlowestGraphWeak

end
