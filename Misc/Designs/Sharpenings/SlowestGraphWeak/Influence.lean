import Misc.Designs.Sharpenings.SlowestGraphWeak.OneStep

/-!
# One gate changes the prediction of `siteSum` little

`predict q w j X` is the mean of `siteSum` after `j` gates from the state `X`, multiplied by `X.h q`. One more gate at
the beginning changes only the characters of sets that meet the blocks at the two ends of the gate, by an amount
proportional to the part of these blocks in the set. Together with the decay of `singleSum` this gives a bound
`8 (1 - g/E)^j`, `g = 1 - eta q`, which does not depend on the number of sites.

## Main results

* `predict_step`: the change by one gate.
* `exists_predict_bound`: the distance of the predictions from a number that does not depend on `j`.

In the docstrings "upper note" is `Notes/wip/lollipop/weak_lean_upper.md` (not in git).
-/

open Finset

noncomputable section

namespace StrongDesign.SlowestGraphWeak

open BlockEquilibration StrongKDesign

variable {n : ℕ} {q : ℝ} {w : Edge n → ℝ} {E : ℝ}

/-! ## One block -/

/-- Upper note, Lemma 4: `(1 - x) (1 - y) ≥ 0` and `(1 + x) (1 - y) ≥ 0` for `x = q^(-a)`, `y = q^(-b)`. -/
theorem abs_blockFactor_le (hq : 2 ≤ q) (a b : ℕ) (t : Bool) (h : 1 + spin t * q⁻¹ ^ (a + b) ≠ 0) :
    |(q⁻¹ ^ a + spin t * q⁻¹ ^ b) / (1 + spin t * q⁻¹ ^ (a + b))| ≤ 1 := by
  sorry

/-- Upper note, Lemma 4. For `a = 0` the left side is `0`. For `a ≥ 1` it is at most
`q^(-b) / (1 - q⁻¹) ≤ 2 q^(-b) ≤ 2 / (1 + b)`, because `1 + b ≤ 2 ^ b`. -/
theorem abs_blockFactor_sub_le (hq : 2 ≤ q) (a b : ℕ) (t : Bool) (h : 1 + spin t * q⁻¹ ^ (a + b) ≠ 0) :
    |(q⁻¹ ^ a + spin t * q⁻¹ ^ b) / (1 + spin t * q⁻¹ ^ (a + b)) - q⁻¹ ^ a| ≤ 2 * (a / ((a + b : ℕ) : ℝ)) := by
  sorry

/-! ## The normalized characters -/

/-- The mean of the character of `S` in the state `X`. It is used for `X.h q ≠ 0` only. -/
def psi (q : ℝ) (S : Finset (Fin n)) (X : SLab n) : ℝ := charMean q S X / X.h q

/-- `psi` is the product over the labels of the factors in `abs_blockFactor_le`, with `a = |S ∩ F|`, `b = |F \ S|`. -/
theorem abs_psi_le (hq : 2 ≤ q) (S : Finset (Fin n)) {X : SLab n} (hX : X.h q ≠ 0) : |psi q S X| ≤ 1 := by
  sorry

/-- `Y` is one of the states that the process can reach from `X` by a gate between two different blocks. -/
def IsStep (X Y : SLab n) : Prop :=
  ∃ e : Edge n, X.l e.1.1 ≠ X.l e.1.2 ∧ (Y = X.merge (X.l e.1.1) (X.l e.1.2) ∨
    Y = X.move e.1.1 (X.l e.1.2) ∨ Y = X.move e.1.2 (X.l e.1.1))

/-- **One gate changes the characters little.** Upper note, Lemma 5, with
`c x = 2 (1[x ∈ F_i]/|F_i| + 1[x ∈ F_j]/|F_j| + the same for the blocks of Y)`. For `S = univ` both values are the
sign `sgn` (`charMean_univ`, `SLab.sgn_merge`; a move keeps the signs), and `siteInd x univ = 0`. For `S ≠ univ` split
off the factors of the two labels (fibres after a gate: `SLab.merge_fib_a`, `merge_fib_b`, `merge_fib_other`,
`move_fib_old`, `move_fib_new`, `move_fib_other` in `SignChain/GateSplit.lean`), and use `abs_blockFactor_le` for the
other labels and `abs_blockFactor_sub_le` for these two, with the common value `q^(-|S ∩ (F_i ∪ F_j)|)`. -/
theorem exists_influence (hq : 2 ≤ q) {X Y : SLab n} (hXY : IsStep X Y) (hX : X.h q ≠ 0) (hY : Y.h q ≠ 0) :
    ∃ c : Fin n → ℝ, (∀ x, 0 ≤ c x) ∧ ∑ x, c x ≤ 8 ∧ ∀ S, |psi q S Y - psi q S X| ≤ ∑ x, c x * siteInd x S := by
  sorry

/-! ## The predictions -/

/-- The mean of `siteSum` after `j` gates from `X`, multiplied by `X.h q`. -/
def predict (q : ℝ) (w : Edge n → ℝ) (j : ℕ) (X : SLab n) : ℝ := (edgeMean q w)^[j] (siteSum q) X

/-- `edgeMean_iterate_siteSum` divided by `X.h q`; `singleSum_sum` with one summand and the coefficient `(X.h q)⁻¹`. -/
theorem predict_div (hq : 1 < q) (w : Edge n → ℝ) (j : ℕ) (X : SLab n) :
    predict q w j X / X.h q = singleSum q w j (fun S => psi q S X) := by
  sorry

/-- **One gate changes the predictions little.** Upper note, Lemma 7(a): `predict_div`, `exists_influence`,
`singleSum_mono` for both signs, `singleSum_sum` and `singleSum_siteInd_le`. -/
theorem predict_step (hn : 2 ≤ n) (hq : 2 ≤ q) (h : IsEdgeLaw w E) {X Y : SLab n} (hXY : IsStep X Y)
    (hX : X.h q ≠ 0) (hY : Y.h q ≠ 0) (j : ℕ) :
    |predict q w j Y / Y.h q - predict q w j X / X.h q| ≤ 8 * (1 - (1 - eta q) / E) ^ j := by
  sorry

/-- **The predictions are close to a fixed number.** Upper note, Lemma 7(b): `u` is the value of `siteSum / h` at the
state with one block and the sign `X.sgn` (all labels equal to one label `k₀`, sign `true` at the other labels). Every
gate fixes this state (`edgeMean_of_const`), so its predictions are `u` for all `j`. The characters of `X` and of this
state agree for `S = ∅` and `S = univ` and differ by at most `2 ≤ 2 ∑ x, siteInd x S` for the other sets. -/
theorem exists_predict_bound (hn : 2 ≤ n) (hq : 2 ≤ q) (h : IsEdgeLaw w E) {X : SLab n} (hX : X.h q ≠ 0) :
    ∃ u : ℝ, ∀ j : ℕ, |predict q w j X / X.h q - u| ≤ 2 * n * (1 - (1 - eta q) / E) ^ j := by
  sorry

end StrongDesign.SlowestGraphWeak

end
