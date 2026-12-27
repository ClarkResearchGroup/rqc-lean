import Misc.Designs.Sharpenings.SlowestGraphWeak.Influence

/-!
# The mean of an exponential of the number of blocks

The number of blocks minus one, plus a correction from the predictions of `siteSum`, is lowered by every random gate by
the factor `1 / (1 + θ/E)` in the mean, `θ = (1 - d) (1 - eta q)`, for any `0 < d < 1`. The correction is bounded by a
constant per site, and one gate changes it by at most a constant. So the same holds for the exponential of a small
multiple of this quantity.

The constants depend on `q` and `d` only: `rateC`, `jump` (the largest change by one gate), `expC` (the coefficient in
the exponential) and `sizeC` (the size of the corrected number of blocks per site).

## Main result

* `edgeMean_iterate_exp_le`: the mean of `exp (expC (N - 1))` after `T` gates is at most
  `exp (sizeC expC n (1 + θ/E)^(-T))`, for every number of sites and every `T`.

In the docstrings "upper note" is `Notes/wip/lollipop/weak_lean_upper.md` (not in git).
-/

open Finset

noncomputable section

namespace StrongDesign.SlowestGraphWeak

open BlockEquilibration StrongKDesign

variable {n : ℕ} {q d : ℝ} {w : Edge n → ℝ} {E : ℝ}

/-! ## The constants -/

/-- The rate of decay, a little below `1 - eta q`. -/
def rateC (q d : ℝ) : ℝ := (1 - d) * (1 - eta q)

/-- A bound for the change of the corrected number of blocks by one gate. -/
def jump (q d : ℝ) : ℝ := 1 + 16 * lossConst q / d

/-- The coefficient in the exponential. -/
def expC (q d : ℝ) : ℝ := d * (1 - eta q) / jump q d ^ 2

/-- The corrected number of blocks is at most `sizeC q d * n`. -/
def sizeC (q d : ℝ) : ℝ := 1 + 4 * lossConst q / d

theorem rateC_pos (hq : 2 ≤ q) (hd1 : d < 1) : 0 < rateC q d := by
  sorry

theorem rateC_le_one (hq : 2 ≤ q) (hd0 : 0 < d) (hd1 : d < 1) : rateC q d ≤ 1 := by
  sorry

theorem expC_pos (hq : 2 ≤ q) (hd0 : 0 < d) : 0 < expC q d := by
  sorry

/-- `1 ≤ jump`, so `expC * jump ≤ d * (1 - eta q) ≤ 1`. -/
theorem expC_mul_jump_le_one (hq : 2 ≤ q) (hd0 : 0 < d) (hd1 : d < 1) : expC q d * jump q d ≤ 1 := by
  sorry

theorem expC_le_one (hq : 2 ≤ q) (hd0 : 0 < d) (hd1 : d < 1) : expC q d ≤ 1 := by
  sorry

theorem one_le_sizeC (hq : 2 ≤ q) (hd0 : 0 < d) : 1 ≤ sizeC q d := by
  sorry

/-! ## The correction -/

/-- The correction with `m` gates still to come, multiplied by the weight `h`; `H_m` in the upper note, Section 4. -/
def corr (q d : ℝ) (w : Edge n → ℝ) (E : ℝ) (m : ℕ) (X : SLab n) : ℝ :=
  lossConst q * (siteSum q X + rateC q d / E * ∑ j ∈ range m, (1 + rateC q d / E) ^ j * predict q w j X -
    (1 + rateC q d / E) ^ m * predict q w m X)

/-- The number of blocks minus one, with the correction for `m` gates still to come. -/
def partsPot (q d : ℝ) (w : Edge n → ℝ) (E : ℝ) (m : ℕ) (X : SLab n) : ℝ :=
  (X.parts : ℝ) - 1 + corr q d w E m X / X.h q

/-- Upper note, Lemma 8(i): `predict q w 0 = siteSum q` by definition. -/
theorem corr_zero (q d : ℝ) (w : Edge n → ℝ) (E : ℝ) (X : SLab n) : corr q d w E 0 X = 0 := by
  sorry

/-- Upper note, Lemma 8(ii). `predict q w (j + 1) = edgeMean q w (predict q w j)` (`Function.iterate_succ_apply'`),
linearity (`edgeMean_add_mul`, `edgeMean_sum`), `Finset.sum_range_succ'` and `ring`. -/
theorem corr_succ (q d : ℝ) (w : Edge n → ℝ) (E : ℝ) (m : ℕ) (X : SLab n) :
    corr q d w E (m + 1) X = (1 + rateC q d / E) *
      (lossConst q * (siteSum q X - edgeMean q w (siteSum q) X) + edgeMean q w (corr q d w E m) X) := by
  sorry

/-- The geometric sum in Lemma 8: `(1 + θ/E) (1 - g/E) ≤ 1 - d g/E`, `g = 1 - eta q`. -/
theorem geom_corr_le (hn : 2 ≤ n) (hq : 2 ≤ q) (hd0 : 0 < d) (hd1 : d < 1) (h : IsEdgeLaw w E) (m : ℕ) :
    rateC q d / E * ∑ j ∈ range m, (1 + rateC q d / E) ^ j * (1 - (1 - eta q) / E) ^ j ≤ (1 - d) / d ∧
      (1 + rateC q d / E) ^ m * (1 - (1 - eta q) / E) ^ m ≤ 1 := by
  sorry

/-- Upper note, Lemma 8(iii): `predict_step` for `j = 0, …, m`, and `geom_corr_le`. -/
theorem corr_step (hn : 2 ≤ n) (hq : 2 ≤ q) (hd0 : 0 < d) (hd1 : d < 1) (h : IsEdgeLaw w E) (m : ℕ) {X Y : SLab n}
    (hXY : IsStep X Y) (hX : X.h q ≠ 0) (hY : Y.h q ≠ 0) :
    |corr q d w E m Y / Y.h q - corr q d w E m X / X.h q| ≤ 16 * lossConst q / d := by
  sorry

/-- Upper note, Lemma 8(iv): the coefficients of the predictions in `corr` have the sum `0`
(`geom_sum_eq` or induction on `m`), so the number `u` of `exists_predict_bound` can be subtracted from all of them. -/
theorem abs_corr_le (hn : 2 ≤ n) (hq : 2 ≤ q) (hd0 : 0 < d) (hd1 : d < 1) (h : IsEdgeLaw w E) (m : ℕ) {X : SLab n}
    (hX : X.h q ≠ 0) : |corr q d w E m X / X.h q| ≤ 4 * lossConst q / d * n := by
  sorry

/-! ## One gate on the exponential -/

/-- **One gate.** Upper note, proof of Lemma 9: `y = partsPot q d w E m X`. The states with `h = 0` contribute `0` on
both sides. For the others `|partsPot Y - y| ≤ jump q d` (`corr_step`, `SLab.parts_merge`, and a move changes the number
of blocks by at most one), and `exp s ≤ 1 + s + s²` for `|s| ≤ 1` (`Real.abs_exp_sub_one_sub_id_le`). Then use
`SLab.h_split`. For a gate inside a block there is equality without the last term. -/
theorem gateMean_exp_le (hn : 2 ≤ n) (hq : 2 ≤ q) (hd0 : 0 < d) (hd1 : d < 1) (h : IsEdgeLaw w E) {z : ℝ}
    (hz0 : 0 ≤ z) (hz : z ≤ expC q d) (m : ℕ) (e : Edge n) {X : SLab n} (hX : X.h q ≠ 0) :
    gateMean q (fun Y => Real.exp (z * partsPot q d w E m Y) * Y.h q) e X ≤
      Real.exp (z * partsPot q d w E m X) * (X.h q +
        z * (gateMean q (fun Y => partsPot q d w E m Y * Y.h q) e X - partsPot q d w E m X * X.h q) +
        (z * jump q d) ^ 2 * (if X.l e.1.1 = X.l e.1.2 then 0 else 1) * X.h q) := by
  sorry

/-- **The mean of the corrected number of blocks.** `edgeMean_parts_le` and `corr_succ`; `h * corr / h = corr` needs the
states with `h ≠ 0` only: a state with `h = 0` has `siteSum = 0` and `corr = 0`, because `|charMean| ≤ h`
(`sum_piWeight_charF_mul_g` with `|χ| ≤ 1`, `SLab.g_nonneg`), and `edgeMean` is monotone. -/
theorem edgeMean_partsPot_le (hn : 2 ≤ n) (hq : 2 ≤ q) (hd1 : d < 1) (h : IsEdgeLaw w E) (m : ℕ) (X : SLab n) :
    edgeMean q w (fun Y => partsPot q d w E m Y * Y.h q) X ≤
      ((X.parts : ℝ) - 1 - (1 - eta q) * crossWeight w X.l) * X.h q +
        corr q d w E (m + 1) X / (1 + rateC q d / E) := by
  sorry

/-- **One random gate.** Upper note, Lemma 9. If `X.h q = 0`, both sides are `0` (`edgeMean_h` and monotonicity: `h`
vanishes at every state that contributes). Otherwise average `gateMean_exp_le`, use `1 + s ≤ exp s`,
`edgeMean_partsPot_le`, `z * jump² ≤ d (1 - eta q)` and `IsEdgeLaw.crossing`. -/
theorem edgeMean_exp_le (hn : 2 ≤ n) (hq : 2 ≤ q) (hd0 : 0 < d) (hd1 : d < 1) (h : IsEdgeLaw w E) {z : ℝ}
    (hz0 : 0 ≤ z) (hz : z ≤ expC q d) (m : ℕ) (X : SLab n) :
    edgeMean q w (fun Y => Real.exp (z * partsPot q d w E m Y) * Y.h q) X ≤
      Real.exp (z / (1 + rateC q d / E) * partsPot q d w E (m + 1) X) * X.h q := by
  sorry

/-- **The mean of the exponential after `T` gates.** Upper note, Proposition 10. Induction on `T` with
`edgeMean_exp_le`, `edgeMean_monotone` and `Function.iterate_succ_apply'` gives the bound
`exp (expC (1 + θ/E)^(-T) partsPot T X) h`; `partsPot 0 = parts - 1` by `corr_zero`, and
`partsPot T X ≤ n + (sizeC - 1) n` by `abs_corr_le` if `X.h q ≠ 0`. -/
theorem edgeMean_iterate_exp_le (hn : 2 ≤ n) (hq : 2 ≤ q) (hd0 : 0 < d) (hd1 : d < 1) (h : IsEdgeLaw w E) (T : ℕ)
    (X : SLab n) :
    (edgeMean q w)^[T] (fun Y => Real.exp (expC q d * ((Y.parts : ℝ) - 1)) * Y.h q) X ≤
      Real.exp (sizeC q d * expC q d * n * ((1 + rateC q d / E) ^ T)⁻¹) * X.h q := by
  sorry

end StrongDesign.SlowestGraphWeak

end
