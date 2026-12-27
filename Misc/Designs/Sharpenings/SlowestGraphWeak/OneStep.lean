import Misc.Designs.Sharpenings.SlowestGraphWeak.CharMean

/-!
# One gate: the loss of blocks, and the weight of single sites

Two inequalities for one gate on a random edge, `g = 1 - eta q`.

* Blocks. A gate between two blocks lowers the mean number of blocks by at least `g`, up to a term that is the change of
  the function `siteSum`. So the total correction over many gates telescopes.
* Sets. `siteInd x` is the indicator of the sets of sites that contain `x` and are not the set of all sites. Under the
  chain on sets its values decay with the factor `1 - g/E` per gate, if one sums over the starting sets `{y}`.

The two halves of this file are independent of each other; the second half does not use `CharMean.lean`.

## Main results

* `edgeMean_parts_le`: the mean number of blocks after one gate.
* `singleSum_siteInd_le`: the decay of `siteInd x`.

In the docstrings "upper note" is `Notes/wip/lollipop/weak_lean_upper.md` (not in git).
-/

open Finset

noncomputable section

namespace StrongDesign.SlowestGraphWeak

open BlockEquilibration StrongKDesign
open WeakRelativeLower (gateAct)

variable {n : ℕ} {q : ℝ} {w : Edge n → ℝ} {E : ℝ}

/-! ## The loss of blocks -/

/-- The coefficient `q / (q + 1)²` of the correction. -/
def lossConst (q : ℝ) : ℝ := q / (q + 1) ^ 2

theorem lossConst_nonneg (hq : 1 < q) : 0 ≤ lossConst q := by
  sorry

/-- **The loss of blocks at one gate** between two different blocks. Upper note, Lemma 2. By `SLab.parts_merge` and
`parts_move_le` (private in `PairsRelative/Process.lean`, `open private`) and `SLab.h_split` it is enough that
`g h ≤ (1 - eta q)/2 h(merge) + lossConst q * (siteSum q X - gateMean q (siteSum q) e X)`. By `siteSum_sub_gateMean` and
the splitting of the products at the two labels (`BlockEquilibration.SLab.h_forms`, `P_split`; for `charMean` split with
`WeakRelativeLower.prod_univ_split_two`) this is an identity in `Y = s_i q^(-(|F_i| - 1))` and
`Y' = s_j q^(-(|F_j| - 1))`, times the product of the other factors. -/
theorem gateMean_parts_le (hq : 2 ≤ q) (e : Edge n) (X : SLab n) (h : X.l e.1.1 ≠ X.l e.1.2) :
    gateMean q (fun Y => (Y.parts : ℝ) * Y.h q) e X ≤
      ((X.parts : ℝ) - (1 - eta q)) * X.h q + lossConst q * (siteSum q X - gateMean q (siteSum q) e X) := by
  sorry

/-- **The loss of blocks at a random gate.** Average of `gateMean_parts_le`; for a gate inside a block both sides are
equal, without the term `1 - eta q`. Only `0 ≤ w` and `∑ e, w e = 1` are used. -/
theorem edgeMean_parts_le (hq : 2 ≤ q) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (X : SLab n) :
    edgeMean q w (fun Y => (Y.parts : ℝ) * Y.h q) X ≤
      ((X.parts : ℝ) - (1 - eta q) * crossWeight w X.l) * X.h q +
        lossConst q * (siteSum q X - edgeMean q w (siteSum q) X) := by
  sorry

/-! ## The weight of single sites -/

/-- The indicator of the sets that contain `x` and are not the set of all sites. -/
def siteInd (x : Fin n) (S : Finset (Fin n)) : ℝ := if x ∈ S ∧ S ≠ univ then 1 else 0

/-- The total weight of the edges with ends `x` and `y`, in both directions. -/
def pairWeight (w : Edge n → ℝ) (x y : Fin n) : ℝ :=
  ∑ e, w e * if (e.1.1 = x ∧ e.1.2 = y) ∨ (e.1.1 = y ∧ e.1.2 = x) then 1 else 0

/-- The sum over the single sites `y` of the value at `{y}` after `j` gates of the chain on sets. -/
def singleSum (q : ℝ) (w : Edge n → ℝ) (j : ℕ) (f : Finset (Fin n) → ℝ) : ℝ := ∑ y, (setMean q w)^[j] f {y}

/-- Induction on `j` with `setMean_mono` (or `Monotone.iterate`). -/
theorem singleSum_mono (hq : 1 < q) (h0 : ∀ e, 0 ≤ w e) (j : ℕ) {f f' : Finset (Fin n) → ℝ} (h : ∀ S, f S ≤ f' S) :
    singleSum q w j f ≤ singleSum q w j f' := by
  sorry

/-- Induction on `j` with `setMean_sum`. -/
theorem singleSum_sum (q : ℝ) (w : Edge n → ℝ) (j : ℕ) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (F : ι → Finset (Fin n) → ℝ) :
    singleSum q w j (fun B => ∑ i ∈ s, c i * F i B) = ∑ i ∈ s, c i * singleSum q w j (F i) := by
  sorry

/-- For each edge at most one `y` counts, and only if `x` is an end. -/
theorem sum_pairWeight_le (h : IsEdgeLaw w E) (x : Fin n) : ∑ y, pairWeight w x y ≤ 1 := by
  sorry

/-- **One gate on `siteInd x`.** Upper note, Lemma 6 (`eta` there is `eta q / 2` here). For `S = ∅` or `S = univ` no
edge crosses `S` and both sides are `0`. If `x ∉ S ≠ univ`, only an edge from `x` to a site of `S` contributes on the
left, with weight at most `eta q / 2`. If `x ∈ S ≠ univ`: a crossing edge without `x` contributes at most `eta q`, one
with `x` at most `eta q / 2`, and the crossing weight is at least `1/E` (`IsEdgeLaw.one_div_le_cut`). For the two sets
of `gateAct` see `wc_cross_pullback`, `wc_not_cross_pullback` (`Misc/Designs/BlockEquilibration/WallCost/Chars.lean`;
copy them or work with membership in `pullback`). -/
theorem setMean_siteInd_le (hn : 2 ≤ n) (hq : 2 ≤ q) (h : IsEdgeLaw w E) (x : Fin n) (S : Finset (Fin n)) :
    setMean q w (siteInd x) S ≤
      (1 - (1 - eta q) / E - eta q / 2 * ∑ y, pairWeight w x y) * siteInd x S +
        ∑ y, eta q / 2 * pairWeight w x y * siteInd y S := by
  sorry

/-- **Decay of the weight of a single site.** Induction on `j` for all `x`, with
`(setMean q w)^[j + 1] f = (setMean q w)^[j] (setMean q w f)`, `singleSum_mono`, `singleSum_sum`,
`setMean_siteInd_le`. The coefficient of `siteInd x` is nonnegative because `1 ≤ E` and `sum_pairWeight_le`. -/
theorem singleSum_siteInd_le (hn : 2 ≤ n) (hq : 2 ≤ q) (h : IsEdgeLaw w E) (j : ℕ) (x : Fin n) :
    singleSum q w j (siteInd x) ≤ (1 - (1 - eta q) / E) ^ j := by
  sorry

end StrongDesign.SlowestGraphWeak

end
