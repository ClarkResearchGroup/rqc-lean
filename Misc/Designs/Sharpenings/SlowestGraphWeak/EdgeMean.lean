import Designs.Graphs.EdgeWeight
import Designs.LowerBounds.WeakRelative.Characters
import Misc.Designs.Sharpenings.PairsRelative.Process

/-!
# One gate on a random edge

The process on signed partitions (`SLab`) of `Misc/Designs/Sharpenings/PairsRelative/`, with a gate on a random edge
with law `w` in place of a uniformly random pair. Functions of a state carry the weight `h` of the state: if
`G Y = f Y * Y.h q`, then `edgeMean q w G X / X.h q` is the mean of `f` after one gate from `X`. In the comments
`N` is the number of blocks (`SLab.parts`), `η = eta q = 2 q / (q² + 1)` and `g = 1 - η`.

## Definitions

* `edgeMean q w G`: the mean over the edges of `gateMean q G e`. `pairMean q` is the case `w = unifW n`.
* `setMean q w f`: the mean over the edges of `gateAct q e f`, for functions `f` of a set of sites.
* `crossWeight w l`: the weight of the edges whose ends have different labels.
* `IsEdgeLaw w E`: `w` is a probability vector and a labelling with `N` labels has `crossWeight w l ≥ (N - 1) / E`.

## Main results

* `edgeMean_monotone`, `edgeMean_add_mul`, `edgeMean_h` and the same for iterates; `setMean_mono`, `setMean_sum`.
* `iterate_powParts_le`: `T` gates lower `a` in `powParts q a` to `a (1 - p₀/E)^T`, `p₀ = ((q-1)/(q+1))²`.
* `isEdgeLaw_reW`: random edges of a connected graph with `E` edges satisfy `IsEdgeLaw`.

In the docstrings "upper note" and "bridge note" are `weak_lean_upper.md` and `weak_lean_bridge.md` in
`Notes/wip/lollipop/` (not in git).
-/

open Finset

noncomputable section

namespace StrongDesign.SlowestGraphWeak

open BlockEquilibration StrongKDesign
open WeakRelativeLower (gateAct)

variable {n : ℕ} {q : ℝ} {w : Edge n → ℝ} {E : ℝ}

/-! ## Definitions -/

/-- One gate on a random edge with law `w`, for the process on signed partitions, multiplied by the weight `h`. -/
def edgeMean (q : ℝ) (w : Edge n → ℝ) (G : SLab n → ℝ) (X : SLab n) : ℝ := ∑ e, w e * gateMean q G e X

/-- One gate on a random edge with law `w`, acting on functions of a set of sites. -/
def setMean (q : ℝ) (w : Edge n → ℝ) (f : Finset (Fin n) → ℝ) (S : Finset (Fin n)) : ℝ := ∑ e, w e * gateAct q e f S

/-- The weight of the edges whose ends have different labels. -/
def crossWeight (w : Edge n → ℝ) (l : Fin n → Fin n) : ℝ := ∑ e, w e * if l e.1.1 = l e.1.2 then 0 else 1

/-- `w` is a probability vector on the edges, and every labelling with `N` labels has crossing weight at least
`(N - 1) / E`. For random edges of a connected graph, `E` is the number of edges (`isEdgeLaw_reW`). -/
structure IsEdgeLaw (w : Edge n → ℝ) (E : ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ w e
  sum_eq_one : ∑ e, w e = 1
  crossing : ∀ l : Fin n → Fin n, ((univ.image l).card : ℝ) - 1 ≤ E * crossWeight w l

/-! ## The mean after one gate is monotone and linear -/

/-- Copy of `pairMean_mono_parts` and `pairMean_monotone` (`PairsRelative/Process.lean:47-65`), with `h0 e` for
`unifW_nonneg' e`. Bridge note, Section 4. -/
theorem edgeMean_monotone (hq : 2 ≤ q) (h0 : ∀ e, 0 ≤ w e) :
    Monotone (edgeMean q w : (SLab n → ℝ) → SLab n → ℝ) := by
  sorry

/-- Copy of `pairMean_add_mul` (`PairsRelative/Process.lean:67`). -/
theorem edgeMean_add_mul (q c d : ℝ) (w : Edge n → ℝ) (G G' : SLab n → ℝ) :
    edgeMean q w (fun Y => c * G Y + d * G' Y) = fun X => c * edgeMean q w G X + d * edgeMean q w G' X := by
  sorry

/-- Copy of `iterate_add_mul` (`PairsRelative/Process.lean:75`). -/
theorem edgeMean_iterate_add_mul (q c d : ℝ) (w : Edge n → ℝ) (G G' : SLab n → ℝ) (T : ℕ) :
    (edgeMean q w)^[T] (fun Y => c * G Y + d * G' Y) =
      fun X => c * (edgeMean q w)^[T] G X + d * (edgeMean q w)^[T] G' X := by
  sorry

/-- `edgeMean` of a finite linear combination. Induction on `s` with `edgeMean_add_mul` (`c = d = 1` for the step), or
unfold `gateMean`, `split_ifs`, `mul_sum`, `sum_add_distrib` and `sum_comm`. -/
theorem edgeMean_sum (q : ℝ) (w : Edge n → ℝ) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (F : ι → SLab n → ℝ)
    (X : SLab n) : edgeMean q w (fun Y => ∑ i ∈ s, c i * F i Y) X = ∑ i ∈ s, c i * edgeMean q w (F i) X := by
  sorry

/-- The weight `h` is preserved. Copy of `pairMean_h` (`PairsRelative/Process.lean:84`), with `h1` for `sum_unifW`. -/
theorem edgeMean_h (hq : 2 ≤ q) (h1 : ∑ e, w e = 1) : edgeMean q w (SLab.h q : SLab n → ℝ) = SLab.h q := by
  sorry

/-- `Function.iterate_fixed` and `edgeMean_h`. -/
theorem edgeMean_iterate_h (hq : 2 ≤ q) (h1 : ∑ e, w e = 1) (T : ℕ) :
    (edgeMean q w)^[T] (SLab.h q : SLab n → ℝ) = SLab.h q := by
  sorry

/-- A state with one block is fixed by every gate: all labels agree, so `gateMean q G e X = G X`. -/
theorem edgeMean_of_const (h1 : ∑ e, w e = 1) (G : SLab n → ℝ) {X : SLab n} (hX : ∀ i j, X.l i = X.l j) :
    edgeMean q w G X = G X := by
  sorry

/-- `sum_le_sum` with `WeakRelativeLower.gateAct_mono`. -/
theorem setMean_mono (hq : 1 < q) (h0 : ∀ e, 0 ≤ w e) {f f' : Finset (Fin n) → ℝ} (h : ∀ S, f S ≤ f' S)
    (S : Finset (Fin n)) : setMean q w f S ≤ setMean q w f' S := by
  sorry

/-- `setMean` of a finite linear combination. Unfold `gateAct`; `mul_sum`, `sum_add_distrib`, `sum_comm`. -/
theorem setMean_sum (q : ℝ) (w : Edge n → ℝ) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (F : ι → Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    setMean q w (fun B => ∑ i ∈ s, c i * F i B) S = ∑ i ∈ s, c i * setMean q w (F i) S := by
  sorry

/-! ## The number of crossing edges -/

/-- The labelling `id` in `IsEdgeLaw.crossing`: `crossWeight w id = ∑ e, w e = 1` because `e.2 : e.1.1 ≠ e.1.2`. -/
theorem IsEdgeLaw.sub_one_le (h : IsEdgeLaw w E) : (n : ℝ) - 1 ≤ E := by
  sorry

/-- From `IsEdgeLaw.sub_one_le`. -/
theorem IsEdgeLaw.one_le (hn : 2 ≤ n) (h : IsEdgeLaw w E) : 1 ≤ E := by
  sorry

/-- `0 ≤ w e` and `∑ e, w e = 1`. -/
theorem IsEdgeLaw.crossWeight_nonneg (h : IsEdgeLaw w E) (l : Fin n → Fin n) : 0 ≤ crossWeight w l := by
  sorry

/-- The two classes `S` and its complement. Apply `IsEdgeLaw.crossing` to a labelling with one label on `S` and another
one elsewhere (two different elements of `Fin n` exist, for example one in `S` and one outside); its image has two
elements. Upper note, (H1'). -/
theorem IsEdgeLaw.one_div_le_cut (hn : 2 ≤ n) (h : IsEdgeLaw w E) {S : Finset (Fin n)} (h0 : S ≠ ∅) (h1 : S ≠ univ) :
    1 / E ≤ ∑ e, w e * if Crosses S (e.1.1, e.1.2) then 1 else 0 := by
  sorry

/-- **Connected graphs.** `E` times the crossing weight is at least the number of labels minus one. Upper note,
Lemma 13: fix a site `o`. For each label `k ≠ l o` in the image of `l` choose `x k` with label `k` at the least distance
`G.dist o (x k)`, and a neighbour `y k` of `x k` that is closer to `o`; its label is not `k`. The ordered pairs
`(x k, y k)` and `(y k, x k)` are `2 (N - 1)` different ordered adjacent pairs, each of weight `1 / (2 E)`. For the
first two fields: `reW_nonneg`, `StrongKDesign.sum_reW (reE_pos hn hG)`. -/
theorem isEdgeLaw_reW (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.Connected) :
    IsEdgeLaw (reW G) (reE G) := by
  sorry

/-! ## The number of blocks at a rate that is not the best one -/

/-- One gate lowers `a` to `a (1 - p₀/E)`. Copy of `pairMean_powParts_le` (`PairsRelative/Process.lean:131-208`) with
`E` for `n`, `IsEdgeLaw.crossing h X.l` for `crossing_ge` and `IsEdgeLaw.one_le` for `2 ≤ n`; note
`X.parts = (univ.image X.l).card` by definition. Upper note, Lemma 3. -/
theorem edgeMean_powParts_le (hn : 2 ≤ n) (hq : 2 ≤ q) (h : IsEdgeLaw w E) {a : ℝ} (ha : 0 ≤ a) (X : SLab n) :
    edgeMean q w (powParts q a) X ≤ powParts q (a * (1 - pPrime q / E)) X := by
  sorry

/-- `T` gates lower `a` to `a (1 - p₀/E)^T`. Copy of `iterate_powParts_le` (`PairsRelative/Process.lean:211`). -/
theorem iterate_powParts_le (hn : 2 ≤ n) (hq : 2 ≤ q) (h : IsEdgeLaw w E) {a : ℝ} (ha : 0 ≤ a) (T : ℕ) (X : SLab n) :
    (edgeMean q w)^[T] (powParts q a) X ≤ powParts q (a * (1 - pPrime q / E) ^ T) X := by
  sorry

end StrongDesign.SlowestGraphWeak

end
