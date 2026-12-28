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

/-! ## One gate -/

/-- A gate inside one block does nothing. -/
private theorem gateMean_same {G : SLab n → ℝ} {e : Edge n} {X : SLab n} (h : X.l e.1.1 = X.l e.1.2) :
    gateMean q G e X = G X := by
  unfold gateMean
  exact ite_eq_left h

/-- A gate between two blocks merges them or moves one of its two sites. -/
private theorem gateMean_diff {G : SLab n → ℝ} {e : Edge n} {X : SLab n} (h : ¬ X.l e.1.1 = X.l e.1.2) :
    gateMean q G e X = (1 - eta q) / 2 * G (X.merge (X.l e.1.1) (X.l e.1.2)) +
      eta q / 2 * G (X.move e.1.1 (X.l e.1.2)) + eta q / 2 * G (X.move e.1.2 (X.l e.1.1)) := by
  unfold gateMean
  exact ite_eq_right h

private theorem gateMean_mono (hq : 2 ≤ q) {G G' : SLab n → ℝ} (h : ∀ Y, G Y ≤ G' Y) (e : Edge n) (X : SLab n) :
    gateMean q G e X ≤ gateMean q G' e X := by
  obtain ⟨hη0, hη1⟩ := eta_bounds hq
  by_cases hab : X.l e.1.1 = X.l e.1.2
  · rw [gateMean_same hab, gateMean_same hab]
    exact h X
  · rw [gateMean_diff hab, gateMean_diff hab]
    have h1 : 0 ≤ (1 - eta q) / 2 := by linarith only [hη1]
    have h2 : 0 ≤ eta q / 2 := by linarith only [hη0]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h _) h1) (mul_le_mul_of_nonneg_left (h _) h2))
      (mul_le_mul_of_nonneg_left (h _) h2)

private theorem gateMean_sum (q : ℝ) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (F : ι → SLab n → ℝ) (e : Edge n)
    (X : SLab n) : gateMean q (fun Y => ∑ i ∈ s, c i * F i Y) e X = ∑ i ∈ s, c i * gateMean q (F i) e X := by
  by_cases hab : X.l e.1.1 = X.l e.1.2
  · refine (gateMean_same hab).trans ?_
    exact sum_congr rfl fun i _ => by rw [gateMean_same hab]
  · refine (gateMean_diff hab).trans ?_
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [gateMean_diff hab]
    ring

private theorem gateAct_sum (q : ℝ) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (F : ι → Finset (Fin n) → ℝ)
    (e : Edge n) (S : Finset (Fin n)) :
    gateAct q e (fun B => ∑ i ∈ s, c i * F i B) S = ∑ i ∈ s, c i * gateAct q e (F i) S := by
  simp only [WeakRelativeLower.gateAct, ← sum_add_distrib, sum_div, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

/-! ## The mean after one gate is monotone and linear -/

/-- One gate on a random edge preserves inequalities between functions of the state. -/
theorem edgeMean_monotone (hq : 2 ≤ q) (h0 : ∀ e, 0 ≤ w e) :
    Monotone (edgeMean q w : (SLab n → ℝ) → SLab n → ℝ) :=
  fun _ _ h X => sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (gateMean_mono hq (fun Y => h Y) e X) (h0 e)

/-- One gate on a random edge is linear in the function of the state. -/
theorem edgeMean_add_mul (q c d : ℝ) (w : Edge n → ℝ) (G G' : SLab n → ℝ) :
    edgeMean q w (fun Y => c * G Y + d * G' Y) = fun X => c * edgeMean q w G X + d * edgeMean q w G' X := by
  funext X
  simp only [edgeMean, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  unfold gateMean
  split_ifs <;> ring

/-- `T` gates on random edges are linear in the function of the state. -/
theorem edgeMean_iterate_add_mul (q c d : ℝ) (w : Edge n → ℝ) (G G' : SLab n → ℝ) (T : ℕ) :
    (edgeMean q w)^[T] (fun Y => c * G Y + d * G' Y) =
      fun X => c * (edgeMean q w)^[T] G X + d * (edgeMean q w)^[T] G' X := by
  induction T generalizing G G' with
  | zero => rfl
  | succ T ih => rw [Function.iterate_succ_apply, edgeMean_add_mul, ih]; rfl

/-- `edgeMean` of a finite linear combination. -/
theorem edgeMean_sum (q : ℝ) (w : Edge n → ℝ) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (F : ι → SLab n → ℝ)
    (X : SLab n) : edgeMean q w (fun Y => ∑ i ∈ s, c i * F i Y) X = ∑ i ∈ s, c i * edgeMean q w (F i) X := by
  have h : ∀ e : Edge n, w e * gateMean q (fun Y => ∑ i ∈ s, c i * F i Y) e X =
      ∑ i ∈ s, c i * (w e * gateMean q (F i) e X) := fun e => by
    rw [gateMean_sum q s c F e X, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  calc edgeMean q w (fun Y => ∑ i ∈ s, c i * F i Y) X
      = ∑ e, ∑ i ∈ s, c i * (w e * gateMean q (F i) e X) := sum_congr rfl fun e _ => h e
    _ = ∑ i ∈ s, ∑ e, c i * (w e * gateMean q (F i) e X) := sum_comm
    _ = ∑ i ∈ s, c i * edgeMean q w (F i) X := sum_congr rfl fun i _ => (mul_sum _ _ _).symm

/-- The weight `h` is preserved by one gate on a random edge. -/
theorem edgeMean_h (hq : 2 ≤ q) (h1 : ∑ e, w e = 1) : edgeMean q w (SLab.h q : SLab n → ℝ) = SLab.h q := by
  funext X
  have h : ∀ e : Edge n, gateMean q (SLab.h q) e X = X.h q := fun e => by
    by_cases hab : X.l e.1.1 = X.l e.1.2
    · exact gateMean_same hab
    · exact (gateMean_diff hab).trans (SLab.h_split (by linarith only [hq]) X (toGate e) hab)
  simp only [edgeMean, h, ← sum_mul, h1, one_mul]

/-- The weight `h` is preserved by `T` gates on random edges. -/
theorem edgeMean_iterate_h (hq : 2 ≤ q) (h1 : ∑ e, w e = 1) (T : ℕ) :
    (edgeMean q w)^[T] (SLab.h q : SLab n → ℝ) = SLab.h q :=
  Function.iterate_fixed (edgeMean_h hq h1) T

/-- A state with one block is fixed by every gate. -/
theorem edgeMean_of_const (h1 : ∑ e, w e = 1) (G : SLab n → ℝ) {X : SLab n} (hX : ∀ i j, X.l i = X.l j) :
    edgeMean q w G X = G X := by
  have h : ∀ e : Edge n, gateMean q G e X = G X := fun e => gateMean_same (hX e.1.1 e.1.2)
  simp only [edgeMean, h, ← sum_mul, h1, one_mul]

/-- One gate on a random edge preserves inequalities between functions of a set of sites. -/
theorem setMean_mono (hq : 1 < q) (h0 : ∀ e, 0 ≤ w e) {f f' : Finset (Fin n) → ℝ} (h : ∀ S, f S ≤ f' S)
    (S : Finset (Fin n)) : setMean q w f S ≤ setMean q w f' S := by
  unfold setMean
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (WeakRelativeLower.gateAct_mono hq e h S) (h0 e)

/-- `setMean` of a finite linear combination. -/
theorem setMean_sum (q : ℝ) (w : Edge n → ℝ) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (F : ι → Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    setMean q w (fun B => ∑ i ∈ s, c i * F i B) S = ∑ i ∈ s, c i * setMean q w (F i) S := by
  have h : ∀ e : Edge n, w e * gateAct q e (fun B => ∑ i ∈ s, c i * F i B) S =
      ∑ i ∈ s, c i * (w e * gateAct q e (F i) S) := fun e => by
    rw [gateAct_sum q s c F e S, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  calc setMean q w (fun B => ∑ i ∈ s, c i * F i B) S
      = ∑ e, ∑ i ∈ s, c i * (w e * gateAct q e (F i) S) := sum_congr rfl fun e _ => h e
    _ = ∑ i ∈ s, ∑ e, c i * (w e * gateAct q e (F i) S) := sum_comm
    _ = ∑ i ∈ s, c i * setMean q w (F i) S := sum_congr rfl fun i _ => (mul_sum _ _ _).symm

/-! ## The number of crossing edges -/

/-- `E` is at least `n - 1`: if every site has its own label, every edge has ends with different labels. -/
theorem IsEdgeLaw.sub_one_le (h : IsEdgeLaw w E) : (n : ℝ) - 1 ≤ E := by
  have h1 : ((univ.image (id : Fin n → Fin n)).card : ℝ) - 1 ≤ E * crossWeight w id := h.crossing id
  have h2 : crossWeight w (id : Fin n → Fin n) = 1 := by
    calc crossWeight w (id : Fin n → Fin n) = ∑ e, w e := by
          unfold crossWeight
          refine sum_congr rfl fun e _ => ?_
          show w e * (if e.1.1 = e.1.2 then (0 : ℝ) else 1) = w e
          rw [ite_eq_right (show ¬ e.1.1 = e.1.2 from e.2), mul_one]
      _ = 1 := h.sum_eq_one
  have h3 : (univ.image (id : Fin n → Fin n)).card = n := by
    rw [card_image_of_injective univ Function.injective_id, card_univ, Fintype.card_fin]
  rw [h2, h3, mul_one] at h1
  exact h1

/-- `E` is at least `1`. -/
theorem IsEdgeLaw.one_le (hn : 2 ≤ n) (h : IsEdgeLaw w E) : 1 ≤ E := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith only [hn', h.sub_one_le]

/-- The weight of a set of edges is not negative. -/
theorem IsEdgeLaw.crossWeight_nonneg (h : IsEdgeLaw w E) (l : Fin n → Fin n) : 0 ≤ crossWeight w l := by
  unfold crossWeight
  refine sum_nonneg fun e _ => mul_nonneg (h.nonneg e) ?_
  split_ifs
  · exact le_rfl
  · exact zero_le_one

/-- If the labelling `l` takes the value `a` exactly on `S`, and one other value `b` elsewhere, the edges whose ends
have different labels are the edges that cross `S`. -/
private theorem crossWeight_two {S : Finset (Fin n)} {a b : Fin n} (hab : a ≠ b) {l : Fin n → Fin n}
    (hl : ∀ i, l i = if i ∈ S then a else b) :
    crossWeight w l = ∑ e, w e * if Crosses S (e.1.1, e.1.2) then 1 else 0 := by
  have h1 : ∀ i, i ∈ S → l i = a := fun i hi => by rw [hl i, ite_eq_left hi]
  have h2 : ∀ i, i ∉ S → l i = b := fun i hi => by rw [hl i, ite_eq_right hi]
  unfold crossWeight
  refine sum_congr rfl fun e _ => ?_
  by_cases hX : Crosses S (e.1.1, e.1.2)
  · have hX' : ¬ (e.1.1 ∈ S ↔ e.1.2 ∈ S) := hX
    have hne : ¬ l e.1.1 = l e.1.2 := by
      intro h'
      by_cases hu : e.1.1 ∈ S
      · by_cases hv : e.1.2 ∈ S
        · exact hX' ⟨fun _ => hv, fun _ => hu⟩
        · exact hab ((h1 _ hu).symm.trans (h'.trans (h2 _ hv)))
      · by_cases hv : e.1.2 ∈ S
        · exact hab ((h1 _ hv).symm.trans (h'.symm.trans (h2 _ hu)))
        · exact hX' ⟨fun h => absurd h hu, fun h => absurd h hv⟩
    rw [ite_eq_right hne, ite_eq_left hX]
  · have hX' : e.1.1 ∈ S ↔ e.1.2 ∈ S := not_not.1 hX
    have heq : l e.1.1 = l e.1.2 := by
      by_cases hu : e.1.1 ∈ S
      · exact (h1 _ hu).trans (h1 _ (hX'.1 hu)).symm
      · exact (h2 _ hu).trans (h2 _ fun hv => hu (hX'.2 hv)).symm
    rw [ite_eq_left heq, ite_eq_right hX]

/-- A random edge crosses a set `S` of sites with probability at least `1 / E`, unless `S` is empty or contains all
sites. This is the bound for the labelling with one label on `S` and another one elsewhere. -/
theorem IsEdgeLaw.one_div_le_cut (hn : 2 ≤ n) (h : IsEdgeLaw w E) {S : Finset (Fin n)} (h0 : S ≠ ∅) (h1 : S ≠ univ) :
    1 / E ≤ ∑ e, w e * if Crosses S (e.1.1, e.1.2) then 1 else 0 := by
  have hE : 0 < E := lt_of_lt_of_le zero_lt_one (h.one_le hn)
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.2 h0
  obtain ⟨b, hb⟩ : ∃ b, b ∉ S := by
    by_contra hcon
    exact h1 (eq_univ_iff_forall.2 fun i => not_not.1 fun hi => hcon ⟨i, hi⟩)
  have hab : a ≠ b := fun h' => hb (h' ▸ ha)
  obtain ⟨l, hl⟩ : ∃ l : Fin n → Fin n, ∀ i, l i = if i ∈ S then a else b :=
    ⟨fun i => if i ∈ S then a else b, fun _ => rfl⟩
  have hla : l a = a := by rw [hl a, ite_eq_left ha]
  have hlb : l b = b := by rw [hl b, ite_eq_right hb]
  have hc : ({a, b} : Finset (Fin n)).card ≤ (univ.image l).card := by
    refine card_le_card fun k hk => ?_
    rcases mem_insert.1 hk with h' | h'
    · rw [h']
      exact mem_image.2 ⟨a, mem_univ a, hla⟩
    · rw [mem_singleton.1 h']
      exact mem_image.2 ⟨b, mem_univ b, hlb⟩
  rw [card_pair hab] at hc
  have hcR : (2 : ℝ) ≤ ((univ.image l).card : ℝ) := by exact_mod_cast hc
  have h2 : ((univ.image l).card : ℝ) - 1 ≤ E * crossWeight w l := h.crossing l
  rw [← crossWeight_two (w := w) hab hl, div_le_iff₀ hE]
  linarith only [h2, hcR]

/-! ## Connected graphs -/

/-- In a connected graph every site `z ≠ o` has a neighbour that is closer to `o`. -/
private theorem exists_closer {G : SimpleGraph (Fin n)} (hG : G.Connected) {o z : Fin n} (h : z ≠ o) :
    ∃ y, G.Adj y z ∧ G.dist o y < G.dist o z := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist o z
  have h0 : G.dist o z ≠ 0 := fun h' => h ((hG.dist_eq_zero_iff).1 h').symm
  obtain ⟨r, hr⟩ : ∃ r, G.dist o z = r + 1 := ⟨G.dist o z - 1, by omega⟩
  have hrp : r < p.length := by omega
  have hadj := p.adj_getVert_succ hrp
  have e : p.getVert (r + 1) = z := by
    rw [show r + 1 = p.length by omega, p.getVert_length]
  rw [e] at hadj
  have h1 : G.dist o (p.getVert r) ≤ r := by
    refine (SimpleGraph.dist_le (p.take r)).trans ?_
    rw [p.take_length]
    omega
  exact ⟨p.getVert r, hadj, by omega⟩

/-- A connected graph has at least `N - 1` edges whose ends have different labels, `N` the number of labels. For a
label `k` other than that of `o` take a site `x` with label `k` at the least distance from `o`, and the edge from `x` to
a neighbour that is closer to `o`. The label of the end that is farther from `o` tells which `k` the edge belongs to. -/
private theorem card_image_le_cross {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.Connected)
    (l : Fin n → Fin n) (o : Fin n) :
    (univ.image l).card ≤ ((gEdges G).filter fun e => ¬ l e.1.1 = l e.1.2).card + 1 := by
  have hsub : (univ.image l).erase (l o) ⊆ ((gEdges G).filter fun e => ¬ l e.1.1 = l e.1.2).image
      fun e => if G.dist o e.1.1 < G.dist o e.1.2 then l e.1.2 else l e.1.1 := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem_erase.1 hk
    obtain ⟨x0, -, hx0⟩ := mem_image.1 hk2
    obtain ⟨x, hx, hmin⟩ := exists_min_image (univ.filter fun i => l i = k) (fun i => G.dist o i)
      ⟨x0, mem_filter.2 ⟨mem_univ x0, hx0⟩⟩
    have hxk : l x = k := (mem_filter.1 hx).2
    have hxo : x ≠ o := fun h => hk1 (hxk.symm.trans (congrArg l h))
    obtain ⟨y, hyx, hd⟩ := exists_closer hG hxo
    have hy : ¬ l y = k := fun h => (not_le.2 hd) (hmin y (mem_filter.2 ⟨mem_univ y, h⟩))
    have hne : ¬ l y = l x := fun h => hy (h.trans hxk)
    have hne' : ¬ l x = l y := fun h => hne h.symm
    rcases lt_or_gt_of_ne hyx.ne with hlt | hlt
    · refine mem_image.2 ⟨⟨(y, x), hyx.ne⟩, mem_filter.2 ⟨mem_gEdges.2 ⟨hlt, hyx⟩, hne⟩, ?_⟩
      show (if G.dist o y < G.dist o x then l x else l y) = k
      rw [ite_eq_left hd, hxk]
    · refine mem_image.2 ⟨⟨(x, y), hyx.ne'⟩, mem_filter.2 ⟨mem_gEdges.2 ⟨hlt, hyx.symm⟩, hne'⟩, ?_⟩
      show (if G.dist o x < G.dist o y then l y else l x) = k
      rw [ite_eq_right (not_lt.2 hd.le), hxk]
  have h1 := (card_le_card hsub).trans card_image_le
  have h2 := card_erase_add_one (mem_image_of_mem l (mem_univ o))
  omega

/-- `E` times the weight of the edges whose ends have different labels is the number of these edges. -/
private theorem reE_mul_crossWeight (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (l : Fin n → Fin n) :
    (reE G : ℝ) * crossWeight (reW G) l = (((gEdges G).filter fun e => ¬ l e.1.1 = l e.1.2).card : ℝ) := by
  have hswap : ∀ e : Edge n, (if l e.1.2 = l e.1.1 then (0 : ℝ) else 1) = if l e.1.1 = l e.1.2 then 0 else 1 := by
    intro e
    by_cases hab : l e.1.1 = l e.1.2
    · rw [ite_eq_left hab, ite_eq_left hab.symm]
    · have hab' : ¬ l e.1.2 = l e.1.1 := fun h' => hab h'.symm
      rw [ite_eq_right hab, ite_eq_right hab']
  have h : (reE G : ℝ) * ∑ e, reW G e * (if l e.1.1 = l e.1.2 then (0 : ℝ) else 1) =
      ∑ e ∈ gEdges G, if l e.1.1 = l e.1.2 then (0 : ℝ) else 1 :=
    sum_reW_mul G (fun e => if l e.1.1 = l e.1.2 then (0 : ℝ) else 1) fun e => hswap e
  have h2 : (((gEdges G).filter fun e => ¬ l e.1.1 = l e.1.2).card : ℝ) =
      ∑ e ∈ gEdges G, if l e.1.1 = l e.1.2 then (0 : ℝ) else 1 := by
    rw [card_filter]
    push_cast
    exact sum_congr rfl fun e _ => by by_cases hab : l e.1.1 = l e.1.2 <;> simp [hab]
  rw [h2]
  exact h

/-- **Connected graphs.** For random edges of a connected graph with `E` edges, `E` times the crossing weight of a
labelling is the number of edges whose ends have different labels, and this is at least the number of labels minus
one. -/
theorem isEdgeLaw_reW (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.Connected) :
    IsEdgeLaw (reW G) (reE G) := by
  refine ⟨reW_nonneg G, sum_reW (reE_pos hn hG), fun l => ?_⟩
  rw [reE_mul_crossWeight G l, sub_le_iff_le_add]
  exact_mod_cast card_image_le_cross hG l ⟨0, by omega⟩

/-! ## The number of blocks at a rate that is not the best one -/

private theorem parts_move_le (X : SLab n) (i j : Fin n) : (X.move i (X.l j)).parts ≤ X.parts := by
  refine card_le_card fun k hk => ?_
  obtain ⟨s, -, rfl⟩ := mem_image.1 hk
  by_cases h : s = i
  · simp [SLab.move, h]
  · simp [SLab.move, h]

/-- The arithmetic of `gateMean_powParts_le`. `H`, `Hm`, `H₂`, `H₃` are the weights of the state and of its three
successors, `r` and `s` the probabilities, `P` a power of `1 + a`. -/
private theorem step_arith {r s P a y p H Hm H₂ H₃ G₂ G₃ : ℝ} (ha : 0 ≤ a) (hP : 0 ≤ P) (hs : 0 ≤ s)
    (hy : y * (1 + a) = p * a) (h1 : r * Hm + s * H₂ + s * H₃ = H) (h2 : p * H ≤ r * Hm)
    (h3 : G₂ ≤ P * (1 + a) * H₂) (h4 : G₃ ≤ P * (1 + a) * H₃) :
    r * (P * Hm) + s * G₂ + s * G₃ ≤ P * (1 + a) * H * (1 - y * 1) := by
  have w2 : s * G₂ ≤ s * (P * (1 + a) * H₂) := mul_le_mul_of_nonneg_left h3 hs
  have w3 : s * G₃ ≤ s * (P * (1 + a) * H₃) := mul_le_mul_of_nonneg_left h4 hs
  have w4 : a * P * (p * H) ≤ a * P * (r * Hm) := mul_le_mul_of_nonneg_left h2 (mul_nonneg ha hP)
  calc r * (P * Hm) + s * G₂ + s * G₃
      ≤ r * (P * Hm) + s * (P * (1 + a) * H₂) + s * (P * (1 + a) * H₃) := add_le_add (add_le_add le_rfl w2) w3
    _ = P * (1 + a) * (r * Hm + s * H₂ + s * H₃) - a * P * (r * Hm) := by ring
    _ = P * (1 + a) * H - a * P * (r * Hm) := by rw [h1]
    _ ≤ P * (1 + a) * H - a * P * (p * H) := sub_le_sub_left w4 _
    _ = P * (1 + a) * H * (1 - y * 1) := by linear_combination (P * H) * hy

/-- One gate between two blocks lowers the mean of `(1 + a)^(N - 1)` by the factor `1 - y`, `y = p₀ a / (1 + a)`. -/
private theorem gateMean_powParts_le (hq : 2 ≤ q) {a y : ℝ} (ha : 0 ≤ a) (hy : y * (1 + a) = pPrime q * a)
    (e : Edge n) (X : SLab n) : gateMean q (powParts q a) e X ≤
      powParts q a X * (1 - y * if X.l e.1.1 = X.l e.1.2 then 0 else 1) := by
  have hq1 : 1 < q := by linarith only [hq]
  have hn : 1 ≤ n := Fin.pos e.1.1
  have h1a : 1 ≤ 1 + a := by linarith only [ha]
  obtain ⟨hη0, -⟩ := eta_bounds hq
  by_cases hab : X.l e.1.1 = X.l e.1.2
  · refine le_of_eq ?_
    rw [gateMean_same hab, ite_eq_left hab, mul_zero, sub_zero, mul_one]
  · have p1 : (X.merge (X.l e.1.1) (X.l e.1.2)).parts + 1 = X.parts := SLab.parts_merge X (toGate e) hab
    have s1 : (1 - eta q) / 2 * (X.merge (X.l e.1.1) (X.l e.1.2)).h q +
        eta q / 2 * (X.move e.1.1 (X.l e.1.2)).h q + eta q / 2 * (X.move e.1.2 (X.l e.1.1)).h q = X.h q :=
      SLab.h_split hq1 X (toGate e) hab
    have s2 : pPrime q * X.h q ≤ (1 - eta q) / 2 * (X.merge (X.l e.1.1) (X.l e.1.2)).h q :=
      SLab.h_merge_ge hq1 X (toGate e) hab
    have hm1 : 1 ≤ (X.merge (X.l e.1.1) (X.l e.1.2)).parts := SLab.one_le_parts _ hn
    obtain ⟨j, hj⟩ : ∃ j, X.parts - 1 = j + 1 := ⟨X.parts - 2, by omega⟩
    have hj' : (X.merge (X.l e.1.1) (X.l e.1.2)).parts - 1 = j := by omega
    have w0 : powParts q a X = (1 + a) ^ j * (1 + a) * X.h q := by
      unfold powParts
      rw [hj, pow_succ]
    have w1 : powParts q a (X.merge (X.l e.1.1) (X.l e.1.2)) =
        (1 + a) ^ j * (X.merge (X.l e.1.1) (X.l e.1.2)).h q := by
      unfold powParts
      rw [hj']
    have hw : ∀ Y : SLab n, Y.parts ≤ X.parts → powParts q a Y ≤ (1 + a) ^ j * (1 + a) * Y.h q := fun Y hY => by
      have hYj : Y.parts - 1 ≤ j + 1 := by omega
      rw [← pow_succ]
      unfold powParts
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1a hYj) (Y.h_nonneg hq1)
    have hP : 0 ≤ (1 + a) ^ j := pow_nonneg (zero_le_one.trans h1a) j
    have hs : 0 ≤ eta q / 2 := by linarith only [hη0]
    rw [gateMean_diff hab, ite_eq_right hab, w1, w0]
    exact step_arith ha hP hs hy s1 s2 (hw _ (parts_move_le X e.1.1 e.1.2)) (hw _ (parts_move_le X e.1.2 e.1.1))

/-- The average of `gateMean_powParts_le` over the edges. -/
private theorem edgeMean_powParts_le_mul (hq : 2 ≤ q) (h : IsEdgeLaw w E) {a y : ℝ} (ha : 0 ≤ a)
    (hy : y * (1 + a) = pPrime q * a) (X : SLab n) :
    edgeMean q w (powParts q a) X ≤ powParts q a X * (1 - y * crossWeight w X.l) := by
  have e1 : ∑ e, (powParts q a X * w e - powParts q a X * y * (w e * if X.l e.1.1 = X.l e.1.2 then 0 else 1)) =
      powParts q a X * ∑ e, w e - powParts q a X * y * crossWeight w X.l := by
    unfold crossWeight
    rw [sum_sub_distrib, mul_sum, mul_sum]
  calc edgeMean q w (powParts q a) X
      ≤ ∑ e, w e * (powParts q a X * (1 - y * if X.l e.1.1 = X.l e.1.2 then 0 else 1)) :=
        sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (gateMean_powParts_le hq ha hy e X) (h.nonneg e)
    _ = ∑ e, (powParts q a X * w e - powParts q a X * y * (w e * if X.l e.1.1 = X.l e.1.2 then 0 else 1)) :=
        sum_congr rfl fun e _ => by ring
    _ = powParts q a X * ∑ e, w e - powParts q a X * y * crossWeight w X.l := e1
    _ = powParts q a X * (1 - y * crossWeight w X.l) := by
        rw [h.sum_eq_one]
        ring

/-- One gate on a random edge lowers `a` to `a (1 - p₀/E)`. -/
theorem edgeMean_powParts_le (hn : 2 ≤ n) (hq : 2 ≤ q) (h : IsEdgeLaw w E) {a : ℝ} (ha : 0 ≤ a) (X : SLab n) :
    edgeMean q w (powParts q a) X ≤ powParts q (a * (1 - pPrime q / E)) X := by
  have hq1 : 1 < q := by linarith only [hq]
  have hE1 : 1 ≤ E := h.one_le hn
  have hE0 : 0 < E := lt_of_lt_of_le zero_lt_one hE1
  have hγ0 : 0 ≤ pPrime q := by unfold pPrime; positivity
  have hγ1 : pPrime q ≤ 1 := pPrime_le_one hq1
  have h1a : 0 < 1 + a := by linarith only [ha]
  have hpa : pPrime q * a ≤ 1 + a := by linarith only [mul_le_of_le_one_left ha hγ1]
  obtain ⟨y, hy0, hy1, hy⟩ : ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ y * (1 + a) = pPrime q * a :=
    ⟨pPrime q * a / (1 + a), div_nonneg (mul_nonneg hγ0 ha) h1a.le, (div_le_one h1a).2 hpa,
      div_mul_cancel₀ _ h1a.ne'⟩
  have hparts : 1 ≤ X.parts := SLab.one_le_parts X (by omega)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = X.parts - 1 := ⟨_, rfl⟩
  have hmR : (X.parts : ℝ) - 1 = (m : ℝ) := by rw [hm, Nat.cast_sub hparts, Nat.cast_one]
  have hc : (m : ℝ) / E ≤ crossWeight w X.l := by
    have h' : (X.parts : ℝ) - 1 ≤ E * crossWeight w X.l := h.crossing X.l
    rw [hmR] at h'
    rw [div_le_iff₀ hE0]
    linarith only [h']
  have hF : powParts q a X = (1 + a) ^ m * X.h q := by
    unfold powParts
    rw [hm]
  have hF0 : 0 ≤ (1 + a) ^ m * X.h q := mul_nonneg (pow_nonneg h1a.le m) (X.h_nonneg hq1)
  have hyE : y / E ≤ 1 := by
    rw [div_le_one hE0]
    linarith only [hy1, hE1]
  have h2 : 1 + (m : ℝ) * -(y / E) ≤ (1 + -(y / E)) ^ m :=
    one_add_mul_le_pow (show (-2 : ℝ) ≤ -(y / E) by linarith only [hyE]) m
  have h3 : 1 - y * crossWeight w X.l ≤ 1 + (m : ℝ) * -(y / E) := by
    have h4 : y * ((m : ℝ) / E) ≤ y * crossWeight w X.l := mul_le_mul_of_nonneg_left hc hy0
    have h5 : (m : ℝ) * -(y / E) = -(y * ((m : ℝ) / E)) := by ring
    rw [h5]
    linarith only [h4]
  have e2 : (1 + a) * (1 + -(y / E)) = 1 + a * (1 - pPrime q / E) := by
    calc (1 + a) * (1 + -(y / E)) = 1 + a - y * (1 + a) / E := by ring
      _ = 1 + a - pPrime q * a / E := by rw [hy]
      _ = 1 + a * (1 - pPrime q / E) := by ring
  calc edgeMean q w (powParts q a) X ≤ powParts q a X * (1 - y * crossWeight w X.l) :=
        edgeMean_powParts_le_mul hq h ha hy X
    _ = (1 + a) ^ m * X.h q * (1 - y * crossWeight w X.l) := by rw [hF]
    _ ≤ (1 + a) ^ m * X.h q * (1 + -(y / E)) ^ m := mul_le_mul_of_nonneg_left (h3.trans h2) hF0
    _ = ((1 + a) * (1 + -(y / E))) ^ m * X.h q := by
        rw [mul_pow]
        exact mul_right_comm _ _ _
    _ = powParts q (a * (1 - pPrime q / E)) X := by
        rw [e2]
        unfold powParts
        rw [hm]

/-- `T` gates on random edges lower `a` to `a (1 - p₀/E)^T`. -/
theorem iterate_powParts_le (hn : 2 ≤ n) (hq : 2 ≤ q) (h : IsEdgeLaw w E) {a : ℝ} (ha : 0 ≤ a) (T : ℕ) (X : SLab n) :
    (edgeMean q w)^[T] (powParts q a) X ≤ powParts q (a * (1 - pPrime q / E) ^ T) X := by
  have hE1 : 1 ≤ E := h.one_le hn
  have hr : 0 ≤ 1 - pPrime q / E := by
    rw [sub_nonneg, div_le_one (lt_of_lt_of_le zero_lt_one hE1)]
    linarith only [pPrime_le_one (show 1 < q by linarith only [hq]), hE1]
  induction T generalizing a X with
  | zero => simp
  | succ T ih =>
    rw [Function.iterate_succ_apply]
    refine ((edgeMean_monotone hq h.nonneg).iterate T (fun Y => edgeMean_powParts_le hn hq h ha Y) X).trans ?_
    refine (ih (mul_nonneg ha hr) X).trans (le_of_eq ?_)
    rw [pow_succ', mul_assoc]

end StrongDesign.SlowestGraphWeak

end
