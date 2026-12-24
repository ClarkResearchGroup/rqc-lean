import StrongKDesign.Graph.Cells.Defs
import StrongKDesign.Graph.Expander.Coloring
import StrongKDesign.Middle.CellCost
import Misc.StrongKDesign.Witness.PosDrel
import Misc.StrongKDesign.Graph.Cells.Defs

/-!
# From cells, leaves and adjacent cell pairs to the gates of the graph

Lemma 4 of the single-log expander notes (step M15 of the Lean plan). Fix a virtual path `VP` of the edge list
`(gEdges G).toList` (each edge of `G` once) with order `v = VP.v`, cells of `m` or `m + 1` consecutive positions
(`Cells/Defs.lean`), and a state `ρ ≻ 0` of trace one in a sector `1 ≤ p + p' ≤ k`. With
`κ_J = 10 + (52/5) log q^{4k}` and the block constants
`K_cell = (2 log 4 + 4 (m + 1) k log q)/Δ + 4/(m − 1)`, `K_blk = (2 log 4 + 8 (m + 1) k log q)/Δ + 4/(m − 1)`:

* cells: `Σ_i D(ρ‖E_{cell i} ρ) ≤ 66 κ_J K_cell Σ_{e ∈ G} JS(ρ, E_e ρ)`;
* leaves: `Σ_{j < n − 1} D(ρ‖E_{leaf j} ρ) ≤ 66 (m + 2) κ_J K_blk Σ_e JS(ρ, E_e ρ)`;
* adjacent cell pairs, for `G` of maximum degree `d ≥ 1`:
  `Σ_{(u,w) adjacent} D(ρ‖E_{u ∪ w} ρ) ≤ 134 (1 + 32 (m + 1)) (m + 1) d κ_J K_blk Σ_e JS(ρ, E_e ρ)`.

Cells and leaves are intervals of positions: Lemma 4.3 (`Drel_regionCE_pathSitesV_le_K`) bounds them by the virtual
pairs inside, which the routing of `VP` bounds by the gates (`sum_Drel_vEdge_le_route`, congestion 2). The union of
two adjacent cells is a path block in the order "positions of `u`, then positions of `w`" (`twoBlock`); its block
edges are the virtual pairs inside `u` and `w` and one junction pair (last site of `u`, first site of `w`). The
junction is routed along a chain of distinct sites: inside `w` up to `y`, across an edge `{x, y}` of `G` joining the
cells, and inside `u` from `x` up to the last site (`sqrt_posQjsN_chain_le`, from the swap routing
`sqrt_qjs_gateCE_route`), then Cauchy–Schwarz over at most `2m + 1` steps.

## Main results

* `sum_gateSeq_toList`: the gate sum of the list `(gEdges G).toList` is the sum over `gEdges G`.
* `sum_vEdgeQjs_le_route`: `Σ_j JS(ρ, E_{vEdge j} ρ) ≤ 66 Σ_m JS(ρ, E_{B_m} ρ)` for a virtual path of `B`.
* `sqrt_qjs_chain_le`, `sqrt_posQjsN_chain_le`: `√JS` of the end pair of a chain of distinct sites is at most
  `4 Σ √JS` of its steps.
* `Drel_twoBlock_le`, `posQjsN_junction_le`, `Drel_two_intervals_le`, `Drel_adj_cells_le`: two disjoint intervals
  (two adjacent cells) joined by an edge of `G`.
* **`sum_cells_Drel_le`**, **`sum_leaves_Drel_le`**, **`sum_adj_Drel_le`**: the three bounds above.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## Constants -/

section Consts

/-- `κ_J = 10 + (52/5) log q^{4k} ≥ 0`. -/
theorem kJ_nonneg (hq : 1 ≤ q) (k : ℕ) : 0 ≤ 10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k)) := by
  have := Real.log_nonneg (one_le_pow₀ (by exact_mod_cast hq : (1 : ℝ) ≤ q) : (1 : ℝ) ≤ (q : ℝ) ^ (4 * k))
  linarith

/-- The block constant of Lemma 4.3 for `L ≥ m` sites is at most the one written with `m` and a larger
numerator coefficient. -/
theorem blockK_le_of (hq : 1 ≤ q) {Δ : ℝ} (hΔ : 0 < Δ) {L m kk : ℕ} {C : ℝ} (hm : 2 ≤ m) (hL : m ≤ L)
    (hC : 4 * ((L * kk : ℕ) : ℝ) ≤ C) :
    (2 * Real.log 4 + 4 * ((L * kk : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((L - 1 : ℕ) : ℝ) ≤
      (2 * Real.log 4 + C * Real.log q) / Δ + 4 / ((m - 1 : ℕ) : ℝ) := by
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hnum : 2 * Real.log 4 + 4 * ((L * kk : ℕ) : ℝ) * Real.log q ≤ 2 * Real.log 4 + C * Real.log q := by
    have := mul_le_mul_of_nonneg_right hC hlogq
    linarith
  have hm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
  have hmL : ((m - 1 : ℕ) : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (show m - 1 ≤ L - 1 by omega)
  exact add_le_add (div_le_div_of_nonneg_right hnum hΔ.le) (div_le_div_of_nonneg_left (by norm_num) hm1 hmL)

theorem blockK_nonneg (hq : 1 ≤ q) {Δ : ℝ} (hΔ : 0 < Δ) {C : ℝ} (hC : 0 ≤ C) (m : ℕ) :
    0 ≤ (2 * Real.log 4 + C * Real.log q) / Δ + 4 / ((m - 1 : ℕ) : ℝ) := by
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hnum : 0 ≤ 2 * Real.log 4 + C * Real.log q :=
    add_nonneg (mul_nonneg (by norm_num) hlog4) (mul_nonneg hC hlogq)
  exact add_nonneg (div_nonneg hnum hΔ.le) (by positivity)

/-- `Σ_i c (A_i + c' B_i) = c (Σ_i A_i + c' Σ_i B_i)`. -/
theorem sum_mul_add_mul {ι : Type*} (s : Finset ι) (c c' : ℝ) (A B : ι → ℝ) :
    ∑ i ∈ s, c * (A i + c' * B i) = c * (∑ i ∈ s, A i + c' * ∑ i ∈ s, B i) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]

end Consts

/-! ## Gate sums, virtual pairs and pairs of positions -/

section Gates

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

theorem qjs_gateCE_nonneg (e : Edge n) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosDef) : 0 ≤ Rqc.qjs ρ (gateCE p p' α e ρ) := by
  have hE := isCondExp_gateCE (q := q) p p' α e
  exact Rqc.qjs_nonneg_of_trace_re_eq hρ (hE.posDef hρ) (by rw [hE.trace])

/-- **The gate sum of the edge list of `G`** is the sum over the edges of `G`. -/
theorem sum_gateSeq_toList {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    ∑ i ∈ Finset.range (gEdges G).toList.length, Rqc.qjs ρ (gateSeq p p' α (gEdges G).toList i ρ) =
      ∑ e ∈ gEdges G, Rqc.qjs ρ (gateCE p p' α e ρ) := by
  rw [Finset.sum_range, ← Finset.sum_map_toList (gEdges G) (fun e => Rqc.qjs ρ (gateCE p p' α e ρ)),
    ← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gateSeq_of_lt p p' α i.2]

/-- `JS(ρ, E_{vEdge v j} ρ)` for the virtual pair `j` (zero when `j + 1 ≥ n`). -/
def vEdgeQjs (v : Fin n ≃ Fin n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (j : ℕ) : ℝ :=
  if h : j + 1 < n then Rqc.qjs ρ (gateCE p p' α (vEdge v j h) ρ) else 0

theorem vEdgeQjs_nonneg (v : Fin n ≃ Fin n) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosDef) (j : ℕ) : 0 ≤ vEdgeQjs p p' α v ρ j := by
  unfold vEdgeQjs
  split_ifs
  · exact qjs_gateCE_nonneg p p' α _ hρ
  · exact le_rfl

/-- **The virtual pairs against the gates, Jensen–Shannon form (congestion 2).** For a virtual path `VP` of `B`:
`Σ_{j < n − 1} JS(ρ, E_{vEdge j} ρ) ≤ 66 Σ_{m < |B|} JS(ρ, E_{B_m} ρ)`. -/
theorem sum_vEdgeQjs_le_route {B : List (Edge n)} (VP : VPath B)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) :
    ∑ j ∈ Finset.range (n - 1), vEdgeQjs p p' α VP.v ρ j ≤
      66 * ∑ i ∈ Finset.range B.length, Rqc.qjs ρ (gateSeq p p' α B i ρ) := by
  have hf : ∀ m : ℕ, 0 ≤ Rqc.qjs ρ (gateSeq p p' α B m ρ) := fun m => by
    have hG := isCondExp_gateSeq (q := q) p p' α B m
    exact Rqc.qjs_nonneg_of_trace_re_eq hρ (hG.posDef hρ) (by rw [hG.trace])
  have hgate : ∀ (j : Fin (n - 1)) (i : Fin (VP.len j - 1)),
      Rqc.qjs ρ (gateCE p p' α (blockEdge (VP.seg j) i) ρ) = Rqc.qjs ρ (gateSeq p p' α B (VP.gate j i) ρ) := by
    intro j i
    have h := gateCE_eq_of_edgeSym_eq (q := q) p p' α (VP.gate_sym j i)
    simp only [List.get_eq_getElem] at h
    rw [gateSeq_of_lt p p' α (VP.gate j i).2, h]
  have hj : ∀ j : Fin (n - 1),
      Rqc.qjs ρ (gateCE p p' α (vEdge VP.v j (by have := j.2; omega)) ρ) ≤
        33 * ∑ i : Fin (VP.len j - 1), Rqc.qjs ρ (gateSeq p p' α B (VP.gate j i) ρ) := by
    intro j
    have h2 := qjs_gateCE_le_seg p p' α (VP.seg j) (VP.len_le_four j)
      (vEdge VP.v j (by have := j.2; omega)) (VP.ends_mem j).1 (VP.ends_mem j).2 hρ
    rw [Finset.sum_congr rfl fun i _ => hgate j i] at h2
    exact h2
  have hcount : ∑ j : Fin (n - 1), ∑ i : Fin (VP.len j - 1), Rqc.qjs ρ (gateSeq p p' α B (VP.gate j i) ρ) ≤
      2 * ∑ m : Fin B.length, Rqc.qjs ρ (gateSeq p p' α B m ρ) := by
    rw [show ∑ j : Fin (n - 1), ∑ i : Fin (VP.len j - 1), Rqc.qjs ρ (gateSeq p p' α B (VP.gate j i) ρ) =
        ∑ x : (Σ j : Fin (n - 1), Fin (VP.len j - 1)), Rqc.qjs ρ (gateSeq p p' α B (VP.gate x.1 x.2) ρ) from
      (Fintype.sum_sigma (fun x : (Σ j : Fin (n - 1), Fin (VP.len j - 1)) =>
        Rqc.qjs ρ (gateSeq p p' α B (VP.gate x.1 x.2) ρ))).symm]
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Σ j : Fin (n - 1), Fin (VP.len j - 1)))
      (fun x => VP.gate x.1 x.2), Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast VP.cong m) (hf m)
  have hsum : ∑ j ∈ Finset.range (n - 1), vEdgeQjs p p' α VP.v ρ j =
      ∑ j : Fin (n - 1), Rqc.qjs ρ (gateCE p p' α (vEdge VP.v j (by have := j.2; omega)) ρ) := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [vEdgeQjs, dite_eq_left (by have := j.2; omega)]
  rw [hsum]
  calc _ ≤ ∑ j : Fin (n - 1), 33 * ∑ i : Fin (VP.len j - 1), Rqc.qjs ρ (gateSeq p p' α B (VP.gate j i) ρ) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = 33 * ∑ j : Fin (n - 1), ∑ i : Fin (VP.len j - 1), Rqc.qjs ρ (gateSeq p p' α B (VP.gate j i) ρ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 33 * (2 * ∑ m : Fin B.length, Rqc.qjs ρ (gateSeq p p' α B m ρ)) :=
        mul_le_mul_of_nonneg_left hcount (by norm_num)
    _ = 66 * ∑ i ∈ Finset.range B.length, Rqc.qjs ρ (gateSeq p p' α B i ρ) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => Rqc.qjs ρ (gateSeq p p' α B i ρ))]
        ring

/-- The virtual pairs of a virtual path of `(gEdges G).toList` against the edges of `G`, relative entropy. -/
theorem vEdgeSum_le_gEdges (hq : 1 ≤ q) {k : ℕ} (hpk : p + p' ≤ k) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (VP : VPath (gEdges G).toList)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) :
    vEdgeSum p p' α VP.v ρ ≤
      66 * (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k))) * ∑ e ∈ gEdges G, Rqc.qjs ρ (gateCE p p' α e ρ) := by
  have h := sum_Drel_vEdge_le_route p p' α hq hpk VP hρ
  rwa [sum_gateSeq_toList] at h

/-- The virtual pairs of a virtual path of `(gEdges G).toList` against the edges of `G`, Jensen–Shannon form. -/
theorem sum_vEdgeQjs_le_gEdges {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (VP : VPath (gEdges G).toList)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) :
    ∑ j ∈ Finset.range (n - 1), vEdgeQjs p p' α VP.v ρ j ≤
      66 * ∑ e ∈ gEdges G, Rqc.qjs ρ (gateCE p p' α e ρ) := by
  have h := sum_vEdgeQjs_le_route p p' α VP hρ
  rwa [sum_gateSeq_toList] at h

/-- `JS(ρ, E_e ρ)` for the pair `e` of the positions `i ≠ j` of `v` (zero unless both are positions `< n`). -/
def posQjsN (v : Fin n ≃ Fin n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (i j : ℕ) : ℝ :=
  if h : i < n ∧ j < n ∧ i ≠ j then Rqc.qjs ρ (gateCE p p' α (posEdgeN v h.1 h.2.1 h.2.2) ρ) else 0

theorem posQjsN_of_lt (v : Fin n ≃ Fin n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    posQjsN p p' α v ρ i j = Rqc.qjs ρ (gateCE p p' α (posEdgeN v hi hj hij) ρ) := by
  rw [posQjsN, dite_eq_left ⟨hi, hj, hij⟩]

theorem posQjsN_nonneg (v : Fin n ≃ Fin n) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosDef) (i j : ℕ) : 0 ≤ posQjsN p p' α v ρ i j := by
  unfold posQjsN
  split_ifs
  · exact qjs_gateCE_nonneg p p' α _ hρ
  · exact le_rfl

theorem posQjsN_congr (v : Fin n ≃ Fin n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    {i j i' j' : ℕ} (hi : i = i') (hj : j = j') : posQjsN p p' α v ρ i j = posQjsN p p' α v ρ i' j' := by
  rw [hi, hj]

theorem posDrelN_congr (v : Fin n ≃ Fin n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    {i j i' j' : ℕ} (hi : i = i') (hj : j = j') : posDrelN p p' α v ρ i j = posDrelN p p' α v ρ i' j' := by
  rw [hi, hj]

theorem posQjsN_comm (v : Fin n ≃ Fin n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (i j : ℕ) :
    posQjsN p p' α v ρ i j = posQjsN p p' α v ρ j i := by
  by_cases h : i < n ∧ j < n ∧ i ≠ j
  · rw [posQjsN_of_lt p p' α v ρ h.1 h.2.1 h.2.2, posQjsN_of_lt p p' α v ρ h.2.1 h.1 (Ne.symm h.2.2),
      gateCE_eq_of_edgeSym_eq (q := q) p p' α (show edgeSym (posEdgeN v h.1 h.2.1 h.2.2) =
        edgeSym (posEdgeN v h.2.1 h.1 (Ne.symm h.2.2)) from Sym2.eq_swap)]
  · have h' : ¬(j < n ∧ i < n ∧ j ≠ i) := fun h' => h ⟨h'.2.1, h'.1, Ne.symm h'.2.2⟩
    rw [posQjsN, posQjsN, dite_eq_right h, dite_eq_right h']

theorem posQjsN_eq_of_edgeSym (v : Fin n ≃ Fin n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) {e : Edge n} (he : edgeSym e = s(v ⟨i, hi⟩, v ⟨j, hj⟩)) :
    posQjsN p p' α v ρ i j = Rqc.qjs ρ (gateCE p p' α e ρ) := by
  rw [posQjsN_of_lt p p' α v ρ hi hj hij, gateCE_eq_of_edgeSym_eq (q := q) p p' α
    (show edgeSym (posEdgeN v hi hj hij) = edgeSym e from he.symm)]

theorem vEdgeQjs_eq_posQjsN (v : Fin n ≃ Fin n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    (j : ℕ) : vEdgeQjs p p' α v ρ j = posQjsN p p' α v ρ j (j + 1) := by
  by_cases h : j + 1 < n
  · rw [vEdgeQjs, dite_eq_left h, vEdge_eq_posEdgeN v j h, posQjsN_of_lt]
  · rw [vEdgeQjs, dite_eq_right h, posQjsN, dite_eq_right fun h' => h h'.2.1]

theorem posDrelN_le_posQjsN (hq : 1 ≤ q) {k : ℕ} (hpk : p + p' ≤ k) (v : Fin n ≃ Fin n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (i j : ℕ) :
    posDrelN p p' α v ρ i j ≤ (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k))) * posQjsN p p' α v ρ i j := by
  by_cases h : i < n ∧ j < n ∧ i ≠ j
  · rw [posDrelN_of_lt p p' α v ρ h.1 h.2.1 h.2.2, posQjsN_of_lt p p' α v ρ h.1 h.2.1 h.2.2]
    exact Drel_gateCE_le_qjs p p' α hq hpk _ hρ
  · have h1 : posDrelN p p' α v ρ i j = 0 := by rw [posDrelN, dite_eq_right h]
    have h2 : posQjsN p p' α v ρ i j = 0 := by rw [posQjsN, dite_eq_right h]
    rw [h1, h2]
    simp

/-- A run of consecutive pairs of positions inside `[a, c)` against the virtual pairs of `[a, c)`. -/
theorem sum_range_posQjsN_le (v : Fin n ≃ Fin n) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosDef) {a b c N : ℕ} (hab : a ≤ b) (hbc : b + N ≤ c) :
    ∑ t ∈ Finset.range N, posQjsN p p' α v ρ (b + t) (b + t + 1) ≤
      ∑ j ∈ Finset.Ico a c, vEdgeQjs p p' α v ρ j := by
  calc ∑ t ∈ Finset.range N, posQjsN p p' α v ρ (b + t) (b + t + 1)
      = ∑ t ∈ Finset.range N, vEdgeQjs p p' α v ρ (b + t) :=
        Finset.sum_congr rfl fun t _ => (vEdgeQjs_eq_posQjsN p p' α v ρ (b + t)).symm
    _ = ∑ j ∈ Finset.Ico b (b + N), vEdgeQjs p p' α v ρ j := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    _ ≤ ∑ j ∈ Finset.Ico a c, vEdgeQjs p p' α v ρ j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hab hbc)
          fun j _ _ => vEdgeQjs_nonneg p p' α v hρ j

/-- The consecutive pairs of `[a, a + L)` are the virtual pairs of `[a, a + L)`. -/
theorem sum_range_posDrelN_eq (v : Fin n ≃ Fin n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    (a L : ℕ) :
    ∑ t ∈ Finset.range (L - 1), posDrelN p p' α v ρ (a + t) (a + t + 1) =
      ∑ j ∈ Finset.Ico a (a + L - 1), vEdgeDrel p p' α v ρ j := by
  rw [Finset.sum_Ico_eq_sum_range, show a + L - 1 - a = L - 1 by omega]
  exact Finset.sum_congr rfl fun t _ => (vEdgeDrel_eq_posDrelN p p' α v ρ (a + t)).symm

end Gates

/-! ## Chains of distinct sites -/

section Chain

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Junction routing: a chain of distinct sites joined by gates.** For distinct sites `z 0, …, z ℓ`, edges `e i`
on the pairs `{z i, z (i + 1)}` and an edge `f` on `{z 0, z ℓ}`:
`√JS(ρ, E_f ρ) ≤ 4 Σ_i √JS(ρ, E_{e i} ρ)`. -/
theorem sqrt_qjs_chain_le {ℓ : ℕ} (z : Fin (ℓ + 1) ↪ Fin n) (e : Fin ℓ → Edge n)
    (he : ∀ i, edgeSym (e i) = s(z i.castSucc, z i.succ)) {f : Edge n}
    (hf : edgeSym f = s(z 0, z (Fin.last ℓ)))
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) :
    √(Rqc.qjs ρ (gateCE p p' α f ρ)) ≤ 4 * ∑ i, √(Rqc.qjs ρ (gateCE p p' α (e i) ρ)) := by
  induction ℓ generalizing f with
  | zero =>
    exfalso
    have hl : (Fin.last 0 : Fin (0 + 1)) = 0 := rfl
    rw [hl] at hf
    unfold edgeSym at hf
    rcases Sym2.eq_iff.1 hf with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact f.2 (h1.trans h2.symm)
  | succ ℓ ih =>
    rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
    · subst h0
      have hfe : edgeSym f = edgeSym (e 0) := by rw [he 0]; exact hf
      rw [gateCE_eq_of_edgeSym_eq (q := q) p p' α hfe, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      exact le_mul_of_one_le_left (Real.sqrt_nonneg _) (by norm_num)
    · have hxy : z 0 ≠ z (Fin.succ 0) := fun h => Fin.succ_ne_zero 0 (z.injective h).symm
      have hxz : z 0 ≠ z (Fin.last (ℓ + 1)) := fun h => Fin.succ_ne_zero (Fin.last ℓ) (z.injective h).symm
      have hne0 : (0 : Fin (ℓ + 1)) ≠ Fin.last ℓ := fun h => by
        have := congrArg Fin.val h
        simp at this
        omega
      have hyz : z (Fin.succ 0) ≠ z (Fin.last (ℓ + 1)) :=
        fun h => hne0 (Fin.succ_injective _ (z.injective h))
      obtain ⟨g, hg1⟩ : ∃ g : Edge n, g.1 = (z (Fin.succ 0), z (Fin.last (ℓ + 1))) := ⟨⟨_, hyz⟩, rfl⟩
      have hgs : edgeSym g = s(z (Fin.succ 0), z (Fin.last (ℓ + 1))) := by
        show s(g.1.1, g.1.2) = _
        rw [hg1]
      have ht : edgeSym (e 0) = s(z 0, z (Fin.succ 0)) := he 0
      have hr := sqrt_qjs_gateCE_route p p' α hxy hxz hyz hf ht hgs hρ
      have ih' : √(Rqc.qjs ρ (gateCE p p' α g ρ)) ≤
          4 * ∑ i : Fin ℓ, √(Rqc.qjs ρ (gateCE p p' α (e i.succ) ρ)) :=
        ih (z := ⟨fun i => z i.succ, fun i j h => Fin.succ_injective _ (z.injective h)⟩)
          (e := fun i => e i.succ) (he := fun i => he i.succ) (hf := hgs)
      rw [Fin.sum_univ_succ]
      linarith

/-- **Junction routing along positions.** For a map `P` injective on `[0, ℓ]` with values `< n`, `ℓ ≥ 1`:
`√JS(ρ, E_{(P 0, P ℓ)} ρ) ≤ 4 Σ_{i < ℓ} √JS(ρ, E_{(P i, P (i + 1))} ρ)` (pairs of positions of `v`). -/
theorem sqrt_posQjsN_chain_le (v : Fin n ≃ Fin n) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosDef) (ℓ : ℕ) (P : ℕ → ℕ) (hℓ : 1 ≤ ℓ) (hlt : ∀ i ≤ ℓ, P i < n)
    (hinj : ∀ i ≤ ℓ, ∀ j ≤ ℓ, P i = P j → i = j) :
    √(posQjsN p p' α v ρ (P 0) (P ℓ)) ≤
      4 * ∑ i ∈ Finset.range ℓ, √(posQjsN p p' α v ρ (P i) (P (i + 1))) := by
  induction ℓ generalizing P with
  | zero => omega
  | succ ℓ ih =>
    rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
    · subst h0
      have h1 : ∑ i ∈ Finset.range (0 + 1), √(posQjsN p p' α v ρ (P i) (P (i + 1))) =
          √(posQjsN p p' α v ρ (P 0) (P (0 + 1))) := Finset.sum_range_one _
      rw [h1]
      exact le_mul_of_one_le_left (Real.sqrt_nonneg _) (by norm_num)
    · have h0 : P 0 < n := hlt 0 (by omega)
      have h1 : P 1 < n := hlt 1 (by omega)
      have hl : P (ℓ + 1) < n := hlt (ℓ + 1) le_rfl
      have n01 : P 0 ≠ P 1 := fun h => by have := hinj 0 (by omega) 1 (by omega) h; omega
      have n0l : P 0 ≠ P (ℓ + 1) := fun h => by have := hinj 0 (by omega) (ℓ + 1) le_rfl h; omega
      have n1l : P 1 ≠ P (ℓ + 1) := fun h => by have := hinj 1 (by omega) (ℓ + 1) le_rfl h; omega
      have hv : ∀ {a b : ℕ} (ha : a < n) (hb : b < n), a ≠ b → v ⟨a, ha⟩ ≠ v ⟨b, hb⟩ :=
        fun _ _ hab h => hab (congrArg Fin.val (v.injective h))
      have hroute : √(posQjsN p p' α v ρ (P 0) (P (ℓ + 1))) ≤
          4 * √(posQjsN p p' α v ρ (P 0) (P 1)) + √(posQjsN p p' α v ρ (P 1) (P (ℓ + 1))) := by
        rw [posQjsN_of_lt p p' α v ρ h0 hl n0l, posQjsN_of_lt p p' α v ρ h0 h1 n01,
          posQjsN_of_lt p p' α v ρ h1 hl n1l]
        exact sqrt_qjs_gateCE_route p p' α (hv h0 h1 n01) (hv h0 hl n0l) (hv h1 hl n1l) rfl rfl rfl hρ
      have ih' : √(posQjsN p p' α v ρ (P 1) (P (ℓ + 1))) ≤
          4 * ∑ i ∈ Finset.range ℓ, √(posQjsN p p' α v ρ (P (i + 1)) (P (i + 1 + 1))) :=
        ih (fun i => P (i + 1)) hpos (fun i hi => hlt (i + 1) (by omega))
          (fun i hi j hj h => by have := hinj (i + 1) (by omega) (j + 1) (by omega) h; omega)
      have hsplit : ∑ i ∈ Finset.range (ℓ + 1), √(posQjsN p p' α v ρ (P i) (P (i + 1))) =
          ∑ i ∈ Finset.range ℓ, √(posQjsN p p' α v ρ (P (i + 1)) (P (i + 1 + 1))) +
            √(posQjsN p p' α v ρ (P 0) (P 1)) :=
        Finset.sum_range_succ' _ _
      rw [hsplit]
      linarith

end Chain

/-! ## Two intervals of positions joined by an edge -/

section TwoIntervals

/-- Position of the `i`-th site of the block made of the positions `[a₁, a₁ + L₁)` followed by the positions
from `a₂` on. -/
def twoPos (a₁ L₁ a₂ i : ℕ) : ℕ := if i < L₁ then a₁ + i else a₂ + (i - L₁)

theorem twoPos_lt {a₁ L₁ a₂ L₂ i : ℕ} (h₁ : a₁ + L₁ ≤ n) (h₂ : a₂ + L₂ ≤ n) (hi : i < L₁ + L₂) :
    twoPos a₁ L₁ a₂ i < n := by
  unfold twoPos
  split_ifs <;> omega

theorem twoPos_inj {a₁ L₁ a₂ L₂ i j : ℕ} (hd : a₁ + L₁ ≤ a₂ ∨ a₂ + L₂ ≤ a₁) (hi : i < L₁ + L₂)
    (hj : j < L₁ + L₂) (h : twoPos a₁ L₁ a₂ i = twoPos a₁ L₁ a₂ j) : i = j := by
  unfold twoPos at h
  split_ifs at h <;> omega

/-- The block of the positions `[a₁, a₁ + L₁)` followed by `[a₂, a₂ + L₂)` (disjoint intervals) of `v`. -/
def twoBlock (v : Fin n ≃ Fin n) (a₁ L₁ a₂ L₂ : ℕ) (h₁ : a₁ + L₁ ≤ n) (h₂ : a₂ + L₂ ≤ n)
    (hd : a₁ + L₁ ≤ a₂ ∨ a₂ + L₂ ≤ a₁) : Fin (L₁ + L₂) ↪ Fin n :=
  ⟨fun i => v ⟨twoPos a₁ L₁ a₂ i, twoPos_lt h₁ h₂ i.2⟩,
    fun i j h => Fin.ext (twoPos_inj hd i.2 j.2 (congrArg Fin.val (v.injective h)))⟩

theorem mem_union_twoBlock_iff (v : Fin n ≃ Fin n) {a₁ L₁ a₂ L₂ : ℕ} (h₁ : a₁ + L₁ ≤ n) (h₂ : a₂ + L₂ ≤ n)
    (hd : a₁ + L₁ ≤ a₂ ∨ a₂ + L₂ ≤ a₁) (x : Fin n) :
    x ∈ pathSitesV v a₁ (a₁ + L₁) ∪ pathSitesV v a₂ (a₂ + L₂) ↔
      ∃ j, twoBlock v a₁ L₁ a₂ L₂ h₁ h₂ hd j = x := by
  have hs : ∀ j : Fin (L₁ + L₂), twoBlock v a₁ L₁ a₂ L₂ h₁ h₂ hd j = x ↔ twoPos a₁ L₁ a₂ j = (v.symm x).1 := by
    intro j
    constructor
    · intro h
      rw [← h]
      show twoPos a₁ L₁ a₂ j = (v.symm (v ⟨twoPos a₁ L₁ a₂ j, twoPos_lt h₁ h₂ j.2⟩)).1
      rw [Equiv.symm_apply_apply]
    · intro h
      apply v.symm.injective
      apply Fin.ext
      show (v.symm (v ⟨twoPos a₁ L₁ a₂ j, twoPos_lt h₁ h₂ j.2⟩)).1 = (v.symm x).1
      rw [Equiv.symm_apply_apply]
      exact h
  simp only [hs, Finset.mem_union, mem_pathSitesV_iff]
  constructor
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · refine ⟨⟨(v.symm x).1 - a₁, by omega⟩, ?_⟩
      show twoPos a₁ L₁ a₂ ((v.symm x).1 - a₁) = _
      unfold twoPos
      split_ifs <;> omega
    · refine ⟨⟨L₁ + ((v.symm x).1 - a₂), by omega⟩, ?_⟩
      show twoPos a₁ L₁ a₂ (L₁ + ((v.symm x).1 - a₂)) = _
      unfold twoPos
      split_ifs <;> omega
  · rintro ⟨j, hj⟩
    have := j.2
    unfold twoPos at hj
    split_ifs at hj
    · left
      omega
    · right
      omega

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Lemma 4.3 on two disjoint intervals of positions**, block order "first interval, then second": the block
edges are the consecutive pairs inside each interval and the junction pair (last of the first, first of the
second). -/
theorem Drel_twoBlock_le (hq : 1 ≤ q) {k : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (v : Fin n ≃ Fin n) {a₁ L₁ a₂ L₂ : ℕ} (h₁ : a₁ + L₁ ≤ n) (h₂ : a₂ + L₂ ≤ n)
    (hd : a₁ + L₁ ≤ a₂ ∨ a₂ + L₂ ≤ a₁) (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (regionCE p p' α (pathSitesV v a₁ (a₁ + L₁) ∪ pathSitesV v a₂ (a₂ + L₂)) ρ) ≤
      ((2 * Real.log 4 + 4 * (((L₁ + L₂) * (p + p') : ℕ) : ℝ) * Real.log q) / Δ +
          4 / ((L₁ + L₂ - 1 : ℕ) : ℝ)) *
        (∑ t ∈ Finset.range (L₁ - 1), posDrelN p p' α v ρ (a₁ + t) (a₁ + t + 1) +
          posDrelN p p' α v ρ (a₁ + L₁ - 1) a₂ +
          ∑ t ∈ Finset.range (L₂ - 1), posDrelN p p' α v ρ (a₂ + t) (a₂ + t + 1)) := by
  have hB : ∀ x, x ∈ pathSitesV v a₁ (a₁ + L₁) ∪ pathSitesV v a₂ (a₂ + L₂) ↔
      ∃ j, twoBlock v a₁ L₁ a₂ L₂ h₁ h₂ hd j = x := mem_union_twoBlock_iff v h₁ h₂ hd
  rw [regionCE_eq_blockTwirl (twoBlock v a₁ L₁ a₂ L₂ h₁ h₂ hd) hB p p' α]
  have h : Rqc.Drel ρ (blockTwirl (twoBlock v a₁ L₁ a₂ L₂ h₁ h₂ hd) p p' α ρ) ≤
      ((2 * Real.log 4 + 4 * (((L₁ + L₂) * (p + p') : ℕ) : ℝ) * Real.log q) / Δ +
          4 / ((L₁ + L₂ - 1 : ℕ) : ℝ)) *
        ∑ i : Fin (L₁ + L₂ - 1),
          Rqc.Drel ρ (gateCE p p' α (blockEdge (twoBlock v a₁ L₁ a₂ L₂ h₁ h₂ hd) i) ρ) :=
    Drel_blockTwirl_le (twoBlock v a₁ L₁ a₂ L₂ h₁ h₂ hd) p p' α hq hΔ hgap hr hpk (by omega)
      (fun i => (parRepA p p' α).comp (gateRep (blockEdge (twoBlock v a₁ L₁ a₂ L₂ h₁ h₂ hd) i)))
      (fun _ _ => rfl) hρ htr
  have hsum : ∑ i : Fin (L₁ + L₂ - 1),
        Rqc.Drel ρ (gateCE p p' α (blockEdge (twoBlock v a₁ L₁ a₂ L₂ h₁ h₂ hd) i) ρ) =
      ∑ t ∈ Finset.range (L₁ + L₂ - 1),
        posDrelN p p' α v ρ (twoPos a₁ L₁ a₂ t) (twoPos a₁ L₁ a₂ (t + 1)) := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := i.2
    have hi1 : twoPos a₁ L₁ a₂ i < n := twoPos_lt h₁ h₂ (by omega)
    have hi2 : twoPos a₁ L₁ a₂ ((i : ℕ) + 1) < n := twoPos_lt h₁ h₂ (by omega)
    have hi3 : twoPos a₁ L₁ a₂ i ≠ twoPos a₁ L₁ a₂ ((i : ℕ) + 1) := fun h' => by
      have := twoPos_inj (L₂ := L₂) hd (by omega) (by omega) h'
      omega
    exact (posDrelN_of_lt p p' α v ρ hi1 hi2 hi3).symm
  have hsplit : ∑ t ∈ Finset.range (L₁ + L₂ - 1),
        posDrelN p p' α v ρ (twoPos a₁ L₁ a₂ t) (twoPos a₁ L₁ a₂ (t + 1)) =
      ∑ t ∈ Finset.range (L₁ - 1), posDrelN p p' α v ρ (a₁ + t) (a₁ + t + 1) +
        posDrelN p p' α v ρ (a₁ + L₁ - 1) a₂ +
        ∑ t ∈ Finset.range (L₂ - 1), posDrelN p p' α v ρ (a₂ + t) (a₂ + t + 1) := by
    rw [show L₁ + L₂ - 1 = (L₁ - 1 + 1) + (L₂ - 1) by omega, Finset.sum_range_add, Finset.sum_range_succ]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      exact posDrelN_congr p p' α v ρ (by unfold twoPos; split_ifs <;> omega)
        (by unfold twoPos; split_ifs <;> omega)
    · exact posDrelN_congr p p' α v ρ (by unfold twoPos; split_ifs <;> omega)
        (by unfold twoPos; split_ifs <;> omega)
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      exact posDrelN_congr p p' α v ρ (by unfold twoPos; split_ifs <;> omega)
        (by unfold twoPos; split_ifs <;> omega)
  rw [hsum, hsplit] at h
  exact h

/-- **The junction pair, routed.** For disjoint intervals `[a₁, a₁ + L₁)`, `[a₂, a₂ + L₂)` of at most `m + 1`
positions and positions `px` in the first, `py` in the second: the junction pair (last position of the first,
first position of the second) satisfies
`JS ≤ 32 (m + 1) (Σ_{virtual pairs inside} JS + JS(ρ, E_{(px, py)} ρ))`. -/
theorem posQjsN_junction_le (v : Fin n ≃ Fin n) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosDef) {m a₁ L₁ a₂ L₂ px py : ℕ} (hL₁ : L₁ ≤ m + 1) (hL₂ : L₂ ≤ m + 1) (h₁ : a₁ + L₁ ≤ n)
    (h₂ : a₂ + L₂ ≤ n) (hd : a₁ + L₁ ≤ a₂ ∨ a₂ + L₂ ≤ a₁) (hpx : a₁ ≤ px) (hpx' : px < a₁ + L₁)
    (hpy : a₂ ≤ py) (hpy' : py < a₂ + L₂) :
    posQjsN p p' α v ρ (a₁ + L₁ - 1) a₂ ≤ 32 * ((m : ℝ) + 1) *
      (∑ j ∈ Finset.Ico a₁ (a₁ + L₁ - 1), vEdgeQjs p p' α v ρ j +
        ∑ j ∈ Finset.Ico a₂ (a₂ + L₂ - 1), vEdgeQjs p p' α v ρ j + posQjsN p p' α v ρ px py) := by
  obtain ⟨A, hA⟩ : ∃ A, A = py - a₂ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = a₁ + L₁ - 1 - px := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ, ∀ i, P i = if i ≤ A then a₂ + i else px + (i - A - 1) :=
    ⟨_, fun _ => rfl⟩
  have hPlt : ∀ i ≤ A + 1 + B, P i < n := fun i hi => by
    rw [hP]
    split_ifs <;> omega
  have hPinj : ∀ i ≤ A + 1 + B, ∀ j ≤ A + 1 + B, P i = P j → i = j := by
    intro i hi j hj h
    rw [hP, hP] at h
    split_ifs at h <;> omega
  have hch := sqrt_posQjsN_chain_le p p' α v hρ (A + 1 + B) P (by omega) hPlt hPinj
  have hP0 : P 0 = a₂ := by
    rw [hP]
    split_ifs <;> omega
  have hPl : P (A + 1 + B) = a₁ + L₁ - 1 := by
    rw [hP]
    split_ifs <;> omega
  rw [hP0, hPl, posQjsN_comm p p' α v ρ a₂ (a₁ + L₁ - 1)] at hch
  have hJ0 := posQjsN_nonneg p p' α v hρ (a₁ + L₁ - 1) a₂
  have hsq : posQjsN p p' α v ρ (a₁ + L₁ - 1) a₂ ≤
      16 * ((A + 1 + B : ℕ) : ℝ) * ∑ i ∈ Finset.range (A + 1 + B), posQjsN p p' α v ρ (P i) (P (i + 1)) := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hch 2
    rw [Real.sq_sqrt hJ0] at h1
    have h2 : (∑ i ∈ Finset.range (A + 1 + B), √(posQjsN p p' α v ρ (P i) (P (i + 1)))) ^ 2 ≤
        ((Finset.range (A + 1 + B)).card : ℝ) *
          ∑ i ∈ Finset.range (A + 1 + B), √(posQjsN p p' α v ρ (P i) (P (i + 1))) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [Finset.card_range] at h2
    have h3 : ∑ i ∈ Finset.range (A + 1 + B), √(posQjsN p p' α v ρ (P i) (P (i + 1))) ^ 2 =
        ∑ i ∈ Finset.range (A + 1 + B), posQjsN p p' α v ρ (P i) (P (i + 1)) :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (posQjsN_nonneg p p' α v hρ _ _)
    rw [h3] at h2
    calc posQjsN p p' α v ρ (a₁ + L₁ - 1) a₂
        ≤ (4 * ∑ i ∈ Finset.range (A + 1 + B), √(posQjsN p p' α v ρ (P i) (P (i + 1)))) ^ 2 := h1
      _ = 16 * (∑ i ∈ Finset.range (A + 1 + B), √(posQjsN p p' α v ρ (P i) (P (i + 1)))) ^ 2 := by ring
      _ ≤ 16 * (((A + 1 + B : ℕ) : ℝ) *
            ∑ i ∈ Finset.range (A + 1 + B), posQjsN p p' α v ρ (P i) (P (i + 1))) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = _ := by ring
  have hsplit : ∑ i ∈ Finset.range (A + 1 + B), posQjsN p p' α v ρ (P i) (P (i + 1)) =
      ∑ t ∈ Finset.range A, posQjsN p p' α v ρ (a₂ + t) (a₂ + t + 1) + posQjsN p p' α v ρ px py +
        ∑ t ∈ Finset.range B, posQjsN p p' α v ρ (px + t) (px + t + 1) := by
    rw [Finset.sum_range_add, Finset.sum_range_succ]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      exact posQjsN_congr p p' α v ρ (by rw [hP]; split_ifs <;> omega) (by rw [hP]; split_ifs <;> omega)
    · rw [posQjsN_comm p p' α v ρ px py]
      exact posQjsN_congr p p' α v ρ (by rw [hP]; split_ifs <;> omega) (by rw [hP]; split_ifs <;> omega)
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      exact posQjsN_congr p p' α v ρ (by rw [hP]; split_ifs <;> omega) (by rw [hP]; split_ifs <;> omega)
  have hb1 : ∑ t ∈ Finset.range A, posQjsN p p' α v ρ (a₂ + t) (a₂ + t + 1) ≤
      ∑ j ∈ Finset.Ico a₂ (a₂ + L₂ - 1), vEdgeQjs p p' α v ρ j :=
    sum_range_posQjsN_le p p' α v hρ le_rfl (by omega)
  have hb2 : ∑ t ∈ Finset.range B, posQjsN p p' α v ρ (px + t) (px + t + 1) ≤
      ∑ j ∈ Finset.Ico a₁ (a₁ + L₁ - 1), vEdgeQjs p p' α v ρ j :=
    sum_range_posQjsN_le p p' α v hρ hpx (by omega)
  have hX0 : 0 ≤ ∑ t ∈ Finset.range A, posQjsN p p' α v ρ (a₂ + t) (a₂ + t + 1) :=
    Finset.sum_nonneg fun t _ => posQjsN_nonneg p p' α v hρ _ _
  have hY0 : 0 ≤ ∑ t ∈ Finset.range B, posQjsN p p' α v ρ (px + t) (px + t + 1) :=
    Finset.sum_nonneg fun t _ => posQjsN_nonneg p p' α v hρ _ _
  have hpq := posQjsN_nonneg p p' α v hρ px py
  have hℓ : ((A + 1 + B : ℕ) : ℝ) ≤ 2 * (m : ℝ) + 1 := by
    have : A + 1 + B ≤ 2 * m + 1 := by omega
    exact_mod_cast this
  rw [hsplit] at hsq
  have hS0 : 0 ≤ ∑ t ∈ Finset.range A, posQjsN p p' α v ρ (a₂ + t) (a₂ + t + 1) + posQjsN p p' α v ρ px py +
      ∑ t ∈ Finset.range B, posQjsN p p' α v ρ (px + t) (px + t + 1) := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith [mul_nonneg (sub_nonneg.2 hℓ) hS0, mul_nonneg hm0 (sub_nonneg.2 hb1),
    mul_nonneg hm0 (sub_nonneg.2 hb2)]

/-- **Two disjoint intervals of `m` or `m + 1` positions joined by an edge `e` of the graph**:
`D(ρ‖E_{I₁ ∪ I₂} ρ) ≤ K_blk (Σ_{virtual pairs inside} D + 32 (m + 1) κ_J (Σ_{virtual pairs inside} JS + JS_e))`. -/
theorem Drel_two_intervals_le (hq : 1 ≤ q) {k : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hr : 1 ≤ p + p') (hpk : p + p' ≤ k) (v : Fin n ≃ Fin n) {m a₁ L₁ a₂ L₂ : ℕ} (hm : 2 ≤ m) (hL₁ : m ≤ L₁)
    (hL₁' : L₁ ≤ m + 1) (hL₂ : m ≤ L₂) (hL₂' : L₂ ≤ m + 1) (h₁ : a₁ + L₁ ≤ n) (h₂ : a₂ + L₂ ≤ n)
    (hd : a₁ + L₁ ≤ a₂ ∨ a₂ + L₂ ≤ a₁) {x y : Fin n} (hx : x ∈ pathSitesV v a₁ (a₁ + L₁))
    (hy : y ∈ pathSitesV v a₂ (a₂ + L₂)) {e : Edge n} (he : edgeSym e = s(x, y))
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (regionCE p p' α (pathSitesV v a₁ (a₁ + L₁) ∪ pathSitesV v a₂ (a₂ + L₂)) ρ) ≤
      ((2 * Real.log 4 + 8 * (((m + 1) * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((m - 1 : ℕ) : ℝ)) *
        (∑ j ∈ Finset.Ico a₁ (a₁ + L₁ - 1), vEdgeDrel p p' α v ρ j +
          ∑ j ∈ Finset.Ico a₂ (a₂ + L₂ - 1), vEdgeDrel p p' α v ρ j +
          (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k))) * (32 * ((m : ℝ) + 1)) *
            (∑ j ∈ Finset.Ico a₁ (a₁ + L₁ - 1), vEdgeQjs p p' α v ρ j +
              ∑ j ∈ Finset.Ico a₂ (a₂ + L₂ - 1), vEdgeQjs p p' α v ρ j + Rqc.qjs ρ (gateCE p p' α e ρ))) := by
  rw [mem_pathSitesV_iff] at hx hy
  have hblk := Drel_twoBlock_le p p' α hq hΔ hgap hr hpk v h₁ h₂ hd (by omega) (by omega) hρ htr
  rw [sum_range_posDrelN_eq p p' α v ρ a₁ L₁, sum_range_posDrelN_eq p p' α v ρ a₂ L₂] at hblk
  have hJ := posDrelN_le_posQjsN p p' α hq hpk v hρ (a₁ + L₁ - 1) a₂
  have hjun := posQjsN_junction_le p p' α v hρ hL₁' hL₂' h₁ h₂ hd hx.1 hx.2 hy.1 hy.2
  have hxy : x ≠ y := by
    rintro rfl
    unfold edgeSym at he
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact e.2 (h1.trans h2.symm)
  have hpe : posQjsN p p' α v ρ (v.symm x).1 (v.symm y).1 = Rqc.qjs ρ (gateCE p p' α e ρ) := by
    refine posQjsN_eq_of_edgeSym p p' α v ρ (v.symm x).2 (v.symm y).2
      (fun h => hxy (v.symm.injective (Fin.ext h))) ?_
    rw [he]
    simp only [Fin.eta, Equiv.apply_symm_apply]
  rw [hpe] at hjun
  have hK := blockK_le_of hq hΔ (L := L₁ + L₂) (kk := p + p') (C := 8 * (((m + 1) * k : ℕ) : ℝ)) hm
    (by omega) (by
      have h1 : (L₁ + L₂) * (p + p') ≤ 2 * ((m + 1) * k) := by
        calc (L₁ + L₂) * (p + p') ≤ (2 * (m + 1)) * k := Nat.mul_le_mul (by omega) hpk
          _ = 2 * ((m + 1) * k) := by ring
      have h2 : (((L₁ + L₂) * (p + p') : ℕ) : ℝ) ≤ 2 * (((m + 1) * k : ℕ) : ℝ) := by exact_mod_cast h1
      linarith)
  have hK0 := blockK_nonneg hq hΔ (C := 8 * (((m + 1) * k : ℕ) : ℝ)) (by positivity) m
  have hkJ0 := kJ_nonneg hq k
  have hVD1 : 0 ≤ ∑ j ∈ Finset.Ico a₁ (a₁ + L₁ - 1), vEdgeDrel p p' α v ρ j :=
    Finset.sum_nonneg fun j _ => vEdgeDrel_nonneg p p' α v hρ htr j
  have hVD2 : 0 ≤ ∑ j ∈ Finset.Ico a₂ (a₂ + L₂ - 1), vEdgeDrel p p' α v ρ j :=
    Finset.sum_nonneg fun j _ => vEdgeDrel_nonneg p p' α v hρ htr j
  have hJ0 := posDrelN_nonneg p p' α v hρ htr (a₁ + L₁ - 1) a₂
  have hjun' := mul_le_mul_of_nonneg_left hjun hkJ0
  refine hblk.trans (mul_le_mul hK ?_ (by linarith) hK0)
  linarith

end TwoIntervals

/-! ## Sums over the cells, the leaves and the adjacent cell pairs -/

section Sums

/-- The sum of `f` over the virtual pairs inside the cell `i`. -/
def cellVSum (n m : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico (cellStart n m i) (cellStart n m (i + 1) - 1), f j

/-- The virtual pairs inside the disjoint cells are at most all virtual pairs. -/
theorem sum_cells_Ico_le {m : ℕ} (hm : 2 ≤ m) (hr' : n % m ≤ n / m) {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) :
    ∑ i : Fin (n / m), cellVSum n m f i ≤ ∑ j ∈ Finset.range (n - 1), f j := by
  have hdisj : ((Finset.univ : Finset (Fin (n / m))) : Set (Fin (n / m))).PairwiseDisjoint
      (fun i : Fin (n / m) => Finset.Ico (cellStart n m i) (cellStart n m (i + 1) - 1)) := by
    intro b _ c _ hbc
    have hbc' : (b : ℕ) ≠ c := fun h => hbc (Fin.ext h)
    refine Finset.disjoint_left.2 fun j hj1 hj2 => ?_
    simp only [Finset.mem_Ico] at hj1 hj2
    rcases Nat.lt_or_gt_of_ne hbc' with h | h
    · have := cellStart_mono (n := n) (m := m) (show (b : ℕ) + 1 ≤ c from h)
      omega
    · have := cellStart_mono (n := n) (m := m) (show (c : ℕ) + 1 ≤ b from h)
      omega
  have hsub : (Finset.univ : Finset (Fin (n / m))).biUnion
      (fun i : Fin (n / m) => Finset.Ico (cellStart n m i) (cellStart n m (i + 1) - 1)) ⊆
        Finset.range (n - 1) := by
    intro j hj
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Ico] at hj
    obtain ⟨i, hj⟩ := hj
    have := cellStart_le hm hr' (show (i : ℕ) + 1 ≤ n / m from i.2)
    rw [Finset.mem_range]
    omega
  calc ∑ i : Fin (n / m), cellVSum n m f i
      = ∑ j ∈ (Finset.univ : Finset (Fin (n / m))).biUnion
          (fun i : Fin (n / m) => Finset.Ico (cellStart n m i) (cellStart n m (i + 1) - 1)), f j :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hf j

/-- The virtual pairs inside the leaves: each virtual pair lies in at most `m + 2` leaves. -/
theorem sum_leaves_Ico_le {m : ℕ} (hm : 2 ≤ m) (hr' : n % m ≤ n / m) {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) :
    ∑ j ∈ Finset.range (n - 1),
        ∑ i ∈ Finset.Ico (cellStart n m (cellOf n m j)) (cellStart n m (cellOf n m (j + 1) + 1) - 1), f i ≤
      ((m : ℝ) + 2) * ∑ i ∈ Finset.range (n - 1), f i := by
  have hsub : ∀ j ∈ Finset.range (n - 1),
      Finset.Ico (cellStart n m (cellOf n m j)) (cellStart n m (cellOf n m (j + 1) + 1) - 1) ⊆
        Finset.range (n - 1) := by
    intro j hj i hi
    rw [Finset.mem_range] at hj ⊢
    rw [Finset.mem_Ico] at hi
    have hs1 := cellOf_spec hm hr' (show j + 1 < n by omega)
    have hc := cellStart_le hm hr' (show cellOf n m (j + 1) + 1 ≤ n / m by omega)
    omega
  have hcount : ∀ i ∈ Finset.range (n - 1), ((Finset.range (n - 1)).filter fun j =>
      i ∈ Finset.Ico (cellStart n m (cellOf n m j)) (cellStart n m (cellOf n m (j + 1) + 1) - 1)).card ≤
        m + 2 := by
    intro i hi
    rw [Finset.mem_range] at hi
    refine le_trans (Finset.card_le_card ?_) (card_leaves_vEdge_le hm hr' i)
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    obtain ⟨hjr, hij⟩ := hj
    rw [Finset.mem_range] at hjr
    rw [Finset.mem_Ico] at hij
    have hj1 : j + 1 < n := by omega
    have hi1 : i + 1 < n := by omega
    have e1 := (cellStart_le_iff hm hr' (show i < n by omega) (a := cellOf n m j)).1 hij.1
    have e2 := (lt_cellStart_iff hm hr' hi1 (b := cellOf n m (j + 1) + 1)).1 (by omega)
    have e3 := cellOf_mono hm hr' (Nat.le_add_right i 1) hi1
    have e4 := cellOf_succ_le hm hr' hj1
    have e5 := cellOf_mono hm hr' (Nat.le_add_right j 1) hj1
    have hci := (cellOf_spec hm hr' (show i < n by omega)).1
    have hci1 := (cellOf_spec hm hr' hi1).1
    refine ⟨Finset.mem_range.2 hjr, ⟨⟨cellOf n m i, hci⟩, mem_leafCells.2 ⟨hj1, ?_⟩, rfl⟩,
      ⟨⟨cellOf n m (i + 1), hci1⟩, mem_leafCells.2 ⟨hj1, ?_⟩, rfl⟩, hi1⟩
    · show cellOf n m i = cellOf n m j ∨ cellOf n m i = cellOf n m (j + 1)
      omega
    · show cellOf n m (i + 1) = cellOf n m j ∨ cellOf n m (i + 1) = cellOf n m (j + 1)
      omega
  calc _ = ∑ j ∈ Finset.range (n - 1), ∑ i ∈ Finset.range (n - 1),
        (if i ∈ Finset.Ico (cellStart n m (cellOf n m j)) (cellStart n m (cellOf n m (j + 1) + 1) - 1)
          then f i else 0) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (hsub j hj)]
    _ = ∑ i ∈ Finset.range (n - 1), ∑ j ∈ Finset.range (n - 1),
        (if i ∈ Finset.Ico (cellStart n m (cellOf n m j)) (cellStart n m (cellOf n m (j + 1) + 1) - 1)
          then f i else 0) := Finset.sum_comm
    _ ≤ ∑ i ∈ Finset.range (n - 1), ((m : ℝ) + 2) * f i := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount i hi) (hf i)
    _ = ((m : ℝ) + 2) * ∑ i ∈ Finset.range (n - 1), f i := (Finset.mul_sum _ _ _).symm

/-- Summing `f u + f w` over the ordered adjacent pairs of a graph of maximum degree `D`. -/
theorem sum_adj_le_two_mul {N D : ℕ} (Gc : SimpleGraph (Fin N)) [DecidableRel Gc.Adj]
    (hD : ∀ u, (Gc.neighborFinset u).card ≤ D) {f : Fin N → ℝ} (hf : ∀ u, 0 ≤ f u) :
    ∑ uw ∈ Finset.univ.filter (fun uw : Fin N × Fin N => Gc.Adj uw.1 uw.2), (f uw.1 + f uw.2) ≤
      2 * (D : ℝ) * ∑ u, f u := by
  have hrow : ∀ u, ∑ w, (if Gc.Adj u w then f u else 0) ≤ D * f u := by
    intro u
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h : (Finset.univ.filter (fun w => Gc.Adj u w)).card ≤ D := by
      rw [← SimpleGraph.neighborFinset_eq_filter]
      exact hD u
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (hf u)
  have hcol : ∀ w, ∑ u, (if Gc.Adj u w then f w else 0) ≤ D * f w := by
    intro w
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h : (Finset.univ.filter (fun u => Gc.Adj u w)).card ≤ D := by
      rw [Finset.filter_congr (fun u _ => Gc.adj_comm u w), ← SimpleGraph.neighborFinset_eq_filter]
      exact hD w
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (hf w)
  have e1 : ∑ uw ∈ Finset.univ.filter (fun uw : Fin N × Fin N => Gc.Adj uw.1 uw.2), f uw.1 =
      ∑ u, ∑ w, (if Gc.Adj u w then f u else 0) := by
    simp only [Finset.sum_filter, Fintype.sum_prod_type]
  have e2 : ∑ uw ∈ Finset.univ.filter (fun uw : Fin N × Fin N => Gc.Adj uw.1 uw.2), f uw.2 =
      ∑ u, ∑ w, (if Gc.Adj u w then f w else 0) := by
    simp only [Finset.sum_filter, Fintype.sum_prod_type]
  have h1 : ∑ u, ∑ w, (if Gc.Adj u w then f u else 0) ≤ D * ∑ u, f u := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => hrow u
  have h2 : ∑ u, ∑ w, (if Gc.Adj u w then f w else 0) ≤ D * ∑ u, f u := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ => hcol w
  rw [Finset.sum_add_distrib, e1, e2]
  linarith

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The Jensen–Shannon sum over the edges of `G` from the cell `a` to the cell `b`. -/
def crossQjs (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n ≃ Fin n) (m : ℕ)
    (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (a b : ℕ) : ℝ :=
  ∑ e ∈ (gEdges G).filter (fun e => e.1.1 ∈ cellSites v m a ∧ e.1.2 ∈ cellSites v m b),
    Rqc.qjs ρ (gateCE p p' α e ρ)

theorem crossQjs_nonneg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n ≃ Fin n) (m : ℕ)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (a b : ℕ) :
    0 ≤ crossQjs p p' α G v m ρ a b :=
  Finset.sum_nonneg fun e _ => qjs_gateCE_nonneg p p' α e hρ

/-- Each edge of `G` joins one ordered pair of cells. -/
theorem sum_crossQjs_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n ≃ Fin n) (m : ℕ)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) :
    ∑ uw : Fin (n / m) × Fin (n / m), crossQjs p p' α G v m ρ uw.1 uw.2 ≤
      ∑ e ∈ gEdges G, Rqc.qjs ρ (gateCE p p' α e ρ) := by
  unfold crossQjs
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter fun uw : Fin (n / m) × Fin (n / m) =>
      e.1.1 ∈ cellSites v m uw.1 ∧ e.1.2 ∈ cellSites v m uw.2).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    rw [Finset.mem_filter] at ha hb
    have h1 : a.1 = b.1 := by
      by_contra h
      exact Finset.disjoint_left.1 (disjoint_cellSites v fun h' => h (Fin.ext h')) ha.2.1 hb.2.1
    have h2 : a.2 = b.2 := by
      by_contra h
      exact Finset.disjoint_left.1 (disjoint_cellSites v fun h' => h (Fin.ext h')) ha.2.2 hb.2.2
    exact Prod.ext h1 h2
  calc _ ≤ (1 : ℝ) * Rqc.qjs ρ (gateCE p p' α e ρ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (qjs_gateCE_nonneg p p' α e hρ)
    _ = _ := one_mul _

/-- **Two adjacent cells.** -/
theorem Drel_adj_cells_le (hq : 1 ≤ q) {k : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hr : 1 ≤ p + p') (hpk : p + p' ≤ k) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (v : Fin n ≃ Fin n)
    {m : ℕ} (hm : 2 ≤ m) (hr' : n % m ≤ n / m) {u w : Fin (n / m)} (huw : (cellGraph G v m).Adj u w)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (regionCE p p' α (cellSites v m u ∪ cellSites v m w) ρ) ≤
      ((2 * Real.log 4 + 8 * (((m + 1) * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((m - 1 : ℕ) : ℝ)) *
        (cellVSum n m (vEdgeDrel p p' α v ρ) u + cellVSum n m (vEdgeDrel p p' α v ρ) w +
          (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k))) * (32 * ((m : ℝ) + 1)) *
            (cellVSum n m (vEdgeQjs p p' α v ρ) u + cellVSum n m (vEdgeQjs p p' α v ρ) w +
              (crossQjs p p' α G v m ρ u w + crossQjs p p' α G v m ρ w u))) := by
  obtain ⟨hne, x, hx, y, hy, hxy⟩ := huw
  obtain ⟨e, he_mem, he⟩ := exists_gEdge_of_adj hxy
  have hcr : Rqc.qjs ρ (gateCE p p' α e ρ) ≤ crossQjs p p' α G v m ρ u w + crossQjs p p' α G v m ρ w u := by
    have he' : s(e.1.1, e.1.2) = s(x, y) := he
    have hf : ∀ e ∈ gEdges G, 0 ≤ Rqc.qjs ρ (gateCE p p' α e ρ) := fun e _ => qjs_gateCE_nonneg p p' α e hρ
    rcases Sym2.eq_iff.1 he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 : Rqc.qjs ρ (gateCE p p' α e ρ) ≤ crossQjs p p' α G v m ρ u w :=
        Finset.single_le_sum (f := fun e => Rqc.qjs ρ (gateCE p p' α e ρ))
          (fun e he => hf e (Finset.mem_filter.1 he).1)
          (Finset.mem_filter.2 ⟨he_mem, by rw [h1]; exact hx, by rw [h2]; exact hy⟩)
      have := crossQjs_nonneg p p' α G v m hρ w u
      linarith
    · have h3 : Rqc.qjs ρ (gateCE p p' α e ρ) ≤ crossQjs p p' α G v m ρ w u :=
        Finset.single_le_sum (f := fun e => Rqc.qjs ρ (gateCE p p' α e ρ))
          (fun e he => hf e (Finset.mem_filter.1 he).1)
          (Finset.mem_filter.2 ⟨he_mem, by rw [h1]; exact hy, by rw [h2]; exact hx⟩)
      have := crossQjs_nonneg p p' α G v m hρ u w
      linarith
  have hu1 : (u : ℕ) + 1 ≤ n / m := u.2
  have hw1 : (w : ℕ) + 1 ≤ n / m := w.2
  have hsu := cellStart_succ (n := n) (m := m) (u : ℕ)
  have hsw := cellStart_succ (n := n) (m := m) (w : ℕ)
  have hcu := cellStart_le hm hr' hu1
  have hcw := cellStart_le hm hr' hw1
  obtain ⟨L₁, hL₁⟩ : ∃ L, cellStart n m ((u : ℕ) + 1) = cellStart n m u + L :=
    ⟨cellStart n m ((u : ℕ) + 1) - cellStart n m u, by split_ifs at hsu <;> omega⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L, cellStart n m ((w : ℕ) + 1) = cellStart n m w + L :=
    ⟨cellStart n m ((w : ℕ) + 1) - cellStart n m w, by split_ifs at hsw <;> omega⟩
  have hm1 : m ≤ L₁ ∧ L₁ ≤ m + 1 := by split_ifs at hsu <;> omega
  have hm2 : m ≤ L₂ ∧ L₂ ≤ m + 1 := by split_ifs at hsw <;> omega
  have hd : cellStart n m u + L₁ ≤ cellStart n m w ∨ cellStart n m w + L₂ ≤ cellStart n m u := by
    rcases Nat.lt_or_gt_of_ne (fun h : (u : ℕ) = w => hne (Fin.ext h)) with h | h
    · left
      rw [← hL₁]
      exact cellStart_mono h
    · right
      rw [← hL₂]
      exact cellStart_mono h
  rw [cellSites, hL₁] at hx
  rw [cellSites, hL₂] at hy
  unfold cellVSum
  rw [cellSites, cellSites, hL₁, hL₂]
  have key := Drel_two_intervals_le p p' α hq hΔ hgap hr hpk v hm hm1.1 hm1.2 hm2.1 hm2.2 (by omega) (by omega)
    hd hx hy he hρ htr
  have hK0 := blockK_nonneg hq hΔ (C := 8 * (((m + 1) * k : ℕ) : ℝ)) (by positivity) m
  have hc := mul_le_mul_of_nonneg_left hcr
    (mul_nonneg (kJ_nonneg hq k) (by positivity) : 0 ≤ (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k))) *
      (32 * ((m : ℝ) + 1)))
  refine key.trans (mul_le_mul_of_nonneg_left ?_ hK0)
  linarith

/-- **The cells (Lemma 4, first part).** `Σ_i D(ρ‖E_{cell i} ρ) ≤ 66 κ_J K_cell Σ_{e ∈ G} JS(ρ, E_e ρ)`. -/
theorem sum_cells_Drel_le (hq : 1 ≤ q) {k : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (VP : VPath (gEdges G).toList) {m : ℕ}
    (hm : 2 ≤ m) (hr' : n % m ≤ n / m) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    ∑ i : Fin (n / m), Rqc.Drel ρ (regionCE p p' α (cellSites VP.v m i) ρ) ≤
      66 * (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k))) *
        ((2 * Real.log 4 + 4 * (((m + 1) * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((m - 1 : ℕ) : ℝ)) *
        ∑ e ∈ gEdges G, Rqc.qjs ρ (gateCE p p' α e ρ) := by
  have hK0 := blockK_nonneg hq hΔ (C := 4 * (((m + 1) * k : ℕ) : ℝ)) (by positivity) m
  have hcell : ∀ i : Fin (n / m), Rqc.Drel ρ (regionCE p p' α (cellSites VP.v m i) ρ) ≤
      ((2 * Real.log 4 + 4 * (((m + 1) * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((m - 1 : ℕ) : ℝ)) *
        cellVSum n m (vEdgeDrel p p' α VP.v ρ) i := by
    intro i
    have hi : (i : ℕ) + 1 ≤ n / m := i.2
    have hs := cellStart_succ (n := n) (m := m) (i : ℕ)
    have hc := cellStart_le hm hr' hi
    have h := Drel_regionCE_pathSitesV_le_K p p' α hq hΔ hgap hr hpk VP.v (a := cellStart n m i)
      (c := cellStart n m ((i : ℕ) + 1)) (by split_ifs at hs <;> omega) hc hρ htr
    have hK := blockK_le_of hq hΔ (L := cellStart n m ((i : ℕ) + 1) - cellStart n m i) (kk := k)
      (C := 4 * (((m + 1) * k : ℕ) : ℝ)) hm (by split_ifs at hs <;> omega) (by
        have h1 : (cellStart n m ((i : ℕ) + 1) - cellStart n m i) * k ≤ (m + 1) * k :=
          Nat.mul_le_mul_right k (by split_ifs at hs <;> omega)
        have h2 : (((cellStart n m ((i : ℕ) + 1) - cellStart n m i) * k : ℕ) : ℝ) ≤ (((m + 1) * k : ℕ) : ℝ) := by
          exact_mod_cast h1
        linarith)
    have hV : 0 ≤ cellVSum n m (vEdgeDrel p p' α VP.v ρ) i :=
      Finset.sum_nonneg fun j _ => vEdgeDrel_nonneg p p' α VP.v hρ htr j
    exact h.trans (mul_le_mul_of_nonneg_right hK hV)
  have hsum : ∑ i : Fin (n / m), cellVSum n m (vEdgeDrel p p' α VP.v ρ) i ≤ vEdgeSum p p' α VP.v ρ := by
    rw [vEdgeSum_eq_sum_range]
    exact sum_cells_Ico_le hm hr' (vEdgeDrel_nonneg p p' α VP.v hρ htr)
  calc ∑ i : Fin (n / m), Rqc.Drel ρ (regionCE p p' α (cellSites VP.v m i) ρ)
      ≤ ∑ i : Fin (n / m),
          ((2 * Real.log 4 + 4 * (((m + 1) * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((m - 1 : ℕ) : ℝ)) *
            cellVSum n m (vEdgeDrel p p' α VP.v ρ) i := Finset.sum_le_sum fun i _ => hcell i
    _ = ((2 * Real.log 4 + 4 * (((m + 1) * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((m - 1 : ℕ) : ℝ)) *
          ∑ i : Fin (n / m), cellVSum n m (vEdgeDrel p p' α VP.v ρ) i := (Finset.mul_sum _ _ _).symm
    _ ≤ ((2 * Real.log 4 + 4 * (((m + 1) * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((m - 1 : ℕ) : ℝ)) *
          (66 * (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k))) * ∑ e ∈ gEdges G, Rqc.qjs ρ (gateCE p p' α e ρ)) :=
        mul_le_mul_of_nonneg_left (hsum.trans (vEdgeSum_le_gEdges p p' α hq hpk VP hρ)) hK0
    _ = _ := by ring

/-- **The leaves (Lemma 4, second part).**
`Σ_{j < n − 1} D(ρ‖E_{leaf j} ρ) ≤ 66 (m + 2) κ_J K_blk Σ_{e ∈ G} JS(ρ, E_e ρ)`. -/
theorem sum_leaves_Drel_le (hq : 1 ≤ q) {k : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hr : 1 ≤ p + p') (hpk : p + p' ≤ k) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (VP : VPath (gEdges G).toList) {m : ℕ} (hm : 2 ≤ m) (hr' : n % m ≤ n / m)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    ∑ j ∈ Finset.range (n - 1), Rqc.Drel ρ (regionCE p p' α (leafSites VP.v m j) ρ) ≤
      66 * ((m : ℝ) + 2) * (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k))) *
        ((2 * Real.log 4 + 8 * (((m + 1) * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((m - 1 : ℕ) : ℝ)) *
        ∑ e ∈ gEdges G, Rqc.qjs ρ (gateCE p p' α e ρ) := by
  have hK0 := blockK_nonneg hq hΔ (C := 8 * (((m + 1) * k : ℕ) : ℝ)) (by positivity) m
  have hleaf : ∀ j ∈ Finset.range (n - 1), Rqc.Drel ρ (regionCE p p' α (leafSites VP.v m j) ρ) ≤
      ((2 * Real.log 4 + 8 * (((m + 1) * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((m - 1 : ℕ) : ℝ)) *
        ∑ i ∈ Finset.Ico (cellStart n m (cellOf n m j)) (cellStart n m (cellOf n m (j + 1) + 1) - 1),
          vEdgeDrel p p' α VP.v ρ i := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj1 : j + 1 < n := by omega
    have hs1 := cellOf_spec hm hr' hj1
    have hmono := cellOf_mono hm hr' (Nat.le_add_right j 1) hj1
    have hsucc := cellOf_succ_le hm hr' hj1
    have hst1 := cellStart_succ (n := n) (m := m) (cellOf n m j)
    have hst2 := cellStart_succ (n := n) (m := m) (cellOf n m j + 1)
    have hm1 := cellStart_mono (n := n) (m := m)
      (show cellOf n m j + 1 ≤ cellOf n m (j + 1) + 1 by omega)
    have hm2 := cellStart_mono (n := n) (m := m)
      (show cellOf n m (j + 1) + 1 ≤ cellOf n m j + 1 + 1 by omega)
    have hc := cellStart_le hm hr' (show cellOf n m (j + 1) + 1 ≤ n / m by omega)
    rw [leafSites_eq_pathSitesV VP.v hm hr' hj1]
    have h := Drel_regionCE_pathSitesV_le_K p p' α hq hΔ hgap hr hpk VP.v
      (a := cellStart n m (cellOf n m j)) (c := cellStart n m (cellOf n m (j + 1) + 1))
      (by split_ifs at hst1 <;> omega) hc hρ htr
    have hK := blockK_le_of hq hΔ
      (L := cellStart n m (cellOf n m (j + 1) + 1) - cellStart n m (cellOf n m j)) (kk := k)
      (C := 8 * (((m + 1) * k : ℕ) : ℝ)) hm (by split_ifs at hst1 <;> omega) (by
        have h1 : (cellStart n m (cellOf n m (j + 1) + 1) - cellStart n m (cellOf n m j)) * k ≤
            2 * ((m + 1) * k) := by
          calc (cellStart n m (cellOf n m (j + 1) + 1) - cellStart n m (cellOf n m j)) * k
              ≤ (2 * (m + 1)) * k := Nat.mul_le_mul_right k (by split_ifs at hst1 hst2 <;> omega)
            _ = 2 * ((m + 1) * k) := by ring
        have h2 : (((cellStart n m (cellOf n m (j + 1) + 1) - cellStart n m (cellOf n m j)) * k : ℕ) : ℝ) ≤
            2 * (((m + 1) * k : ℕ) : ℝ) := by exact_mod_cast h1
        linarith)
    have hV : 0 ≤ ∑ i ∈ Finset.Ico (cellStart n m (cellOf n m j)) (cellStart n m (cellOf n m (j + 1) + 1) - 1),
        vEdgeDrel p p' α VP.v ρ i := Finset.sum_nonneg fun i _ => vEdgeDrel_nonneg p p' α VP.v hρ htr i
    exact h.trans (mul_le_mul_of_nonneg_right hK hV)
  have hsum : ∑ i ∈ Finset.range (n - 1), vEdgeDrel p p' α VP.v ρ i ≤
      66 * (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k))) * ∑ e ∈ gEdges G, Rqc.qjs ρ (gateCE p p' α e ρ) := by
    rw [← vEdgeSum_eq_sum_range]
    exact vEdgeSum_le_gEdges p p' α hq hpk VP hρ
  calc ∑ j ∈ Finset.range (n - 1), Rqc.Drel ρ (regionCE p p' α (leafSites VP.v m j) ρ)
      ≤ ∑ j ∈ Finset.range (n - 1),
          ((2 * Real.log 4 + 8 * (((m + 1) * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((m - 1 : ℕ) : ℝ)) *
            ∑ i ∈ Finset.Ico (cellStart n m (cellOf n m j)) (cellStart n m (cellOf n m (j + 1) + 1) - 1),
              vEdgeDrel p p' α VP.v ρ i := Finset.sum_le_sum hleaf
    _ = ((2 * Real.log 4 + 8 * (((m + 1) * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((m - 1 : ℕ) : ℝ)) *
          ∑ j ∈ Finset.range (n - 1),
            ∑ i ∈ Finset.Ico (cellStart n m (cellOf n m j)) (cellStart n m (cellOf n m (j + 1) + 1) - 1),
              vEdgeDrel p p' α VP.v ρ i := (Finset.mul_sum _ _ _).symm
    _ ≤ ((2 * Real.log 4 + 8 * (((m + 1) * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((m - 1 : ℕ) : ℝ)) *
          (((m : ℝ) + 2) * ∑ i ∈ Finset.range (n - 1), vEdgeDrel p p' α VP.v ρ i) :=
        mul_le_mul_of_nonneg_left (sum_leaves_Ico_le hm hr' (vEdgeDrel_nonneg p p' α VP.v hρ htr)) hK0
    _ ≤ ((2 * Real.log 4 + 8 * (((m + 1) * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((m - 1 : ℕ) : ℝ)) *
          (((m : ℝ) + 2) * (66 * (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k))) *
            ∑ e ∈ gEdges G, Rqc.qjs ρ (gateCE p p' α e ρ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) hK0
    _ = _ := by ring

/-- **The adjacent cell pairs (Lemma 4, third part).** For `G` of maximum degree `d ≥ 1`:
`Σ_{(u,w) adjacent} D(ρ‖E_{u ∪ w} ρ) ≤ 134 (1 + 32 (m + 1)) (m + 1) d κ_J K_blk Σ_{e ∈ G} JS(ρ, E_e ρ)`. -/
theorem sum_adj_Drel_le (hq : 1 ≤ q) {k : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (VP : VPath (gEdges G).toList)
    {m d : ℕ} (hm : 2 ≤ m) (hr' : n % m ≤ n / m) (hd : 1 ≤ d) (hdeg : MaxDegLe G d)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    ∑ uw ∈ Finset.univ.filter (fun uw : Fin (n / m) × Fin (n / m) => (cellGraph G VP.v m).Adj uw.1 uw.2),
        Rqc.Drel ρ (regionCE p p' α (cellSites VP.v m uw.1 ∪ cellSites VP.v m uw.2) ρ) ≤
      134 * (1 + 32 * ((m : ℝ) + 1)) * (((m + 1) * d : ℕ) : ℝ) *
        (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k))) *
        ((2 * Real.log 4 + 8 * (((m + 1) * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((m - 1 : ℕ) : ℝ)) *
        ∑ e ∈ gEdges G, Rqc.qjs ρ (gateCE p p' α e ρ) := by
  have hK0 := blockK_nonneg hq hΔ (C := 8 * (((m + 1) * k : ℕ) : ℝ)) (by positivity) m
  have hkJ0 := kJ_nonneg hq k
  have hS0 : 0 ≤ ∑ e ∈ gEdges G, Rqc.qjs ρ (gateCE p p' α e ρ) :=
    Finset.sum_nonneg fun e _ => qjs_gateCE_nonneg p p' α e hρ
  have hM0 : (0 : ℝ) ≤ 32 * ((m : ℝ) + 1) := by positivity
  have hDc1 : (1 : ℝ) ≤ (((m + 1) * d : ℕ) : ℝ) := by
    have : 1 ≤ (m + 1) * d := Nat.mul_pos (Nat.succ_pos m) hd
    exact_mod_cast this
  have hdeg' := cellGraph_degree_le hdeg VP.v hm hr'
  -- the pairs
  have h1 : ∑ uw ∈ Finset.univ.filter (fun uw : Fin (n / m) × Fin (n / m) => (cellGraph G VP.v m).Adj uw.1 uw.2),
        Rqc.Drel ρ (regionCE p p' α (cellSites VP.v m uw.1 ∪ cellSites VP.v m uw.2) ρ) ≤
      ((2 * Real.log 4 + 8 * (((m + 1) * k : ℕ) : ℝ) * Real.log q) / Δ + 4 / ((m - 1 : ℕ) : ℝ)) *
        (∑ uw ∈ Finset.univ.filter (fun uw : Fin (n / m) × Fin (n / m) => (cellGraph G VP.v m).Adj uw.1 uw.2),
            (cellVSum n m (vEdgeDrel p p' α VP.v ρ) uw.1 + cellVSum n m (vEdgeDrel p p' α VP.v ρ) uw.2) +
          (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k))) * (32 * ((m : ℝ) + 1)) *
            ∑ uw ∈ Finset.univ.filter (fun uw : Fin (n / m) × Fin (n / m) => (cellGraph G VP.v m).Adj uw.1 uw.2),
              (cellVSum n m (vEdgeQjs p p' α VP.v ρ) uw.1 + cellVSum n m (vEdgeQjs p p' α VP.v ρ) uw.2 +
                (crossQjs p p' α G VP.v m ρ uw.1 uw.2 + crossQjs p p' α G VP.v m ρ uw.2 uw.1))) :=
    (Finset.sum_le_sum fun uw huw => Drel_adj_cells_le p p' α hq hΔ hgap hr hpk VP.v hm hr'
      (Finset.mem_filter.1 huw).2 hρ htr).trans (le_of_eq (sum_mul_add_mul _ _ _ _ _))
  have hB : ∑ uw ∈ Finset.univ.filter (fun uw : Fin (n / m) × Fin (n / m) => (cellGraph G VP.v m).Adj uw.1 uw.2),
        (cellVSum n m (vEdgeQjs p p' α VP.v ρ) uw.1 + cellVSum n m (vEdgeQjs p p' α VP.v ρ) uw.2 +
          (crossQjs p p' α G VP.v m ρ uw.1 uw.2 + crossQjs p p' α G VP.v m ρ uw.2 uw.1)) =
      ∑ uw ∈ Finset.univ.filter (fun uw : Fin (n / m) × Fin (n / m) => (cellGraph G VP.v m).Adj uw.1 uw.2),
          (cellVSum n m (vEdgeQjs p p' α VP.v ρ) uw.1 + cellVSum n m (vEdgeQjs p p' α VP.v ρ) uw.2) +
        ∑ uw ∈ Finset.univ.filter (fun uw : Fin (n / m) × Fin (n / m) => (cellGraph G VP.v m).Adj uw.1 uw.2),
          (crossQjs p p' α G VP.v m ρ uw.1 uw.2 + crossQjs p p' α G VP.v m ρ uw.2 uw.1) :=
    Finset.sum_add_distrib
  rw [hB] at h1
  -- the virtual pairs inside the cells
  have hA : ∑ uw ∈ Finset.univ.filter (fun uw : Fin (n / m) × Fin (n / m) => (cellGraph G VP.v m).Adj uw.1 uw.2),
        (cellVSum n m (vEdgeDrel p p' α VP.v ρ) uw.1 + cellVSum n m (vEdgeDrel p p' α VP.v ρ) uw.2) ≤
      2 * (((m + 1) * d : ℕ) : ℝ) * (66 * (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k))) *
        ∑ e ∈ gEdges G, Rqc.qjs ρ (gateCE p p' α e ρ)) := by
    have h := sum_adj_le_two_mul (cellGraph G VP.v m) hdeg'
      (f := fun u : Fin (n / m) => cellVSum n m (vEdgeDrel p p' α VP.v ρ) u)
      (fun u => Finset.sum_nonneg fun j _ => vEdgeDrel_nonneg p p' α VP.v hρ htr j)
    have h2 : ∑ u : Fin (n / m), cellVSum n m (vEdgeDrel p p' α VP.v ρ) u ≤
        66 * (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k))) * ∑ e ∈ gEdges G, Rqc.qjs ρ (gateCE p p' α e ρ) := by
      have h3 := sum_cells_Ico_le hm hr' (vEdgeDrel_nonneg p p' α VP.v hρ htr)
      rw [← vEdgeSum_eq_sum_range] at h3
      exact h3.trans (vEdgeSum_le_gEdges p p' α hq hpk VP hρ)
    exact h.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hB1 : ∑ uw ∈ Finset.univ.filter (fun uw : Fin (n / m) × Fin (n / m) => (cellGraph G VP.v m).Adj uw.1 uw.2),
        (cellVSum n m (vEdgeQjs p p' α VP.v ρ) uw.1 + cellVSum n m (vEdgeQjs p p' α VP.v ρ) uw.2) ≤
      2 * (((m + 1) * d : ℕ) : ℝ) * (66 * ∑ e ∈ gEdges G, Rqc.qjs ρ (gateCE p p' α e ρ)) := by
    have h := sum_adj_le_two_mul (cellGraph G VP.v m) hdeg'
      (f := fun u : Fin (n / m) => cellVSum n m (vEdgeQjs p p' α VP.v ρ) u)
      (fun u => Finset.sum_nonneg fun j _ => vEdgeQjs_nonneg p p' α VP.v hρ j)
    have h2 : ∑ u : Fin (n / m), cellVSum n m (vEdgeQjs p p' α VP.v ρ) u ≤
        66 * ∑ e ∈ gEdges G, Rqc.qjs ρ (gateCE p p' α e ρ) :=
      (sum_cells_Ico_le hm hr' (vEdgeQjs_nonneg p p' α VP.v hρ)).trans (sum_vEdgeQjs_le_gEdges p p' α VP hρ)
    exact h.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  -- the edges of `G` between the cells
  have hB2 : ∑ uw ∈ Finset.univ.filter (fun uw : Fin (n / m) × Fin (n / m) => (cellGraph G VP.v m).Adj uw.1 uw.2),
        (crossQjs p p' α G VP.v m ρ uw.1 uw.2 + crossQjs p p' α G VP.v m ρ uw.2 uw.1) ≤
      2 * ∑ e ∈ gEdges G, Rqc.qjs ρ (gateCE p p' α e ρ) := by
    have hsw : ∑ uw : Fin (n / m) × Fin (n / m), crossQjs p p' α G VP.v m ρ uw.2 uw.1 =
        ∑ uw : Fin (n / m) × Fin (n / m), crossQjs p p' α G VP.v m ρ uw.1 uw.2 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    have hc := sum_crossQjs_le p p' α G VP.v m hρ
    calc _ ≤ ∑ uw : Fin (n / m) × Fin (n / m),
          (crossQjs p p' α G VP.v m ρ uw.1 uw.2 + crossQjs p p' α G VP.v m ρ uw.2 uw.1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun uw _ _ =>
            add_nonneg (crossQjs_nonneg p p' α G VP.v m hρ _ _) (crossQjs_nonneg p p' α G VP.v m hρ _ _)
      _ = ∑ uw : Fin (n / m) × Fin (n / m), crossQjs p p' α G VP.v m ρ uw.1 uw.2 +
          ∑ uw : Fin (n / m) × Fin (n / m), crossQjs p p' α G VP.v m ρ uw.2 uw.1 := Finset.sum_add_distrib
      _ ≤ _ := by rw [hsw]; linarith
  -- arithmetic
  have p1 := mul_le_mul_of_nonneg_left hA hK0
  have p2 := mul_le_mul_of_nonneg_left hB1 (mul_nonneg (mul_nonneg hK0 hkJ0) hM0)
  have p3 := mul_le_mul_of_nonneg_left hB2 (mul_nonneg (mul_nonneg hK0 hkJ0) hM0)
  have p4 := mul_nonneg (mul_nonneg (mul_nonneg hK0 hkJ0) hS0) (le_trans zero_le_one hDc1)
  have p5 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK0 hkJ0) hS0) hM0) (sub_nonneg.2 hDc1)
  linarith

end Sums

end StrongKDesign
