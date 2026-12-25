import Misc.RqcLean.Entropy.TwoPoint
import Misc.Designs.StrongKDesign.Graph.Cells.Witness
import Misc.Designs.StrongKDesign.Graph.Cells.Defs
import Misc.Designs.StrongKDesign.Graph.Cells.LeafCE
import Misc.Designs.StrongKDesign.Graph.Cells.Transport
import Misc.Designs.StrongKDesign.Witness.K1

/-!
# The leaf bound (Proposition L)

For the single-log strong `k`-design theorem on bounded-degree expanders. Fix an order `v`, a cell size `m ≥ 2`
with `n % m ≤ n / m`, a sector `(r + 1, r' + 1)` with `2(r + r' + 2) ≤ q^m`, a state `ρ ≻ 0` of trace one,
`ρ̃ = famPinch cellQ ρ`, a leaf `j` (`j + 1 < n`) with cells `L = leafCells n m j` and sites `leafSites v m j`,
a graph `Gc` on the cells and a threshold `S`. A pattern `s` of the cells is bad for the leaf if the cluster of
`L` through the paired cells of `s` has at least `S` members (`leafBadProj`).

## Main result

* **`Drel_leaf_le`** (Proposition L, M11):
  `D(ρ̃ ‖ F_L ρ̃) ≤ a₁ D(ρ ‖ E_L ρ) + a₂ Σ_{i ∈ L} Σ_{s : s i = false, |cluster of {i}| < S} j(s, i) + b_L tr(B⁺ ρ)`
  with `κ = x/(1 − x)`, `x = 2 P_r / q^{2m}`, `K₃ = 10 + (52/5) log q^{4k(m+1)}`,
  `c_T2 = 2(1 + 8 x q^{2(m+1)}) q^{2(m+1)}`, `a₁ = 1 + 4κK₃ + 2κc_T2`, `a₂ = 8K₃ + 2c_T2` and
  `b_L = log q^{4k(m+1)} + 4(m + 1) log q`.

## Proof

The chain rule of the leaf (`Drel_leaf_eq`) splits `D(ρ̃ ‖ F_L ρ̃)` into `T1 = D(ρ̃ ‖ F^pat ρ̃)` and
`T2 = D(τ ‖ F_L τ)`, `τ = F^pat ρ̃`. `T1` is additive over the cell patterns (`lb_T1_eq`); the patterns with a free
leaf cell cost at most `D(ρ ‖ E_L ρ)` (N0), the fully paired good ones are bounded by N2 and the bad ones by the
index bound (`lb_T1_le`). For `T2` the outside patterns `y` (patterns that are `false` on `L`) give orthogonal
projections `R_y = patProj (offFam cellQ L) y` fixed by `F_L`; `T2` is additive over them (`lb_T2_eq`), and each
block is bounded by the two-point bounds of `Misc/RqcLean/Entropy/TwoPoint.lean` (one or two cells,
`priorBounds_Drel_le_of_card`) with the coefficients identified as cell blocks of `τ` and their transports
(`lb_cellBlk_eq`, `lb_transport_eq`) and then by N1 (`qjs_tau_le`), or by the log bound for bad `y`
(`lb_T2_block`, `lb_T2_le`).
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## Patterns of a set of cells and of the other cells -/

section Patterns

variable {M : ℕ}

/-- The pattern `t` with the members of `L` made paired (`false`). -/
def lbRest (L : Finset (Fin M)) (t : Fin M → Bool) : Fin M → Bool := fun c => if c ∈ L then false else t c

/-- The patterns that agree with `y` outside `L`. -/
def lbFiber (L : Finset (Fin M)) (y : Fin M → Bool) : Finset (Fin M → Bool) :=
  Finset.univ.filter fun t : Fin M → Bool => ∀ c, c ∉ L → t c = y c

/-- The patterns that are paired (`false`) on `L`: one representative of each fibre. -/
def lbBase (L : Finset (Fin M)) : Finset (Fin M → Bool) :=
  Finset.univ.filter fun y : Fin M → Bool => ∀ c ∈ L, y c = false

/-- The pattern equal to `u` on `L` (through `L.equivFin`) and to `y` outside `L`. -/
def lbComb (L : Finset (Fin M)) (y : Fin M → Bool) (u : Fin L.card → Bool) : Fin M → Bool :=
  fun c => if h : c ∈ L then u (L.equivFin ⟨c, h⟩) else y c

theorem mem_lbFiber {L : Finset (Fin M)} {y t : Fin M → Bool} : t ∈ lbFiber L y ↔ ∀ c, c ∉ L → t c = y c := by
  unfold lbFiber
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_lbBase {L : Finset (Fin M)} {y : Fin M → Bool} : y ∈ lbBase L ↔ ∀ c ∈ L, y c = false := by
  unfold lbBase
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem lbRest_of_mem {L : Finset (Fin M)} {t : Fin M → Bool} {c : Fin M} (hc : c ∈ L) : lbRest L t c = false := by
  show (if c ∈ L then false else t c) = false
  exact ite_eq_left hc

theorem lbRest_of_not_mem {L : Finset (Fin M)} {t : Fin M → Bool} {c : Fin M} (hc : c ∉ L) :
    lbRest L t c = t c := by
  show (if c ∈ L then false else t c) = t c
  exact ite_eq_right hc

theorem lbComb_of_mem {L : Finset (Fin M)} {y : Fin M → Bool} {u : Fin L.card → Bool} {c : Fin M} (hc : c ∈ L) :
    lbComb L y u c = u (L.equivFin ⟨c, hc⟩) := by
  show (if h : c ∈ L then u (L.equivFin ⟨c, h⟩) else y c) = u (L.equivFin ⟨c, hc⟩)
  exact dite_eq_left hc

theorem lbComb_of_not_mem {L : Finset (Fin M)} {y : Fin M → Bool} {u : Fin L.card → Bool} {c : Fin M}
    (hc : c ∉ L) : lbComb L y u c = y c := by
  show (if h : c ∈ L then u (L.equivFin ⟨c, h⟩) else y c) = y c
  exact dite_eq_right hc

theorem lbComb_equivFin (L : Finset (Fin M)) (y : Fin M → Bool) (u : Fin L.card → Bool) (b : Fin L.card) :
    lbComb L y u (L.equivFin.symm b).1 = u b := by
  rw [lbComb_of_mem (L.equivFin.symm b).2, Subtype.coe_eta, Equiv.apply_symm_apply]

theorem lbComb_mem_lbFiber (L : Finset (Fin M)) (y : Fin M → Bool) (u : Fin L.card → Bool) :
    lbComb L y u ∈ lbFiber L y :=
  mem_lbFiber.2 fun _ hc => lbComb_of_not_mem hc

theorem eq_lbComb {L : Finset (Fin M)} {y t : Fin M → Bool} {u : Fin L.card → Bool}
    (h1 : ∀ c, c ∉ L → t c = y c) (h2 : ∀ b, t (L.equivFin.symm b).1 = u b) : t = lbComb L y u := by
  funext c
  by_cases hc : c ∈ L
  · rw [lbComb_of_mem hc, ← h2]
    simp only [Equiv.symm_apply_apply]
  · rw [lbComb_of_not_mem hc]
    exact h1 c hc

theorem lbComb_update (L : Finset (Fin M)) (y : Fin M → Bool) (u : Fin L.card → Bool) (b : Fin L.card)
    (c : Bool) : lbComb L y (Function.update u b c) = Function.update (lbComb L y u) (L.equivFin.symm b).1 c := by
  funext x
  by_cases hx : x ∈ L
  · by_cases hxb : x = (L.equivFin.symm b).1
    · have he : L.equivFin ⟨x, hx⟩ = b := by
        rw [show (⟨x, hx⟩ : L) = L.equivFin.symm b from Subtype.ext hxb, Equiv.apply_symm_apply]
      rw [lbComb_of_mem hx, he, Function.update_self, hxb, Function.update_self]
    · have he : L.equivFin ⟨x, hx⟩ ≠ b := fun h => hxb (by rw [← h]; simp)
      rw [lbComb_of_mem hx, Function.update_of_ne he, Function.update_of_ne hxb, lbComb_of_mem hx]
  · have hxb : x ≠ (L.equivFin.symm b).1 := fun h => hx (by rw [h]; exact (L.equivFin.symm b).2)
    rw [lbComb_of_not_mem hx, Function.update_of_ne hxb, lbComb_of_not_mem hx]

/-- Summing over the patterns of `L` is summing over the fibre of `y`. -/
theorem sum_lbComb {β : Type*} [AddCommMonoid β] (L : Finset (Fin M)) (y : Fin M → Bool)
    (f : (Fin M → Bool) → β) : ∑ u : Fin L.card → Bool, f (lbComb L y u) = ∑ t ∈ lbFiber L y, f t :=
  Finset.sum_nbij' (lbComb L y) (fun t b => t (L.equivFin.symm b).1) (fun u _ => lbComb_mem_lbFiber L y u)
    (fun _ _ => Finset.mem_univ _) (fun u _ => funext fun b => lbComb_equivFin L y u b)
    (fun _ ht => (eq_lbComb (mem_lbFiber.1 ht) fun _ => rfl).symm) (fun _ _ => rfl)

/-- The fibres over the base patterns partition all patterns. -/
theorem sum_lbFiber {β : Type*} [AddCommMonoid β] (L : Finset (Fin M)) (f : (Fin M → Bool) → β) :
    ∑ y ∈ lbBase L, ∑ t ∈ lbFiber L y, f t = ∑ t, f t := by
  have key : ∀ y ∈ lbBase L, lbFiber L y = Finset.univ.filter (fun t : Fin M → Bool => lbRest L t = y) :=
    fun y hy => by
      have hy' := mem_lbBase.1 hy
      unfold lbFiber
      refine Finset.filter_congr fun t _ => ?_
      constructor
      · intro h
        funext c
        by_cases hc : c ∈ L
        · rw [lbRest_of_mem hc, hy' c hc]
        · rw [lbRest_of_not_mem hc, h c hc]
      · intro h c hc
        rw [← h, lbRest_of_not_mem hc]
  calc ∑ y ∈ lbBase L, ∑ t ∈ lbFiber L y, f t
      = ∑ y ∈ lbBase L, ∑ t ∈ Finset.univ.filter (fun t : Fin M → Bool => lbRest L t = y), f t :=
        Finset.sum_congr rfl fun y hy => by rw [key y hy]
    _ = ∑ t, f t :=
        Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := lbBase L) (g := lbRest L)
          (fun t _ => mem_lbBase.2 fun _ hc => lbRest_of_mem hc) f

/-- Reindexing a sum over `Fin L.card` as a sum over `L`. -/
theorem sum_finset_equivFin {β : Type*} [AddCommMonoid β] (L : Finset (Fin M)) (f : Fin M → β) :
    ∑ b : Fin L.card, f (L.equivFin.symm b).1 = ∑ i ∈ L, f i :=
  (Fintype.sum_equiv L.equivFin.symm (fun b => f (L.equivFin.symm b).1) (fun x : L => f x.1)
    fun _ => rfl).trans (Finset.sum_coe_sort ..)

/-- Changing a pattern outside `L` does not change the cluster of `L`. -/
theorem clusterOf_pairedSet_eq (Gc : SimpleGraph (Fin M)) (L : Finset (Fin M)) {t y : Fin M → Bool}
    (h : ∀ c, c ∉ L → t c = y c) : clusterOf Gc L (pairedSet t) = clusterOf Gc L (pairedSet y) := by
  have hU : L ∪ pairedSet t = L ∪ pairedSet y := by
    ext c
    simp only [Finset.mem_union, mem_pairedSet]
    by_cases hc : c ∈ L
    · simp [hc]
    · rw [h c hc]
  ext u
  rw [mem_clusterOf Gc, mem_clusterOf Gc]
  unfold ReachIn
  rw [hU]

/-- The cluster of a member of `L` lies in the cluster of `L`. -/
theorem card_clusterOf_singleton_le (Gc : SimpleGraph (Fin M)) {L : Finset (Fin M)} {i : Fin M} (hi : i ∈ L)
    (B : Finset (Fin M)) : (clusterOf Gc {i} B).card ≤ (clusterOf Gc L B).card := by
  refine Finset.card_le_card fun u hu => ?_
  obtain ⟨a, ha, w, hw⟩ := (mem_clusterOf Gc).1 hu
  have hai : a = i := Finset.mem_singleton.1 ha
  refine (mem_clusterOf Gc).2 ⟨a, hai ▸ hi, w, fun x hx => ?_⟩
  rcases Finset.mem_union.1 (hw x hx) with h | h
  · exact Finset.mem_union_left _ ((Finset.mem_singleton.1 h) ▸ hi)
  · exact Finset.mem_union_right _ h

end Patterns

/-! ## The projectors of the outside patterns -/

section Matrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The family `Q` with the members of `L` replaced by `0`. -/
def offFam {M : ℕ} (Q : Fin M → Matrix ι ι ℂ) (L : Finset (Fin M)) : Fin M → Matrix ι ι ℂ :=
  fun c => if c ∈ L then 0 else Q c

omit [Fintype ι] [DecidableEq ι] in
theorem offFam_of_mem {M : ℕ} {Q : Fin M → Matrix ι ι ℂ} {L : Finset (Fin M)} {c : Fin M} (hc : c ∈ L) :
    offFam Q L c = 0 := by
  show (if c ∈ L then (0 : Matrix ι ι ℂ) else Q c) = 0
  exact ite_eq_left hc

omit [Fintype ι] [DecidableEq ι] in
theorem offFam_of_not_mem {M : ℕ} {Q : Fin M → Matrix ι ι ℂ} {L : Finset (Fin M)} {c : Fin M} (hc : c ∉ L) :
    offFam Q L c = Q c := by
  show (if c ∈ L then (0 : Matrix ι ι ℂ) else Q c) = Q c
  exact ite_eq_right hc

theorem isProjFamily_offFam {M : ℕ} {Q : Fin M → Matrix ι ι ℂ} (hQ : IsProjFamily Q) (L : Finset (Fin M)) :
    IsProjFamily (offFam Q L) := by
  refine ⟨fun b => ?_, fun b => ?_, fun b c => ?_⟩
  · by_cases hb : b ∈ L
    · rw [offFam_of_mem hb, conjTranspose_zero]
    · rw [offFam_of_not_mem hb]
      exact hQ.herm b
  · by_cases hb : b ∈ L
    · rw [offFam_of_mem hb, Matrix.zero_mul]
    · rw [offFam_of_not_mem hb]
      exact hQ.idem b
  · by_cases hb : b ∈ L
    · rw [offFam_of_mem hb]
      exact Commute.zero_left _
    · by_cases hc : c ∈ L
      · rw [offFam_of_mem hc]
        exact Commute.zero_right _
      · rw [offFam_of_not_mem hb, offFam_of_not_mem hc]
        exact hQ.comm b c

omit [Fintype ι] [DecidableEq ι] in
theorem offFam_empty {M : ℕ} (Q : Fin M → Matrix ι ι ℂ) : offFam Q (∅ : Finset (Fin M)) = Q :=
  funext fun c => offFam_of_not_mem (by simp)

omit [Fintype ι] [DecidableEq ι] in
theorem offFam_insert {M : ℕ} (Q : Fin M → Matrix ι ι ℂ) (L : Finset (Fin M)) (a : Fin M) :
    offFam Q (insert a L) = Function.update (offFam Q L) a 0 := by
  funext c
  by_cases hca : c = a
  · rw [hca, Function.update_self]
    exact offFam_of_mem (Finset.mem_insert_self a L)
  · rw [Function.update_of_ne hca]
    by_cases hc : c ∈ L
    · rw [offFam_of_mem (Finset.mem_insert_of_mem hc), offFam_of_mem hc]
    · rw [offFam_of_not_mem (by rw [Finset.mem_insert, not_or]; exact ⟨hca, hc⟩), offFam_of_not_mem hc]

theorem commute_offFam_patProj {M : ℕ} {Q : Fin M → Matrix ι ι ℂ} (hQ : IsProjFamily Q) (L : Finset (Fin M))
    (x : Fin M) (y : Fin M → Bool) : Commute (Q x) (patProj (offFam Q L) y) :=
  commute_patProj (fun c => by
    by_cases hc : c ∈ L
    · rw [offFam_of_mem hc]
      exact Commute.zero_right _
    · rw [offFam_of_not_mem hc]
      exact hQ.comm x c) y

/-- **The projector of an outside pattern** is the sum of the pattern projectors of its fibre. -/
theorem sum_patProj_lbFiber {M : ℕ} {Q : Fin M → Matrix ι ι ℂ} (hQ : IsProjFamily Q) (L : Finset (Fin M)) :
    ∀ y : Fin M → Bool, (∀ c ∈ L, y c = false) →
      ∑ t ∈ lbFiber L y, patProj Q t = patProj (offFam Q L) y := by
  induction L using Finset.induction_on with
  | empty =>
    intro y _
    have hf : lbFiber (∅ : Finset (Fin M)) y = {y} := by
      ext t
      rw [mem_lbFiber, Finset.mem_singleton, funext_iff]
      simp
    rw [hf, Finset.sum_singleton, offFam_empty]
  | insert a L ha ih =>
    intro y hy
    have hya : y a = false := hy a (Finset.mem_insert_self a L)
    have hyL : ∀ c ∈ L, y c = false := fun c hc => hy c (Finset.mem_insert_of_mem hc)
    have hyL' : ∀ c ∈ L, Function.update y a true c = false := fun c hc => by
      rw [Function.update_of_ne (fun h => ha (by rw [← h]; exact hc))]
      exact hyL c hc
    have hQL := isProjFamily_offFam hQ L
    have hsplit : patProj (offFam Q (insert a L)) y =
        patProj (offFam Q L) (Function.update y a true) + patProj (offFam Q L) y := by
      have h1 := projSel_mul_patProj_update hQL hya true
      have h2 := projSel_mul_patProj_update hQL hya false
      have e : Function.update y a false = y := Function.update_eq_self_iff.2 hya.symm
      rw [e] at h2
      rw [offFam_insert, ← h1, ← h2, ← Matrix.add_mul, projSel_true_add_false, Matrix.one_mul]
    rw [hsplit, ← ih _ hyL', ← ih y hyL,
      ← Finset.sum_filter_add_sum_filter_not (lbFiber (insert a L) y) (fun t => t a = true)]
    congr 1
    · refine Finset.sum_congr (Finset.ext fun t => ?_) fun _ _ => rfl
      rw [Finset.mem_filter, mem_lbFiber, mem_lbFiber]
      constructor
      · rintro ⟨h1, h2⟩ c hc
        by_cases hca : c = a
        · rw [hca, Function.update_self]
          exact h2
        · rw [Function.update_of_ne hca]
          exact h1 c (by rw [Finset.mem_insert, not_or]; exact ⟨hca, hc⟩)
      · intro h
        refine ⟨fun c hc => ?_, ?_⟩
        · rw [Finset.mem_insert, not_or] at hc
          have h3 := h c hc.2
          rwa [Function.update_of_ne hc.1] at h3
        · have h3 := h a ha
          rwa [Function.update_self] at h3
    · refine Finset.sum_congr (Finset.ext fun t => ?_) fun _ _ => rfl
      rw [Finset.mem_filter, mem_lbFiber, mem_lbFiber]
      constructor
      · rintro ⟨h1, h2⟩ c hc
        by_cases hca : c = a
        · rw [hca, hya]
          exact Bool.eq_false_iff.2 h2
        · exact h1 c (by rw [Finset.mem_insert, not_or]; exact ⟨hca, hc⟩)
      · intro h
        refine ⟨fun c hc => h c (by rw [Finset.mem_insert, not_or] at hc; exact hc.2), ?_⟩
        rw [h a ha, hya]
        exact Bool.false_ne_true

/-- `R_y P^L_u = P_{(y, u)}`: the outside projector times a pattern projector of `L` is the projector of the
combined pattern. -/
theorem patProj_offFam_mul {M : ℕ} {Q : Fin M → Matrix ι ι ℂ} (hQ : IsProjFamily Q) (L : Finset (Fin M))
    {y : Fin M → Bool} (hy : ∀ c ∈ L, y c = false) (u : Fin L.card → Bool) :
    patProj (offFam Q L) y * patProj (fun b => Q (L.equivFin.symm b).1) u = patProj Q (lbComb L y u) := by
  rw [← sum_patProj_lbFiber hQ L y hy, Finset.sum_mul, Finset.sum_eq_single (lbComb L y u)]
  · exact (hQ.patProj_mul_patProj_comp (lbComb L y u) (fun b => (L.equivFin.symm b).1) u).trans
      (ite_eq_left fun b => lbComb_equivFin L y u b)
  · intro t ht hne
    exact (hQ.patProj_mul_patProj_comp t (fun b => (L.equivFin.symm b).1) u).trans
      (ite_eq_right fun hall => hne (eq_lbComb (mem_lbFiber.1 ht) hall))
  · intro hn
    exact absurd (lbComb_mem_lbFiber L y u) hn

omit [DecidableEq ι] in
/-- `tr(P A P) = tr(P A)` for an idempotent `P`. -/
theorem re_trace_proj_mul_mul {P : Matrix ι ι ℂ} (hPP : P * P = P) (A : Matrix ι ι ℂ) :
    (P * A * P).trace.re = (P * A).trace.re := by
  rw [Matrix.trace_mul_comm (P * A) P, ← Matrix.mul_assoc, hPP]

omit [DecidableEq ι] in
theorem mul_proj_mul_aux {R PL a : Matrix ι ι ℂ} (hRR : R * R = R) (hc : Commute R PL) :
    R * PL * (R * a * R) = R * PL * a * R := by
  calc R * PL * (R * a * R) = R * (PL * R) * a * R := by simp only [Matrix.mul_assoc]
    _ = R * (R * PL) * a * R := by rw [← hc.eq]
    _ = R * PL * a * R := by rw [← Matrix.mul_assoc R R PL, hRR]

omit [DecidableEq ι] in
theorem block_eq_aux {R PL τ a : Matrix ι ι ℂ} (hc : Commute R PL) (hca : Commute a PL)
    (hPLPL : PL * PL = PL) (hPτ : PL * τ = PL * a) : R * PL * τ * (R * PL) = R * PL * a * R := by
  calc R * PL * τ * (R * PL) = R * (PL * τ) * (R * PL) := by rw [Matrix.mul_assoc R PL τ]
    _ = R * (PL * a) * (R * PL) := by rw [hPτ]
    _ = R * PL * a * (PL * R) := by
      conv_lhs => rw [hc.eq]
      rw [← Matrix.mul_assoc R PL a]
    _ = R * PL * (a * PL) * R := by simp only [Matrix.mul_assoc]
    _ = R * PL * (PL * a) * R := by rw [hca.eq]
    _ = R * PL * a * R := by rw [← Matrix.mul_assoc (R * PL) PL a, Matrix.mul_assoc R PL PL, hPLPL]

/-- **The two-point bound of a leaf block, one or two cells.** -/
theorem priorBounds_Drel_le_of_card {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {M : ℕ} {Q : Fin M → Matrix ι ι ℂ}
    {x t : ℝ} (h : PriorBounds E Q x t) (hM : M = 1 ∨ M = 2) {R : Matrix ι ι ℂ} (hRh : Rᴴ = R)
    (hRR : R * R = R) (hER : E R = R) (hRQ : ∀ b, Commute R (Q b)) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) :
    Drel (R * patCE E Q ρ * R) (E (R * patCE E Q ρ * R)) ≤
      2 * (1 + 8 * (x / t)) / t * ∑ s : Fin M → Bool, ∑ b : Fin M, if s b = false then
        qjs (R * patProj Q s * patCoeff E Q s ρ * R)
          (R * patProj Q s * patCoeff E Q (Function.update s b true) ρ * R)
      else 0 := by
  rcases hM with rfl | rfl
  · have h1 := h.Drel_one_le hRh hRR hER (hRQ 0) hρ
    have hD0 : 0 ≤ Drel (R * patCE E Q ρ * R) (E (R * patCE E Q ρ * R)) :=
      h.pat.ce.Drel_block_nonneg hRh hRR hER (h.pat.isCondExp_patCE.posDef hρ)
    have hupd : Function.update (fun _ : Fin 1 => false) 0 true = fun _ => true := by decide
    have hsum : (∑ s : Fin 1 → Bool, ∑ b : Fin 1, if s b = false then
        qjs (R * patProj Q s * patCoeff E Q s ρ * R)
          (R * patProj Q s * patCoeff E Q (Function.update s b true) ρ * R)
        else 0) =
        qjs (R * patProj Q (fun _ => false) * patCoeff E Q (fun _ => false) ρ * R)
          (R * patProj Q (fun _ => false) * patCoeff E Q (fun _ => true) ρ * R) := by
      simp only [sum_fin_one_bool, Fin.sum_univ_one, hupd]
      simp
    have hq0 : 0 ≤ qjs (R * patProj Q (fun _ => false) * patCoeff E Q (fun _ => false) ρ * R)
        (R * patProj Q (fun _ => false) * patCoeff E Q (fun _ => true) ρ * R) := by
      refine not_lt.1 fun hneg => ?_
      have := mul_neg_of_pos_of_neg (div_pos two_pos h.t_pos) hneg
      linarith
    have hx0 : 0 ≤ x / t := div_nonneg (h.t_pos.le.trans h.t_le) h.t_pos.le
    have hc0 : 0 ≤ 16 * (x / t) / t := div_nonneg (mul_nonneg (by norm_num) hx0) h.t_pos.le
    rw [hsum]
    calc Drel (R * patCE E Q ρ * R) (E (R * patCE E Q ρ * R))
        ≤ 2 / t * qjs (R * patProj Q (fun _ => false) * patCoeff E Q (fun _ => false) ρ * R)
          (R * patProj Q (fun _ => false) * patCoeff E Q (fun _ => true) ρ * R) := h1
      _ ≤ 2 / t * qjs (R * patProj Q (fun _ => false) * patCoeff E Q (fun _ => false) ρ * R)
          (R * patProj Q (fun _ => false) * patCoeff E Q (fun _ => true) ρ * R) +
          16 * (x / t) / t * qjs (R * patProj Q (fun _ => false) * patCoeff E Q (fun _ => false) ρ * R)
          (R * patProj Q (fun _ => false) * patCoeff E Q (fun _ => true) ρ * R) :=
          le_add_of_nonneg_right (mul_nonneg hc0 hq0)
      _ = 2 * (1 + 8 * (x / t)) / t * qjs (R * patProj Q (fun _ => false) * patCoeff E Q (fun _ => false) ρ * R)
          (R * patProj Q (fun _ => false) * patCoeff E Q (fun _ => true) ρ * R) := by ring
  · exact h.Drel_two_le hRh hRR hER hRQ hρ

/-- **The log bound of a leaf block, one or two cells.** -/
theorem priorBounds_Drel_le_log_of_card {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {M : ℕ}
    {Q : Fin M → Matrix ι ι ℂ} {x t : ℝ} (h : PriorBounds E Q x t) (hM : M = 1 ∨ M = 2) {R : Matrix ι ι ℂ}
    (hRh : Rᴴ = R) (hRR : R * R = R) (hER : E R = R) (hRQ : ∀ b, Commute R (Q b)) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosDef) :
    Drel (R * patCE E Q ρ * R) (E (R * patCE E Q ρ * R)) ≤ 2 * Real.log (1 / t) * (R * ρ * R).trace.re := by
  rcases hM with rfl | rfl
  · have h1 := h.Drel_one_le_log hRh hRR hER (hRQ 0) hρ
    have hD0 : 0 ≤ Drel (R * patCE E Q ρ * R) (E (R * patCE E Q ρ * R)) :=
      h.pat.ce.Drel_block_nonneg hRh hRR hER (h.pat.isCondExp_patCE.posDef hρ)
    linarith
  · exact h.Drel_two_le_log hRh hRR hER hRQ hρ

end Matrices

/-! ## The leaf bound -/

section Cell

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatW" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- The pattern part of the block `s`: `D(ρ̃^s ‖ F^pat ρ̃^s)`. -/
def lbD (v : Fin n ≃ Fin n) (m j : ℕ) (ρ : LatW) (s : Fin (n / m) → Bool) : ℝ :=
  Drel (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ))
    (leafPatCE v m j (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)))

/-- The blocks with a free leaf cell (bounded by N0). -/
def lbFree (v : Fin n ≃ Fin n) (m j : ℕ) (ρ : LatW) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool => ∃ i ∈ leafCells n m j, s i = true), lbD v m j ρ s

/-- The routed quantities of the good sources of the leaf. -/
def lbJ (v : Fin n ≃ Fin n) (m j : ℕ) (Gc : SimpleGraph (Fin (n / m))) (S : ℕ) (ρ : LatW) : ℝ :=
  ∑ i ∈ leafCells n m j, ∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool =>
    s i = false ∧ (clusterOf Gc {i} (pairedSet s)).card < S), jq v m ρ s i

/-- The weight of the bad patterns of the leaf. -/
def lbBt (v : Fin n ≃ Fin n) (m j : ℕ) (Gc : SimpleGraph (Fin (n / m))) (S : ℕ) (ρ : LatW) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool => S ≤ (clusterOf Gc (leafCells n m j) (pairedSet s)).card),
    (cellBlk v m s ρ).trace.re

/-- The routed quantities of a pattern `t` at the paired cells of the leaf. -/
def lbPsi1 (v : Fin n ≃ Fin n) (m j : ℕ) (ρ : LatW) (t : Fin (n / m) → Bool) : ℝ :=
  ∑ b : Fin (leafCells n m j).card, if t ((leafCells n m j).equivFin.symm b).1 = false then
    jq v m ρ t ((leafCells n m j).equivFin.symm b).1 else 0

/-- The pattern parts of the released patterns of `t` at the paired cells of the leaf. -/
def lbPsi2 (v : Fin n ≃ Fin n) (m j : ℕ) (ρ : LatW) (t : Fin (n / m) → Bool) : ℝ :=
  ∑ b : Fin (leafCells n m j).card, if t ((leafCells n m j).equivFin.symm b).1 = false then
    lbD v m j ρ (Function.update t ((leafCells n m j).equivFin.symm b).1 true) else 0

theorem re_trace_cellBlk_nonneg (v : Fin n ≃ Fin n) (m : ℕ) {ρ : LatW} (hρ : ρ.PosSemidef)
    (s : Fin (n / m) → Bool) : 0 ≤ (cellBlk v m s ρ).trace.re := by
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  have e : (cellBlk v m s ρ).trace.re = (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s * ρ).trace.re :=
    re_trace_proj_mul_mul (hQ.patProj_mul_self s) ρ
  rw [e]
  exact Rqc.re_trace_mul_nonneg (hQ.posSemidef_patProj s) hρ

theorem lbD_nonneg (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (j : ℕ) {ρ : LatW} (hρ : ρ.PosDef) (s : Fin (n / m) → Bool) :
    0 ≤ lbD v m j ρ s := by
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  exact (isCondExp_leafPatCE (α := α) hq v hm hr hα j).Drel_block_nonneg (hQ.conjTranspose_patProj s)
    (hQ.patProj_mul_self s) (leafPatCE_patProj (α := α) hq v hm hr hα j s) (hQ.isCondExp_famPinch.posDef hρ)

theorem lbFree_nonneg (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (j : ℕ) {ρ : LatW} (hρ : ρ.PosDef) : 0 ≤ lbFree v m j ρ :=
  Finset.sum_nonneg fun s _ => lbD_nonneg hq v hm hr hα j hρ s

/-- The routed quantity is nonnegative. -/
theorem jq_nonneg (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) {ρ : LatW} (hρ : ρ.PosDef) (s : Fin (n / m) → Bool)
    {i : Fin (n / m)} (hs : s i = false) : 0 ≤ jq v m ρ s i := by
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  have hρt : (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ).PosDef := hQ.isCondExp_famPinch.posDef hρ
  have TD := transportData_cell (α := α) hq v hm hr i hα
  obtain ⟨R, hRh, hRR, hER, hRQ, hRQi, hRzi⟩ :=
    exists_cellRest_proj (q := q) (r := r) (r' := r') (α := α) v m hs
  have hA : PosDefOn (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s)
      (cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)) :=
    posDefOn_one_sub_of_posDef (hQ.conjTranspose_patProj s) (hQ.patProj_mul_self s) hρt
  have hB : PosDefOn (R * latQ (r + 1) (r' + 1) α (cellSites v m i))
      (cellBlk v m (Function.update s i true) (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)) := by
    rw [hRQi]
    exact posDefOn_one_sub_of_posDef (hQ.conjTranspose_patProj _) (hQ.patProj_mul_self _) hρt
  have hT := TD.posDefOn_transport hRh hRR hER hRQ hB
  rw [hRzi] at hT
  exact qjs_nonneg_of_posDefOn (hQ.conjTranspose_patProj s) (hQ.patProj_mul_self s) hA hT

/-- The released patterns at a leaf cell are among the patterns with a free leaf cell. -/
theorem lb_sum_update_le (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (j : ℕ) {ρ : LatW} (hρ : ρ.PosDef) {i : Fin (n / m)}
    (hi : i ∈ leafCells n m j) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin (n / m) → Bool => t i = false), lbD v m j ρ (Function.update t i true) ≤
      lbFree v m j ρ := by
  calc ∑ t ∈ Finset.univ.filter (fun t : Fin (n / m) → Bool => t i = false), lbD v m j ρ (Function.update t i true)
      = ∑ t ∈ Finset.univ.filter (fun t : Fin (n / m) → Bool => t i = true), lbD v m j ρ t := by
        refine Finset.sum_nbij' (fun t => Function.update t i true) (fun t => Function.update t i false)
          ?_ ?_ ?_ ?_ (fun _ _ => rfl)
        · intro t _
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, Function.update_self i true t⟩
        · intro t _
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, Function.update_self i false t⟩
        · intro t ht
          have hti : t i = false := (Finset.mem_filter.1 ht).2
          show Function.update (Function.update t i true) i false = t
          rw [Function.update_idem, Function.update_eq_self_iff]
          exact hti.symm
        · intro t ht
          have hti : t i = true := (Finset.mem_filter.1 ht).2
          show Function.update (Function.update t i false) i true = t
          rw [Function.update_idem, Function.update_eq_self_iff]
          exact hti.symm
    _ ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool => ∃ i ∈ leafCells n m j, s i = true),
          lbD v m j ρ s :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun t ht => Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨i, hi, (Finset.mem_filter.1 ht).2⟩⟩)
          (fun t _ _ => lbD_nonneg hq v hm hr hα j hρ t)
    _ = lbFree v m j ρ := rfl

theorem lbBt_eq (v : Fin n ≃ Fin n) (m j : ℕ) (Gc : SimpleGraph (Fin (n / m))) (S : ℕ) (ρ : LatW) :
    lbBt v m j Gc S ρ =
      (leafBadProj (cellQ (q := q) (r + 1) (r' + 1) α v m) Gc (leafCells n m j) S * ρ).trace.re := by
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  unfold lbBt leafBadProj
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun s _ => re_trace_proj_mul_mul (hQ.patProj_mul_self s) ρ

/-! ### `T1`: the pattern part -/

/-- `D(ρ̃ ‖ F^pat ρ̃)` is the sum of the pattern parts of the blocks. -/
theorem lb_T1_eq (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (j : ℕ) {ρ : LatW} (hρ : ρ.PosDef) :
    Drel (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)
        (leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)) =
      ∑ s, lbD v m j ρ s := by
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  have hP := hQ.isCondExp_famPinch
  have hρt : (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ).PosDef := hP.posDef hρ
  have e : (∑ s, patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s *
      famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ * patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s) =
      famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ :=
    (famPinch_apply _ _).symm.trans (hP.idem ρ)
  calc Drel (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)
        (leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ))
      = Drel (∑ s, patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s *
            famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ * patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s)
          (leafPatCE v m j (∑ s, patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s *
            famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ *
              patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s)) := by rw [e]
    _ = ∑ s, Drel (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s *
            famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ * patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s)
          (leafPatCE v m j (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s *
            famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ *
              patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s)) :=
        hQ.Drel_sum_patProj (isCondExp_leafPatCE (α := α) hq v hm hr hα j)
          (leafPatCE_cellQ (α := α) hq v hm hr hα j)
          hρt.isHermitian Finset.univ
    _ = ∑ s, lbD v m j ρ s := rfl

/-- **`T1`.** The patterns with a free leaf cell, the good fully paired ones (N2) and the bad ones (index bound). -/
theorem lb_T1_le (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) {k : ℕ} (hpk : (r + 1) + (r' + 1) ≤ k)
    (Gc : SimpleGraph (Fin (n / m))) (S : ℕ) {j : ℕ} (hj : j + 1 < n) {ρ : LatW} (hρ : ρ.PosDef) :
    ∑ s, lbD v m j ρ s ≤ lbFree v m j ρ +
      8 * (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k * (m + 1)))) * lbJ v m j Gc S ρ +
      4 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
          (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m))) *
        (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k * (m + 1)))) * lbFree v m j ρ +
      Real.log ((q : ℝ) ^ (4 * k * (m + 1))) * lbBt v m j Gc S ρ := by
  have hκ0 := (kappa_mem (r := r) (r' := r') hq hα).1
  have hlc : 0 ≤ Real.log ((q : ℝ) ^ (4 * k * (m + 1))) :=
    Real.log_nonneg (one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega)))
  have hK : 0 ≤ 10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k * (m + 1))) := by linarith
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (n / m), i₀ ∈ leafCells n m j :=
    ⟨⟨cellOf n m j, (cellOf_spec hm hr (show j < n by omega)).1⟩, mem_leafCells.2 ⟨hj, Or.inl rfl⟩⟩
  have hfp : ∀ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool => ¬∃ i ∈ leafCells n m j, s i = true),
      s i₀ = false := fun s hs =>
    Bool.eq_false_iff.2 fun h => (Finset.mem_filter.1 hs).2 ⟨i₀, hi₀, h⟩
  have hA1 : ∑ s ∈ (Finset.univ.filter (fun s : Fin (n / m) → Bool => ¬∃ i ∈ leafCells n m j, s i = true)).filter
      (fun s => ¬S ≤ (clusterOf Gc (leafCells n m j) (pairedSet s)).card), jq v m ρ s i₀ ≤ lbJ v m j Gc S ρ := by
    calc ∑ s ∈ (Finset.univ.filter (fun s : Fin (n / m) → Bool => ¬∃ i ∈ leafCells n m j, s i = true)).filter
          (fun s => ¬S ≤ (clusterOf Gc (leafCells n m j) (pairedSet s)).card), jq v m ρ s i₀
        ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool =>
            s i₀ = false ∧ (clusterOf Gc {i₀} (pairedSet s)).card < S), jq v m ρ s i₀ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun s hs => by
              obtain ⟨hs1, hs2⟩ := Finset.mem_filter.1 hs
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hfp s hs1,
                lt_of_le_of_lt (card_clusterOf_singleton_le Gc hi₀ _) (not_le.1 hs2)⟩)
            (fun s hs _ => jq_nonneg hq v hm hr hα hρ s (Finset.mem_filter.1 hs).2.1)
      _ ≤ ∑ i ∈ leafCells n m j, ∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool =>
            s i = false ∧ (clusterOf Gc {i} (pairedSet s)).card < S), jq v m ρ s i :=
          Finset.single_le_sum (f := fun i => ∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool =>
            s i = false ∧ (clusterOf Gc {i} (pairedSet s)).card < S), jq v m ρ s i)
            (fun i _ => Finset.sum_nonneg fun s hs => jq_nonneg hq v hm hr hα hρ s (Finset.mem_filter.1 hs).2.1)
            hi₀
      _ = lbJ v m j Gc S ρ := rfl
  have hA2 : ∑ s ∈ (Finset.univ.filter (fun s : Fin (n / m) → Bool => ¬∃ i ∈ leafCells n m j, s i = true)).filter
      (fun s => ¬S ≤ (clusterOf Gc (leafCells n m j) (pairedSet s)).card),
        lbD v m j ρ (Function.update s i₀ true) ≤ lbFree v m j ρ := by
    calc ∑ s ∈ (Finset.univ.filter (fun s : Fin (n / m) → Bool => ¬∃ i ∈ leafCells n m j, s i = true)).filter
          (fun s => ¬S ≤ (clusterOf Gc (leafCells n m j) (pairedSet s)).card),
            lbD v m j ρ (Function.update s i₀ true)
        ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin (n / m) → Bool => t i₀ = false),
            lbD v m j ρ (Function.update t i₀ true) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun s hs => Finset.mem_filter.2 ⟨Finset.mem_univ _, hfp s (Finset.mem_filter.1 hs).1⟩)
            (fun t _ _ => lbD_nonneg hq v hm hr hα j hρ _)
      _ ≤ lbFree v m j ρ := lb_sum_update_le hq v hm hr hα j hρ hi₀
  have hb : ∑ s ∈ (Finset.univ.filter (fun s : Fin (n / m) → Bool => ¬∃ i ∈ leafCells n m j, s i = true)).filter
      (fun s => S ≤ (clusterOf Gc (leafCells n m j) (pairedSet s)).card),
        Real.log ((q : ℝ) ^ (4 * k * (m + 1))) * (cellBlk v m s ρ).trace.re ≤
      Real.log ((q : ℝ) ^ (4 * k * (m + 1))) * lbBt v m j Gc S ρ := by
    calc ∑ s ∈ (Finset.univ.filter (fun s : Fin (n / m) → Bool => ¬∃ i ∈ leafCells n m j, s i = true)).filter
          (fun s => S ≤ (clusterOf Gc (leafCells n m j) (pairedSet s)).card),
            Real.log ((q : ℝ) ^ (4 * k * (m + 1))) * (cellBlk v m s ρ).trace.re
        = Real.log ((q : ℝ) ^ (4 * k * (m + 1))) *
            ∑ s ∈ (Finset.univ.filter (fun s : Fin (n / m) → Bool => ¬∃ i ∈ leafCells n m j, s i = true)).filter
              (fun s => S ≤ (clusterOf Gc (leafCells n m j) (pairedSet s)).card), (cellBlk v m s ρ).trace.re :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.log ((q : ℝ) ^ (4 * k * (m + 1))) *
            ∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool =>
              S ≤ (clusterOf Gc (leafCells n m j) (pairedSet s)).card), (cellBlk v m s ρ).trace.re :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (fun s hs => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hs).2⟩)
            (fun s _ _ => re_trace_cellBlk_nonneg v m hρ.posSemidef s)) hlc
      _ = Real.log ((q : ℝ) ^ (4 * k * (m + 1))) * lbBt v m j Gc S ρ := rfl
  have hnf : ∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool => ¬∃ i ∈ leafCells n m j, s i = true),
        lbD v m j ρ s ≤
      Real.log ((q : ℝ) ^ (4 * k * (m + 1))) * lbBt v m j Gc S ρ +
        (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k * (m + 1)))) *
          (8 * lbJ v m j Gc S ρ + 4 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
            (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m))) * lbFree v m j ρ) := by
    calc ∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool => ¬∃ i ∈ leafCells n m j, s i = true),
          lbD v m j ρ s
        ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool => ¬∃ i ∈ leafCells n m j, s i = true),
            (if S ≤ (clusterOf Gc (leafCells n m j) (pairedSet s)).card then
              Real.log ((q : ℝ) ^ (4 * k * (m + 1))) * (cellBlk v m s ρ).trace.re
            else (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k * (m + 1)))) *
              (8 * jq v m ρ s i₀ + 4 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
                (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m))) *
                  lbD v m j ρ (Function.update s i₀ true))) :=
          Finset.sum_le_sum fun s hs => by
            split_ifs
            · exact Drel_fullyPaired_le_log hq v hm hr hα hpk j hρ s
            · exact Drel_fullyPaired_le hq v hm hr hα hpk j hρ s hi₀ (hfp s hs)
      _ = ∑ s ∈ (Finset.univ.filter (fun s : Fin (n / m) → Bool => ¬∃ i ∈ leafCells n m j, s i = true)).filter
            (fun s => S ≤ (clusterOf Gc (leafCells n m j) (pairedSet s)).card),
              Real.log ((q : ℝ) ^ (4 * k * (m + 1))) * (cellBlk v m s ρ).trace.re +
          ∑ s ∈ (Finset.univ.filter (fun s : Fin (n / m) → Bool => ¬∃ i ∈ leafCells n m j, s i = true)).filter
            (fun s => ¬S ≤ (clusterOf Gc (leafCells n m j) (pairedSet s)).card),
              (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k * (m + 1)))) *
                (8 * jq v m ρ s i₀ + 4 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
                  (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m))) *
                    lbD v m j ρ (Function.update s i₀ true)) := Finset.sum_ite _ _
      _ = ∑ s ∈ (Finset.univ.filter (fun s : Fin (n / m) → Bool => ¬∃ i ∈ leafCells n m j, s i = true)).filter
            (fun s => S ≤ (clusterOf Gc (leafCells n m j) (pairedSet s)).card),
              Real.log ((q : ℝ) ^ (4 * k * (m + 1))) * (cellBlk v m s ρ).trace.re +
          (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k * (m + 1)))) *
            (8 * ∑ s ∈ (Finset.univ.filter
                (fun s : Fin (n / m) → Bool => ¬∃ i ∈ leafCells n m j, s i = true)).filter
                (fun s => ¬S ≤ (clusterOf Gc (leafCells n m j) (pairedSet s)).card), jq v m ρ s i₀ +
              4 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
                (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m))) *
                ∑ s ∈ (Finset.univ.filter
                  (fun s : Fin (n / m) → Bool => ¬∃ i ∈ leafCells n m j, s i = true)).filter
                  (fun s => ¬S ≤ (clusterOf Gc (leafCells n m j) (pairedSet s)).card),
                    lbD v m j ρ (Function.update s i₀ true)) := by
          congr 1
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := add_le_add hb (mul_le_mul_of_nonneg_left
          (by linarith [mul_le_mul_of_nonneg_left hA2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hκ0)]) hK)
  have hfree : ∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool => ∃ i ∈ leafCells n m j, s i = true),
      lbD v m j ρ s = lbFree v m j ρ := rfl
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun s : Fin (n / m) → Bool => ∃ i ∈ leafCells n m j, s i = true)]
  linarith [hnf, hfree]

/-! ### `T2`: the blocks of the outside patterns -/

/-- The projector of an outside pattern is fixed by the independent twirl of the leaf. -/
theorem latIndepCE_offProj (v : Fin n ≃ Fin n) (m j : ℕ) (y : Fin (n / m) → Bool) :
    latIndepCE (r + 1) (r' + 1) α (leafSites v m j)
        (patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y) =
      patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y := by
  refine (isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α (leafSites v m j)).map_patProj (fun c => ?_) y
  by_cases hc : c ∈ leafCells n m j
  · rw [offFam_of_mem hc, map_zero]
  · rw [offFam_of_not_mem hc, cellQ_apply]
    exact latIndepCE_latQ_of_disjoint (r + 1) (r' + 1) α (disjoint_leafSites_cellSites v m j hc)

/-- The projector of an outside pattern commutes with `F^pat ρ̃`. -/
theorem commute_offProj_leafPatCE (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (j : ℕ) (X : LatW) (y : Fin (n / m) → Bool) :
    Commute (patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y)
      (leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) X)) := by
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  rw [leafPatCE_famPinch hq v hm hr hα j X]
  refine (commute_patProj (fun c => ?_) y).symm
  by_cases hc : c ∈ leafCells n m j
  · rw [offFam_of_mem hc]
    exact Commute.zero_right _
  · rw [offFam_of_not_mem hc]
    exact (commute_of_mul_eq (mul_famPinch_comm hQ c _)).symm

/-- **The cell block of `F^pat X` at a combined pattern** is `R_y P^L_u a_u R_y`. -/
theorem lb_cellBlk_eq (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (j : ℕ) {y : Fin (n / m) → Bool}
    (hy : ∀ c ∈ leafCells n m j, y c = false) (u : Fin (leafCells n m j).card → Bool) (X : LatW) :
    cellBlk v m (lbComb (leafCells n m j) y u) (leafPatCE v m j X) =
      patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y *
          patProj (leafQ (q := q) (r := r) (r' := r') (α := α) v m j) u *
          patCoeff (latIndepCE (q := q) (r + 1) (r' + 1) α (leafSites v m j))
            (leafQ (q := q) (r := r) (r' := r') (α := α) v m j) u X *
        patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y := by
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  have h := patData_leaf (α := α) hq v hm hr hα j
  have hPe : patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (lbComb (leafCells n m j) y u) =
      patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y *
        patProj (leafQ (q := q) (r := r) (r' := r') (α := α) v m j) u :=
    (patProj_offFam_mul hQ (leafCells n m j) hy u).symm
  have hcRPL : Commute (patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y)
      (patProj (leafQ (q := q) (r := r) (r' := r') (α := α) v m j) u) :=
    commute_patProj (fun b => (commute_offFam_patProj hQ (leafCells n m j)
      ((leafCells n m j).equivFin.symm b).1 y).symm) u
  have hPτ : patProj (leafQ (q := q) (r := r) (r' := r') (α := α) v m j) u * leafPatCE v m j X =
      patProj (leafQ (q := q) (r := r) (r' := r') (α := α) v m j) u *
        patCoeff (latIndepCE (q := q) (r + 1) (r' + 1) α (leafSites v m j))
          (leafQ (q := q) (r := r) (r' := r') (α := α) v m j) u X :=
    h.patProj_mul_patCE u X
  unfold cellBlk
  rw [hPe]
  exact block_eq_aux hcRPL (h.commute_patCoeff u u X) (h.fam.patProj_mul_self u) hPτ

/-- **The transport of the released block** is `R_y P^L_u a_{u[b ↦ true]} R_y`. -/
theorem lb_transport_eq (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (j : ℕ) {y : Fin (n / m) → Bool}
    (hy : ∀ c ∈ leafCells n m j, y c = false) (u : Fin (leafCells n m j).card → Bool)
    {b : Fin (leafCells n m j).card} (hub : u b = false) (X : LatW) :
    cellTransport v m ((leafCells n m j).equivFin.symm b).1
        (cellBlk v m (Function.update (lbComb (leafCells n m j) y u) ((leafCells n m j).equivFin.symm b).1 true)
          (leafPatCE v m j X)) =
      patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y *
          patProj (leafQ (q := q) (r := r) (r' := r') (α := α) v m j) u *
          patCoeff (latIndepCE (q := q) (r + 1) (r' + 1) α (leafSites v m j))
            (leafQ (q := q) (r := r) (r' := r') (α := α) v m j) (Function.update u b true) X *
        patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y := by
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  have h := patData_leaf (α := α) hq v hm hr hα j
  have hRf := isProjFamily_offFam hQ (leafCells n m j)
  have hRR := hRf.patProj_mul_self y
  have hFR := latIndepCE_offProj (q := q) (r := r) (r' := r') (α := α) v m j y
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α (leafSites v m j)
  have hcomm : ∀ w : Fin (leafCells n m j).card → Bool,
      Commute (patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y)
        (patProj (leafQ (q := q) (r := r) (r' := r') (α := α) v m j) w) := fun w =>
    commute_patProj (fun b' => (commute_offFam_patProj hQ (leafCells n m j)
      ((leafCells n m j).equivFin.symm b').1 y).symm) w
  have hPe : ∀ w : Fin (leafCells n m j).card → Bool,
      patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (lbComb (leafCells n m j) y w) =
        patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y *
          patProj (leafQ (q := q) (r := r) (r' := r') (α := α) v m j) w := fun w =>
    (patProj_offFam_mul hQ (leafCells n m j) hy w).symm
  have hFa : latIndepCE (r + 1) (r' + 1) α (leafSites v m j)
      (patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y *
        patCoeff (latIndepCE (q := q) (r + 1) (r' + 1) α (leafSites v m j))
          (leafQ (q := q) (r := r) (r' := r') (α := α) v m j) (Function.update u b true) X *
        patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y) =
      patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y *
        patCoeff (latIndepCE (q := q) (r + 1) (r' + 1) α (leafSites v m j))
          (leafQ (q := q) (r := r) (r' := r') (α := α) v m j) (Function.update u b true) X *
        patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y := by
    rw [hF.map_mul_mul_of_fixed hFR hFR, h.E_patCoeff]
  have hs : lbComb (leafCells n m j) y u ((leafCells n m j).equivFin.symm b).1 = false := by
    rw [lbComb_equivFin]
    exact hub
  have e1 : cellBlk v m (Function.update (lbComb (leafCells n m j) y u) ((leafCells n m j).equivFin.symm b).1 true)
        (leafPatCE v m j X) =
      patProj (cellQ (q := q) (r + 1) (r' + 1) α v m)
          (Function.update (lbComb (leafCells n m j) y u) ((leafCells n m j).equivFin.symm b).1 true) *
        (patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y *
          patCoeff (latIndepCE (q := q) (r + 1) (r' + 1) α (leafSites v m j))
            (leafQ (q := q) (r := r) (r' := r') (α := α) v m j) (Function.update u b true) X *
          patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y) := by
    rw [← lbComb_update, lb_cellBlk_eq hq v hm hr hα j hy (Function.update u b true) X, hPe,
      mul_proj_mul_aux hRR (hcomm _)]
  rw [e1, cellTransport_mul_fixed_leaf hq v hm hr hα
    (cellSites_subset_leafSites v m j ((leafCells n m j).equivFin.symm b).2) _ hs hFa, hPe,
    mul_proj_mul_aux hRR (hcomm u)]

/-- `T2` is additive over the outside patterns. -/
theorem lb_T2_eq (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (j : ℕ) {ρ : LatW} (hρ : ρ.PosDef) :
    Drel (leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ))
        (latIndepCE (r + 1) (r' + 1) α (leafSites v m j)
          (leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ))) =
      ∑ y ∈ lbBase (leafCells n m j),
        Drel (patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y *
            leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) *
            patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y)
          (latIndepCE (r + 1) (r' + 1) α (leafSites v m j)
            (patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y *
              leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) *
              patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y)) := by
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α (leafSites v m j)
  have hRf := isProjFamily_offFam hQ (leafCells n m j)
  have hτ : (leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)).PosDef :=
    (isCondExp_leafPatCE (α := α) hq v hm hr hα j).posDef (hQ.isCondExp_famPinch.posDef hρ)
  have hsumR : ∑ y ∈ lbBase (leafCells n m j),
      patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y = 1 := by
    calc ∑ y ∈ lbBase (leafCells n m j),
          patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y
        = ∑ y ∈ lbBase (leafCells n m j), ∑ t ∈ lbFiber (leafCells n m j) y,
            patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) t :=
          Finset.sum_congr rfl fun y hy => (sum_patProj_lbFiber hQ (leafCells n m j) y (mem_lbBase.1 hy)).symm
      _ = ∑ t, patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) t := sum_lbFiber _ _
      _ = 1 := Rqc.sum_patProj _
  have hblk : ∀ y : Fin (n / m) → Bool,
      patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y *
          leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) *
          patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y =
        patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y *
          leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) := fun y => by
    rw [Matrix.mul_assoc, ← (commute_offProj_leafPatCE hq v hm hr hα j ρ y).eq, ← Matrix.mul_assoc,
      hRf.patProj_mul_self y]
  have hτsum : ∑ y ∈ lbBase (leafCells n m j),
      patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y *
          leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) *
          patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y =
        leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) := by
    calc ∑ y ∈ lbBase (leafCells n m j),
          patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y *
            leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) *
            patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y
        = ∑ y ∈ lbBase (leafCells n m j),
            patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y *
              leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) :=
          Finset.sum_congr rfl fun y _ => hblk y
      _ = (∑ y ∈ lbBase (leafCells n m j),
            patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y) *
              leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) :=
          (Finset.sum_mul _ _ _).symm
      _ = leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) := by
          rw [hsumR, Matrix.one_mul]
  calc Drel (leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ))
        (latIndepCE (r + 1) (r' + 1) α (leafSites v m j)
          (leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)))
      = Drel (∑ y ∈ lbBase (leafCells n m j),
            patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y *
              leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) *
              patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y)
          (latIndepCE (r + 1) (r' + 1) α (leafSites v m j) (∑ y ∈ lbBase (leafCells n m j),
            patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y *
              leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) *
              patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y)) := by
        rw [hτsum]
    _ = _ := hF.Drel_sum_of_orthogonal (lbBase (leafCells n m j))
        (fun y => patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y)
        (fun y => patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y *
          leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) *
          patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y)
        (fun y _ => hRf.patProj_mul_self y) (fun _ _ _ _ hne => hRf.patProj_mul_of_ne hne)
        (fun y _ => latIndepCE_offProj v m j y) (fun y _ => hRf.isHermitian_block y hτ.isHermitian)
        (fun y _ => proj_mul_block (hRf.patProj_mul_self y) _) (fun y _ => block_mul_proj (hRf.patProj_mul_self y) _)

/-- **One outside block of `T2`**: the two-point bound of the leaf with N1 for a good outside pattern, the log bound
for a bad one. -/
theorem lb_T2_block (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (Gc : SimpleGraph (Fin (n / m))) (S : ℕ) {j : ℕ}
    (hj : j + 1 < n) {ρ : LatW} (hρ : ρ.PosDef) {y : Fin (n / m) → Bool}
    (hy : ∀ c ∈ leafCells n m j, y c = false) :
    Drel (patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y *
          leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) *
          patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y)
        (latIndepCE (r + 1) (r' + 1) α (leafSites v m j)
          (patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y *
            leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) *
            patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y)) ≤
      if S ≤ (clusterOf Gc (leafCells n m j) (pairedSet y)).card then
        2 * Real.log (1 / ((q : ℝ) ^ (2 * (m + 1)))⁻¹) *
          ∑ t ∈ lbFiber (leafCells n m j) y, (cellBlk v m t ρ).trace.re
      else
        2 * (1 + 8 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) / ((q : ℝ) ^ (2 * (m + 1)))⁻¹)) /
            ((q : ℝ) ^ (2 * (m + 1)))⁻¹ *
          ∑ t ∈ lbFiber (leafCells n m j) y,
            (2 * lbPsi1 v m j ρ t +
              2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
                (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m)) * lbPsi2 v m j ρ t) := by
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  have hρt : (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ).PosDef := hQ.isCondExp_famPinch.posDef hρ
  have PB := priorBounds_leaf (α := α) hq v hm hr hα j hj
  have hM := card_leafCells hm hr hj
  have hRf := isProjFamily_offFam hQ (leafCells n m j)
  have hFR := latIndepCE_offProj (q := q) (r := r) (r' := r') (α := α) v m j y
  have hRQ : ∀ b, Commute (patProj (offFam (cellQ (q := q) (r + 1) (r' + 1) α v m) (leafCells n m j)) y)
      (leafQ (q := q) (r := r) (r' := r') (α := α) v m j b) := fun b =>
    (commute_offFam_patProj hQ (leafCells n m j) ((leafCells n m j).equivFin.symm b).1 y).symm
  split_ifs with hbad
  · refine (priorBounds_Drel_le_log_of_card PB hM (hRf.conjTranspose_patProj y) (hRf.patProj_mul_self y) hFR hRQ
      hρt).trans (le_of_eq ?_)
    congr 1
    rw [re_trace_proj_mul_mul (hRf.patProj_mul_self y) _, ← sum_patProj_lbFiber hQ (leafCells n m j) y hy,
      Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact (re_trace_proj_mul_mul (hQ.patProj_mul_self t) _).symm.trans
      (congrArg (fun Z => Z.trace.re) (cellBlk_famPinch v m t ρ))
  · have hC0 : (0 : ℝ) ≤ 2 * (1 + 8 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
        ((q : ℝ) ^ (2 * (m + 1)))⁻¹)) / ((q : ℝ) ^ (2 * (m + 1)))⁻¹ := by positivity
    have hsum : ∑ u : Fin (leafCells n m j).card → Bool,
        (2 * lbPsi1 v m j ρ (lbComb (leafCells n m j) y u) +
          2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
            (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m)) *
              lbPsi2 v m j ρ (lbComb (leafCells n m j) y u)) =
        ∑ t ∈ lbFiber (leafCells n m j) y,
          (2 * lbPsi1 v m j ρ t +
            2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
              (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m)) * lbPsi2 v m j ρ t) :=
      sum_lbComb (leafCells n m j) y (fun t => 2 * lbPsi1 v m j ρ t +
        2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
          (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m)) * lbPsi2 v m j ρ t)
    rw [← hsum]
    refine (priorBounds_Drel_le_of_card PB hM (hRf.conjTranspose_patProj y) (hRf.patProj_mul_self y) hFR hRQ
      hρt).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) hC0)
    unfold lbPsi1 lbPsi2
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [lbComb_equivFin]
    by_cases hub : u b = false
    · rw [ite_eq_left hub, ite_eq_left hub, ite_eq_left hub]
      calc _ = qjs (cellBlk v m (lbComb (leafCells n m j) y u)
              (leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)))
            (cellTransport v m ((leafCells n m j).equivFin.symm b).1
              (cellBlk v m (Function.update (lbComb (leafCells n m j) y u)
                ((leafCells n m j).equivFin.symm b).1 true)
                (leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)))) := by
            rw [lb_cellBlk_eq hq v hm hr hα j hy u, lb_transport_eq hq v hm hr hα j hy u hub]
        _ ≤ _ := qjs_tau_le hq v hm hr hα j hρ _ ((leafCells n m j).equivFin.symm b).2
            (by rw [lbComb_equivFin]; exact hub)
    · rw [ite_eq_right hub, ite_eq_right hub, ite_eq_right hub]
      simp

/-- The good outside patterns: their routed quantities at the leaf cells are good sources. -/
theorem lb_sum_psi1_le (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (Gc : SimpleGraph (Fin (n / m))) (S : ℕ) (j : ℕ) {ρ : LatW}
    (hρ : ρ.PosDef) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin (n / m) → Bool =>
        ¬S ≤ (clusterOf Gc (leafCells n m j) (pairedSet t)).card), lbPsi1 v m j ρ t ≤ lbJ v m j Gc S ρ := by
  calc ∑ t ∈ Finset.univ.filter (fun t : Fin (n / m) → Bool =>
          ¬S ≤ (clusterOf Gc (leafCells n m j) (pairedSet t)).card), lbPsi1 v m j ρ t
      = ∑ t ∈ Finset.univ.filter (fun t : Fin (n / m) → Bool =>
          ¬S ≤ (clusterOf Gc (leafCells n m j) (pairedSet t)).card),
            ∑ i ∈ leafCells n m j, (if t i = false then jq v m ρ t i else 0) :=
        Finset.sum_congr rfl fun t _ =>
          sum_finset_equivFin (leafCells n m j) (fun i => if t i = false then jq v m ρ t i else 0)
    _ = ∑ i ∈ leafCells n m j, ∑ t ∈ Finset.univ.filter (fun t : Fin (n / m) → Bool =>
          ¬S ≤ (clusterOf Gc (leafCells n m j) (pairedSet t)).card),
            (if t i = false then jq v m ρ t i else 0) := Finset.sum_comm
    _ = ∑ i ∈ leafCells n m j, ∑ t ∈ (Finset.univ.filter (fun t : Fin (n / m) → Bool =>
          ¬S ≤ (clusterOf Gc (leafCells n m j) (pairedSet t)).card)).filter (fun t => t i = false),
            jq v m ρ t i := Finset.sum_congr rfl fun i _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ i ∈ leafCells n m j, ∑ t ∈ Finset.univ.filter (fun t : Fin (n / m) → Bool =>
          t i = false ∧ (clusterOf Gc {i} (pairedSet t)).card < S), jq v m ρ t i :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum_of_subset_of_nonneg
          (fun t ht => by
            obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 ht
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ht2,
              lt_of_le_of_lt (card_clusterOf_singleton_le Gc hi _) (not_le.1 (Finset.mem_filter.1 ht1).2)⟩)
          (fun t ht _ => jq_nonneg hq v hm hr hα hρ t (Finset.mem_filter.1 ht).2.1)
    _ = lbJ v m j Gc S ρ := rfl

/-- The released pattern parts of the good outside patterns. -/
theorem lb_sum_psi2_le (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (Gc : SimpleGraph (Fin (n / m))) (S : ℕ) (j : ℕ) {ρ : LatW}
    (hρ : ρ.PosDef) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin (n / m) → Bool =>
        ¬S ≤ (clusterOf Gc (leafCells n m j) (pairedSet t)).card), lbPsi2 v m j ρ t ≤ 2 * lbFree v m j ρ := by
  have hpsi : ∀ t, 0 ≤ lbPsi2 v m j ρ t := fun t => by
    unfold lbPsi2
    exact Finset.sum_nonneg fun b _ => by
      split_ifs
      · exact lbD_nonneg hq v hm hr hα j hρ _
      · exact le_refl _
  calc ∑ t ∈ Finset.univ.filter (fun t : Fin (n / m) → Bool =>
          ¬S ≤ (clusterOf Gc (leafCells n m j) (pairedSet t)).card), lbPsi2 v m j ρ t
      ≤ ∑ t, lbPsi2 v m j ρ t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun t _ _ => hpsi t)
    _ = ∑ t, ∑ i ∈ leafCells n m j,
          (if t i = false then lbD v m j ρ (Function.update t i true) else 0) :=
        Finset.sum_congr rfl fun t _ => sum_finset_equivFin (leafCells n m j)
          (fun i => if t i = false then lbD v m j ρ (Function.update t i true) else 0)
    _ = ∑ i ∈ leafCells n m j, ∑ t,
          (if t i = false then lbD v m j ρ (Function.update t i true) else 0) := Finset.sum_comm
    _ = ∑ i ∈ leafCells n m j, ∑ t ∈ Finset.univ.filter (fun t : Fin (n / m) → Bool => t i = false),
          lbD v m j ρ (Function.update t i true) := Finset.sum_congr rfl fun i _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ _i ∈ leafCells n m j, lbFree v m j ρ :=
        Finset.sum_le_sum fun i hi => lb_sum_update_le hq v hm hr hα j hρ hi
    _ = ((leafCells n m j).card : ℝ) * lbFree v m j ρ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * lbFree v m j ρ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_leafCells_le (n := n) (m := m) j) (lbFree_nonneg hq v hm hr hα j hρ)

/-- **`T2`.** -/
theorem lb_T2_le (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (Gc : SimpleGraph (Fin (n / m))) (S : ℕ) {j : ℕ}
    (hj : j + 1 < n) {ρ : LatW} (hρ : ρ.PosDef) :
    Drel (leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ))
        (latIndepCE (r + 1) (r' + 1) α (leafSites v m j)
          (leafPatCE v m j (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ))) ≤
      2 * Real.log (1 / ((q : ℝ) ^ (2 * (m + 1)))⁻¹) * lbBt v m j Gc S ρ +
        2 * (1 + 8 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) / ((q : ℝ) ^ (2 * (m + 1)))⁻¹)) /
            ((q : ℝ) ^ (2 * (m + 1)))⁻¹ *
          (2 * lbJ v m j Gc S ρ +
            2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
              (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m)) * (2 * lbFree v m j ρ)) := by
  have hκ0 := (kappa_mem (r := r) (r' := r') hq hα).1
  have hC0 : (0 : ℝ) ≤ 2 * (1 + 8 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
      ((q : ℝ) ^ (2 * (m + 1)))⁻¹)) / ((q : ℝ) ^ (2 * (m + 1)))⁻¹ := by positivity
  have hP1 := lb_sum_psi1_le hq v hm hr hα Gc S j hρ
  have hP2 := lb_sum_psi2_le hq v hm hr hα Gc S j hρ
  rw [lb_T2_eq hq v hm hr hα j hρ]
  calc _ ≤ ∑ y ∈ lbBase (leafCells n m j),
        (if S ≤ (clusterOf Gc (leafCells n m j) (pairedSet y)).card then
          2 * Real.log (1 / ((q : ℝ) ^ (2 * (m + 1)))⁻¹) *
            ∑ t ∈ lbFiber (leafCells n m j) y, (cellBlk v m t ρ).trace.re
        else
          2 * (1 + 8 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) / ((q : ℝ) ^ (2 * (m + 1)))⁻¹)) /
              ((q : ℝ) ^ (2 * (m + 1)))⁻¹ *
            ∑ t ∈ lbFiber (leafCells n m j) y,
              (2 * lbPsi1 v m j ρ t +
                2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
                  (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m)) * lbPsi2 v m j ρ t)) :=
      Finset.sum_le_sum fun y hy => lb_T2_block hq v hm hr hα Gc S hj hρ (mem_lbBase.1 hy)
    _ = ∑ y ∈ lbBase (leafCells n m j), ∑ t ∈ lbFiber (leafCells n m j) y,
        (if S ≤ (clusterOf Gc (leafCells n m j) (pairedSet t)).card then
          2 * Real.log (1 / ((q : ℝ) ^ (2 * (m + 1)))⁻¹) * (cellBlk v m t ρ).trace.re
        else
          2 * (1 + 8 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) / ((q : ℝ) ^ (2 * (m + 1)))⁻¹)) /
              ((q : ℝ) ^ (2 * (m + 1)))⁻¹ *
            (2 * lbPsi1 v m j ρ t +
              2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
                (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m)) * lbPsi2 v m j ρ t)) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hb : S ≤ (clusterOf Gc (leafCells n m j) (pairedSet y)).card
      · rw [ite_eq_left hb, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [clusterOf_pairedSet_eq Gc _ (mem_lbFiber.1 ht), ite_eq_left hb]
      · rw [ite_eq_right hb, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [clusterOf_pairedSet_eq Gc _ (mem_lbFiber.1 ht), ite_eq_right hb]
    _ = ∑ t, (if S ≤ (clusterOf Gc (leafCells n m j) (pairedSet t)).card then
          2 * Real.log (1 / ((q : ℝ) ^ (2 * (m + 1)))⁻¹) * (cellBlk v m t ρ).trace.re
        else
          2 * (1 + 8 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) / ((q : ℝ) ^ (2 * (m + 1)))⁻¹)) /
              ((q : ℝ) ^ (2 * (m + 1)))⁻¹ *
            (2 * lbPsi1 v m j ρ t +
              2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
                (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m)) * lbPsi2 v m j ρ t)) :=
      sum_lbFiber _ _
    _ = ∑ t ∈ Finset.univ.filter (fun t : Fin (n / m) → Bool =>
          S ≤ (clusterOf Gc (leafCells n m j) (pairedSet t)).card),
            2 * Real.log (1 / ((q : ℝ) ^ (2 * (m + 1)))⁻¹) * (cellBlk v m t ρ).trace.re +
        ∑ t ∈ Finset.univ.filter (fun t : Fin (n / m) → Bool =>
          ¬S ≤ (clusterOf Gc (leafCells n m j) (pairedSet t)).card),
            2 * (1 + 8 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
                ((q : ℝ) ^ (2 * (m + 1)))⁻¹)) / ((q : ℝ) ^ (2 * (m + 1)))⁻¹ *
              (2 * lbPsi1 v m j ρ t +
                2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
                  (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m)) * lbPsi2 v m j ρ t) :=
      Finset.sum_ite _ _
    _ ≤ _ := by
      refine add_le_add (le_of_eq ?_) ?_
      · rw [← Finset.mul_sum]
        rfl
      · rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hP2 hκ0]) hC0

/-! ### The leaf bound -/

/-- **Leaf bound (Proposition L, M11).** For a leaf `j` with cells `L`, a graph `Gc` on the cells and a threshold
`S`: `D(ρ̃ ‖ F_L ρ̃) ≤ a₁ D(ρ ‖ E_L ρ) + a₂ Σ_{i ∈ L} Σ_{s : s i = false, |cluster of {i}| < S} j(s, i) +
b_L tr(B⁺ ρ)`, with `κ = x/(1 − x)`, `x = 2 P_r/q^{2m}`, `K₃ = 10 + (52/5) log q^{4k(m+1)}`,
`c_T2 = 2(1 + 8 x q^{2(m+1)}) q^{2(m+1)}`, `a₁ = 1 + 4κK₃ + 2κc_T2`, `a₂ = 8K₃ + 2c_T2`,
`b_L = log q^{4k(m+1)} + 4(m + 1) log q`. -/
theorem Drel_leaf_le (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) {k : ℕ} (hpk : (r + 1) + (r' + 1) ≤ k)
    (Gc : SimpleGraph (Fin (n / m))) (S : ℕ) (j : ℕ) (hj : j + 1 < n) {ρ : LatW} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    Drel (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)
        (latIndepCE (r + 1) (r' + 1) α (leafSites v m j) (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)) ≤
      (1 + 4 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
            (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m))) *
          (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k * (m + 1)))) +
        2 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
            (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m))) *
          (2 * (1 + 8 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) * (q : ℝ) ^ (2 * (m + 1)))) *
            (q : ℝ) ^ (2 * (m + 1)))) *
          Drel ρ (regionCE (r + 1) (r' + 1) α (leafSites v m j) ρ) +
        (8 * (10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k * (m + 1)))) +
          2 * (2 * (1 + 8 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) * (q : ℝ) ^ (2 * (m + 1)))) *
            (q : ℝ) ^ (2 * (m + 1)))) *
          ∑ i ∈ leafCells n m j, ∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool =>
            s i = false ∧ (clusterOf Gc {i} (pairedSet s)).card < S), jq v m ρ s i +
        (Real.log ((q : ℝ) ^ (4 * k * (m + 1))) + 4 * (m + 1) * Real.log q) *
          (leafBadProj (cellQ (q := q) (r + 1) (r' + 1) α v m) Gc (leafCells n m j) S * ρ).trace.re := by
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  have hρt : (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ).PosDef := hQ.isCondExp_famPinch.posDef hρ
  have e0 := Drel_leaf_eq hq v hm hr hα j hρt
  have e1 := lb_T1_eq hq v hm hr hα j hρ
  have h1 := lb_T1_le hq v hm hr hα hpk Gc S hj hρ
  have h2 := lb_T2_le hq v hm hr hα Gc S hj hρ
  have h3 : lbFree v m j ρ ≤ Drel ρ (regionCE (r + 1) (r' + 1) α (leafSites v m j) ρ) :=
    sum_free_Drel_leafPatCE_le hq v hm hr hα j hρ htr
  have hκ0 := (kappa_mem (r := r) (r' := r') hq hα).1
  have hlc : 0 ≤ Real.log ((q : ℝ) ^ (4 * k * (m + 1))) :=
    Real.log_nonneg (one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega)))
  have hK0 : 0 ≤ 10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k * (m + 1))) := by linarith
  have hC'0 : (0 : ℝ) ≤ 2 * (1 + 8 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) *
      (q : ℝ) ^ (2 * (m + 1)))) * (q : ℝ) ^ (2 * (m + 1)) := by positivity
  have hC : 2 * (1 + 8 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) / ((q : ℝ) ^ (2 * (m + 1)))⁻¹)) /
        ((q : ℝ) ^ (2 * (m + 1)))⁻¹ =
      2 * (1 + 8 * (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) * (q : ℝ) ^ (2 * (m + 1)))) *
        (q : ℝ) ^ (2 * (m + 1)) := by
    simp only [div_inv_eq_mul]
  have hlt : 2 * Real.log (1 / ((q : ℝ) ^ (2 * (m + 1)))⁻¹) = 4 * ((m : ℝ) + 1) * Real.log q := by
    rw [one_div, inv_inv, Real.log_pow]
    push_cast
    ring
  rw [hC, hlt, lbBt_eq] at h2
  rw [lbBt_eq] at h1
  have hJ : lbJ v m j Gc S ρ = ∑ i ∈ leafCells n m j, ∑ s ∈ Finset.univ.filter (fun s : Fin (n / m) → Bool =>
      s i = false ∧ (clusterOf Gc {i} (pairedSet s)).card < S), jq v m ρ s i := rfl
  rw [hJ] at h1 h2
  have h4 := mul_le_mul_of_nonneg_left h3
    (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hκ0) hK0)
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hκ0) hC'0))
  linarith [e0, e1, h1, h2, h3, h4]

end Cell

end StrongKDesign

end
