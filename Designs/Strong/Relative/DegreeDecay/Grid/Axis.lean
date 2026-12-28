import Designs.Strong.Relative.DegreeDecay.Grid.Geometry
import Designs.Strong.Relative.DegreeDecay.Proof

/-!
# Two layers along one axis of the grid

The two brickwork layers of an axis act on each line in that direction as two layers of a chain. `axisA E q t m c` is the
composition over all lines in direction `m` of the average over the gates of parity `c` and then over those of parity
`c + 1` on the line.

## Main results

* `foldl_layers_eq_axisA`: two layers of gates in direction `m`, one after the other, have the average `axisA`;
* `commute_rowP_axisA`: `axisA` commutes with the projections of the lines in direction `m` and of the `(m + 1)`-flats;
* **`sum_hsRe_sub_linesP_le`**: with `Y = axisA X`, the sum over the row copies `r` of `⟨Y, Y - Λ r Y⟩`, where `Λ r` is the
  product of the projections of the lines in direction `m`, is at most `K (‖X‖² - ‖Y‖²)`, `K = lineConst q C c t`. This
  adds up `sum_hsRe_sub_rowProj_line_le` over the lines.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign.GridDecay

open StrongDesign hiding Experiment embedGate
open Rqc Rqc.Weingarten
open PathGap (Op layerTwirlL slice siteL siteR)

/-! ## Compositions along lists -/

section Lists

variable {ι κ β : Type*}

theorem listComp_map (E : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (f : β → κ) (l : List β) :
    listComp E (l.map f) = listComp (fun i => E (f i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    refine LinearMap.ext fun X => ?_
    rw [List.map_cons, listComp_cons, listComp_cons, ih]

theorem listComp_flatMap (E : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (b : β → List κ) (l : List β) (X : Matrix ι ι ℂ) :
    listComp E (l.flatMap b) X = listComp (fun i => listComp E (b i)) l X := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons, PermSpaces.listComp_append, listComp_cons, ih]

/-- Two families one after the other, member by member. -/
theorem listComp_listComp {U V : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {l : List κ} (hl : l.Nodup)
    (h : ∀ i ∈ l, ∀ k ∈ l, i ≠ k → ∀ X, V i (U k X) = U k (V i X)) (X : Matrix ι ι ℂ) :
    listComp U l (listComp V l X) = listComp (fun i => U i ∘ₗ V i) l X := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi, hl'⟩ := List.nodup_cons.1 hl
    have h1 : ∀ Y, listComp U l (V i Y) = V i (listComp U l Y) := fun Y =>
      (comm_listComp (fun k hk => h i List.mem_cons_self k (List.mem_cons_of_mem i hk) fun h' => hi (h' ▸ hk)) Y).symm
    rw [listComp_cons, listComp_cons, listComp_cons, h1,
      ih hl' fun a ha b hb => h a (List.mem_cons_of_mem i ha) b (List.mem_cons_of_mem i hb), LinearMap.comp_apply]

variable [Fintype ι]

/-- A composition of maps that do not increase the Hilbert–Schmidt norm does not increase it. -/
theorem hsRe_listComp_le {E : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {l : List κ}
    (h : ∀ i ∈ l, ∀ X, hsRe (E i X) (E i X) ≤ hsRe X X) (X : Matrix ι ι ℂ) :
    hsRe (listComp E l X) (listComp E l X) ≤ hsRe X X := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [listComp_cons]
    exact (h i List.mem_cons_self _).trans (ih fun k hk => h k (List.mem_cons_of_mem i hk))

/-- **`1 - ∏ P ≤ ∑ (1 - P)`** for commuting projections. -/
theorem hsRe_sub_listComp_le {P : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {l : List κ}
    (hP : ∀ i ∈ l, IsHSProjection (P i)) (hc : ∀ i ∈ l, ∀ k ∈ l, ∀ X, P i (P k X) = P k (P i X)) (Y : Matrix ι ι ℂ) :
    hsRe Y (Y - listComp P l Y) ≤ (l.map fun i => hsRe Y (Y - P i Y)).sum := by
  induction l with
  | nil =>
    rw [List.map_nil, List.sum_nil, show listComp P [] Y = Y from rfl, sub_self]
    simp [hsRe]
  | cons i l ih =>
    have hP' : ∀ k ∈ l, IsHSProjection (P k) := fun k hk => hP k (List.mem_cons_of_mem i hk)
    have hc' : ∀ k ∈ l, ∀ m ∈ l, ∀ X, P k (P m X) = P m (P k X) := fun k hk m hm =>
      hc k (List.mem_cons_of_mem i hk) m (List.mem_cons_of_mem i hm)
    have hQ : IsHSProjection (listComp P l) := isHSProjection_listComp hP' hc'
    have hi := hP i List.mem_cons_self
    have hiQ : ∀ X, P i (listComp P l X) = listComp P l (P i X) :=
      comm_listComp fun k hk => hc i List.mem_cons_self k (List.mem_cons_of_mem i hk)
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = Y - listComp P l Y := ⟨_, rfl⟩
    have hQZ : listComp P l Z = 0 := by rw [hZ, map_sub, hQ.idem, sub_self]
    have h1 : hsRe (listComp P l Y) (P i Z) = 0 := by
      rw [hsRe_hsProjection_symm hQ, ← hiQ, hQZ, map_zero]
      simp [hsRe]
    have h2 : hsRe Y (P i Z) = hsRe Z (P i Z) := by
      nth_rewrite 2 [hZ]
      rw [hsRe_sub_left, h1, sub_zero]
    have h3 : hsRe Y (P i Z) ≤ hsRe Y (Y - listComp P l Y) := by
      rw [h2, hsRe_sub_proj hQ, ← hZ]
      exact hsRe_proj_le hi Z
    have h4 : Y - P i (listComp P l Y) = (Y - P i Y) + P i Z := by
      rw [hZ, map_sub]
      abel
    rw [List.map_cons, List.sum_cons, listComp_cons, h4, hsRe_add_right]
    exact add_le_add_right (h3.trans (ih hP' hc')) _

end Lists

/-! ## The gates of a line -/

section Gates

variable {n D L : ℕ} (E : Fin n ≃ (Fin D → Fin L))

/-- The line of `x` in direction `m`, as an embedding of a chain of `L` sites. -/
def lineEmb (m : Fin D) (x : Fin n) : Fin L ↪ Fin n where
  toFun b := E.symm (Function.update (E x) m b)
  inj' b b' h := by
    have h1 := congrFun (E.symm.injective h) m
    rwa [Function.update_self, Function.update_self] at h1

variable {E}

theorem lineEmb_self {m : Fin D} {x : Fin n} (b : Fin L) : E (lineEmb E m x b) m = b := by
  change E (E.symm (Function.update (E x) m b)) m = b
  rw [Equiv.apply_symm_apply, Function.update_self]

theorem lineEmb_of_ne {m : Fin D} {x : Fin n} (b : Fin L) {i : Fin D} (hi : i ≠ m) : E (lineEmb E m x b) i = E x i := by
  change E (E.symm (Function.update (E x) m b)) i = E x i
  rw [Equiv.apply_symm_apply, Function.update_of_ne hi]

theorem map_lineEmb (m : Fin D) (x : Fin n) : Finset.univ.map (lineEmb E m x) = line E m x := by
  ext k
  rw [Finset.mem_map, mem_line]
  constructor
  · rintro ⟨b, -, rfl⟩ i hi
    exact lineEmb_of_ne b hi
  · refine fun h => ⟨E k m, Finset.mem_univ _, E.injective (funext fun i => ?_)⟩
    by_cases hi : i = m
    · rw [hi, lineEmb_self]
    · rw [lineEmb_of_ne _ hi, h i hi]

variable (E)

/-- The gate on the sites with coordinates `i` and `i + 1` of a line. -/
def lineGate (m : Fin D) (x : Fin n) (i : Fin (L - 1)) : Edge n :=
  ⟨(lineEmb E m x (siteL i), lineEmb E m x (siteR i)), fun h =>
    PathGap.siteL_ne_siteR i ((lineEmb E m x).injective h)⟩

/-- The gates of parity `p` on a line. -/
def lineGates (m : Fin D) (x : Fin n) (p : ℕ) : List (Edge n) :=
  ((List.finRange (L - 1)).filter fun i => i.1 % 2 = p).map (lineGate E m x)

/-- One site in each line in direction `m`: the one with coordinate `m` equal to `0`. -/
def lineReps (m : Fin D) : List (Fin n) := (Finset.univ.filter fun x => (E x m).1 = 0).toList

variable {E}

theorem mem_lineReps {m : Fin D} {x : Fin n} : x ∈ lineReps E m ↔ (E x m).1 = 0 := by
  rw [lineReps, Finset.mem_toList, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ x)

theorem mem_linesOf_iff_reps {m : Fin D} {B : Finset (Fin n)} :
    B ∈ linesOf E m ↔ B ∈ (lineReps E m).map (line E m) := by
  rw [mem_linesOf, List.mem_map]
  constructor
  · rintro ⟨z, rfl⟩
    have hL : 0 < L := (E z m).pos
    refine ⟨lineEmb E m z ⟨0, hL⟩, mem_lineReps.2 (by rw [lineEmb_self]), line_eq_of_mem ?_⟩
    exact mem_line.2 fun i hi => lineEmb_of_ne _ hi
  · rintro ⟨x, -, hx⟩
    exact ⟨x, hx⟩

/-- The lines of two different representatives are disjoint. -/
theorem disjoint_line_of_ne {m : Fin D} {x y : Fin n} (hx : x ∈ lineReps E m) (hy : y ∈ lineReps E m) (h : x ≠ y) :
    Disjoint (line E m x) (line E m y) := by
  refine Finset.disjoint_left.2 fun k hk hk' => h (E.injective (funext fun i => ?_))
  by_cases hi : i = m
  · rw [hi]
    exact Fin.ext ((mem_lineReps.1 hx).trans (mem_lineReps.1 hy).symm)
  · rw [← mem_line.1 hk i hi, mem_line.1 hk' i hi]

/-- The two sites of a gate of a line are on the line and differ only in coordinate `m`. -/
theorem mem_lineGates {m : Fin D} {x : Fin n} {p : ℕ} {e : Edge n} (he : e ∈ lineGates E m x p) :
    e.1.1 ∈ line E m x ∧ e.1.2 ∈ line E m x ∧ ∀ i, i ≠ m → E e.1.1 i = E e.1.2 i := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  refine ⟨mem_line.2 fun k hk => lineEmb_of_ne _ hk, mem_line.2 fun k hk => lineEmb_of_ne _ hk, fun k hk => ?_⟩
  exact (lineEmb_of_ne _ hk).trans (lineEmb_of_ne _ hk).symm

end Gates

/-! ## The averages -/

section Averages

variable {n D L : ℕ} (E : Fin n ≃ (Fin D → Fin L)) (q t : ℕ)

/-- The average over the gates of parity `p` on a line. -/
def lineAvg (m : Fin D) (p : ℕ) (x : Fin n) : Op n q t →ₗ[ℂ] Op n q t :=
  listComp (PermSpaces.edgeT q t) (lineGates E m x p)

/-- The average over two layers on a line: first the gates of parity `c`, then those of parity `c + 1`. -/
def lineA (m : Fin D) (c : ℕ) (x : Fin n) : Op n q t →ₗ[ℂ] Op n q t :=
  lineAvg E q t m ((c + 1) % 2) x ∘ₗ lineAvg E q t m (c % 2) x

/-- The average over two layers in direction `m`: the composition of `lineA` over all lines. -/
def axisA (m : Fin D) (c : ℕ) : Op n q t →ₗ[ℂ] Op n q t := listComp (lineA E q t m c) (lineReps E m)

variable {E q t}

theorem slice_lineAvg (m : Fin D) (p : ℕ) (x : Fin n) (w : PathGap.OutPair (lineEmb E m x) t q) (X : Op n q t) :
    slice (lineEmb E m x) t w (lineAvg E q t m p x X) = layerTwirlL q t L p (slice (lineEmb E m x) t w X) := by
  rw [lineAvg, lineGates, listComp_map]
  exact map_listComp (slice (lineEmb E m x) t w) (fun i _ Y => slice_edgeT (lineEmb E m x) t rfl rfl w Y) X

theorem hsRe_edgeT_le (e : Edge n) (X : Op n q t) :
    hsRe (PermSpaces.edgeT q t e X) (PermSpaces.edgeT q t e X) ≤ hsRe X X :=
  (hsRe_proj_self (isHSProjection_edgeT e) X).trans_le (hsRe_proj_le (isHSProjection_edgeT e) X)

theorem hsRe_lineA_le (m : Fin D) (c : ℕ) (x : Fin n) (X : Op n q t) :
    hsRe (lineA E q t m c x X) (lineA E q t m c x X) ≤ hsRe X X :=
  (hsRe_listComp_le (fun e _ => hsRe_edgeT_le e) _).trans (hsRe_listComp_le (fun e _ => hsRe_edgeT_le e) X)

theorem hsRe_axisA_le (m : Fin D) (c : ℕ) (X : Op n q t) :
    hsRe (axisA E q t m c X) (axisA E q t m c X) ≤ hsRe X X :=
  hsRe_listComp_le (fun x _ => hsRe_lineA_le m c x) X

theorem isTraceless_listComp {κ : Type*} {F : κ → Op n q t →ₗ[ℂ] Op n q t} {l : List κ}
    (h : ∀ i ∈ l, ∀ X, IsTraceless X → IsTraceless (F i X)) {X : Op n q t} (hX : IsTraceless X) :
    IsTraceless (listComp F l X) := by
  induction l with
  | nil => exact hX
  | cons i l ih =>
    rw [listComp_cons]
    exact h i List.mem_cons_self _ (ih fun k hk => h k (List.mem_cons_of_mem i hk))

theorem isTraceless_axisA {m : Fin D} {c : ℕ} {X : Op n q t} (hX : IsTraceless X) :
    IsTraceless (axisA E q t m c X) := by
  have h : ∀ p x (Y : Op n q t), IsTraceless Y → IsTraceless (lineAvg E q t m p x Y) := fun p x Y hY =>
    isTraceless_listComp (F := PermSpaces.edgeT q t) (fun e _ Z hZ => isTraceless_foldl [e] hZ) hY
  have hA : ∀ x (Y : Op n q t), IsTraceless Y → IsTraceless (lineA E q t m c x Y) := fun x Y hY => by
    rw [lineA, LinearMap.comp_apply]
    exact h _ x _ (h _ x Y hY)
  exact isTraceless_listComp (F := lineA E q t m c) (fun x _ Y hY => hA x Y hY) hX

/-- The projection of a set of sites that contains with a site its whole line in direction `m` commutes with the averages
in direction `m`. -/
theorem rowProj_lineA_comm {m : Fin D} {B : Finset (Fin n)}
    (hB : ∀ k l, (∀ i, i ≠ m → E k i = E l i) → (k ∈ B ∧ l ∈ B) ∨ (k ∉ B ∧ l ∉ B)) (c : ℕ) (x : Fin n) (r : Fin t)
    (X : Op n q t) :
    rowProj (splitReg B q) r (lineA E q t m c x X) = lineA E q t m c x (rowProj (splitReg B q) r X) := by
  have h : ∀ p Y, rowProj (splitReg B q) r (lineAvg E q t m p x Y) = lineAvg E q t m p x (rowProj (splitReg B q) r Y) :=
    fun p Y => comm_listComp (fun e he Z => rowProj_edgeT_comm (hB _ _ (mem_lineGates he).2.2) r Z) Y
  rw [lineA, LinearMap.comp_apply, LinearMap.comp_apply, h, h]

theorem commute_rowP_axisA {m : Fin D} {B : Finset (Fin n)}
    (hB : ∀ k l, (∀ i, i ≠ m → E k i = E l i) → (k ∈ B ∧ l ∈ B) ∨ (k ∉ B ∧ l ∉ B)) (c : ℕ) (r : Fin t) :
    Commute (hsCLM (axisA E q t m c)) (rowP q r B) :=
  commute_hsCLM fun X => (comm_listComp (fun x _ Z => rowProj_lineA_comm hB c x r Z) X).symm

/-! ## The estimate for all lines -/

/-- The estimate of one line is not made worse by the averages on the other lines. -/
theorem hsRe_sub_rowProj_lineA_le {m : Fin D} (c : ℕ) (x y : Fin n) (r : Fin t) (Y : Op n q t) :
    hsRe (lineA E q t m c x Y) (lineA E q t m c x Y - rowProj (splitReg (line E m y) q) r (lineA E q t m c x Y)) ≤
      hsRe Y (Y - rowProj (splitReg (line E m y) q) r Y) := by
  have hP := isHSProjection_rowProj (splitReg (line E m y) q) r
  rw [hsRe_sub_proj hP, hsRe_sub_proj hP Y,
    rowProj_lineA_comm (fun k l h => line_edge (mem_linesOf.2 ⟨y, rfl⟩) h) c x r Y, ← map_sub]
  exact hsRe_lineA_le m c x _

theorem sum_lines_le {C c₀ : ℝ} (hq : 2 ≤ q) (hC : 0 ≤ C) (h : BrickworkDegreeDecay q C c₀) (hc : 2 * c₀ ≤ 1)
    (hL : 2 ≤ L) (ht : t ^ 2 ≤ q ^ L) (m : Fin D) (c : ℕ) (l : List (Fin n)) (X : Op n q t) :
    (l.map fun x => ∑ r, hsRe (listComp (lineA E q t m c) l X) (listComp (lineA E q t m c) l X -
        rowProj (splitReg (line E m x) q) r (listComp (lineA E q t m c) l X))).sum ≤
      lineConst q C c₀ t * (hsRe X X - hsRe (listComp (lineA E q t m c) l X) (listComp (lineA E q t m c) l X)) := by
  induction l with
  | nil =>
    rw [List.map_nil, List.sum_nil, show listComp (lineA E q t m c) [] X = X from rfl, sub_self, mul_zero]
  | cons x l ih =>
    obtain ⟨Y, hY⟩ : ∃ Y, Y = listComp (lineA E q t m c) l X := ⟨_, rfl⟩
    rw [← hY] at ih
    rw [List.map_cons, List.sum_cons, listComp_cons, ← hY]
    have h1 := sum_hsRe_sub_rowProj_line_le hq hC h hc hL ht c (lineEmb E m x) (A := lineA E q t m c x)
      (fun w Z => by rw [lineA, LinearMap.comp_apply, slice_lineAvg, slice_lineAvg]) Y
    rw [map_lineEmb] at h1
    have h2 : (l.map fun y => ∑ r, hsRe (lineA E q t m c x Y) (lineA E q t m c x Y -
        rowProj (splitReg (line E m y) q) r (lineA E q t m c x Y))).sum ≤
        (l.map fun y => ∑ r, hsRe Y (Y - rowProj (splitReg (line E m y) q) r Y)).sum :=
      List.sum_le_sum fun y _ => Finset.sum_le_sum fun r _ => hsRe_sub_rowProj_lineA_le c x y r Y
    refine (add_le_add h1 (h2.trans ih)).trans_eq ?_
    ring

theorem linesP_vecE (m : Fin D) (r : Fin t) (Y : Op n q t) :
    linesP E q r m (vecE Y) = vecE (listComp (fun B => rowProj (splitReg B q) r) (linesOf E m) Y) := by
  rw [← hsCLM_vecE, hsCLM_listComp]
  rfl

theorem sum_list_sum {κ : Type*} (l : List κ) (f : κ → Fin t → ℝ) :
    ∑ r, (l.map fun x => f x r).sum = (l.map fun x => ∑ r, f x r).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- **Two layers in direction `m`.** With `Y` the average of `X` over two layers in direction `m` and `Λ r` the product of
the projections of the lines in direction `m`, `∑ r, ‖Y - Λ r Y‖² ≤ K (‖X‖² - ‖Y‖²)`. -/
theorem sum_hsRe_sub_linesP_le {C c₀ : ℝ} (hq : 2 ≤ q) (hC : 0 ≤ C) (h : BrickworkDegreeDecay q C c₀)
    (hc : 2 * c₀ ≤ 1) (hL : 2 ≤ L) (ht : t ^ 2 ≤ q ^ L) (m : Fin D) (c : ℕ) (X : Op n q t) :
    ∑ r, ‖vecE (axisA E q t m c X) - linesP E q r m (vecE (axisA E q t m c X))‖ ^ 2 ≤
      lineConst q C c₀ t * (‖vecE X‖ ^ 2 - ‖vecE (axisA E q t m c X)‖ ^ 2) := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = axisA E q t m c X := ⟨_, rfl⟩
  have hproj : ∀ (r : Fin t), ∀ B ∈ linesOf E m, IsHSProjection (rowProj (splitReg B q) r) := fun r B _ =>
    isHSProjection_rowProj _ r
  have hcomm : ∀ (r : Fin t), ∀ B ∈ linesOf E m, ∀ B' ∈ linesOf E m, ∀ Z : Op n q t,
      rowProj (splitReg B q) r (rowProj (splitReg B' q) r Z) = rowProj (splitReg B' q) r (rowProj (splitReg B q) r Z) :=
    fun r B hB B' hB' Z => by
      rcases linesOf_eq_or_disjoint hB hB' with rfl | hd
      · rfl
      · exact rowProj_sites_comm hd r Z
  have h1 : ∀ r, ‖vecE Y - linesP E q r m (vecE Y)‖ ^ 2 ≤
      ((lineReps E m).map fun x => hsRe Y (Y - rowProj (splitReg (line E m x) q) r Y)).sum := fun r => by
    rw [linesP_vecE, ← map_sub, norm_sq_vecE, ← hsRe_sub_proj (isHSProjection_listComp (hproj r) (hcomm r)),
      listComp_eq_of_mem_iff (hproj r) (hcomm r) fun B => mem_linesOf_iff_reps]
    refine (hsRe_sub_listComp_le (fun B _ => isHSProjection_rowProj _ r)
      (fun B hB B' hB' => hcomm r B (mem_linesOf_iff_reps.2 hB) B' (mem_linesOf_iff_reps.2 hB')) Y).trans_eq ?_
    rw [List.map_map]
    rfl
  rw [← hY]
  refine (Finset.sum_le_sum fun r _ => h1 r).trans ?_
  rw [sum_list_sum, norm_sq_vecE, norm_sq_vecE, hY]
  exact sum_lines_le hq hC h hc hL ht m c (lineReps E m) X

/-! ## The layers of gates -/

/-- **Two layers of gates in direction `m`.** If the list `l₀` consists of the gates of parity `c` on all lines in
direction `m` and `l₁` of those of parity `c + 1`, and the gates in each list are disjoint, then the average over the
gates of `l₀` and then of `l₁` is `axisA`. -/
theorem foldl_layers_eq_axisA {m : Fin D} {c : ℕ} {l₀ l₁ : List (Edge n)}
    (h₀ : ∀ e, e ∈ l₀ ↔ ∃ x ∈ lineReps E m, e ∈ lineGates E m x (c % 2))
    (h₁ : ∀ e, e ∈ l₁ ↔ ∃ x ∈ lineReps E m, e ∈ lineGates E m x ((c + 1) % 2))
    (hd₀ : l₀.Pairwise fun e f => ¬ Touches e f) (hd₁ : l₁.Pairwise fun e f => ¬ Touches e f) (X : Op n q t) :
    l₁.foldl (fun Y e => edgeTwirlR q t e Y) (l₀.foldl (fun Y e => edgeTwirlR q t e Y) X) = axisA E q t m c X := by
  have hlayer : ∀ {l : List (Edge n)} {p : ℕ}, (∀ e, e ∈ l ↔ ∃ x ∈ lineReps E m, e ∈ lineGates E m x p) →
      (l.Pairwise fun e f => ¬ Touches e f) → ∀ Y : Op n q t,
        l.foldl (fun Y e => edgeTwirlR q t e Y) Y = listComp (lineAvg E q t m p) (lineReps E m) Y := by
    intro l p hl hd Y
    have hc := PermSpaces.comm_of_pairwise (q := q) (j := t) hd
    have h1 : l.foldl (fun Y e => edgeTwirlR q t e Y) Y = listComp (PermSpaces.edgeT q t) l Y :=
      foldl_eq_listComp hc Y
    rw [h1, listComp_eq_of_mem_iff (l' := (lineReps E m).flatMap fun x => lineGates E m x p)
      (fun e _ => isHSProjection_edgeT e) hc fun e => by rw [hl, List.mem_flatMap], listComp_flatMap]
    rfl
  rw [hlayer h₀ hd₀, hlayer h₁ hd₁]
  refine listComp_listComp (Finset.nodup_toList _) (fun x hx y hy hxy Y => ?_) X
  -- gates on different lines have no common site
  have hdisj := Finset.disjoint_left.1 (disjoint_line_of_ne hx hy hxy)
  refine comm_listComp (fun f hf Z => (comm_listComp (fun e he W => PermSpaces.edgeT_comm (fun htouch => ?_) W) Z).symm) Y
  obtain ⟨hf1, hf2, -⟩ := mem_lineGates hf
  obtain ⟨he1, he2, -⟩ := mem_lineGates he
  rcases htouch with h | h | h | h
  · exact hdisj he1 (h ▸ hf1)
  · exact hdisj he2 (h ▸ hf1)
  · exact hdisj he1 (h ▸ hf2)
  · exact hdisj he2 (h ▸ hf2)

end Averages

end StrongKDesign.GridDecay

end
