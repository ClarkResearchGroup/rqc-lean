import Designs.Model.ErrorStatement
import Designs.Model.TwoQueries.LightConeStatement
import Designs.TwoCopies.VoterReduction.Coins
import Results.Definitions.Laws

/-!
# Voter lemmas for one bounded block of sites

`ex q w D F` is the expectation of `F` of the set after the gate list `w` of the biased voter model runs from `D`.

## Main results

* `Shuf`, `ex_shuf`: swapping neighbouring gates on disjoint sites does not change the law; `shuf_layers`: running
  blocks on disjoint sites in parallel layers is such a rearrangement of running them one after another.
* `ex_le_of_outside`: a gate list inside `B` does not change the set outside `B`.
* `block_fill`: `k` copies of `N` sweeps of a list `T` that contains all edges needed to connect `B` fill `B` with
  probability at least `1 − q^{−2 |D ∩ B|} − (1 − η)^k`, `η` the chance that all coins of one copy win.
-/

open Finset

noncomputable section

namespace StrongKDesign.Chosen

open StrongDesign StrongDesign.Coins

variable {n q : ℕ}

/-! ## Rearranging gates on disjoint sites -/

/-- Lists that differ by swaps of neighbouring disjoint gates. -/
inductive Shuf : List (Edge n) → List (Edge n) → Prop
  | refl (l) : Shuf l l
  | trans {l₁ l₂ l₃} : Shuf l₁ l₂ → Shuf l₂ l₃ → Shuf l₁ l₃
  | cons (e) {l l'} : Shuf l l' → Shuf (e :: l) (e :: l')
  | swap {e f} (l) : GateDisjoint e f → Shuf (e :: f :: l) (f :: e :: l)

theorem GateDisjoint.symm {e f : Edge n} (h : GateDisjoint e f) : GateDisjoint f e :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

theorem Shuf.append_left (a : List (Edge n)) {l l' : List (Edge n)} (h : Shuf l l') : Shuf (a ++ l) (a ++ l') := by
  induction a with
  | nil => exact h
  | cons e a ih => exact .cons e ih

theorem Shuf.append_right {l l' : List (Edge n)} (h : Shuf l l') (b : List (Edge n)) : Shuf (l ++ b) (l' ++ b) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ ih ih' => exact .trans ih ih'
  | cons e _ ih => exact .cons e ih
  | swap l h => exact .swap _ h

theorem Shuf.append {a a' b b' : List (Edge n)} (h : Shuf a a') (h' : Shuf b b') : Shuf (a ++ b) (a' ++ b') :=
  .trans (h.append_right b) (h'.append_left a')

theorem Shuf.reverse {l l' : List (Edge n)} (h : Shuf l l') : Shuf l.reverse l'.reverse := by
  induction h with
  | refl => exact .refl _
  | trans _ _ ih ih' => exact .trans ih ih'
  | cons e _ ih =>
    rw [List.reverse_cons, List.reverse_cons]
    exact ih.append_right _
  | @swap e f l h =>
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    exact Shuf.append_left _ (.swap _ (GateDisjoint.symm h))

theorem Shuf.flatten_replicate {l l' : List (Edge n)} (h : Shuf l l') (t : ℕ) :
    Shuf (List.replicate t l).flatten (List.replicate t l').flatten := by
  induction t with
  | zero => exact .refl _
  | succ t ih =>
    rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, List.flatten_cons]
    exact h.append ih

theorem step_comm {e f : Edge n} (h : GateDisjoint e f) (V : Finset (Fin n)) (β γ : Bool) :
    step (step V e β) f γ = step (step V f γ) e β := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hf : IsConflict (step V e β) f ↔ IsConflict V f := by
    unfold IsConflict
    rw [mem_step_iff β (Or.inr ⟨h1.symm, h3.symm⟩), mem_step_iff β (Or.inr ⟨h2.symm, h4.symm⟩)]
  have he : IsConflict (step V f γ) e ↔ IsConflict V e := by
    unfold IsConflict
    rw [mem_step_iff γ (Or.inr ⟨h1, h2⟩), mem_step_iff γ (Or.inr ⟨h3, h4⟩)]
  ext x
  by_cases hxe : x = e.1.1 ∨ x = e.1.2
  · have hxf : x ≠ f.1.1 ∧ x ≠ f.1.2 := by
      rcases hxe with rfl | rfl
      exacts [⟨h1, h2⟩, ⟨h3, h4⟩]
    rw [mem_step_iff γ (Or.inr hxf)]
    by_cases hc : IsConflict V e
    · have hc' := he.2 hc
      cases β
      · rw [step_false hc, step_false hc']
        rcases hxe with rfl | rfl <;> simp
      · rw [step_true hc, step_true hc']
        rcases hxe with rfl | rfl <;> simp
    · rw [step_of_not_conflict hc, step_of_not_conflict (mt he.1 hc), mem_step_iff γ (Or.inr hxf)]
  · rw [not_or] at hxe
    rw [mem_step_iff β (Or.inr hxe)]
    by_cases hc : IsConflict V f
    · have hc' := hf.2 hc
      by_cases hxf : x = f.1.1 ∨ x = f.1.2
      · cases γ
        · rw [step_false hc, step_false hc']
          rcases hxf with rfl | rfl <;> simp
        · rw [step_true hc, step_true hc']
          rcases hxf with rfl | rfl <;> simp
      · rw [not_or] at hxf
        rw [mem_step_iff γ (Or.inr hxf), mem_step_iff γ (Or.inr hxf), mem_step_iff β (Or.inr hxe)]
    · rw [step_of_not_conflict hc, step_of_not_conflict (mt hf.1 hc), mem_step_iff β (Or.inr hxe)]

theorem ex_shuf {l l' : List (Edge n)} (h : Shuf l l') :
    ∀ (V : Finset (Fin n)) (F : Finset (Fin n) → ℝ), ex q l V F = ex q l' V F := by
  induction h with
  | refl => intros; rfl
  | trans _ _ ih ih' => intro V F; rw [ih, ih']
  | cons e _ ih => intro V F; simp only [ex_cons, ih]
  | swap l h =>
    intro V F
    simp only [ex_cons, step_comm h]
    ring

/-- A gate that is disjoint from every gate of `a` moves past `a`. -/
theorem shuf_middle (e : Edge n) (a b : List (Edge n)) (h : ∀ f ∈ a, GateDisjoint f e) :
    Shuf (a ++ e :: b) (e :: (a ++ b)) := by
  induction a with
  | nil => exact .refl _
  | cons f a ih =>
    exact .trans (.cons f (ih fun g hg => h g (List.mem_cons_of_mem _ hg))) (.swap _ (h f (by simp)))

theorem shuf_comm_blocks (a b c : List (Edge n)) (h : ∀ f ∈ a, ∀ e ∈ b, GateDisjoint f e) :
    Shuf (a ++ (b ++ c)) (b ++ (a ++ c)) := by
  induction b with
  | nil => exact .refl _
  | cons e b ih =>
    exact .trans (shuf_middle e a (b ++ c) fun f hf => h f hf e (by simp))
      (.cons e (ih fun f hf g hg => h f hf g (List.mem_cons_of_mem _ hg)))

/-- Two gate lists on disjoint sites. -/
def Apart (a b : List (Edge n)) : Prop := ∀ e ∈ a, ∀ f ∈ b, GateDisjoint e f

theorem shuf_heads (Ws : List (List (Edge n))) (h : Ws.Pairwise Apart) :
    Shuf (Ws.filterMap (·[0]?) ++ (Ws.map List.tail).flatten) Ws.flatten := by
  induction Ws with
  | nil => exact .refl _
  | cons w Ws ih =>
    rw [List.pairwise_cons] at h
    cases w with
    | nil => simpa using ih h.2
    | cons e w =>
      simp only [List.filterMap_cons, List.length_cons, Nat.zero_lt_succ, getElem?_pos, List.getElem_cons_zero,
        List.map_cons, List.tail_cons, List.flatten_cons, List.cons_append]
      refine .cons e (.trans (shuf_comm_blocks _ _ _ ?_) ((ih h.2).append_left w))
      intro f hf g hg
      obtain ⟨u, hu, huf⟩ := List.mem_filterMap.1 hf
      exact GateDisjoint.symm (h.1 u hu g (List.mem_cons_of_mem _ hg) f (List.mem_of_getElem? huf))

/-- The `j`-th layer takes the `j`-th gate of every block. -/
def layers (h : ℕ) (Ws : List (List (Edge n))) : List (List (Edge n)) :=
  (List.range h).map fun j => Ws.filterMap (·[j]?)

theorem shuf_layers (h : ℕ) (Ws : List (List (Edge n))) (hp : Ws.Pairwise Apart) (hl : ∀ w ∈ Ws, w.length ≤ h) :
    Shuf (layers h Ws).flatten Ws.flatten := by
  induction h generalizing Ws with
  | zero =>
    have : Ws.flatten = [] := by
      rw [List.flatten_eq_nil_iff]
      intro w hw
      exact List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (hl w hw))
    rw [this]; exact .refl _
  | succ h ih =>
    have e : layers (h + 1) Ws = Ws.filterMap (·[0]?) :: layers h (Ws.map List.tail) := by
      unfold layers
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      rw [Function.comp_apply, List.filterMap_map]
      exact List.filterMap_congr fun w _ => by simp
    rw [e, List.flatten_cons]
    refine .trans (Shuf.append_left _ (ih _ ?_ ?_)) (shuf_heads Ws hp)
    · rw [List.pairwise_map]
      exact hp.imp fun h e he f hf => h e (List.mem_of_mem_tail he) f (List.mem_of_mem_tail hf)
    · intro w hw
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
      have := hl u hu
      simp only [List.length_tail]; omega

theorem mem_layers_flatten {h : ℕ} {Ws : List (List (Edge n))} (hl : ∀ w ∈ Ws, w.length ≤ h) {e : Edge n} :
    e ∈ (layers h Ws).flatten ↔ ∃ w ∈ Ws, e ∈ w := by
  simp only [layers, List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨j, _, rfl⟩, he⟩
    obtain ⟨w, hw, hwe⟩ := List.mem_filterMap.1 he
    exact ⟨w, hw, List.mem_of_getElem? hwe⟩
  · rintro ⟨w, hw, he⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 he
    exact ⟨_, ⟨j, lt_of_lt_of_le hj (hl w hw), rfl⟩, List.mem_filterMap.2 ⟨w, hw, List.getElem?_eq_getElem hj⟩⟩

theorem pairwise_layer {h : ℕ} {Ws : List (List (Edge n))} (hp : Ws.Pairwise Apart) :
    ∀ M ∈ layers h Ws, M.Pairwise GateDisjoint := by
  intro M hM
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hM
  rw [List.pairwise_filterMap]
  exact hp.imp fun h e he f hf => h e (List.mem_of_getElem? he) f (List.mem_of_getElem? hf)

/-! ## Gates inside a block -/

/-- All gates of `w` lie inside `B`. -/
def InB (B : Finset (Fin n)) (w : List (Edge n)) : Prop := ∀ e ∈ w, e.1.1 ∈ B ∧ e.1.2 ∈ B

theorem step_outside {B : Finset (Fin n)} {e : Edge n} (h1 : e.1.1 ∈ B) (h2 : e.1.2 ∈ B) (D : Finset (Fin n))
    (β : Bool) {x : Fin n} (hx : x ∉ B) : x ∈ step D e β ↔ x ∈ D :=
  mem_step_iff β (Or.inr ⟨fun h => hx (h ▸ h1), fun h => hx (h ▸ h2)⟩)

/-- It is enough to compare two functions on the sets that agree with the start outside the block. -/
theorem ex_le_of_outside {B : Finset (Fin n)} {w : List (Edge n)} (hw : InB B w) (D : Finset (Fin n))
    {F G : Finset (Fin n) → ℝ} (h : ∀ D', (∀ x ∉ B, x ∈ D' ↔ x ∈ D) → F D' ≤ G D') :
    ex q w D F ≤ ex q w D G := by
  induction w generalizing D with
  | nil => exact h D fun _ _ => Iff.rfl
  | cons e w ih =>
    have he := hw e (by simp)
    have key : ∀ β, ex q w (step D e β) F ≤ ex q w (step D e β) G := fun β =>
      ih (fun f hf => hw f (List.mem_cons_of_mem _ hf)) _ fun D' hD' =>
        h D' fun x hx => (hD' x hx).trans (step_outside he.1 he.2 D β hx)
    simp only [ex_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (key _) (coefP_nonneg q))
      (mul_le_mul_of_nonneg_left (key _) (one_sub_coefP_nonneg q))

theorem step_of_full {B : Finset (Fin n)} {e : Edge n} (h1 : e.1.1 ∈ B) (h2 : e.1.2 ∈ B) {D : Finset (Fin n)}
    (h : B ⊆ D) (β : Bool) : step D e β = D :=
  step_of_not_conflict (by unfold IsConflict; simp [h h1, h h2]) β

theorem step_of_empty {B : Finset (Fin n)} {e : Edge n} (h1 : e.1.1 ∈ B) (h2 : e.1.2 ∈ B) {D : Finset (Fin n)}
    (h : Disjoint D B) (β : Bool) : step D e β = D := by
  have ha : e.1.1 ∉ D := fun hm => disjoint_left.1 h hm h1
  have hb : e.1.2 ∉ D := fun hm => disjoint_left.1 h hm h2
  exact step_of_not_conflict (by unfold IsConflict; simp [ha, hb]) β

/-- Indicator that the block is neither empty nor full. -/
def unf (B D : Finset (Fin n)) : ℝ := if Disjoint D B ∨ B ⊆ D then 0 else 1

theorem unf_nonneg (B D : Finset (Fin n)) : 0 ≤ unf B D := by
  unfold unf; split_ifs <;> norm_num

theorem unf_le_one (B D : Finset (Fin n)) : unf B D ≤ 1 := by
  unfold unf; split_ifs <;> norm_num

theorem ex_of_settled {B : Finset (Fin n)} {w : List (Edge n)} (hw : InB B w) {D : Finset (Fin n)}
    (h : Disjoint D B ∨ B ⊆ D) (F : Finset (Fin n) → ℝ) : ex q w D F = F D := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    have he := hw e (by simp)
    have hs : ∀ β, step D e β = D := fun β =>
      h.elim (fun h => step_of_empty he.1 he.2 h β) (fun h => step_of_full he.1 he.2 h β)
    rw [ex_cons, hs, hs, ih fun f hf => hw f (List.mem_cons_of_mem _ hf)]
    ring

/-! ## Filling a block -/

/-- The set when every coin wins. -/
def grow (w : List (Edge n)) (D : Finset (Fin n)) : Finset (Fin n) := w.foldl (fun V e => step V e true) D

theorem subset_step_true (V : Finset (Fin n)) (e : Edge n) : V ⊆ step V e true := by
  by_cases h : IsConflict V e
  · rw [step_true h]
    exact (subset_insert _ _).trans (subset_insert _ _)
  · rw [step_of_not_conflict h]

theorem subset_grow (w : List (Edge n)) (D : Finset (Fin n)) : D ⊆ grow w D := by
  induction w generalizing D with
  | nil => exact Subset.rfl
  | cons e w ih => exact (subset_step_true D e).trans (ih _)

theorem grow_append (a b : List (Edge n)) (D : Finset (Fin n)) : grow (a ++ b) D = grow b (grow a D) :=
  List.foldl_append

theorem pow_grow_le (w : List (Edge n)) (D : Finset (Fin n)) {F : Finset (Fin n) → ℝ}
    (hF : ∀ E, 0 ≤ F E) : coefP q ^ w.length * F (grow w D) ≤ ex q w D F := by
  induction w generalizing D with
  | nil => simp [grow]
  | cons e w ih =>
    have h0 : 0 ≤ (1 - coefP q) * ex q w (step D e false) F :=
      mul_nonneg (one_sub_coefP_nonneg q) (ex_nonneg _ _ _ hF)
    have h1 := mul_le_mul_of_nonneg_left (ih (step D e true)) (coefP_nonneg q)
    rw [ex_cons, List.length_cons, pow_succ', mul_assoc]
    exact h1.trans (le_add_of_nonneg_right h0)

/-- `T` connects `B`: every set that splits `B` has a conflict among the gates of `T`. -/
def Spans (T : List (Edge n)) (B : Finset (Fin n)) : Prop :=
  ∀ D : Finset (Fin n), ¬ Disjoint D B → ¬ B ⊆ D → ∃ e ∈ T, IsConflict D e

/-- One sweep with winning coins adds a site of `B`, unless `B` is full. -/
theorem card_grow_sweep {B : Finset (Fin n)} {T : List (Edge n)} (hT : InB B T) (hs : Spans T B)
    {D : Finset (Fin n)} (h0 : ¬ Disjoint D B) (h1 : ¬ B ⊆ D) : (D ∩ B).card < (grow T D ∩ B).card := by
  refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_inter_right (subset_grow T D), fun heq => ?_⟩)
  obtain ⟨e, he, hc⟩ := hs D h0 h1
  obtain ⟨a, b, rfl⟩ := List.append_of_mem he
  have heB := hT e he
  set V := grow a D with hV
  have hsub : grow a D ⊆ grow (a ++ e :: b) D := by
    rw [grow_append]; exact subset_grow _ _
  have hVB : ∀ x ∈ B, x ∈ V → x ∈ D := fun x hx hxV => by
    have : x ∈ grow (a ++ e :: b) D ∩ B := mem_inter.2 ⟨hsub hxV, hx⟩
    rw [← heq] at this
    exact (mem_inter.1 this).1
  have hVe : ∀ x ∈ B, (x ∈ V ↔ x ∈ D) := fun x hx => ⟨hVB x hx, fun h => subset_grow a D h⟩
  have hcV : IsConflict V e := by
    unfold IsConflict at hc ⊢
    rwa [hVe _ heB.1, hVe _ heB.2]
  have hboth : e.1.1 ∈ grow (a ++ e :: b) D ∧ e.1.2 ∈ grow (a ++ e :: b) D := by
    have h2 : grow (a ++ e :: b) D = grow b (step V e true) := by
      rw [grow_append]; rfl
    rw [h2, step_true hcV]
    exact ⟨subset_grow _ _ (mem_insert_self _ _), subset_grow _ _ (mem_insert_of_mem (mem_insert_self _ _))⟩
  have h3 : e.1.1 ∈ D ∧ e.1.2 ∈ D := by
    have e1 : e.1.1 ∈ grow (a ++ e :: b) D ∩ B := mem_inter.2 ⟨hboth.1, heB.1⟩
    have e2 : e.1.2 ∈ grow (a ++ e :: b) D ∩ B := mem_inter.2 ⟨hboth.2, heB.2⟩
    rw [← heq] at e1 e2
    exact ⟨(mem_inter.1 e1).1, (mem_inter.1 e2).1⟩
  rcases hc with ⟨_, h⟩ | ⟨h, _⟩
  exacts [h h3.2, h h3.1]

/-- `m` sweeps. -/
def sweeps (m : ℕ) (T : List (Edge n)) : List (Edge n) := (List.replicate m T).flatten

theorem inB_flatten_replicate {B : Finset (Fin n)} {w : List (Edge n)} (h : InB B w) (k : ℕ) :
    InB B (List.replicate k w).flatten := by
  intro e he
  obtain ⟨l, hl, hel⟩ := List.mem_flatten.1 he
  rw [(List.mem_replicate.1 hl).2] at hel
  exact h e hel

theorem grow_sweeps_full {B : Finset (Fin n)} {T : List (Edge n)} (hT : InB B T) (hs : Spans T B)
    {D : Finset (Fin n)} (h0 : ¬ Disjoint D B) {m : ℕ} (hm : B.card ≤ m) : B ⊆ grow (sweeps m T) D := by
  have key : ∀ m, B ⊆ grow (sweeps m T) D ∨ m + 1 ≤ (grow (sweeps m T) D ∩ B).card := by
    intro m
    induction m with
    | zero =>
      refine Or.inr ?_
      obtain ⟨x, hxD, hxB⟩ := not_disjoint_iff.1 h0
      exact card_pos.2 ⟨x, mem_inter.2 ⟨hxD, hxB⟩⟩
    | succ m ih =>
      have e : grow (sweeps (m + 1) T) D = grow T (grow (sweeps m T) D) := by
        unfold sweeps
        rw [List.replicate_succ', List.flatten_append, grow_append, List.flatten_singleton]
      rw [e]
      by_cases hf : B ⊆ grow (sweeps m T) D
      · exact Or.inl (hf.trans (subset_grow _ _))
      refine Or.inr ?_
      have hne : ¬ Disjoint (grow (sweeps m T) D) B := fun h =>
        h0 (h.mono_left (subset_grow _ _))
      have := card_grow_sweep hT hs hne hf
      have := ih.resolve_left hf
      omega
  rcases key m with h | h
  · exact h
  · have h1 : (grow (sweeps m T) D ∩ B).card ≤ B.card := card_le_card inter_subset_right
    omega

/-- One copy of `N` sweeps leaves a split block split with probability at most `1 − p^{|U|}`. -/
theorem ex_unf_one {B : Finset (Fin n)} {T : List (Edge n)} (hT : InB B T) (hs : Spans T B)
    {N : ℕ} (hN : B.card ≤ N) {len : ℕ} (hlen : (sweeps N T).length ≤ len) (D : Finset (Fin n)) :
    ex q (sweeps N T) D (unf B) ≤ (1 - coefP q ^ len) * unf B D := by
  have hU : InB B (sweeps N T) := inB_flatten_replicate hT N
  by_cases hD : Disjoint D B ∨ B ⊆ D
  · rw [ex_of_settled hU hD]; simp [unf, hD]
  rw [not_or] at hD
  have hfull : B ⊆ grow (sweeps N T) D := grow_sweeps_full hT hs hD.1 hN
  have h := pow_grow_le (q := q) (sweeps N T) D (F := fun E => 1 - unf B E) fun E => sub_nonneg.2 (unf_le_one B E)
  have e1 : unf B (grow (sweeps N T) D) = 0 := by simp [unf, hfull]
  have e2 : ex q (sweeps N T) D (fun E => 1 - unf B E) = 1 - ex q (sweeps N T) D (unf B) := by
    have := ex_add q (sweeps N T) D (fun E => 1 - unf B E) (unf B)
    simp only [sub_add_cancel, ex_const] at this
    linarith
  rw [e1, sub_zero, mul_one, e2] at h
  have h3 : coefP q ^ len ≤ coefP q ^ (sweeps N T).length :=
    pow_le_pow_of_le_one (coefP_nonneg q) (coefP_le_one q) hlen
  have e3 : unf B D = 1 := by simp [unf, hD.1, hD.2]
  rw [e3, mul_one]
  linarith

theorem ex_unf_iter {B : Finset (Fin n)} {T : List (Edge n)} (hT : InB B T) (hs : Spans T B)
    {N : ℕ} (hN : B.card ≤ N) {len : ℕ} (hlen : (sweeps N T).length ≤ len) (k : ℕ) (D : Finset (Fin n)) :
    ex q (List.replicate k (sweeps N T)).flatten D (unf B) ≤ (1 - coefP q ^ len) ^ k * unf B D := by
  have h0 : 0 ≤ 1 - coefP q ^ len := sub_nonneg.2 (pow_le_one₀ (coefP_nonneg q) (coefP_le_one q))
  induction k generalizing D with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, ex_append]
    refine (ex_mono _ _ _ ih).trans ?_
    rw [ex_smul, pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ex_unf_one hT hs hN hlen D) (pow_nonneg h0 _)

/-! ## The martingale -/

/-- `q^{−2 |D ∩ B|}`. -/
def mg (q : ℕ) (B D : Finset (Fin n)) : ℝ := (1 / (q : ℝ) ^ 2) ^ (D ∩ B).card

theorem mg_step (hq : 2 ≤ q) {B : Finset (Fin n)} {e : Edge n} (h1 : e.1.1 ∈ B) (h2 : e.1.2 ∈ B)
    (D : Finset (Fin n)) :
    coefP q * mg q B (step D e true) + (1 - coefP q) * mg q B (step D e false) = mg q B D := by
  by_cases hc : IsConflict D e
  swap
  · rw [step_of_not_conflict hc, step_of_not_conflict hc]; ring
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hq1 : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  obtain ⟨a, b, ha, hb, haB, hbB, hab, et, ef⟩ : ∃ a b : Fin n, a ∈ D ∧ b ∉ D ∧ a ∈ B ∧ b ∈ B ∧ a ≠ b ∧
      step D e true = insert b D ∧ step D e false = D.erase a := by
    rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine ⟨e.1.1, e.1.2, ha, hb, h1, h2, e.2, ?_, ?_⟩
      · rw [step_true (Or.inl ⟨ha, hb⟩)]
        exact insert_eq_of_mem (mem_insert_of_mem ha)
      · rw [step_false (Or.inl ⟨ha, hb⟩)]
        exact erase_eq_of_notMem fun h => hb (mem_of_mem_erase h)
    · refine ⟨e.1.2, e.1.1, hb, ha, h2, h1, e.2.symm, ?_, ?_⟩
      · rw [step_true (Or.inr ⟨ha, hb⟩), insert_eq_of_mem hb]
      · rw [step_false (Or.inr ⟨ha, hb⟩), erase_eq_of_notMem ha]
  have ea : a ∈ D ∩ B := mem_inter.2 ⟨ha, haB⟩
  obtain ⟨m, hm⟩ : ∃ m, (D ∩ B).card = m + 1 :=
    ⟨(D ∩ B).card - 1, by have := card_pos.2 ⟨a, ea⟩; omega⟩
  have c1 : (insert b D ∩ B).card = m + 2 := by
    rw [insert_inter_of_mem hbB, card_insert_of_notMem fun h => hb (mem_inter.1 h).1, hm]
  have c2 : (D.erase a ∩ B).card = m := by
    rw [erase_inter, card_erase_of_mem ea, hm]; rfl
  unfold mg
  rw [et, ef, c1, c2, hm]
  have key : coefP q * (1 / (q : ℝ) ^ 2) ^ 2 + (1 - coefP q) = 1 / (q : ℝ) ^ 2 := by
    unfold coefP
    field_simp
    ring
  linear_combination (1 / (q : ℝ) ^ 2) ^ m * key

theorem ex_mg (hq : 2 ≤ q) {B : Finset (Fin n)} {w : List (Edge n)} (hw : InB B w) (D : Finset (Fin n)) :
    ex q w D (mg q B) = mg q B D := by
  induction w generalizing D with
  | nil => rfl
  | cons e w ih =>
    have he := hw e (by simp)
    rw [ex_cons, ih (fun f hf => hw f (List.mem_cons_of_mem _ hf)), ih fun f hf => hw f (List.mem_cons_of_mem _ hf)]
    exact mg_step hq he.1 he.2 D

/-- **Filling a block.** -/
theorem block_fill (hq : 2 ≤ q) {B : Finset (Fin n)} {T : List (Edge n)} (hT : InB B T) (hs : Spans T B)
    {N : ℕ} (hN : B.card ≤ N) {len : ℕ} (hlen : (sweeps N T).length ≤ len) (k : ℕ) (D : Finset (Fin n)) :
    1 - mg q B D - (1 - coefP q ^ len) ^ k ≤
      ex q (List.replicate k (sweeps N T)).flatten D (fun D' => if B ⊆ D' then 1 else 0) := by
  have hU : InB B (List.replicate k (sweeps N T)).flatten :=
    inB_flatten_replicate (inB_flatten_replicate hT N) k
  have h0 : 0 ≤ 1 - coefP q ^ len := sub_nonneg.2 (pow_le_one₀ (coefP_nonneg q) (coefP_le_one q))
  have hpt : ∀ E : Finset (Fin n), 1 ≤ (if B ⊆ E then (1 : ℝ) else 0) + mg q B E + unf B E := by
    intro E
    have hmg : 0 ≤ mg q B E := by unfold mg; positivity
    by_cases h1 : B ⊆ E
    · rw [ite_eq_left h1]; linarith [unf_nonneg B E]
    rw [ite_eq_right h1, zero_add]
    by_cases h2 : Disjoint E B
    · have : mg q B E = 1 := by rw [mg, disjoint_iff_inter_eq_empty.1 h2, card_empty, pow_zero]
      linarith [unf_nonneg B E]
    · have : unf B E = 1 := by simp [unf, h1, h2]
      linarith
  have h := ex_mono q (List.replicate k (sweeps N T)).flatten D (F := fun _ => (1 : ℝ)) hpt
  rw [ex_const, ex_add, ex_add, ex_mg hq hU] at h
  have h2 := ex_unf_iter (q := q) hT hs hN hlen k D
  have h3 := h2.trans (mul_le_of_le_one_right (pow_nonneg h0 k) (unf_le_one B D))
  linarith

end StrongKDesign.Chosen

end
