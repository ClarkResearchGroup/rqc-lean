import Designs.Strong.Additive.SecondMoments.Trees.SlowSweeps.Support
import Designs.Strong.Additive.SecondMoments.Trees.SlowSweeps.Statement
import Designs.Graphs.CompleteTree

/-!
# Return control on the `b`-ary tree under a repeated sweep

For a vertex `v ≠ root` let `Y_v` and `Z_v` be the expected numbers of firings of the parent edge of `v` just before,
resp. just after, which `v` is occupied. `ReturnControl T h`: in every segment of at most `T` sweeps, started with the
branch at `v` empty, `Y_v ≤ Z_v / 20`, for every `v` of height at least `h`.

## Main results

* `returnControl_one`: `ReturnControl 1 0`.
* `returnControl_double`: `ReturnControl 2^j h → ReturnControl 2^(j+1) (h + 12 + 2 j)`.
* `returnControl_pow`: `ReturnControl 2^ℓ (ℓ² + 11 ℓ)`.
* `tsPost_child_le`: under return control `Z_c ≤ (5/6)^(j+1) Z_v` for the `j`-th child `c` of `v`.
-/

open Finset

noncomputable section

namespace StrongDesign.TreeSlow

open StrongDesign StrongDesign.Graphical StrongKDesign

variable {n b H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ} {B : List (Edge n)}

/-- A segment of the repeated sweep. -/
def Seg (B w : List (Edge n)) : Prop := ∃ N, w <:+: (List.replicate N B).flatten

theorem Seg.of_infix {w w' : List (Edge n)} (h : Seg B w) (h' : w' <:+: w) : Seg B w' :=
  let ⟨N, hN⟩ := h
  ⟨N, h'.trans hN⟩

theorem getElem?_flatten_replicate {β : Type*} (l : List β) : ∀ (N k : ℕ), k < N * l.length →
    (List.replicate N l).flatten[k]? = l[k % l.length]?
  | 0, k, h => by simp at h
  | N + 1, k, h => by
    rw [List.replicate_succ, List.flatten_cons]
    by_cases hk : k < l.length
    · rw [List.getElem?_append_left hk, Nat.mod_eq_of_lt hk]
    · rw [not_lt] at hk
      rw [List.getElem?_append_right hk, getElem?_flatten_replicate l N (k - l.length)
        (by rw [Nat.succ_mul] at h; omega), ← Nat.mod_eq_sub_mod hk]

/-- A segment no longer than one sweep has no edge twice. -/
theorem nodup_of_seg (hB : (B.map es).Nodup) {w : List (Edge n)} (hw : Seg B w) (hl : w.length ≤ B.length) :
    (w.map es).Nodup := by
  obtain ⟨N, s, t, hst⟩ := hw
  have hget : ∀ k < w.length, (w.map es)[k]? = (B.map es)[(s.length + k) % B.length]? := by
    intro k hk
    have hlen : (s ++ w ++ t).length = N * B.length := by rw [hst]; simp
    simp only [List.length_append] at hlen
    have h1 : (List.replicate N B).flatten[s.length + k]? = w[k]? := by
      rw [← hst, List.append_assoc, List.getElem?_append_right (by omega),
        List.getElem?_append_left (by omega)]
      congr 1
      omega
    rw [getElem?_flatten_replicate B N _ (by omega)] at h1
    simp only [List.getElem?_map, h1]
  rw [List.nodup_iff_injective_get]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  simp only [List.length_map] at hi hj
  simp only [List.get_eq_getElem, Fin.mk.injEq] at hij ⊢
  have hL : 0 < B.length := by omega
  have key : (B.map es)[(s.length + i) % B.length]? = (B.map es)[(s.length + j) % B.length]? := by
    rw [← hget i hi, ← hget j hj, List.getElem?_eq_getElem (by simpa using hi),
      List.getElem?_eq_getElem (by simpa using hj), hij]
  have hm : (s.length + i) % B.length < (B.map es).length := by
    rw [List.length_map]; exact Nat.mod_lt _ hL
  have h2 := (List.Nodup.getElem?_inj hm hB).1 key
  have h3 : i % B.length = j % B.length := Nat.ModEq.add_left_cancel' s.length h2
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3

/-- A segment of at most `T` sweeps has each edge at most `T` times. -/
theorem count_le_of_seg (hB : (B.map es).Nodup) (f : Sym2 (Fin n)) : ∀ (T : ℕ) (w : List (Edge n)), Seg B w →
    w.length ≤ T * B.length → (w.map es).count f ≤ T
  | 0, w, _, hl => by
    have : w = [] := List.length_eq_zero_iff.1 (by omega)
    simp [this]
  | T + 1, w, hw, hl => by
    have h1 := List.nodup_iff_count_le_one.1
      (nodup_of_seg hB (hw.of_infix (List.take_prefix B.length w).isInfix) (by simp)) f
    have h2 := count_le_of_seg hB f T (w.drop B.length) (hw.of_infix (List.drop_suffix _ _).isInfix)
      (by rw [Nat.succ_mul] at hl; simp; omega)
    have h3 : (w.map es).count f =
        ((w.take B.length).map es).count f + ((w.drop B.length).map es).count f := by
      rw [← List.count_append, ← List.map_append, List.take_append_drop]
    omega

/-! ## The branch at `v` -/

/-- Every gate is a tree edge. -/
def TreeGates (root : Fin n) (par : Fin n → Fin n) (w : List (Edge n)) : Prop :=
  ∀ e ∈ w, ∃ x, x ≠ root ∧ es e = s(x, par x)

theorem treeGates_of_seg (hB : IsTreeSweep root par B) {w : List (Edge n)} (hw : Seg B w) :
    TreeGates root par w := by
  intro e he
  obtain ⟨N, hN⟩ := hw
  have h := hN.subset he
  rw [List.mem_flatten] at h
  obtain ⟨l, hl, hel⟩ := h
  rw [List.eq_of_mem_replicate hl] at hel
  exact (hB.2 _).1 (List.mem_map_of_mem hel)

/-- A tree edge other than the parent edge of `v` does not touch an empty branch from outside. -/
theorem disjoint_gateS {v x : Fin n} {e : Edge n} (hx : x ≠ root)
    (he : es e = s(x, par x)) (hne : es e ≠ s(v, par v)) (mk : Mark) {U : Finset (Fin n)}
    (hU : Disjoint (darySub par v) U) : Disjoint (darySub par v) (gateS e mk U) := by
  have hxv : x ≠ v := fun h => hne (h ▸ he)
  have hiff : x ∈ darySub par v ↔ par x ∈ darySub par v :=
    ⟨fun h => IsDaryTree.par_mem_darySub h hxv, mem_darySub_of_par_mem⟩
  have hmem : ∀ y, y ∈ es e → (y ∈ darySub par v ↔ x ∈ darySub par v) := by
    intro y hy
    rw [he, Sym2.mem_iff] at hy
    rcases hy with rfl | rfl
    exacts [Iff.rfl, hiff.symm]
  rw [disjoint_left] at hU ⊢
  intro y hy hy'
  by_cases hye : y ∈ es e
  · have hboth : ∀ z ∈ es e, z ∉ U := fun z hz => hU ((hmem z hz).2 ((hmem y hye).1 hy))
    have h1 := hboth _ (Sym2.mem_mk_left _ _)
    have h2 := hboth _ (Sym2.mem_mk_right _ _)
    rcases Sym2.mem_iff.1 hye with rfl | rfl
    · rw [fst_mem_gateS] at hy'
      exact (not_or.2 ⟨h1, h2⟩) hy'.1
    · rw [snd_mem_gateS] at hy'
      exact (not_or.2 ⟨h1, h2⟩) hy'.1
  · rw [mem_gateS_of_notMem_es hye] at hy'
    exact hU hy hy'

/-- If the parent edge of `v` fires at most once and the branch at `v` is empty, then `Y_v = 0`. -/
theorem tsPre_eq_zero {q : ℕ} (hq : 1 ≤ q) (T : IsDaryTree b H root par ht) {v : Fin n} :
    ∀ (w : List (Edge n)), TreeGates root par w → (w.map es).count s(v, par v) ≤ 1 →
      ∀ U, Disjoint (darySub par v) U → tsPre q s(v, par v) v w U = 0
  | [], _, _, _, _ => rfl
  | e :: w, hw, hc, U, hU => by
    have hvU : v ∉ U := disjoint_left.1 hU (mem_darySub_self v)
    have hw' : TreeGates root par w := fun f hf => hw f (List.mem_cons_of_mem _ hf)
    simp only [List.map_cons, List.count_cons, beq_iff_eq] at hc
    simp only [tsPre, hvU, and_false, ↓reduceIte, zero_add]
    refine sum_eq_zero fun mk _ => ?_
    by_cases he : es e = s(v, par v)
    · rw [ite_eq_left he] at hc
      have h1 := tsPre_le_count hq s(v, par v) v w (gateS e mk U)
      have h2 := tsPre_nonneg hq s(v, par v) v w (gateS e mk U)
      have h3 : (w.map es).count s(v, par v) = 0 := by omega
      rw [h3, Nat.cast_zero] at h1
      rw [le_antisymm h1 h2, mul_zero]
    · obtain ⟨x, hx, hex⟩ := hw e (List.mem_cons_self ..)
      rw [ite_eq_right he, add_zero] at hc
      rw [tsPre_eq_zero hq T w hw' hc _ (disjoint_gateS hx hex he mk hU), mul_zero]

/-- The probability that an empty branch is touched is at most `Z_v`. -/
theorem touched_le {q : ℕ} (hq : 1 ≤ q) (T : IsDaryTree b H root par ht) {v : Fin n} (hv : v ≠ root) :
    ∀ (w : List (Edge n)), TreeGates root par w → ∀ U, Disjoint (darySub par v) U →
      tsEx q w (fun U' => if Disjoint (darySub par v) U' then 0 else 1) U ≤ tsPost q s(v, par v) v w U
  | [], _, U, hU => by simp [tsEx, tsPost, hU]
  | e :: w, hw, U, hU => by
    have hw' : TreeGates root par w := fun f hf => hw f (List.mem_cons_of_mem _ hf)
    simp only [tsEx, tsPost]
    refine avg_mono hq fun mk => ?_
    by_cases he : es e = s(v, par v)
    · simp only [he, true_and]
      by_cases hvm : v ∈ gateS e mk U
      · rw [ite_eq_left hvm]
        have h1 := tsEx_mono hq (φ := fun U' : Finset (Fin n) =>
          if Disjoint (darySub par v) U' then (0 : ℝ) else 1) (ψ := fun _ => 1)
          (fun _ => by split_ifs <;> norm_num) w (gateS e mk U)
        rw [tsEx_const] at h1
        have h2 := tsPost_nonneg hq s(v, par v) v w (gateS e mk U)
        linarith
      · rw [ite_eq_right hvm, zero_add]
        refine touched_le hq T hv w hw' _ ?_
        rw [disjoint_left] at hU ⊢
        intro y hy hy'
        by_cases hye : y ∈ es e
        · rw [he, Sym2.mem_iff] at hye
          rcases hye with rfl | rfl
          · exact hvm hy'
          · exact T.par_not_mem_darySub hv hy
        · rw [mem_gateS_of_notMem_es hye] at hy'
          exact hU hy hy'
    · obtain ⟨x, hx, hex⟩ := hw e (List.mem_cons_self ..)
      have hd := disjoint_gateS hx hex he mk hU
      simp only [he, false_and, ↓reduceIte, zero_add]
      exact touched_le hq T hv w hw' _ hd

/-! ## The cyclic order at an internal vertex -/

theorem cyc_of_getElem {d : ℕ} (f : Fin (d + 1) → Sym2 (Fin n)) : ∀ (l : List (Sym2 (Fin n))) (i : Fin (d + 1)),
    (∀ k (hk : k < l.length), l[k] = f (i + Fin.ofNat (d + 1) k)) → Cyc f i l
  | [], _, _ => trivial
  | a :: l, i, h => by
    have h0 : a = f i := by
      have := h 0 (Nat.zero_lt_succ _)
      rw [show Fin.ofNat (d + 1) 0 = 0 from Fin.ext (by simp [Fin.ofNat]), add_zero] at this
      exact this
    refine ⟨h0, cyc_of_getElem f l (i + 1) fun k hk => ?_⟩
    have := h (k + 1) (by simpa using hk)
    rw [List.getElem_cons_succ] at this
    rw [this]
    congr 1
    have : Fin.ofNat (d + 1) (k + 1) = Fin.ofNat (d + 1) k + 1 := by
      ext
      simp [Fin.ofNat, Fin.val_add, Nat.add_mod]
    rw [this]
    ac_rfl

/-- The edges at an internal vertex `v ≠ root` in cyclic order, the parent edge first: every segment of the repeated
sweep runs through them cyclically. -/
theorem exists_cyclic (T : IsDaryTree b H root par ht) (hB : IsTreeSweep root par B) {v : Fin n}
    (hv : v ≠ root) (hh : 1 ≤ ht v) :
    ∃ (f : Fin (b + 1) → Sym2 (Fin n)) (c : Fin b → Fin n), Function.Injective f ∧ (∀ i, v ∈ f i) ∧
      f 0 = s(v, par v) ∧ (∀ j, c j ∈ daryChildren root par v ∧ f j.succ = s(v, c j)) ∧
      ∀ w, Seg B w → ∃ i, Cyc f i (atV v w) := by
  classical
  set F := atV v B with hF
  have hFnd : F.Nodup := hB.1.filter _
  have hmemF : ∀ z, z ∈ F ↔ z = s(v, par v) ∨ ∃ c ∈ daryChildren root par v, z = s(v, c) := by
    intro z
    rw [hF, atV, List.mem_filter, hB.2, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hvz⟩
      rcases Sym2.mem_iff.1 hvz with rfl | h
      · exact Or.inl rfl
      · refine Or.inr ⟨x, mem_daryChildren.2 ⟨hx, h.symm⟩, ?_⟩
        rw [h]
        exact Sym2.eq_swap
    · rintro (rfl | ⟨c, hc, rfl⟩)
      · exact ⟨⟨v, hv, rfl⟩, Sym2.mem_mk_left _ _⟩
      · rw [mem_daryChildren] at hc
        exact ⟨⟨c, hc.1, by rw [hc.2]; exact Sym2.eq_swap⟩, Sym2.mem_mk_left _ _⟩
  have hchild_inj : Set.InjOn (fun c => s(v, c)) (daryChildren root par v : Set (Fin n)) :=
    fun _ _ _ _ h => Sym2.congr_right.1 h
  have hpar : s(v, par v) ∉ (daryChildren root par v).image (fun c => s(v, c)) := by
    rw [mem_image]
    rintro ⟨c, hc, h⟩
    have h1 := T.ht_child hc
    rw [Sym2.congr_right.1 h, T.ht_par v hv] at h1
    omega
  have hlen : F.length = b + 1 := by
    have hset : F.toFinset = insert s(v, par v) ((daryChildren root par v).image fun c => s(v, c)) := by
      ext z
      simp only [List.mem_toFinset, hmemF, mem_insert, mem_image, eq_comm]
    rw [← List.toFinset_card_of_nodup hFnd, hset, card_insert_of_notMem hpar,
      card_image_of_injOn hchild_inj, T.card_daryChildren hh]
  have hf0mem : s(v, par v) ∈ F := (hmemF _).2 (Or.inl rfl)
  set r := F.idxOf s(v, par v) with hr
  have hrlt : r < F.length := List.idxOf_lt_length_iff.2 hf0mem
  set G := F.rotate r with hG
  have hGlen : G.length = b + 1 := by rw [hG, List.length_rotate, hlen]
  have hGnd : G.Nodup := List.nodup_rotate.2 hFnd
  set f : Fin (b + 1) → Sym2 (Fin n) := fun i => G[i.1]'(by rw [hGlen]; exact i.2) with hf
  have hfinj : Function.Injective f := fun i j h => Fin.ext ((hGnd.getElem_inj_iff).1 h)
  have hf0 : f 0 = s(v, par v) := by
    simp only [hf, hG, Fin.val_zero, List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hrlt]
    exact List.getElem_idxOf hrlt
  have hfF : ∀ i, f i ∈ F := fun i => List.mem_rotate.1 (List.getElem_mem _)
  have hchild : ∀ j : Fin b, ∃ c ∈ daryChildren root par v, f j.succ = s(v, c) := by
    intro j
    rcases (hmemF _).1 (hfF j.succ) with h | h
    · exact absurd (hfinj (h.trans hf0.symm)) (Fin.succ_ne_zero j)
    · exact h
  choose c hc using hchild
  refine ⟨f, c, hfinj, fun i => ?_, hf0, hc, fun w hw => ?_⟩
  · have := (List.mem_filter.1 (hfF i)).2
    simpa using this
  obtain ⟨N, hN⟩ := hw
  have hinf : atV v w <:+: (List.replicate N F).flatten := by
    have h := (hN.map es).filter (fun z => decide (v ∈ z))
    rw [List.map_flatten, List.filter_flatten, List.map_replicate, List.map_replicate] at h
    exact h
  obtain ⟨s, t, hst⟩ := hinf
  refine ⟨Fin.ofNat (b + 1) (s.length + (b + 1 - r)), cyc_of_getElem f _ _ fun k hk => ?_⟩
  have hlen' : (s ++ atV v w ++ t).length = N * F.length := by rw [hst]; simp
  simp only [List.length_append] at hlen'
  have h1 : (List.replicate N F).flatten[s.length + k]? = some ((atV v w)[k]) := by
    rw [← hst, List.append_assoc, List.getElem?_append_right (by omega),
      List.getElem?_append_left (by omega), ← List.getElem?_eq_getElem hk]
    congr 1
    omega
  rw [getElem?_flatten_replicate F N _ (by omega), hlen] at h1
  obtain ⟨_, h2⟩ := List.getElem?_eq_some_iff.1 h1
  rw [← h2]
  simp only [hf, hG, List.getElem_rotate, hlen]
  congr 1
  simp only [Fin.ofNat, Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]
  have : s.length + (b + 1 - r) + k + r = s.length + k + (b + 1) := by omega
  rw [this, Nat.add_mod_right]

/-! ## Return control -/

/-- In every segment of at most `T` sweeps, started with the branch at `v` empty, `Y_v ≤ Z_v / 20`, for every
`v ≠ root` of height at least `h`. -/
def ReturnControl (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ) (B : List (Edge n)) (T h : ℕ) : Prop :=
  ∀ v, v ≠ root → h ≤ ht v → ∀ w, Seg B w → w.length ≤ T * B.length → ∀ U, Disjoint (darySub par v) U →
    tsPre 2 s(v, par v) v w U ≤ 1 / 20 * tsPost 2 s(v, par v) v w U

theorem chain_bound {d : ℕ} {g : ℝ} (hg : 0 ≤ g) {z e : ℕ → ℝ} (h : ∀ j < d, z (j + 1) ≤ g * (z j + e j)) :
    ∀ k ≤ d, z k ≤ g ^ k * z 0 + ∑ j ∈ range k, g ^ (k - j) * e j
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := chain_bound hg h k (by omega)
    have h1 := (h k (by omega)).trans (mul_le_mul_of_nonneg_left (add_le_add ih le_rfl) hg)
    refine h1.trans (le_of_eq ?_)
    have hs : ∑ j ∈ range k, g ^ (k + 1 - j) * e j = g * ∑ j ∈ range k, g ^ (k - j) * e j := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
      ring
    rw [sum_range_succ, hs, show k + 1 - k = 1 by omega]
    ring

/-- One internal vertex: if `Y_c ≤ Z_c / 20 + e_c` at every child `c`, then `Z_{c_j} ≤ g^{j+1} Z_v + …` and
`Y_v ≤ g^b Z_v + …`, `g = 5/6`, where the dots are the propagated errors. -/
theorem vertex_bound (T : IsDaryTree b H root par ht) (hb : 1 ≤ b) (hB : IsTreeSweep root par B) {v : Fin n}
    (hv : v ≠ root) (hh : 1 ≤ ht v) :
    ∃ c : Fin b → Fin n, (∀ j, c j ∈ daryChildren root par v) ∧
      (∀ x ∈ daryChildren root par v, ∃ j, c j = x) ∧
      ∀ w, Seg B w → ∀ U, v ∉ U → ∀ e : ℕ → ℝ,
        (∀ j : Fin b, tsPre 2 s(c j, v) (c j) w U ≤ 1 / 20 * tsPost 2 s(c j, v) (c j) w U + e j) →
        (∀ j : Fin b, tsPost 2 s(c j, v) (c j) w U ≤
          (5 / 6) ^ (j.1 + 1) * tsPost 2 s(v, par v) v w U +
            ∑ i ∈ range (j.1 + 1), (5 / 6) ^ (j.1 + 1 - i) * e i) ∧
        tsPre 2 s(v, par v) v w U ≤
          (5 / 6) ^ b * tsPost 2 s(v, par v) v w U + ∑ i ∈ range b, (5 / 6) ^ (b - i) * e i := by
  obtain ⟨f, c, hfinj, hfv, hf0, hc, hcyc⟩ := exists_cyclic T hB hv hh
  have hcinj : Function.Injective c := by
    intro i j h
    have : f i.succ = f j.succ := by rw [(hc i).2, (hc j).2, h]
    exact Fin.succ_injective _ (hfinj this)
  refine ⟨c, fun j => (hc j).1, fun x hx => ?_, fun w hw U hvU e he => ?_⟩
  · have himg : univ.image c = daryChildren root par v := by
      refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
      · obtain ⟨j, -, rfl⟩ := mem_image.1 hy
        exact (hc j).1
      · rw [card_image_of_injective _ hcinj, T.card_daryChildren hh, card_univ, Fintype.card_fin]
    rw [← himg] at hx
    obtain ⟨j, -, hj⟩ := mem_image.1 hx
    exact ⟨j, hj⟩
  obtain ⟨i, hi⟩ := hcyc w hw
  have hpre : ∀ j : Fin (b + 1), tsPre 2 (f j) v w U ≤ tsPost 2 (f (j - 1)) v w U := by
    intro j
    have h := tsPre_le_post_prev (q := 2) (by norm_num) hb hfinj hfv j w i hi U
    simpa [hvU] using h
  set z : ℕ → ℝ := fun k => tsPost 2 (f (Fin.ofNat (b + 1) k)) v w U with hz
  have hz0 : z 0 = tsPost 2 s(v, par v) v w U := by
    rw [← hf0]; rfl
  have hofs : ∀ j : Fin b, Fin.ofNat (b + 1) (j.1 + 1) = j.succ := fun j =>
    Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt (Nat.succ_lt_succ j.2)])
  have hofc : ∀ j : Fin b, Fin.ofNat (b + 1) j.1 = j.castSucc := fun j =>
    Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt j.2)])
  have hzs : ∀ j : Fin b, z (j.1 + 1) = tsPost 2 s(c j, v) (c j) w U := by
    intro j
    have hfj : f j.succ = s(v, c j) := (hc j).2
    simp only [hz, hofs]
    rw [tsPost_swap hfj w U, hfj, Sym2.eq_swap]
  have hstep : ∀ j < b, z (j + 1) ≤ 5 / 6 * (z j + e j) := by
    intro j hj
    have hfj : f (Fin.succ ⟨j, hj⟩) = s(c ⟨j, hj⟩, v) := by rw [(hc _).2]; exact Sym2.eq_swap
    have h1 := tsPost_le_add (q := 2) (by norm_num) (f := f (Fin.succ ⟨j, hj⟩)) (v := v)
      (c := c ⟨j, hj⟩) ((hc _).2) w U
    have h2 := hpre (Fin.succ ⟨j, hj⟩)
    have h3 : Fin.succ (⟨j, hj⟩ : Fin b) - 1 = Fin.ofNat (b + 1) j := by
      rw [hofc ⟨j, hj⟩, sub_eq_iff_eq_add, Fin.coeSucc_eq_succ]
    rw [h3] at h2
    have h4 := he ⟨j, hj⟩
    rw [← hfj] at h4
    have h5 : z (j + 1) = tsPost 2 (f (Fin.succ ⟨j, hj⟩)) (c ⟨j, hj⟩) w U := by
      have := hzs ⟨j, hj⟩
      rw [← hfj] at this
      exact this
    rw [← h5] at h1 h4
    have hp : coefP 2 = 4 / 5 := by norm_num [coefP]
    rw [hp] at h1
    change tsPre 2 _ v w U ≤ z j at h2
    linarith
  have hchain := chain_bound (d := b) (g := 5 / 6) (by norm_num) hstep
  refine ⟨fun j => ?_, ?_⟩
  · have := hchain (j.1 + 1) j.2
    rw [hzs j, hz0] at this
    exact this
  · have h1 := hpre 0
    rw [hf0] at h1
    have h2 : (0 : Fin (b + 1)) - 1 = Fin.ofNat (b + 1) b := by
      rw [sub_eq_iff_eq_add]
      have : Fin.ofNat (b + 1) b = Fin.last b := Fin.ext (by simp [Fin.ofNat])
      rw [this, Fin.last_add_one]
    rw [h2] at h1
    refine h1.trans ?_
    have := hchain b le_rfl
    rwa [hz0] at this

theorem returnControl_one (T : IsDaryTree b H root par ht) (hB : IsTreeSweep root par B) :
    ReturnControl root par ht B 1 0 := by
  intro v _ _ w hw hl U hU
  rw [tsPre_eq_zero (by norm_num) T w (treeGates_of_seg hB hw) (count_le_of_seg hB.1 _ 1 w hw hl) U hU]
  exact mul_nonneg (by norm_num) (tsPost_nonneg (by norm_num) _ _ _ _)

/-- Under return control at the children, `Z_c ≤ (5/6)^(j+1) Z_v`. -/
theorem tsPost_child_le (T : IsDaryTree b H root par ht) (hb : 1 ≤ b) (hB : IsTreeSweep root par B) {τ h : ℕ}
    (hR : ReturnControl root par ht B τ h) {v : Fin n} (hv : v ≠ root) (hh : h + 1 ≤ ht v) :
    ∃ c : Fin b → Fin n, (∀ j, c j ∈ daryChildren root par v) ∧
      (∀ x ∈ daryChildren root par v, ∃ j, c j = x) ∧
      ∀ w, Seg B w → w.length ≤ τ * B.length → ∀ U, Disjoint (darySub par v) U → ∀ j : Fin b,
        tsPost 2 s(c j, v) (c j) w U ≤ (5 / 6) ^ (j.1 + 1) * tsPost 2 s(v, par v) v w U := by
  obtain ⟨c, hc, hsur, hbd⟩ := vertex_bound T hb hB hv (by omega)
  refine ⟨c, hc, hsur, fun w hw hl U hU j => ?_⟩
  have hvU : v ∉ U := disjoint_left.1 hU (mem_darySub_self v)
  have h := (hbd w hw U hvU (fun _ => 0) fun j => ?_).1 j
  · simpa using h
  have hcj := mem_daryChildren.1 (hc j)
  have hsub : darySub par (c j) ⊆ darySub par v := fun x hx =>
    (T.darySub_eq v).symm ▸ mem_insert_of_mem (mem_biUnion.2 ⟨c j, hc j, hx⟩)
  have := hR (c j) hcj.1 (by have := T.ht_child (hc j); omega) w hw hl U (disjoint_of_subset_left hsub hU)
  rw [hcj.2] at this
  simpa using this

/-- `β_b = b (5/6)^(b+1)` decreases for `b ≥ 17`. -/
theorem beta_le (hb : 17 ≤ b) : (b : ℝ) * (5 / 6) ^ (b + 1) ≤ 17 * (5 / 6) ^ 18 := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    refine le_trans ?_ ih
    have hm' : (17 : ℝ) ≤ m := by exact_mod_cast hm
    rw [show (5 / 6 : ℝ) ^ (m + 1 + 1) = (5 / 6) ^ (m + 1) * (5 / 6) from pow_succ _ _, Nat.cast_add, Nat.cast_one]
    have h0 : (0 : ℝ) ≤ (5 / 6) ^ (m + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (show ((m : ℝ) + 1) * (5 / 6) ≤ m by linarith) h0]

theorem numeric_step (hb : 17 ≤ b) (j : ℕ) :
    (5 / 6 : ℝ) ^ b + 2 ^ j * ((b : ℝ) * (5 / 6) ^ (b + 1)) ^ (12 + 2 * j) ≤ 1 / 20 := by
  have h1 : (5 / 6 : ℝ) ^ b ≤ (5 / 6) ^ 17 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
  have h2 : (2 : ℝ) ^ j * ((b : ℝ) * (5 / 6) ^ (b + 1)) ^ (12 + 2 * j) ≤ (17 * (5 / 6) ^ 18) ^ 12 := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (beta_le hb) _)
      (by positivity)) ?_
    rw [pow_add, pow_mul, mul_left_comm, ← mul_pow]
    refine mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) ?_)
    norm_num
  have h3 : (5 / 6 : ℝ) ^ 17 + (17 * (5 / 6) ^ 18) ^ 12 ≤ 1 / 20 := by norm_num
  linarith

theorem returnControl_double (T : IsDaryTree b H root par ht) (hb : 17 ≤ b) (hB : IsTreeSweep root par B) {j h : ℕ}
    (hR : ReturnControl root par ht B (2 ^ j) h) :
    ReturnControl root par ht B (2 ^ (j + 1)) (h + (12 + 2 * j)) := by
  intro v hv hhv w hw hl U hU
  have hb1 : 1 ≤ b := by omega
  set w₁ := w.take (2 ^ j * B.length) with hw₁
  set w₂ := w.drop (2 ^ j * B.length) with hw₂
  have hsplit : w = w₁ ++ w₂ := (List.take_append_drop _ _).symm
  have hs₁ : Seg B w₁ := hw.of_infix (List.take_prefix _ _).isInfix
  have hs₂ : Seg B w₂ := hw.of_infix (List.drop_suffix _ _).isInfix
  have hl₁ : w₁.length ≤ 2 ^ j * B.length := by simp [hw₁]
  have hl₂ : w₂.length ≤ 2 ^ j * B.length := by
    rw [pow_succ, mul_right_comm] at hl
    simp only [hw₂, List.length_drop]
    omega
  set β : ℝ := (b : ℝ) * (5 / 6) ^ (b + 1) with hβ
  have hβ0 : 0 ≤ β := by positivity
  -- the error of a vertex `i` levels above the branches of height `h`
  have claim : ∀ i u, u ≠ root → h + i ≤ ht u → Disjoint (darySub par u) U →
      tsPre 2 s(u, par u) u w U ≤ 1 / 20 * tsPost 2 s(u, par u) u w U +
          2 ^ j * β ^ i * tsPost 2 s(u, par u) u w₁ U ∧
      (1 ≤ i → tsPre 2 s(u, par u) u w U ≤ (5 / 6) ^ b * tsPost 2 s(u, par u) u w U +
          2 ^ j * β ^ i * tsPost 2 s(u, par u) u w₁ U) := by
    intro i
    induction i with
    | zero =>
      intro u hu hhu hUu
      refine ⟨?_, fun h0 => absurd h0 (by omega)⟩
      rw [pow_zero, mul_one]
      set f := s(u, par u) with hf
      have h1 := hR u hu (by omega) w₁ hs₁ hl₁ U hUu
      have h2 : ∀ U₁, tsPre 2 f u w₂ U₁ ≤ 1 / 20 * tsPost 2 f u w₂ U₁ +
          2 ^ j * (if Disjoint (darySub par u) U₁ then 0 else 1) := by
        intro U₁
        split_ifs with hd
        · rw [mul_zero, add_zero]
          exact hR u hu (by omega) w₂ hs₂ hl₂ U₁ hd
        · have h3 := tsPre_le_count (q := 2) (by norm_num) f u w₂ U₁
          have h4 : ((w₂.map es).count f : ℝ) ≤ 2 ^ j := by
            exact_mod_cast count_le_of_seg hB.1 f _ w₂ hs₂ hl₂
          have h5 := tsPost_nonneg (q := 2) (by norm_num) f u w₂ U₁
          linarith
      have h6 := tsEx_mono (q := 2) (by norm_num) h2 w₁ U
      rw [tsEx_add, tsEx_const_mul, tsEx_const_mul] at h6
      have h7 := touched_le (q := 2) (by norm_num) T hu w₁ (treeGates_of_seg hB hs₁) U hUu
      rw [← hf] at h7
      have h8 := mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ 2 ^ j by positivity)
      rw [show tsPre 2 f u w U = tsPre 2 f u (w₁ ++ w₂) U by rw [← hsplit],
        show tsPost 2 f u w U = tsPost 2 f u (w₁ ++ w₂) U by rw [← hsplit], tsPre_append, tsPost_append]
      rw [← hf] at h1
      linarith
    | succ i ih =>
      intro u hu hhu hUu
      obtain ⟨c, hc, -, hbd⟩ := vertex_bound T hb1 hB hu (by omega)
      obtain ⟨c', hc', -, hch⟩ := tsPost_child_le T hb1 hB hR hu (by omega)
      have huU : u ∉ U := disjoint_left.1 hUu (mem_darySub_self u)
      set Z₁ := tsPost 2 s(u, par u) u w₁ U with hZ₁
      set e : ℕ → ℝ := fun k => 2 ^ j * β ^ i * (5 / 6) ^ (k + 1) * Z₁ with he
      have hchild : ∀ k : Fin b, tsPre 2 s(c k, u) (c k) w U ≤
          1 / 20 * tsPost 2 s(c k, u) (c k) w U + e k := by
        intro k
        have hck := mem_daryChildren.1 (hc k)
        have hsub : darySub par (c k) ⊆ darySub par u := fun x hx =>
          (T.darySub_eq u).symm ▸ mem_insert_of_mem (mem_biUnion.2 ⟨c k, hc k, hx⟩)
        have h1 := (ih (c k) hck.1 (by have := T.ht_child (hc k); omega)
          (disjoint_of_subset_left hsub hUu)).1
        rw [hck.2] at h1
        refine h1.trans (add_le_add le_rfl ?_)
        have h2 := (hbd w₁ hs₁ U huU (fun _ => 0) fun k' => ?_).1 k
        · simp only [mul_zero, sum_const_zero, add_zero] at h2
          have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 ^ j * β ^ i by positivity)
          refine this.trans (le_of_eq ?_)
          simp only [he]
          ring
        have hck' := mem_daryChildren.1 (hc k')
        have hsub' : darySub par (c k') ⊆ darySub par u := fun x hx =>
          (T.darySub_eq u).symm ▸ mem_insert_of_mem (mem_biUnion.2 ⟨c k', hc k', hx⟩)
        have := hR (c k') hck'.1 (by have := T.ht_child (hc k'); omega) w₁ hs₁ hl₁ U
          (disjoint_of_subset_left hsub' hUu)
        rw [hck'.2] at this
        simpa using this
      have htop := (hbd w hw U huU e hchild).2
      have hsum : ∑ k ∈ range b, (5 / 6 : ℝ) ^ (b - k) * e k = 2 ^ j * β ^ (i + 1) * Z₁ := by
        have : ∀ k ∈ range b, (5 / 6 : ℝ) ^ (b - k) * e k =
            2 ^ j * β ^ i * (5 / 6) ^ (b + 1) * Z₁ := by
          intro k hk
          rw [mem_range] at hk
          have : (5 / 6 : ℝ) ^ (b - k) * (5 / 6) ^ (k + 1) = (5 / 6) ^ (b + 1) := by
            rw [← pow_add]; congr 1; omega
          simp only [he]
          rw [← this]
          ring
        rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul, pow_succ, hβ]
        ring
      rw [hsum] at htop
      refine ⟨htop.trans (add_le_add (mul_le_mul_of_nonneg_right ?_
        (tsPost_nonneg (by norm_num) _ _ _ _)) le_rfl), fun _ => htop⟩
      have h1 : (5 / 6 : ℝ) ^ b ≤ (5 / 6) ^ 17 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
      exact h1.trans (by norm_num)
  have htop := (claim (12 + 2 * j) v hv hhv hU).2 (by omega)
  have hmono : tsPost 2 s(v, par v) v w₁ U ≤ tsPost 2 s(v, par v) v w U := by
    conv_rhs => rw [hsplit, tsPost_append]
    refine le_add_of_nonneg_right ?_
    have := tsEx_mono (q := 2) (by norm_num)
      (fun U₁ => tsPost_nonneg (q := 2) (by norm_num) s(v, par v) v w₂ U₁) w₁ U
    rwa [tsEx_const] at this
  have h2 := mul_le_mul_of_nonneg_left hmono (show (0 : ℝ) ≤ 2 ^ j * β ^ (12 + 2 * j) by positivity)
  have h3 := mul_le_mul_of_nonneg_right (numeric_step hb j)
    (tsPost_nonneg (q := 2) (by norm_num) s(v, par v) v w U)
  rw [← hβ, add_mul] at h3
  linarith

theorem returnControl_pow (T : IsDaryTree b H root par ht) (hb : 17 ≤ b) (hB : IsTreeSweep root par B) :
    ∀ ℓ, ReturnControl root par ht B (2 ^ ℓ) (ℓ ^ 2 + 11 * ℓ)
  | 0 => returnControl_one T hB
  | ℓ + 1 => by
    have h := returnControl_double T hb hB (returnControl_pow T hb hB ℓ)
    rwa [show (ℓ + 1) ^ 2 + 11 * (ℓ + 1) = ℓ ^ 2 + 11 * ℓ + (12 + 2 * ℓ) by ring]

end StrongDesign.TreeSlow

end
