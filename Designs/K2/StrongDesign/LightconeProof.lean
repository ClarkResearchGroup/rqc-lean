import StrongDesign.LightconeStatement
import StrongDesign.Proof

/-!
# Lightcone lower bound: proofs

Note `StrongDesign/note/lightcone_lower_bound_brief.md`; statements in `LightconeStatement.lean`.

The support chain under marks (`Graphical.suppMap`, `Marks.lean`) never leaves the lightcone, so by
`circuitKernel_mul_suppMat` the row `K_S(s, ·)` puts all its mass on strings supported in `lightcone S (supp s)`.
If a site `z` lies outside, the uniform law gives the strings that are the identity at `z` mass at most `q^{−2}`
(`sum_pihat_avoid`), so `TV ≥ 1 − q^{−2}` (`sub_le_tv`). No hypothesis on the schedule is needed.

For the depth corollaries, one layer of pairwise disjoint gates moves the lightcone by at most one step along the
gates (`mem_foldr_matching`) and at most doubles it (`card_foldr_matching`).

## Main results

* `tau_ge_of_lightcone`: `T ≠ ∅`, `lightcone S T ≠ univ` ⇒ `1 − q^{−2} ≤ τ(S)`.
* `lightconeLowerBound`, `lightconeExperiment`, `lightconeGraph`, `lightconeGrid`, `lightconeLogDepth`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n : ℕ}

/-! ## The lightcone -/

theorem lightcone_succ {L : ℕ} (S : Fin (L + 1) → Edge n) (T : Finset (Fin n)) :
    lightcone S T = lcStep (S 0) (lightcone (fun k => S k.succ) T) := by
  simp [lightcone, List.ofFn_succ]

theorem mem_lcStep {e : Edge n} {T : Finset (Fin n)} {x : Fin n} :
    x ∈ lcStep e T ↔ x ∈ T ∨ ((e.1.1 ∈ T ∨ e.1.2 ∈ T) ∧ (x = e.1.1 ∨ x = e.1.2)) := by
  unfold lcStep
  split_ifs with h
  · simp only [mem_insert]
    tauto
  · tauto

theorem lcStep_pos {e : Edge n} {T : Finset (Fin n)} (h : e.1.1 ∈ T ∨ e.1.2 ∈ T) :
    lcStep e T = insert e.1.1 (insert e.1.2 T) := ite_eq_left h

theorem lcStep_neg {e : Edge n} {T : Finset (Fin n)} (h : ¬(e.1.1 ∈ T ∨ e.1.2 ∈ T)) : lcStep e T = T :=
  ite_eq_right h

theorem lcStep_mono (e : Edge n) {T T' : Finset (Fin n)} (h : T ⊆ T') : lcStep e T ⊆ lcStep e T' := by
  intro x hx
  rw [mem_lcStep] at hx ⊢
  rcases hx with hx | ⟨hm, hx⟩
  · exact Or.inl (h hx)
  · exact Or.inr ⟨hm.imp (fun h1 => h h1) (fun h2 => h h2), hx⟩

/-- One gate of the support chain stays inside one gate of the lightcone. -/
theorem gateS_subset (e : Edge n) (mk : Graphical.Mark) (T : Finset (Fin n)) :
    Graphical.gateS e mk T ⊆ lcStep e T := by
  intro x hx
  rw [mem_lcStep]
  unfold Graphical.gateS at hx
  by_cases hm : e.1.1 ∈ T ∨ e.1.2 ∈ T
  · by_cases hx1 : x = e.1.1
    · exact Or.inr ⟨hm, Or.inl hx1⟩
    by_cases hx2 : x = e.1.2
    · exact Or.inr ⟨hm, Or.inr hx2⟩
    exact Or.inl ((Graphical.mem_setPair_of_ne e _ _ T hx1 hx2).1 hx)
  · left
    obtain ⟨h1, h2⟩ := not_or.1 hm
    have hb : Graphical.bits e T = (false, false) := by simp [Graphical.bits, h1, h2]
    have hout : Graphical.suppOut mk (false, false) = (false, false) := by fin_cases mk <;> rfl
    rw [hb, hout] at hx
    by_cases hx1 : x = e.1.1
    · rw [hx1, Graphical.mem_setPair_fst] at hx
      exact absurd hx (by simp)
    by_cases hx2 : x = e.1.2
    · rw [hx2, Graphical.mem_setPair_snd] at hx
      exact absurd hx (by simp)
    exact (Graphical.mem_setPair_of_ne e _ _ T hx1 hx2).1 hx

/-- The support chain under any marks stays inside the lightcone. -/
theorem suppMap_subset : ∀ {L : ℕ} (S : Fin L → Edge n) (m : Fin L → Graphical.Mark) (T : Finset (Fin n)),
    Graphical.suppMap S m T ⊆ lightcone S T
  | 0, S, m, T => by simp [Graphical.suppMap, lightcone]
  | L + 1, S, m, T => by
    rw [Graphical.suppMap, lightcone_succ]
    exact (gateS_subset _ _ _).trans
      (lcStep_mono _ (suppMap_subset (fun k => S k.succ) (fun k => m k.succ) T))

/-! ## The total variation bound -/

section Kernels

variable {q : ℕ} [NeZero q]

/-- `∑_{s'} K_S(s, s') φ(supp s') = ∑_T k_S(supp s, T) φ(T)`. -/
theorem sum_circuitKernel_supp (hq : 2 ≤ q) {L : ℕ} (S : Fin L → Edge n) (s : PString n q)
    (φ : Finset (Fin n) → ℝ) :
    ∑ s', circuitKernel (q := q) S s s' * φ (supp s') = ∑ T, suppKernel q S (supp s) T * φ T := by
  have key : ∀ T, ∑ s', circuitKernel (q := q) S s s' * suppMat q n s' T = suppKernel q S (supp s) T := by
    intro T
    have h := congrFun (congrFun (circuitKernel_mul_suppMat (q := q) hq S) s) T
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    rw [h]
    simp [suppMat]
  have hpt : ∀ s', circuitKernel (q := q) S s s' * φ (supp s') =
      ∑ T, circuitKernel (q := q) S s s' * suppMat q n s' T * φ T := by
    intro s'
    simp [suppMat]
  simp only [hpt]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, key]

/-- `∑_{s'} K_H(s, s') φ(supp s') = ∑_T pihat(T) φ(T)` for `s ≠ 0`. -/
theorem sum_haarKernel_supp (hq : 2 ≤ q) (s : PString n q) (hs : s ≠ 0) (φ : Finset (Fin n) → ℝ) :
    ∑ s', haarKernel s s' * φ (supp s') = ∑ T, pihat q n T * φ T := by
  simp only [haarKernel_eq hq s _ hs]
  rw [sum_supp (fun T => pihat q n T / ((q : ℝ) ^ 2 - 1) ^ T.card * φ T)]
  refine Finset.sum_congr rfl fun T _ => ?_
  have := (pow_pos (sq_sub_one_pos hq) T.card).ne'
  field_simp

theorem tv_le_tau {L : ℕ} (S : Fin L → Edge n) (s : PString n q) (hs : s ≠ 0) :
    tv (circuitKernel (q := q) S s) (haarKernel s) ≤ tau (q := q) S :=
  le_ciSup (f := fun s : {s : PString n q // s ≠ 0} => tv (circuitKernel (q := q) S s.1) (haarKernel s.1))
    (Finite.bddAbove_range _) ⟨s, hs⟩

/-- A site outside the lightcone of `supp s` gives `TV(K_S(s, ·), K_H(s, ·)) ≥ 1 − q^{−2}`. -/
theorem tv_ge_of_lightcone (hq : 2 ≤ q) {L : ℕ} (S : Fin L → Edge n) (s : PString n q) (hs : s ≠ 0)
    {z : Fin n} (hz : z ∉ lightcone S (supp s)) :
    1 - 1 / (q : ℝ) ^ 2 ≤ tv (circuitKernel (q := q) S s) (haarKernel s) := by
  have hn : 1 ≤ n := by have := z.2; omega
  have hrow : ∑ s', circuitKernel (q := q) S s s' = ∑ s', haarKernel s s' := by
    have h1 := sum_circuitKernel_supp hq S s (fun _ => 1)
    have h1' := Graphical.suppKernel_sum q S (supp s) (fun _ => 1)
    have h2 := sum_haarKernel_supp hq s hs (fun _ => 1)
    rw [Graphical.markEx_one] at h1'
    simp only [mul_one] at h1 h1' h2
    rw [h1, h1', h2, Graphical.sum_pihat hq hn]
  have hin : ∑ s', (if z ∉ supp s' then circuitKernel (q := q) S s s' else 0) = 1 := by
    have h := sum_circuitKernel_supp hq S s (fun T => if z ∉ T then 1 else 0)
    rw [Graphical.suppKernel_sum] at h
    have hm : (fun m => (if z ∉ Graphical.suppMap S m (supp s) then (1 : ℝ) else 0)) = fun _ => 1 := by
      funext m
      exact ite_eq_left fun h' => hz (suppMap_subset S m _ h')
    simp only [mul_ite, mul_one, mul_zero] at h
    rw [h, hm, Graphical.markEx_one]
  have hout : ∑ s', (if z ∉ supp s' then haarKernel s s' else 0) ≤ 1 / (q : ℝ) ^ 2 := by
    have h := sum_haarKernel_supp hq s hs (fun T => if z ∉ T then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at h
    rw [h]
    exact Graphical.sum_pihat_avoid hq hn z
  have := Graphical.sub_le_tv (circuitKernel (q := q) S s) (haarKernel s) hrow (fun s' => z ∉ supp s')
  linarith

/-- Lightcone lower bound for a nonempty set: `lightcone S T ≠ univ ⇒ 1 − q^{−2} ≤ τ(S)`. -/
theorem tau_ge_of_lightcone (hq : 2 ≤ q) {L : ℕ} (S : Fin L → Edge n) {T : Finset (Fin n)}
    (hT : T.Nonempty) (h : lightcone S T ≠ univ) : 1 - 1 / (q : ℝ) ^ 2 ≤ tau (q := q) S := by
  obtain ⟨z, hz⟩ : ∃ z, z ∉ lightcone S T := by
    by_contra hc
    exact h (eq_univ_iff_forall.2 fun z => by_contra fun hz => hc ⟨z, hz⟩)
  let lab : Fin q × Fin q := (⟨1, by omega⟩, 0)
  have hlab : lab ≠ 0 := by
    intro h
    have := congrArg (fun p : Fin q × Fin q => (p.1 : ℕ)) h
    simp [lab] at this
  let s : PString n q := fun y => if y ∈ T then lab else 0
  have hsupp : supp s = T := by
    ext y
    by_cases hy : y ∈ T <;> simp [mem_supp, s, hy, hlab]
  have hs : s ≠ 0 := by
    intro h
    obtain ⟨y, hy⟩ := hT
    have := congrFun h y
    simp [s, hy, hlab] at this
  rw [← hsupp] at hz
  exact (tv_ge_of_lightcone hq S s hs hz).trans (tv_le_tau S s hs)

end Kernels

theorem lightconeLowerBound : LightconeLowerBound := fun _ _ _ hq _ S y h =>
  tau_ge_of_lightcone hq S (singleton_nonempty y) h

theorem lightconeExperiment : LightconeExperiment := by
  intro n q _ hq L S hS Q₁ Q₂ hQ y hy
  obtain ⟨-, x, hx⟩ := theorem1Mixed n q hq L S hS Q₁ Q₂ hQ
  refine ⟨x, ?_⟩
  rw [hx]
  cases Q₂ <;> simp only [coneFor] at hy <;> simp only [tauFor] <;> exact lightconeLowerBound n q hq L _ y hy

/-! ## Layers of disjoint gates -/

/-- After a layer of pairwise disjoint gates, a site of the lightcone is old or shares a gate with an old site. -/
theorem mem_foldr_matching : ∀ (M : List (Edge n)), M.Pairwise GateDisjoint → ∀ (T : Finset (Fin n)) (x : Fin n),
    x ∈ M.foldr lcStep T → x ∈ T ∨ ∃ e ∈ M, (e.1.1 ∈ T ∨ e.1.2 ∈ T) ∧ (x = e.1.1 ∨ x = e.1.2)
  | [], _, T, x, hx => Or.inl (by simpa using hx)
  | e :: M, hM, T, x, hx => by
    rw [List.pairwise_cons] at hM
    rw [List.foldr_cons, mem_lcStep] at hx
    rcases hx with hx | ⟨hm, hxe⟩
    · rcases mem_foldr_matching M hM.2 T x hx with h | ⟨f, hf, hfT, hxf⟩
      · exact Or.inl h
      · exact Or.inr ⟨f, List.mem_cons_of_mem _ hf, hfT, hxf⟩
    · have key : e.1.1 ∈ T ∨ e.1.2 ∈ T := by
        rcases hm with hu | hu
        · rcases mem_foldr_matching M hM.2 T _ hu with h | ⟨f, hf, -, hxf⟩
          · exact Or.inl h
          · have hd := hM.1 f hf
            rcases hxf with h' | h'
            · exact absurd h' hd.1
            · exact absurd h' hd.2.1
        · rcases mem_foldr_matching M hM.2 T _ hu with h | ⟨f, hf, -, hxf⟩
          · exact Or.inr h
          · have hd := hM.1 f hf
            rcases hxf with h' | h'
            · exact absurd h' hd.2.2.1
            · exact absurd h' hd.2.2.2
      exact Or.inr ⟨e, by simp, key, hxe⟩

/-- A gate disjoint from a layer meets the lightcone after the layer only if it meets it before. -/
theorem meets_of_meets_foldr (M : List (Edge n)) (hM : M.Pairwise GateDisjoint) (e : Edge n)
    (he : ∀ f ∈ M, GateDisjoint e f) (T : Finset (Fin n))
    (h : e.1.1 ∈ M.foldr lcStep T ∨ e.1.2 ∈ M.foldr lcStep T) : e.1.1 ∈ T ∨ e.1.2 ∈ T := by
  rcases h with hu | hu
  · rcases mem_foldr_matching M hM T _ hu with h | ⟨f, hf, -, hxf⟩
    · exact Or.inl h
    · have hd := he f hf
      rcases hxf with h' | h'
      · exact absurd h' hd.1
      · exact absurd h' hd.2.1
  · rcases mem_foldr_matching M hM T _ hu with h | ⟨f, hf, -, hxf⟩
    · exact Or.inr h
    · have hd := he f hf
      rcases hxf with h' | h'
      · exact absurd h' hd.2.2.1
      · exact absurd h' hd.2.2.2

theorem lightcone_eq_layers {L : ℕ} (S : Fin L → Edge n) (ls : List (List (Edge n)))
    (h : List.ofFn S = ls.flatten) (T : Finset (Fin n)) :
    lightcone S T = ls.foldr (fun M T => M.foldr lcStep T) T := by
  rw [lightcone, h, List.foldr_flatten]

/-- A potential `φ` that changes by at most one along every gate grows by at most one per layer. -/
theorem foldr_layers_le (φ : Fin n → ℕ) (T : Finset (Fin n)) (c : ℕ) (hT : ∀ x ∈ T, φ x ≤ c) :
    ∀ ls : List (List (Edge n)), (∀ M ∈ ls, M.Pairwise GateDisjoint) →
      (∀ M ∈ ls, ∀ e ∈ M, φ e.1.1 ≤ φ e.1.2 + 1 ∧ φ e.1.2 ≤ φ e.1.1 + 1) →
      ∀ x ∈ ls.foldr (fun M T => M.foldr lcStep T) T, φ x ≤ c + ls.length
  | [], _, _, x, hx => by simpa using hT x hx
  | M :: ls, hP, hL, x, hx => by
    simp only [List.foldr_cons] at hx
    have ih := foldr_layers_le φ T c hT ls (fun M hM => hP M (List.mem_cons_of_mem _ hM))
      (fun M hM => hL M (List.mem_cons_of_mem _ hM))
    simp only [List.length_cons]
    rcases mem_foldr_matching M (hP M (by simp)) _ x hx with h | ⟨e, he, hm, hxe⟩
    · have := ih x h
      omega
    · have hle := hL M (by simp) e he
      rcases hm with hu | hu <;> rcases hxe with rfl | rfl <;> (have := ih _ hu; omega)

/-- A layer of pairwise disjoint gates at most doubles a set (stronger form for the induction). -/
theorem card_foldr_matching_aux : ∀ (M : List (Edge n)), M.Pairwise GateDisjoint → ∀ T : Finset (Fin n),
    (M.foldr lcStep T).card ≤ T.card + (T.filter fun u => ∃ f ∈ M, u = f.1.1 ∨ u = f.1.2).card
  | [], _, T => by simp
  | e :: M, hM, T => by
    rw [List.pairwise_cons] at hM
    have ih := card_foldr_matching_aux M hM.2 T
    have hsub : (T.filter fun u => ∃ f ∈ M, u = f.1.1 ∨ u = f.1.2) ⊆
        (T.filter fun u => ∃ f ∈ e :: M, u = f.1.1 ∨ u = f.1.2) := by
      intro u hu
      simp only [mem_filter] at hu ⊢
      obtain ⟨h1, f, hf, h2⟩ := hu
      exact ⟨h1, f, List.mem_cons_of_mem _ hf, h2⟩
    rw [List.foldr_cons]
    by_cases hm : e.1.1 ∈ M.foldr lcStep T ∨ e.1.2 ∈ M.foldr lcStep T
    · obtain ⟨u, huT, hue⟩ : ∃ u ∈ T, u = e.1.1 ∨ u = e.1.2 := by
        rcases meets_of_meets_foldr M hM.2 e hM.1 T hm with h | h
        exacts [⟨_, h, Or.inl rfl⟩, ⟨_, h, Or.inr rfl⟩]
      have hu1 : u ∉ (T.filter fun u => ∃ f ∈ M, u = f.1.1 ∨ u = f.1.2) := by
        simp only [mem_filter, not_and, not_exists]
        intro _ f hf hf'
        have hd := hM.1 f hf
        rcases hue with rfl | rfl <;> rcases hf' with h | h
        exacts [hd.1 h, hd.2.1 h, hd.2.2.1 h, hd.2.2.2 h]
      have hu2 : u ∈ (T.filter fun u => ∃ f ∈ e :: M, u = f.1.1 ∨ u = f.1.2) :=
        mem_filter.2 ⟨huT, e, by simp, hue⟩
      have hcard : (T.filter fun u => ∃ f ∈ M, u = f.1.1 ∨ u = f.1.2).card + 1 ≤
          (T.filter fun u => ∃ f ∈ e :: M, u = f.1.1 ∨ u = f.1.2).card := by
        rw [← card_insert_of_notMem hu1]
        exact card_le_card (insert_subset hu2 hsub)
      have hstep : (lcStep e (M.foldr lcStep T)).card ≤ (M.foldr lcStep T).card + 1 := by
        rw [lcStep_pos hm]
        rcases hm with h | h
        · rw [insert_eq_of_mem (mem_insert_of_mem h)]
          exact card_insert_le _ _
        · rw [insert_eq_of_mem h]
          exact card_insert_le _ _
      omega
    · rw [lcStep_neg hm]
      have := card_le_card hsub
      omega

theorem card_foldr_layers_le (T : Finset (Fin n)) :
    ∀ ls : List (List (Edge n)), (∀ M ∈ ls, M.Pairwise GateDisjoint) →
      (ls.foldr (fun M T => M.foldr lcStep T) T).card ≤ 2 ^ ls.length * T.card
  | [], _ => by simp
  | M :: ls, hP => by
    simp only [List.foldr_cons, List.length_cons]
    have ih := card_foldr_layers_le T ls (fun M hM => hP M (List.mem_cons_of_mem _ hM))
    have h := card_foldr_matching_aux M (hP M (by simp)) (ls.foldr (fun M T => M.foldr lcStep T) T)
    have h' := card_filter_le (ls.foldr (fun M T => M.foldr lcStep T) T) fun u => ∃ f ∈ M, u = f.1.1 ∨ u = f.1.2
    rw [pow_succ]
    nlinarith

theorem gateDisjoint_symm {e f : Edge n} (h : GateDisjoint e f) : GateDisjoint f e :=
  ⟨Ne.symm h.1, Ne.symm h.2.2.1, Ne.symm h.2.1, Ne.symm h.2.2.2⟩

theorem ofFn_rev {L : ℕ} (S : Fin L → Edge n) : List.ofFn (rev S) = (List.ofFn S).reverse := by
  apply List.ext_get
  · simp
  · intro i h1 h2
    simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn, rev,
      Function.comp_apply]
    congr 1
    ext
    simp only [Fin.val_rev]
    simp at h1
    omega

theorem isLayered_rev {L R : ℕ} {S : Fin L → Edge n} (h : IsLayered S R) : IsLayered (rev S) R := by
  obtain ⟨ls, hlen, hP, hS⟩ := h
  refine ⟨(ls.map List.reverse).reverse, by simp [hlen], ?_, ?_⟩
  · intro M hM
    simp only [List.mem_reverse, List.mem_map] at hM
    obtain ⟨M', hM', rfl⟩ := hM
    rw [List.pairwise_reverse]
    exact (hP M' hM').imp gateDisjoint_symm
  · rw [ofFn_rev, hS, List.reverse_flatten]

/-- A potential that changes by at most one along every gate, and exceeds `φ y + R` at some `x`, shows that the
lightcone of `y` after `R` layers misses `x`. -/
theorem lightcone_ne_univ_of_potential {L R : ℕ} {S : Fin L → Edge n} (hS : IsLayered S R) (φ : Fin n → ℕ)
    (hφ : ∀ k, φ (S k).1.1 ≤ φ (S k).1.2 + 1 ∧ φ (S k).1.2 ≤ φ (S k).1.1 + 1) {y x : Fin n}
    (hxy : φ y + R < φ x) : lightcone S {y} ≠ univ := by
  obtain ⟨ls, hlen, hP, hSl⟩ := hS
  intro h
  have hx : x ∈ lightcone S {y} := h ▸ mem_univ x
  rw [lightcone_eq_layers S ls hSl] at hx
  have hL : ∀ M ∈ ls, ∀ e ∈ M, φ e.1.1 ≤ φ e.1.2 + 1 ∧ φ e.1.2 ≤ φ e.1.1 + 1 := by
    intro M hM e he
    have : e ∈ List.ofFn S := hSl ▸ List.mem_flatten.2 ⟨M, hM, he⟩
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 this
    exact hφ k
  have := foldr_layers_le φ {y} (φ y) (fun z hz => by rw [mem_singleton.1 hz]) ls hP hL x hx
  omega

theorem tau_ge_of_potential {q : ℕ} [NeZero q] (hq : 2 ≤ q) {L R : ℕ} {S : Fin L → Edge n}
    (hS : IsLayered S R) (φ : Fin n → ℕ)
    (hφ : ∀ k, φ (S k).1.1 ≤ φ (S k).1.2 + 1 ∧ φ (S k).1.2 ≤ φ (S k).1.1 + 1) {y x : Fin n}
    (hxy : φ y + R < φ x) :
    1 - 1 / (q : ℝ) ^ 2 ≤ tau (q := q) S ∧ 1 - 1 / (q : ℝ) ^ 2 ≤ tau (q := q) (rev S) :=
  ⟨lightconeLowerBound n q hq L S y (lightcone_ne_univ_of_potential hS φ hφ hxy),
    lightconeLowerBound n q hq L (rev S) y
      (lightcone_ne_univ_of_potential (isLayered_rev hS) φ (fun k => hφ (Fin.rev k)) hxy)⟩

theorem lightconeGraph : LightconeGraph := by
  intro n q _ G L R S hq hG hS y x hxy
  refine tau_ge_of_potential hq hS (G.dist y) (fun k => ?_) (y := y) (x := x) (by simpa using hxy)
  have h1 := (hG k).diff_dist_adj (u := y)
  have h2 := (hG k).symm.diff_dist_adj (u := y)
  omega

theorem gridAdj_potential (L : ℕ) {a b : Fin (L * L)} (h : gridAdj L a b) :
    a.1 / L + a.1 % L ≤ b.1 / L + b.1 % L + 1 ∧ b.1 / L + b.1 % L ≤ a.1 / L + a.1 % L + 1 := by
  unfold gridAdj at h
  generalize a.1 / L = r₁ at *
  generalize a.1 % L = c₁ at *
  generalize b.1 / L = r₂ at *
  generalize b.1 % L = c₂ at *
  omega

theorem lightconeGrid : LightconeGrid := by
  intro L q M R _ S hq hG hS hR
  have hL : 2 ≤ L := by omega
  have hpos : 0 < L * L := Nat.mul_pos (by omega) (by omega)
  have hsplit : L * L - 1 = (L - 1) + L * (L - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring_nf
    omega
  have hdiv : (L * L - 1) / L = L - 1 := by
    rw [hsplit, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have hmod : (L * L - 1) % L = L - 1 := by
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  refine tau_ge_of_potential hq hS (fun a => a.1 / L + a.1 % L) (fun k => gridAdj_potential L (hG k))
    (y := ⟨0, hpos⟩) (x := ⟨L * L - 1, by omega⟩) ?_
  simp only [Nat.zero_div, Nat.zero_mod, hdiv, hmod]
  omega

theorem lightconeLogDepth : LightconeLogDepth := by
  intro n q _ L R S hq hS hn
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn
  let y : Fin n := ⟨0, hn0⟩
  have hne : ∀ {S' : Fin L → Edge n}, IsLayered S' R → lightcone S' {y} ≠ univ := by
    intro S' hS' h
    obtain ⟨ls, hlen, hP, hSl⟩ := hS'
    have hc := card_foldr_layers_le {y} ls hP
    rw [← lightcone_eq_layers S' ls hSl, h, card_univ, Fintype.card_fin, card_singleton, hlen] at hc
    omega
  exact ⟨lightconeLowerBound n q hq L S y (hne hS), lightconeLowerBound n q hq L (rev S) y (hne (isLayered_rev hS))⟩

end StrongDesign
