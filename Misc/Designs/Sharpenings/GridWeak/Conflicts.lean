import Misc.Designs.Sharpenings.GridWeak.Boxes

/-!
# Conflicts of a set of sites with the layers of the brickwork

* `mwt_conf_le`, `mwt_layer_le`: a layer of disjoint gates gives the factor `eta q ^ conf G A`.
* `block_free`, `block_any`: conflicts in one block, the two layers of one direction.
* `mwt_grid_le`: `P + 1` periods of the brickwork give at least `4 (D - c) P` conflicts if `c < D` directions are cut by
  a side near `z`, and `D P` if `c = D`. This holds for every path of the set, so it bounds the weight `mwt` along the
  worst path. `wt_grid_le` is the same bound for the mean `wt` over the paths.
-/

open Finset Matrix

noncomputable section

namespace StrongDesign.GridWeak

open BlockEquilibration
open StrongDesign (brickLayer IsBrickOrder GateDisjoint)

variable {n L D : ℕ}

/-! ## One layer -/

/-- A gate without conflict keeps its two sites. -/
theorem Succ.mem_iff {G : List (Edge n)} {A A' : Finset (Fin n)} (h : Succ G A A') {e : Edge n} (he : e ∈ G)
    (hc : e.1.1 ∈ A ↔ e.1.2 ∈ A) {x : Fin n} (hx : x = e.1.1 ∨ x = e.1.2) : x ∈ A' ↔ x ∈ A := by
  have h1 := h.1 e he
  have h2 := h.2.1 e he hc
  rcases hx with rfl | rfl
  · exact h2
  · rw [← h1, h2, hc]

/-- A site that changes is on a gate in conflict. -/
theorem Succ.exists_conf {G : List (Edge n)} {A A' : Finset (Fin n)} (h : Succ G A A') {x : Fin n}
    (hx : ¬(x ∈ A' ↔ x ∈ A)) : ∃ e ∈ G, (x = e.1.1 ∨ x = e.1.2) ∧ ¬(e.1.1 ∈ A ↔ e.1.2 ∈ A) := by
  by_contra hno
  push Not at hno
  refine hx (h.2.2 x fun e he => ?_)
  by_contra hxe
  have hxe' : x = e.1.1 ∨ x = e.1.2 := by tauto
  exact hx (h.mem_iff he (hno e he hxe') hxe')

theorem Succ.eq_of_conf {G : List (Edge n)} {A A' : Finset (Fin n)} (h : Succ G A A') (h0 : conf G A = 0) :
    A' = A := by
  ext x
  by_contra hx
  obtain ⟨e, he, -, hc⟩ := h.exists_conf hx
  exact absurd (List.countP_eq_zero.1 h0 e he) (by simpa using hc)

theorem Succ.nonempty {G : List (Edge n)} {A A' : Finset (Fin n)} (h : Succ G A A') (hA : A'.Nonempty) :
    A.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  subst hne
  rw [h.eq_of_conf (List.countP_eq_zero.2 fun e _ => by simp)] at hA
  simp at hA

/-- The first gate `e` of a layer: `B` is `A` after `e`. -/
theorem succ_cons {e : Edge n} {G : List (Edge n)} (hG : ∀ f ∈ G, GateDisjoint e f) {A B : Finset (Fin n)}
    (hB : ∀ x, x ≠ e.1.1 → x ≠ e.1.2 → (x ∈ B ↔ x ∈ A)) (hB1 : e.1.1 ∈ B ↔ e.1.2 ∈ B)
    (hB2 : (e.1.1 ∈ A ↔ e.1.2 ∈ A) → (e.1.1 ∈ B ↔ e.1.1 ∈ A)) :
    conf G B = conf G A ∧ ∀ A', Succ G B A' → Succ (e :: G) A A' := by
  have h1 : ∀ f ∈ G, (f.1.1 ∈ B ↔ f.1.1 ∈ A) ∧ (f.1.2 ∈ B ↔ f.1.2 ∈ A) := fun f hf =>
    ⟨hB _ (hG f hf).1.symm (hG f hf).2.2.1.symm, hB _ (hG f hf).2.1.symm (hG f hf).2.2.2.symm⟩
  refine ⟨List.countP_congr fun f hf => by simp only [(h1 f hf).1, (h1 f hf).2], fun A' h => ?_⟩
  have e1 : e.1.1 ∈ A' ↔ e.1.1 ∈ B := h.2.2 _ fun f hf => ⟨(hG f hf).1, (hG f hf).2.1⟩
  have e2 : e.1.2 ∈ A' ↔ e.1.2 ∈ B := h.2.2 _ fun f hf => ⟨(hG f hf).2.2.1, (hG f hf).2.2.2⟩
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · rw [e1, e2, hB1]
    · exact h.1 f hf
  · intro f hf hc
    rcases List.mem_cons.1 hf with rfl | hf
    · rw [e1, hB2 hc]
    · rw [h.2.1 f hf (by rw [(h1 f hf).1, (h1 f hf).2, hc]), (h1 f hf).1]
  · have he := hx e List.mem_cons_self
    rw [h.2.2 x fun f hf => hx f (List.mem_cons_of_mem _ hf), hB x he.1 he.2]

theorem mwt_conf_le {q b : ℝ} (hq : 1 < q) {W : List (Edge n)} : ∀ {G : List (Edge n)}, G.Pairwise GateDisjoint →
    ∀ {A : Finset (Fin n)}, (∀ A', Succ G A A' → mwt q W A' ≤ b) → mwt q (G ++ W) A ≤ eta q ^ conf G A * b
  | [], _, A, h => by simpa [conf] using h A ⟨by simp, by simp, by simp⟩
  | e :: G, hG, A, h => by
    obtain ⟨hG1, hG2⟩ := List.pairwise_cons.1 hG
    have key : ∀ B : Finset (Fin n), (∀ x, x ≠ e.1.1 → x ≠ e.1.2 → (x ∈ B ↔ x ∈ A)) → (e.1.1 ∈ B ↔ e.1.2 ∈ B) →
        ((e.1.1 ∈ A ↔ e.1.2 ∈ A) → (e.1.1 ∈ B ↔ e.1.1 ∈ A)) → mwt q (G ++ W) B ≤ eta q ^ conf G A * b := by
      intro B h1 h2 h3
      obtain ⟨hc, hs⟩ := succ_cons hG1 h1 h2 h3
      rw [← hc]
      exact mwt_conf_le hq hG2 fun A' hA' => h A' (hs A' hA')
    have hm : ∀ u v x, x ∈ pullback A u v ↔ (if x = u then v else x) ∈ A := fun u v x => by
      simp [pullback, relabel, Function.update_apply]
    have h1 := key (pullback A e.1.1 e.1.2) (fun x h1 _ => by simp [hm, h1]) (by simp [hm]) fun h => by simp [hm, h]
    have h2 := key (pullback A e.1.2 e.1.1) (fun x _ h2 => by simp [hm, h2]) (by simp [hm]) fun _ => by simp [hm]
    have h3 := max_le h1 h2
    rw [List.cons_append, mwt_cons, maxAct, conf, List.countP_cons, ← conf]
    by_cases hc : e.1.1 ∈ A ↔ e.1.2 ∈ A
    · simp only [Crosses, hc, not_true_eq_false, decide_false, ite_false, Bool.false_eq_true, one_mul, add_zero]
      linarith only [h3]
    · simp only [Crosses, hc, not_false_eq_true, decide_true, ite_true, pow_succ]
      linarith only [mul_le_mul_of_nonneg_left h3 (zero_lt_eta hq).le]

theorem mwt_layer_le {q : ℝ} (hq : 1 < q) {G W : List (Edge n)} (hG : G.Pairwise GateDisjoint)
    {A : Finset (Fin n)} (M : ℕ) (h : ∀ A', Succ G A A' → A'.Nonempty → mwt q W A' ≤ eta q ^ (M - conf G A)) :
    mwt q (G ++ W) A ≤ eta q ^ M := by
  refine (mwt_conf_le hq hG (b := eta q ^ (M - conf G A)) fun A' hA' => ?_).trans ?_
  · rcases A'.eq_empty_or_nonempty with rfl | hne
    · rw [mwt_empty]
      exact pow_nonneg (zero_lt_eta hq).le _
    · exact h A' hA' hne
  · rw [← pow_add]
    exact pow_le_pow_of_le_one (zero_lt_eta hq).le (eta_le_one hq) (by omega)

/-- The two layers of a block. -/
theorem mwt_block_le {q : ℝ} (hq : 1 < q) {j : Fin D} {p p' : Fin 2} {W : List (Edge (L ^ D))}
    {A : Finset (Fin (L ^ D))} (M : ℕ)
    (h : ∀ A₁ A₂, Succ (brickLayer L D j p) A A₁ → Succ (brickLayer L D j p') A₁ A₂ → A₂.Nonempty →
      mwt q W A₂ ≤ eta q ^ (M - (conf (brickLayer L D j p) A + conf (brickLayer L D j p') A₁))) :
    mwt q (brickLayer L D j p ++ (brickLayer L D j p' ++ W)) A ≤ eta q ^ M := by
  refine mwt_layer_le hq (GridDBrick.brickLayer_pairwise j p) M fun A₁ h₁ _ => ?_
  refine mwt_layer_le hq (GridDBrick.brickLayer_pairwise j p') _ fun A₂ h₂ hne => ?_
  rw [Nat.sub_sub]
  exact h A₁ A₂ h₁ h₂ hne

/-! ## Lines of the grid -/

/-- The site `x` with the digit `j` replaced by `a`. -/
def st (x : Fin (L ^ D)) (j : Fin D) (a : ℕ) : Fin (L ^ D) :=
  if h : a < L then finFunctionFinEquiv (Function.update (finFunctionFinEquiv.symm x) j ⟨a, h⟩) else x

theorem symm_val (x : Fin (L ^ D)) (i : Fin D) : ((finFunctionFinEquiv.symm x i : Fin L) : ℕ) = dg x i :=
  finFunctionFinEquiv_symm_apply_val x i

theorem dg_ext {x y : Fin (L ^ D)} (h : ∀ i, dg x i = dg y i) : x = y :=
  finFunctionFinEquiv.symm.injective (funext fun i => Fin.ext (by rw [symm_val, symm_val, h]))

theorem dg_st_self (x : Fin (L ^ D)) (j : Fin D) {a : ℕ} (h : a < L) : dg (st x j a) j = a := by
  rw [st, dite_eq_left h, dg_equiv, Function.update_self]

theorem dg_st_ne (x : Fin (L ^ D)) {i j : Fin D} (hij : i ≠ j) (a : ℕ) : dg (st x j a) i = dg x i := by
  unfold st
  split_ifs with h
  · rw [dg_equiv, Function.update_of_ne hij, symm_val]
  · rfl

theorem st_dg (x : Fin (L ^ D)) (j : Fin D) : st x j (dg x j) = x := dg_ext fun i => by
  by_cases h : i = j
  · rw [h, dg_st_self x j (dg_lt x j)]
  · rw [dg_st_ne x h]

theorem st_st (x : Fin (L ^ D)) (j : Fin D) (a : ℕ) {b : ℕ} (hb : b < L) : st (st x j a) j b = st x j b :=
  dg_ext fun i => by
    by_cases h : i = j
    · rw [h, dg_st_self _ j hb, dg_st_self _ j hb]
    · rw [dg_st_ne _ h, dg_st_ne _ h, dg_st_ne _ h]

theorem st_comm (x : Fin (L ^ D)) {i j : Fin D} (hij : i ≠ j) {a b : ℕ} (ha : a < L) (hb : b < L) :
    st (st x i a) j b = st (st x j b) i a := dg_ext fun l => by
  by_cases h : l = i
  · rw [h, dg_st_ne _ hij, dg_st_self _ i ha, dg_st_self _ i ha]
  · by_cases h' : l = j
    · rw [h', dg_st_self _ j hb, dg_st_ne _ hij.symm, dg_st_self _ j hb]
    · rw [dg_st_ne _ h', dg_st_ne _ h, dg_st_ne _ h, dg_st_ne _ h']

theorem exists_gate {j : Fin D} {p : Fin 2} {x : Fin (L ^ D)} (hp : dg x j % 2 = p.1) (h : dg x j + 1 < L) :
    ∃ e ∈ brickLayer L D j p, e.1.1 = x ∧ e.1.2 = st x j (dg x j + 1) :=
  ⟨_, GridDBrick.brickGate_mem hp h, rfl, by
    rw [st, dite_eq_left h]
    exact Fin.ext (finFunctionFinEquiv_update_succ j x h).symm⟩

theorem of_gate {j : Fin D} {p : Fin 2} {e : Edge (L ^ D)} (he : e ∈ brickLayer L D j p) :
    dg e.1.1 j % 2 = p.1 ∧ dg e.1.1 j + 1 < L ∧ e.1.2 = st e.1.1 j (dg e.1.1 j + 1) := by
  obtain ⟨x, h, hp, rfl⟩ := GridDBrick.mem_brickLayer he
  refine ⟨hp, h, ?_⟩
  rw [st, dite_eq_left (show dg (brickGate L D j x h).1.1 j + 1 < L from h)]
  exact Fin.ext (finFunctionFinEquiv_update_succ j x h).symm

/-- `x` is the lower end of a gate of the layer `(j, p)` in conflict with `A`. -/
def IsC (j : Fin D) (p : Fin 2) (A : Finset (Fin (L ^ D))) (x : Fin (L ^ D)) : Prop :=
  dg x j % 2 = p.1 ∧ dg x j + 1 < L ∧ ¬(x ∈ A ↔ st x j (dg x j + 1) ∈ A)

theorem isC_of_gate {j : Fin D} {p : Fin 2} {A : Finset (Fin (L ^ D))} {e : Edge (L ^ D)}
    (he : e ∈ brickLayer L D j p) (hc : ¬(e.1.1 ∈ A ↔ e.1.2 ∈ A)) : IsC j p A e.1.1 := by
  obtain ⟨h1, h2, h3⟩ := of_gate he
  exact ⟨h1, h2, h3 ▸ hc⟩

theorem card_le_conf {j : Fin D} {p : Fin 2} {A C : Finset (Fin (L ^ D))} (h : ∀ x ∈ C, IsC j p A x) :
    C.card ≤ conf (brickLayer L D j p) A := by
  unfold conf
  rw [List.countP_eq_length_filter, ← List.length_map (f := fun e : Edge (L ^ D) => e.1.1)]
  refine le_trans (Finset.card_le_card fun x hx => ?_) (List.toFinset_card_le _)
  obtain ⟨h1, h2, h3⟩ := h x hx
  obtain ⟨e, he, rfl, he2⟩ := exists_gate h1 h2
  rw [List.mem_toFinset, List.mem_map]
  exact ⟨e, List.mem_filter.2 ⟨he, by simpa [he2] using h3⟩, rfl⟩

theorem closed_st {j : Fin D} {p : Fin 2} {A : Finset (Fin (L ^ D))}
    (hA : ∀ e ∈ brickLayer L D j p, (e.1.1 ∈ A ↔ e.1.2 ∈ A)) (x : Fin (L ^ D)) {a : ℕ} (ha : a % 2 = p.1)
    (h : a + 1 < L) : st x j a ∈ A ↔ st x j (a + 1) ∈ A := by
  have hd : dg (st x j a) j = a := dg_st_self x j (by omega)
  obtain ⟨e, he, h1, h2⟩ := exists_gate (p := p) (x := st x j a) (by rw [hd, ha]) (by rw [hd]; exact h)
  have := hA e he
  rwa [h1, h2, hd, st_st x j a h] at this

/-- A site away from the sides is on a gate of each layer of direction `j`. -/
theorem touched {j : Fin D} (p : Fin 2) {x : Fin (L ^ D)} (h1 : 1 ≤ dg x j) (h2 : dg x j + 2 ≤ L) :
    ∃ e ∈ brickLayer L D j p, x = e.1.1 ∨ x = e.1.2 := by
  by_cases hp : dg x j % 2 = p.1
  · obtain ⟨e, he, h, -⟩ := exists_gate hp (by omega)
    exact ⟨e, he, Or.inl h.symm⟩
  · have hd : dg (st x j (dg x j - 1)) j = dg x j - 1 := dg_st_self x j (by omega)
    obtain ⟨e, he, -, h⟩ := exists_gate (p := p) (x := st x j (dg x j - 1)) (by rw [hd]; omega) (by omega)
    refine ⟨e, he, Or.inr ?_⟩
    rw [h, hd, st_st _ _ _ (by omega), Nat.sub_add_cancel h1, st_dg]

theorem exists_step {Q : ℕ → Prop} {a b : ℕ} (ha : Q a) (hab : a ≤ b) (hb : ¬Q b) :
    ∃ c, a ≤ c ∧ c < b ∧ Q c ∧ ¬Q (c + 1) := by
  by_contra h
  push Not at h
  exact hb (Nat.le_induction (P := fun c _ => c ≤ b → Q c) (fun _ => ha)
    (fun c hc ih hcb => h c hc hcb (ih (Nat.le_of_succ_le hcb))) b hab le_rfl)

/-- A set that is closed under one layer has two conflicts with the other one on each line that it meets. -/
theorem two_conf {j : Fin D} {p p' : Fin 2} (hp : p ≠ p') {A : Finset (Fin (L ^ D))}
    (hA : ∀ e ∈ brickLayer L D j p, (e.1.1 ∈ A ↔ e.1.2 ∈ A)) (hs : ∀ x ∈ A, 1 ≤ dg x j ∧ dg x j + 2 ≤ L)
    {x : Fin (L ^ D)} (hx : x ∈ A) :
    ∃ C : Finset (Fin (L ^ D)), C.card = 2 ∧ ∀ y ∈ C, IsC j p' A y ∧ ∀ i, i ≠ j → dg y i = dg x i := by
  have hv : p.1 ≠ p'.1 := fun h => hp (Fin.ext h)
  have hx1 := hs x hx
  have mk : ∀ a, a + 1 < L → ¬(st x j a ∈ A ↔ st x j (a + 1) ∈ A) →
      IsC j p' A (st x j a) ∧ ∀ i, i ≠ j → dg (st x j a) i = dg x i := by
    intro a ha hc
    have hd : dg (st x j a) j = a := dg_st_self x j (by omega)
    have : a % 2 ≠ p.1 := fun h => hc (closed_st hA x h ha)
    refine ⟨⟨by rw [hd]; omega, by rw [hd]; exact ha, ?_⟩, fun i hi => dg_st_ne x hi a⟩
    rwa [hd, st_st x j a ha]
  have hmem : st x j (dg x j) ∈ A := by rwa [st_dg]
  have h0 : st x j 0 ∉ A := fun h => by
    have := (hs _ h).1
    rw [dg_st_self x j (by omega)] at this
    omega
  have h1 : st x j (L - 1) ∉ A := fun h => by
    have := (hs _ h).2
    rw [dg_st_self x j (by omega)] at this
    omega
  obtain ⟨a, -, ha, ha1, ha2⟩ := exists_step (Q := fun a => st x j a ∉ A) h0 (Nat.zero_le (dg x j)) (not_not.2 hmem)
  obtain ⟨b, hb, hb', hb1, hb2⟩ := exists_step (Q := fun a => st x j a ∈ A) hmem (b := L - 1) (by omega) h1
  have hab : st x j a ≠ st x j b := fun h => by
    have := congrArg (fun y => dg y j) h
    simp only [dg_st_self x j (show a < L by omega), dg_st_self x j (show b < L by omega)] at this
    omega
  refine ⟨{st x j a, st x j b}, Finset.card_pair hab, fun y hy => ?_⟩
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact mk a (by omega) (by tauto)
  · rw [Finset.mem_singleton.1 hy]
    exact mk b (by omega) (by tauto)

/-- If `A` looks the same on the lines with digits `c`, `c'` in the direction `j₀`, a conflict on one has a twin. -/
theorem two_twin {j₀ j : Fin D} (hj : j₀ ≠ j) {p : Fin 2} {A : Finset (Fin (L ^ D))} {c c' : ℕ} (hc' : c' < L)
    (hcc : c ≠ c') (h : ∀ v, dg v j₀ = c → (v ∈ A ↔ st v j₀ c' ∈ A)) {w : Fin (L ^ D)} (hw : IsC j p A w)
    (hwc : dg w j₀ = c) : 2 ≤ conf (brickLayer L D j p) A := by
  obtain ⟨h1, h2, h3⟩ := hw
  have hd : dg (st w j₀ c') j = dg w j := dg_st_ne w hj.symm c'
  have hne : w ≠ st w j₀ c' := fun h => hcc (by rw [← hwc, ← dg_st_self w j₀ hc', ← h])
  have hw' : IsC j p A (st w j₀ c') := by
    refine ⟨by rw [hd, h1], by rw [hd]; exact h2, ?_⟩
    rw [hd, st_comm w hj hc' h2, ← h w hwc, ← h _ (by rw [dg_st_ne _ hj, hwc])]
    exact h3
  rw [← Finset.card_pair hne]
  refine card_le_conf fun x hx => ?_
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact ⟨h1, h2, h3⟩
  · rwa [Finset.mem_singleton.1 hx]

/-! ## One block -/

/-- One block in a direction in which the sets stay away from the sides. -/
theorem block_free {j₀ j : Fin D} (hj : j₀ ≠ j) {p₀ p p' : Fin 2} (hp : p ≠ p') {A A₁ A₂ : Finset (Fin (L ^ D))}
    (hA : ∀ e ∈ brickLayer L D j₀ p₀, (e.1.1 ∈ A ↔ e.1.2 ∈ A)) (h₁ : Succ (brickLayer L D j p) A A₁)
    (h₂ : Succ (brickLayer L D j p') A₁ A₂) (hne : A₂.Nonempty)
    (hs : ∀ x, x ∈ A ∨ x ∈ A₁ ∨ x ∈ A₂ → 1 ≤ dg x j ∧ dg x j + 2 ≤ L) :
    4 ≤ conf (brickLayer L D j p) A + conf (brickLayer L D j p') A₁ + idle j₀ p₀ A ∧ idle j p' A₂ = 0 := by
  have hs₁ : ∀ x ∈ A₁, 1 ≤ dg x j ∧ dg x j + 2 ≤ L := fun x hx => hs x (Or.inr (Or.inl hx))
  obtain ⟨x₁, hx₁⟩ := h₂.nonempty hne
  have hc2 : 2 ≤ conf (brickLayer L D j p') A₁ := by
    obtain ⟨C, hC, h⟩ := two_conf hp h₁.1 hs₁ hx₁
    exact hC ▸ card_le_conf fun y hy => (h y hy).1
  constructor
  · unfold idle
    split_ifs with hi
    · by_cases h0 : conf (brickLayer L D j p) A = 0
      · rw [h₁.eq_of_conf h0] at hx₁
        obtain ⟨e, he, hxe⟩ := touched p (hs x₁ (Or.inl hx₁)).1 (hs x₁ (Or.inl hx₁)).2
        have hc : e.1.1 ∈ A ↔ e.1.2 ∈ A := by simpa using List.countP_eq_zero.1 h0 e he
        have h12 : e.1.1 ∈ A ∧ e.1.2 ∈ A := by
          rcases hxe with rfl | rfl
          · exact ⟨hx₁, hc.1 hx₁⟩
          · exact ⟨hc.2 hx₁, hx₁⟩
        have : 2 ≤ A.card := by
          rw [← Finset.card_pair e.2]
          exact Finset.card_le_card (Finset.insert_subset h12.1 (Finset.singleton_subset_iff.2 h12.2))
        omega
      · have := (h₁.nonempty ⟨x₁, hx₁⟩).card_pos
        omega
    · push Not at hi
      obtain ⟨x, hxA, e, he, hxe⟩ := hi
      obtain ⟨-, he2, he3⟩ := of_gate he
      have hc := hA e he
      have hd1 : dg e.1.2 j₀ = dg e.1.1 j₀ + 1 := by rw [he3, dg_st_self _ _ he2]
      have h12 : e.1.1 ∈ A ∧ e.1.2 ∈ A := by
        by_cases h : x = e.1.1
        · exact ⟨h ▸ hxA, hc.1 (h ▸ hxA)⟩
        · exact ⟨hc.2 (hxe h ▸ hxA), hxe h ▸ hxA⟩
      by_cases hb : e.1.1 ∈ A₁ ∧ e.1.2 ∈ A₁
      · obtain ⟨C, hC, h⟩ := two_conf hp h₁.1 hs₁ hb.1
        obtain ⟨C', hC', h'⟩ := two_conf hp h₁.1 hs₁ hb.2
        have hdis : Disjoint C C' := Finset.disjoint_left.2 fun y hy hy' => by
          have := (h y hy).2 j₀ hj
          have := (h' y hy').2 j₀ hj
          omega
        have : (C ∪ C').card ≤ conf (brickLayer L D j p') A₁ := card_le_conf fun y hy =>
          (Finset.mem_union.1 hy).elim (fun hy => (h y hy).1) fun hy => (h' y hy).1
        rw [Finset.card_union_of_disjoint hdis] at this
        omega
      · -- the layer `(j₀, p₀)` pairs the two lines site by site
        have hT : ∀ v, dg v j₀ = dg e.1.1 j₀ → (v ∈ A ↔ st v j₀ (dg e.1.1 j₀ + 1) ∈ A) := fun v hv => by
          have := closed_st hA v (of_gate he).1 he2
          rwa [← hv, st_dg, hv] at this
        have hT' : ∀ v, dg v j₀ = dg e.1.1 j₀ + 1 → (v ∈ A ↔ st v j₀ (dg e.1.1 j₀) ∈ A) := fun v hv => by
          have := closed_st hA v (of_gate he).1 he2
          rw [this, ← hv, st_dg]
        have hline : ∀ y ∈ A, y ∉ A₁ → ∃ w, IsC j p A w ∧ dg w j₀ = dg y j₀ := fun y hy hy' => by
          obtain ⟨f, hf, hyf, hfc⟩ := h₁.exists_conf (x := y) (by tauto)
          refine ⟨f.1.1, isC_of_gate hf hfc, ?_⟩
          rcases hyf with rfl | rfl
          · rfl
          · rw [(of_gate hf).2.2, dg_st_ne _ hj]
        have : 2 ≤ conf (brickLayer L D j p) A := by
          by_cases h : e.1.1 ∈ A₁
          · obtain ⟨w, hw, hw'⟩ := hline _ h12.2 fun h' => hb ⟨h, h'⟩
            exact two_twin hj (by omega) (by omega) hT' hw (hw'.trans hd1)
          · obtain ⟨w, hw, hw'⟩ := hline _ h12.1 h
            exact two_twin hj he2 (by omega) hT hw hw'
        omega
  · obtain ⟨x, hx⟩ := hne
    have hx' := hs x (Or.inr (Or.inr hx))
    obtain ⟨e, he, hxe⟩ := touched p' hx'.1 hx'.2
    refine ite_eq_right fun h => ?_
    have := h x hx e he
    tauto

/-- One block in any direction. -/
theorem block_any (hL : 5 ≤ L) {j : Fin D} {p p' : Fin 2} (hp : p ≠ p') {A A₁ A₂ : Finset (Fin (L ^ D))}
    (h₁ : Succ (brickLayer L D j p) A A₁) (h₂ : Succ (brickLayer L D j p') A₁ A₂) (hne : A₂.Nonempty)
    {u : ℕ} (hu : u < L) (hs : ∀ x, x ∈ A ∨ x ∈ A₁ → dg x j ≠ u) :
    1 ≤ conf (brickLayer L D j p) A + conf (brickLayer L D j p') A₁ ∧
      idle j p' A₂ ≤ conf (brickLayer L D j p) A + conf (brickLayer L D j p') A₁ := by
  have hv : p.1 ≠ p'.1 := fun h => hp (Fin.ext h)
  constructor
  · by_contra hlt
    have h0 : conf (brickLayer L D j p) A = 0 ∧ conf (brickLayer L D j p') A₁ = 0 := by omega
    have hcl : ∀ e ∈ brickLayer L D j p', (e.1.1 ∈ A₁ ↔ e.1.2 ∈ A₁) := fun e he => by
      simpa using List.countP_eq_zero.1 h0.2 e he
    obtain ⟨x, hx⟩ := h₂.nonempty hne
    -- `A₁` is closed under both layers, so it contains the line of `x`
    have hstep : ∀ a, a + 1 < L → (st x j a ∈ A₁ ↔ st x j (a + 1) ∈ A₁) := fun a ha => by
      by_cases h : a % 2 = p.1
      · exact closed_st h₁.1 x h ha
      · exact closed_st hcl x (by omega) ha
    have hall : ∀ a, a < L → (st x j a ∈ A₁ ↔ st x j 0 ∈ A₁) := by
      intro a
      induction a with
      | zero => exact fun _ => Iff.rfl
      | succ a ih => exact fun ha => (hstep a ha).symm.trans (ih (by omega))
    have : st x j u ∈ A₁ := by
      rw [hall u hu, ← hall _ (dg_lt x j), st_dg]
      exact hx
    exact hs _ (Or.inr this) (dg_st_self x j hu)
  · unfold idle
    split_ifs with hi
    swap
    · exact Nat.zero_le _
    -- each `x ∈ A₂` is at a side; its neighbour is on a gate in conflict
    have hside : ∀ x ∈ A₂, dg x j = 0 ∨ dg x j = L - 1 := fun x hx => by
      by_contra h
      have := dg_lt x j
      obtain ⟨e, he, hxe⟩ := touched p' (x := x) (j := j) (by omega) (by omega)
      have := hi x hx e he
      tauto
    have hmem : ∀ x ∈ A₂, x ∈ A₁ := fun x hx => (h₂.2.2 x (hi x hx)).1 hx
    have hcf : ∀ y ∈ A₁, ∀ e ∈ brickLayer L D j p', y = e.1.1 ∨ y = e.1.2 → IsC j p' A₁ e.1.1 := by
      intro y hy e he hye
      refine isC_of_gate he fun hc => ?_
      have := hi y ((h₂.mem_iff he hc hye).2 hy) e he
      tauto
    have hC : ∀ x ∈ A₂, IsC j p' A₁ (st x j (if dg x j = 0 then 1 else L - 3)) := by
      intro x hx
      have hxA := hmem x hx
      by_cases h : dg x j = 0
      · have hp' : p'.1 ≠ 0 := fun h' => by
          obtain ⟨e, he, h1, -⟩ := exists_gate (p := p') (x := x) (j := j) (by rw [h, h']) (by omega)
          exact (hi x hx e he).1 h1.symm
        have h1 : st x j 1 ∈ A₁ := by
          rw [← closed_st h₁.1 x (a := 0) (by omega) (by omega), ← h, st_dg]
          exact hxA
        have hd : dg (st x j 1) j = 1 := dg_st_self x j (by omega)
        obtain ⟨e, he, h2, -⟩ := exists_gate (p := p') (x := st x j 1) (j := j) (by omega) (by omega)
        rw [ite_eq_left h, ← h2]
        exact hcf _ h1 e he (Or.inl h2.symm)
      · have hx1 : dg x j = L - 1 := (hside x hx).resolve_left h
        have hd2 : dg (st x j (L - 2)) j = L - 2 := dg_st_self x j (by omega)
        have hst : st x j (L - 2 + 1) = x := by rw [show L - 2 + 1 = dg x j by omega, st_dg]
        have hp' : (L - 2) % 2 ≠ p'.1 := fun h' => by
          obtain ⟨e, he, -, h1⟩ := exists_gate (p := p') (x := st x j (L - 2)) (j := j) (by omega) (by omega)
          rw [hd2, st_st _ _ _ (by omega), hst] at h1
          exact (hi x hx e he).2 h1.symm
        have h1 : st x j (L - 2) ∈ A₁ := by
          rw [closed_st h₁.1 x (a := L - 2) (by omega) (by omega), hst]
          exact hxA
        have hd : dg (st x j (L - 3)) j = L - 3 := dg_st_self x j (by omega)
        obtain ⟨e, he, h2, h3⟩ := exists_gate (p := p') (x := st x j (L - 3)) (j := j) (by omega) (by omega)
        rw [hd, st_st _ _ _ (by omega), show L - 3 + 1 = L - 2 by omega] at h3
        rw [ite_eq_right h, ← h2]
        exact hcf _ h1 e he (Or.inr h3.symm)
    have hinj : Set.InjOn (fun x : Fin (L ^ D) => st x j (if dg x j = 0 then 1 else L - 3))
        (A₂ : Set (Fin (L ^ D))) := by
      intro x hx y hy hxy
      have hxy' : ∀ i, dg (st x j (if dg x j = 0 then 1 else L - 3)) i =
        dg (st y j (if dg y j = 0 then 1 else L - 3)) i := fun i => congrArg (fun v => dg v i) hxy
      refine dg_ext fun i => ?_
      by_cases h : i = j
      · subst h
        have h1 := hxy' i
        rw [dg_st_self _ _ (by split_ifs <;> omega), dg_st_self _ _ (by split_ifs <;> omega)] at h1
        have h2 := hside x hx
        have h3 := hside y hy
        split_ifs at h1 <;> omega
      · have h1 := hxy' i
        rwa [dg_st_ne _ h, dg_st_ne _ h] at h1
    rw [← Finset.card_image_of_injOn hinj]
    refine (card_le_conf fun y hy => ?_).trans (Nat.le_add_left _ _)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact hC x hx

/-! ## The order of the layers -/

theorem order_ne {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (t : ℕ) {k : ℕ} (hk : 0 < k) (hk' : k < 2 * D) :
    σ (t + k) ≠ σ t := by
  intro h
  have hbij : Function.Bijective fun t : Fin (2 * D) => σ t.1 :=
    (Fintype.bijective_iff_surjective_and_card _).2
      ⟨fun a => (hσ.2 a).elim fun t ht => ⟨⟨t, ht.1⟩, ht.2⟩, by simp [mul_comm]⟩
  have hmod : ∀ t, σ (t % (2 * D)) = σ t := fun t => by
    conv_rhs => rw [← Nat.mod_add_div t (2 * D)]
    exact (GridDBrick.order_periodic hσ _ _).symm
  have h1 := hbij.1 (a₁ := ⟨(t + k) % (2 * D), Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨t % (2 * D), Nat.mod_lt _ (by omega)⟩)
    (by simp only [hmod, h])
  have h2 : k ≡ 0 [MOD 2 * D] := Nat.ModEq.add_left_cancel' t (congrArg Fin.val h1)
  have h3 : k % (2 * D) = 0 % (2 * D) := h2
  rw [Nat.mod_eq_of_lt hk', Nat.zero_mod] at h3
  omega

/-- The two layers of block `s` have different parities, and block `s + 1` has a new direction. -/
theorem order_block (hD : 2 ≤ D) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    (hpair : ∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) (s : ℕ) :
    (σ (2 * s)).2 ≠ (σ (2 * s + 1)).2 ∧ (σ (2 * s)).1 ≠ (σ (2 * (s + 1))).1 := by
  have h1 : (σ (2 * s)).2 ≠ (σ (2 * s + 1)).2 := fun h =>
    order_ne hσ (2 * s) one_pos (by omega) (Prod.ext (hpair s) h.symm)
  refine ⟨h1, fun h => ?_⟩
  by_cases h2 : (σ (2 * (s + 1))).2 = (σ (2 * s)).2
  · exact order_ne hσ (2 * s) two_pos (by omega) (Prod.ext h.symm h2)
  · exact order_ne hσ (2 * s + 1) one_pos (by omega)
      (Prod.ext (h.symm.trans (hpair s).symm) (show (σ (2 * (s + 1))).2 = _ by omega))

/-- The number of blocks `s, …, E - 1` whose direction is not in `C`. -/
def fr (σ : ℕ → Fin D × Fin 2) (C : Finset (Fin D)) (s E : ℕ) : ℕ :=
  ∑ t ∈ Finset.Ico s E, if (σ (2 * t)).1 ∉ C then 1 else 0

theorem le_fr {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (hpair : ∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1)
    (C : Finset (Fin D)) (m : ℕ) : ∀ P, (D - C.card) * P ≤ fr σ C (D * m) (D * m + D * P)
  | 0 => by simp
  | P + 1 => by
    have h1 : D - C.card ≤ fr σ C (D * m + D * P) (D * m + D * (P + 1)) := by
      unfold fr
      rw [← Finset.card_filter]
      calc D - C.card = Cᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]
        _ ≤ (Finset.image (fun t => (σ (2 * t)).1) _).card := Finset.card_le_card fun j hj => ?_
        _ ≤ _ := Finset.card_image_le
      obtain ⟨t, ht, hjt⟩ := hσ.2 (j, 0)
      have h2 : (σ (2 * (t / 2))).1 = j := by
        rcases Nat.mod_two_eq_zero_or_one t with h | h
        · rw [show 2 * (t / 2) = t by omega, hjt]
        · rw [← hpair, show 2 * (t / 2) + 1 = t by omega, hjt]
      have h3 : (σ (2 * (D * m + D * P + t / 2))).1 = j := by
        rw [show 2 * (D * m + D * P + t / 2) = 2 * (t / 2) + 2 * D * (m + P) by ring,
          GridDBrick.order_periodic hσ, h2]
      refine Finset.mem_image.2 ⟨D * m + D * P + t / 2, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, ?_⟩, ?_⟩, h3⟩
      · rw [mul_add, mul_one]
        omega
      · rw [h3]
        exact Finset.mem_compl.1 hj
    have h2 := le_fr hσ hpair C m P
    have h3 : fr σ C (D * m) (D * m + D * P) + fr σ C (D * m + D * P) (D * m + D * (P + 1)) =
        fr σ C (D * m) (D * m + D * (P + 1)) :=
      Finset.sum_Ico_consecutive _ (Nat.le_add_right _ _) (by rw [mul_add]; omega)
    rw [mul_add, mul_one]
    omega

theorem slab_block {σ : ℕ → Fin D × Fin 2} (hpair : ∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) (s N : ℕ) :
    slab L D σ (2 * s) (2 * (N + 1)) = brickLayer L D (σ (2 * s)).1 (σ (2 * s)).2 ++
      (brickLayer L D (σ (2 * s)).1 (σ (2 * s + 1)).2 ++ slab L D σ (2 * (s + 1)) (2 * N)) := by
  rw [← hpair s]
  conv_rhs => rw [hpair s]
  change (List.range' (2 * s) (2 * N + 1 + 1)).flatMap _ = _
  rw [List.range'_succ, List.range'_succ, List.flatMap_cons, List.flatMap_cons, hpair s]
  rfl

theorem Succ.subset_box {j : Fin D} {p : Fin 2} {A A' : Finset (Fin (L ^ D))} (h : Succ (brickLayer L D j p) A A')
    {z : Fin (L ^ D)} {b : ℕ} (hA : A ⊆ box z b) : A' ⊆ box z (b + 1) := by
  intro x hx
  by_cases hxA : x ∈ A
  · exact box_mono z (Nat.le_succ b) (hA hxA)
  · obtain ⟨e, he, hxe, hc⟩ := h.exists_conf (x := x) (by tauto)
    have hadj := GridDBrick.gridDAdj_of_mem_brickLayer he
    rcases hxe with rfl | rfl
    · refine mem_box_of_adj (x := e.1.2) ?_ (hA (by tauto))
      obtain ⟨i, h1, h2⟩ := hadj
      exact ⟨i, fun j hj => (h1 j hj).symm, h2.symm⟩
    · exact mem_box_of_adj hadj (hA (by tauto))

/-- A box of radius `R` with `2 R + 2 ≤ L` misses a value of each digit. -/
theorem exists_dg_ne (z : Fin (L ^ D)) {R : ℕ} (hL : 2 * R + 2 ≤ L) (j : Fin D) :
    ∃ u < L, ∀ x ∈ box z R, dg x j ≠ u := by
  by_cases h : R < dg z j
  · refine ⟨0, by omega, fun x hx => ?_⟩
    have := mem_box.1 hx j
    omega
  · refine ⟨L - 1, by omega, fun x hx => ?_⟩
    have := mem_box.1 hx j
    omega

/-- At least one conflict for each block. -/
theorem mwt_blocks_any {q : ℝ} (hq : 1 < q) (hD : 2 ≤ D) {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ) (hpair : ∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) (z : Fin (L ^ D)) {R : ℕ} (hL5 : 5 ≤ L)
    (hL : 2 * R + 2 ≤ L) : ∀ (N s b : ℕ) (A : Finset (Fin (L ^ D))), A ⊆ box z b → b + 2 * N ≤ R →
      mwt q (slab L D σ (2 * s) (2 * N)) A ≤ eta q ^ N
  | 0, s, b, A, _, _ => by
    change (if A = ∅ then (0 : ℝ) else 1) ≤ 1
    split_ifs <;> norm_num
  | N + 1, s, b, A, hA, hb => by
    rw [slab_block hpair]
    refine mwt_block_le hq _ fun A₁ A₂ h₁ h₂ hne => ?_
    have hA₁ := h₁.subset_box hA
    obtain ⟨u, hu, hu'⟩ := exists_dg_ne z hL (σ (2 * s)).1
    have := (block_any hL5 (order_block hD hσ hpair s).1 h₁ h₂ hne hu fun x hx => hu' x
      (hx.elim (fun h => box_mono z (by omega) (hA h)) fun h => box_mono z (by omega) (hA₁ h))).1
    exact (mwt_blocks_any hq hD hσ hpair z hL5 hL N (s + 1) (b + 2) A₂ (h₂.subset_box hA₁) (by omega)).trans
      (pow_le_pow_of_le_one (zero_lt_eta hq).le (eta_le_one hq) (by omega))

/-- Four conflicts for each block whose direction is not cut, less the credit `idle` of the start set. -/
theorem mwt_blocks_free {q : ℝ} (hq : 1 < q) (hD : 2 ≤ D) {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ) (hpair : ∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) (z : Fin (L ^ D)) {R : ℕ} (hL5 : 5 ≤ L)
    (hL : 2 * R + 2 ≤ L) : ∀ (N s b : ℕ) (A : Finset (Fin (L ^ D))), A ⊆ box z b → b + 2 * N ≤ R →
      (∀ e ∈ brickLayer L D (σ (2 * s)).1 (σ (2 * s + 1)).2, (e.1.1 ∈ A ↔ e.1.2 ∈ A)) →
      mwt q (slab L D σ (2 * (s + 1)) (2 * N)) A ≤
        eta q ^ (4 * fr σ (cuts z R) (s + 1) (s + 1 + N) - idle (σ (2 * s)).1 (σ (2 * s + 1)).2 A)
  | 0, s, b, A, _, _, _ => by
    have h0 : fr σ (cuts z R) (s + 1) (s + 1 + 0) = 0 := by simp [fr]
    rw [h0, Nat.mul_zero, Nat.zero_sub, pow_zero]
    change (if A = ∅ then (0 : ℝ) else 1) ≤ 1
    split_ifs <;> norm_num
  | N + 1, s, b, A, hA, hb, hcl => by
    rw [slab_block hpair]
    refine mwt_block_le hq _ fun A₁ A₂ h₁ h₂ hne => ?_
    have hA₁ := h₁.subset_box hA
    have hA₂ := h₂.subset_box hA₁
    have ho := (order_block hD hσ hpair (s + 1)).1
    have hR : A ⊆ box z R ∧ A₁ ⊆ box z R ∧ A₂ ⊆ box z R :=
      ⟨hA.trans (box_mono z (by omega)), hA₁.trans (box_mono z (by omega)), hA₂.trans (box_mono z (by omega))⟩
    refine (mwt_blocks_free hq hD hσ hpair z hL5 hL N (s + 1) (b + 2) A₂ hA₂ (by omega) h₂.1).trans
      (pow_le_pow_of_le_one (zero_lt_eta hq).le (eta_le_one hq) ?_)
    have hf : fr σ (cuts z R) (s + 1) (s + 1 + (N + 1)) = (if (σ (2 * (s + 1))).1 ∉ cuts z R then 1 else 0) +
        fr σ (cuts z R) (s + 1 + 1) (s + 1 + 1 + N) := by
      unfold fr
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), show s + 1 + (N + 1) = s + 1 + 1 + N by omega]
    rw [hf]
    by_cases hc : (σ (2 * (s + 1))).1 ∈ cuts z R
    · obtain ⟨u, hu, hu'⟩ := exists_dg_ne z hL (σ (2 * (s + 1))).1
      have := (block_any hL5 ho h₁ h₂ hne hu fun x hx => hu' x (hx.elim (fun h => hR.1 h) fun h => hR.2.1 h)).2
      rw [ite_eq_right (not_not.2 hc)]
      omega
    · have hz : R < dg z (σ (2 * (s + 1))).1 ∧ dg z (σ (2 * (s + 1))).1 + R + 1 < L := by
        simpa [cuts] using hc
      have := block_free (order_block hD hσ hpair s).2 ho hcl h₁ h₂ hne fun x hx => by
        have hx' : x ∈ box z R := hx.elim (fun h => hR.1 h) fun h => h.elim (fun h => hR.2.1 h) fun h => hR.2.2 h
        have := mem_box.1 hx' (σ (2 * (s + 1))).1
        omega
      rw [ite_eq_left hc]
      omega

/-- **The number of conflicts in `P + 1` periods**, for every path of a set near `z`. -/
theorem mwt_grid_le {q : ℝ} (hq : 1 < q) (hD : 2 ≤ D) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    (hpair : ∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) (z : Fin (L ^ D)) {ρ P a : ℕ}
    (hL : 2 * (ρ + 2 * D * (P + 1)) + 2 ≤ L) {A : Finset (Fin (L ^ D))} (hAb : A ⊆ box z ρ) :
    mwt q (slab L D σ (2 * D * a) (2 * D * (P + 1))) A ≤
      eta q ^ (if (cuts z (ρ + 2 * D * (P + 1))).card = D then D * P
        else 4 * (D - (cuts z (ρ + 2 * D * (P + 1))).card) * P) := by
  have hDP : 2 * D ≤ 2 * D * (P + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos P)
  have hL5 : 5 ≤ L := by omega
  rw [show 2 * D * a = 2 * (D * a) by ring, show slab L D σ (2 * (D * a)) (2 * D * (P + 1)) =
    slab L D σ (2 * (D * a)) (2 * (D * (P + 1))) by rw [mul_assoc]]
  split_ifs with hc
  · refine (mwt_blocks_any hq hD hσ hpair z hL5 hL (D * (P + 1)) (D * a) ρ A hAb (by rw [mul_assoc])).trans
      (pow_le_pow_of_le_one (zero_lt_eta hq).le (eta_le_one hq) ?_)
    exact Nat.mul_le_mul_left D (Nat.le_succ P)
  · set R := ρ + 2 * D * (P + 1) with hR
    obtain ⟨N, hN⟩ : ∃ N, D * (P + 1) = N + 1 := ⟨D * (P + 1) - 1, by
      have : 0 < D * (P + 1) := Nat.mul_pos (by omega) (Nat.succ_pos P)
      omega⟩
    have hR' : R = ρ + 2 * (N + 1) := by rw [hR, mul_assoc, hN]
    have hF : (D - (cuts z R).card) * P ≤ fr σ (cuts z R) (D * a + 1) (D * a + 1 + N) := by
      refine (le_fr hσ hpair (cuts z R) (a + 1) P).trans (Finset.sum_le_sum_of_subset ?_)
      refine Finset.Ico_subset_Ico (by rw [mul_add]; omega) ?_
      rw [mul_add] at hN ⊢
      omega
    rw [hN, slab_block hpair]
    refine mwt_block_le hq _ fun A₁ A₂ h₁ h₂ hne => ?_
    have hA₁ := h₁.subset_box hAb
    obtain ⟨u, hu, hu'⟩ := exists_dg_ne z hL (σ (2 * (D * a))).1
    have := (block_any hL5 (order_block hD hσ hpair (D * a)).1 h₁ h₂ hne hu fun x hx => hu' x
      (hx.elim (fun h => box_mono z (by omega) (hAb h)) fun h => box_mono z (by omega) (hA₁ h))).2
    refine (mwt_blocks_free hq hD hσ hpair z hL5 hL N (D * a) (ρ + 2) A₂ (h₂.subset_box hA₁) (by omega)
      h₂.1).trans (pow_le_pow_of_le_one (zero_lt_eta hq).le (eta_le_one hq) ?_)
    rw [mul_assoc]
    omega

/-- The same bound for the mean over the paths. -/
theorem wt_grid_le {q : ℝ} (hq : 1 < q) (hD : 2 ≤ D) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    (hpair : ∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) (z : Fin (L ^ D)) {ρ P a : ℕ}
    (hL : 2 * (ρ + 2 * D * (P + 1)) + 2 ≤ L) {A : Finset (Fin (L ^ D))} (hAb : A ⊆ box z ρ) :
    wt q (slab L D σ (2 * D * a) (2 * D * (P + 1))) A ≤
      eta q ^ (if (cuts z (ρ + 2 * D * (P + 1))).card = D then D * P
        else 4 * (D - (cuts z (ρ + 2 * D * (P + 1))).card) * P) :=
  (wt_le_mwt hq _ A).trans (mwt_grid_le hq hD hσ hpair z hL hAb)

end StrongDesign.GridWeak

end
