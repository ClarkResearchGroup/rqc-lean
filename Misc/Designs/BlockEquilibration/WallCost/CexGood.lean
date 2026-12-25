import Misc.Designs.BlockEquilibration.WallCost.Main
import Misc.Designs.BlockEquilibration.WallCost.Moment
import Misc.Designs.BlockEquilibration.WallCost.Union
import Misc.Designs.BlockEquilibration.WallCostCexStatement

/-!
# Proposition 8(c): the good order

The good order of the counterexample family (`note/wall_cost.md`, section 9, Proposition 8(c)): for the adaptive
adversary on `P_M^rev`, `V ≤ θ^M + 4((1 + θ^Q)^{n-2} - 1)`.

## Main result

* `cexGoodOrder : CexGoodOrder`.

## Outline

The processed list `(cexList M r Q).reverse` is `busy(Y')^rev busy(X')^rev W'` (`cg_decomp`).
1. The terminal value after the two busy phases (`cg_terminal`): every reachable partition keeps `X'` saturated,
   and Theorem 5 (`wallUnion`) with `m*(W'; Y') ≥ M` (`cg_wall`: the zipper never crosses `Y'`, and each reversed
   chain forces one crossing) gives `E ≤ θ^M + 2·2^{|p|-1} - 4`.
2. The moment bound of a busy phase (`cg_phase`, `cg_phase_single`): `Q` repetitions of a star on `Z`, from a
   partition where the sites of `Z` are singletons, give `E[2^{|p|-1}] ≤ 2^{|p|-|Z|}(1 + θ^Q)^{|Z|-1}` (Lemma 4
   per repetition, `expMoment`, iterated as in Corollary 4.1 with the number of parts outside `Z` fixed).
3. `cexGoodOrder` composes the two phases using `cg_adv_mono_inv` (monotonicity restricted to an invariant) and
   `cg_adv_affine`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-! ## The adversarial value: affine payoffs and invariant-restricted monotonicity -/

private theorem cg_theta_nonneg {q : ℝ} (hq : 1 < q) : 0 ≤ theta q := by
  unfold theta
  have : 0 < q := by linarith
  positivity

private theorem cg_theta_le_one {q : ℝ} (hq : 1 < q) : theta q ≤ 1 := by
  unfold theta
  have h : 0 < (q + 1) ^ 2 := by positivity
  rw [div_le_one h]
  nlinarith [sq_nonneg (q - 1)]

private theorem cg_adv_cons_of_rel {th : ℝ} {f : Setoid (Fin n) → ℝ} {e : Gate n} {W : List (Gate n)}
    {t : Setoid (Fin n)} (h : t e.fst e.snd) : advValue th f (e :: W) t = advValue th f W t := by
  simp [advValue, h]

private theorem cg_adv_cons_of_not_rel {th : ℝ} {f : Setoid (Fin n) → ℝ} {e : Gate n} {W : List (Gate n)}
    {t : Setoid (Fin n)} (h : ¬ t e.fst e.snd) :
    advValue th f (e :: W) t =
      max (advValue th f W (t ⊔ joinPair e.fst e.snd))
        ((1 - th) * advValue th f W (t ⊔ joinPair e.fst e.snd) +
          th * max (advValue th f W (moveTo t e.fst e.snd)) (advValue th f W (moveTo t e.snd e.fst))) := by
  simp [advValue, h]

private theorem cg_adv_affine (th : ℝ) (f : Setoid (Fin n) → ℝ) {a : ℝ} (ha : 0 ≤ a) (d : ℝ)
    (W : List (Gate n)) (t : Setoid (Fin n)) :
    advValue th (fun s => a * f s + d) W t = a * advValue th f W t + d := by
  induction W generalizing t with
  | nil => rfl
  | cons e W ih =>
    by_cases hr : t e.fst e.snd
    · rw [cg_adv_cons_of_rel hr, cg_adv_cons_of_rel hr, ih]
    · rw [cg_adv_cons_of_not_rel hr, cg_adv_cons_of_not_rel hr]
      simp only [ih]
      generalize advValue th f W (t ⊔ joinPair e.fst e.snd) = x
      generalize advValue th f W (moveTo t e.fst e.snd) = y1
      generalize advValue th f W (moveTo t e.snd e.fst) = y2
      have h1 : max (a * y1 + d) (a * y2 + d) = a * max y1 y2 + d := by
        rw [max_add_add_right, mul_max_of_nonneg _ _ ha]
      rw [h1]
      have h2 : (1 - th) * (a * x + d) + th * (a * max y1 y2 + d) =
          a * ((1 - th) * x + th * max y1 y2) + d := by ring
      rw [h2, max_add_add_right, mul_max_of_nonneg _ _ ha]

private theorem cg_adv_mono_inv {th : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (Inv : Setoid (Fin n) → Prop)
    {f g : Setoid (Fin n) → ℝ} (L : List (Gate n))
    (hpres : ∀ e ∈ L, ∀ t, Inv t → Inv (t ⊔ joinPair e.fst e.snd) ∧ Inv (moveTo t e.fst e.snd) ∧
      Inv (moveTo t e.snd e.fst))
    (hfg : ∀ t, Inv t → f t ≤ g t) : ∀ t, Inv t → advValue th f L t ≤ advValue th g L t := by
  have h1' : 0 ≤ 1 - th := by linarith
  induction L with
  | nil => exact hfg
  | cons e L ih =>
    intro t ht
    obtain ⟨hm, hv1, hv2⟩ := hpres e (List.mem_cons_self) t ht
    have ih' := ih (fun e' he' => hpres e' (List.mem_cons_of_mem _ he'))
    by_cases hr : t e.fst e.snd
    · rw [cg_adv_cons_of_rel hr, cg_adv_cons_of_rel hr]
      exact ih' t ht
    · rw [cg_adv_cons_of_not_rel hr, cg_adv_cons_of_not_rel hr]
      refine max_le_max (ih' _ hm) ?_
      have a1 := ih' _ hm
      have a2 := max_le_max (ih' _ hv1) (ih' _ hv2)
      linarith only [mul_le_mul_of_nonneg_left a1 h1', mul_le_mul_of_nonneg_left a2 h0]


/-! ## Partitions that keep a set `Z` saturated -/

/-- All of `Z` collapsed to one class, everything else singletons. -/
private def cgE (Z : Finset (Fin n)) : Setoid (Fin n) where
  r x y := x = y ∨ (x ∈ Z ∧ y ∈ Z)
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.2, h.1⟩)
      trans := fun {x y z} h h' => by
        rcases h with rfl | ⟨hx, hy⟩
        · exact h'
        · rcases h' with rfl | ⟨_, hz⟩
          · exact Or.inr ⟨hx, hy⟩
          · exact Or.inr ⟨hx, hz⟩ }

/-- `x ~ y` iff `x ∈ Z ↔ y ∈ Z`. -/
private def cgS (Z : Finset (Fin n)) : Setoid (Fin n) where
  r x y := (x ∈ Z ↔ y ∈ Z)
  iseqv := ⟨fun _ => Iff.rfl, fun h => h.symm, fun h h' => h.trans h'⟩

private theorem cg_sat_iff {t : Setoid (Fin n)} {Z : Finset (Fin n)} : Saturated t Z ↔ t ≤ cgS Z :=
  ⟨fun h x y hxy => h x y hxy, fun h _ _ hxy => h hxy⟩

private theorem cg_relabel_mem {Z : Finset (Fin n)} {u v : Fin n} (huv : u ∈ Z ↔ v ∈ Z) (x : Fin n) :
    relabel u v x ∈ Z ↔ x ∈ Z := by
  by_cases hx : x = u
  · subst hx
    simpa [relabel] using huv.symm
  · simp [relabel, hx]

private theorem cg_sat_merge {t : Setoid (Fin n)} {Z : Finset (Fin n)} {a b : Fin n}
    (hs : Saturated t Z) (hab : a ∈ Z ↔ b ∈ Z) : Saturated (t ⊔ joinPair a b) Z := by
  rw [cg_sat_iff]
  exact sup_le (cg_sat_iff.1 hs) (pairS_le.2 hab)

private theorem cg_sat_move {t : Setoid (Fin n)} {Z : Finset (Fin n)} {u v : Fin n}
    (hs : Saturated t Z) (huv : u ∈ Z ↔ v ∈ Z) : Saturated (moveTo t u v) Z := by
  intro x y hxy
  have h : relabel u v x ∈ Z ↔ relabel u v y ∈ Z := hs _ _ hxy
  rwa [cg_relabel_mem huv, cg_relabel_mem huv] at h

private theorem cg_pair_le_E {Z : Finset (Fin n)} {a b : Fin n} (ha : a ∈ Z) (hb : b ∈ Z) :
    pairS a b ≤ cgE Z := pairS_le.2 (Or.inr ⟨ha, hb⟩)

private theorem cg_sup_E_merge {t : Setoid (Fin n)} {Z : Finset (Fin n)} {a b : Fin n}
    (ha : a ∈ Z) (hb : b ∈ Z) : (t ⊔ joinPair a b) ⊔ cgE Z = t ⊔ cgE Z := by
  have h : joinPair a b ⊔ cgE Z = cgE Z := sup_eq_right.2 (cg_pair_le_E ha hb)
  rw [sup_assoc, h]

private theorem cg_sup_E_move {t : Setoid (Fin n)} {Z : Finset (Fin n)} {u v : Fin n}
    (hs : Saturated t Z) (hu : u ∈ Z) (hv : v ∈ Z) : moveTo t u v ⊔ cgE Z = t ⊔ cgE Z := by
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    intro x y h
    have hx : (t ⊔ cgE Z) x (relabel u v x) := by
      by_cases hxu : x = u
      · subst hxu
        have : relabel x v x = v := by simp [relabel]
        rw [this]
        exact (le_sup_right : cgE Z ≤ t ⊔ cgE Z) (Or.inr ⟨hu, hv⟩)
      · have : relabel u v x = x := by simp [relabel, hxu]
        rw [this]
    have hy : (t ⊔ cgE Z) y (relabel u v y) := by
      by_cases hyu : y = u
      · subst hyu
        have : relabel y v y = v := by simp [relabel]
        rw [this]
        exact (le_sup_right : cgE Z ≤ t ⊔ cgE Z) (Or.inr ⟨hu, hv⟩)
      · have : relabel u v y = y := by simp [relabel, hyu]
        rw [this]
    have hxy : t (relabel u v x) (relabel u v y) := h
    exact Setoid.trans' _ hx (Setoid.trans' _ ((le_sup_left : t ≤ t ⊔ cgE Z) hxy) (Setoid.symm' _ hy))
  · refine sup_le ?_ le_sup_right
    intro x y h
    by_cases hx : x = u
    · subst hx
      by_cases hy : y = x
      · subst hy
        exact Setoid.refl' _ _
      · have hyZ : y ∈ Z := (hs _ _ h).1 hu
        exact (le_sup_right : cgE Z ≤ moveTo t x v ⊔ cgE Z) (Or.inr ⟨hu, hyZ⟩)
    · by_cases hy : y = u
      · subst hy
        have hxZ : x ∈ Z := (hs _ _ h).2 hu
        exact (le_sup_right : cgE Z ≤ moveTo t y v ⊔ cgE Z) (Or.inr ⟨hxZ, hu⟩)
      · refine (le_sup_left : moveTo t u v ≤ moveTo t u v ⊔ cgE Z) ?_
        have hx' : relabel u v x = x := by simp [relabel, hx]
        have hy' : relabel u v y = y := by simp [relabel, hy]
        show t (relabel u v x) (relabel u v y)
        rw [hx', hy']
        exact h

/-! ## `joinList` of a star -/

private theorem cg_le_joinList (R : List (Gate n)) (t : Setoid (Fin n)) : t ≤ joinList R t := by
  induction R generalizing t with
  | nil => exact le_rfl
  | cons e R ih => exact le_sup_left.trans (ih _)

private theorem cg_rel_mem {e : Gate n} :
    ∀ (B : List (Gate n)) (t : Setoid (Fin n)), e ∈ B → joinList B t e.fst e.snd
  | [], _, h => absurd h (by simp)
  | f :: B, t, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact cg_le_joinList B _ ((le_sup_right : pairS _ _ ≤ t ⊔ pairS _ _) (pairS_le.1 le_rfl))
    · exact cg_rel_mem B _ h

private theorem cg_joinList_le {E : Setoid (Fin n)} (B : List (Gate n))
    (hB : ∀ e ∈ B, pairS e.fst e.snd ≤ E) : ∀ t : Setoid (Fin n), joinList B t ≤ t ⊔ E := by
  induction B with
  | nil => intro t; exact le_sup_left
  | cons e B ih =>
    intro t
    have h1 := ih (fun e' he' => hB e' (List.mem_cons_of_mem _ he')) (t ⊔ pairS e.fst e.snd)
    have h2 : t ⊔ pairS e.fst e.snd ⊔ E = t ⊔ E := by
      rw [sup_assoc, sup_eq_right.2 (hB e List.mem_cons_self)]
    exact h1.trans h2.le

/-- `B` is inside `Z` and joins all of `Z` (through the hub `h0`). -/
private def CgStar (Z : Finset (Fin n)) (B : List (Gate n)) (h0 : Fin n) : Prop :=
  (∀ e ∈ B, e.fst ∈ Z ∧ e.snd ∈ Z) ∧ h0 ∈ Z ∧
    ∀ x ∈ Z, x ≠ h0 → ∃ e ∈ B, (e.fst = x ∧ e.snd = h0) ∨ (e.fst = h0 ∧ e.snd = x)

private theorem cg_joinList_eq {Z : Finset (Fin n)} {B : List (Gate n)} {h0 : Fin n}
    (hB : CgStar Z B h0) (t : Setoid (Fin n)) : joinList B t = t ⊔ cgE Z := by
  obtain ⟨hin, hh, hub⟩ := hB
  apply le_antisymm
  · exact cg_joinList_le B (fun e he => cg_pair_le_E (hin e he).1 (hin e he).2) t
  · refine sup_le (cg_le_joinList B t) ?_
    have key : ∀ z ∈ Z, joinList B t z h0 := by
      intro z hz
      by_cases hzh : z = h0
      · subst hzh; exact Setoid.refl' _ _
      · obtain ⟨e, he, h | h⟩ := hub z hz hzh
        · have := cg_rel_mem B t he
          rwa [h.1, h.2] at this
        · have := cg_rel_mem B t he
          rw [h.1, h.2] at this
          exact Setoid.symm' _ this
    intro x y h
    rcases h with rfl | ⟨hx, hy⟩
    · exact Setoid.refl' _ _
    · exact Setoid.trans' _ (key x hx) (Setoid.symm' _ (key y hy))

/-! ## Counting classes when the sites of `Z` are singletons -/

private def cgJ (h : Fin n) : List (Fin n) → Setoid (Fin n) → Setoid (Fin n)
  | [], t => t
  | x :: l, t => cgJ h l (t ⊔ pairS x h)

private theorem cg_J_count (h : Fin n) : ∀ (l : List (Fin n)) (t : Setoid (Fin n)), l.Nodup →
    (∀ y ∈ l, y ≠ h ∧ ∀ z, t y z → z = y) → numClasses (cgJ h l t) + l.length = numClasses t := by
  intro l
  induction l with
  | nil => intro t _ _; simp [cgJ]
  | cons x l ih =>
    intro t hnd hs
    obtain ⟨hxh, hxs⟩ := hs x List.mem_cons_self
    have hnr : ¬ t x h := fun hh => hxh (hxs h hh).symm
    have h1 := numClasses_sup_pairS_of_not_rel hnr
    have h2 := ih (t ⊔ pairS x h) (List.nodup_cons.1 hnd).2 (by
      intro y hy
      obtain ⟨hyh, hys⟩ := hs y (List.mem_cons_of_mem _ hy)
      have hyx : y ≠ x := fun e => (List.nodup_cons.1 hnd).1 (e ▸ hy)
      refine ⟨hyh, fun z hz => ?_⟩
      rcases (sup_pairS_rel t x h y z).1 hz with h' | ⟨hyx', _⟩ | ⟨hyh', _⟩
      · exact hys z h'
      · exact absurd (hys x hyx').symm hyx
      · exact absurd (hys h hyh').symm hyh)
    simp only [cgJ, List.length_cons]
    omega

private theorem cg_J_le {Z : Finset (Fin n)} {h : Fin n} (hh : h ∈ Z) :
    ∀ (l : List (Fin n)) (t : Setoid (Fin n)), (∀ x ∈ l, x ∈ Z) → cgJ h l t ≤ t ⊔ cgE Z := by
  intro l
  induction l with
  | nil => intro t _; exact le_sup_left
  | cons x l ih =>
    intro t hl
    have h1 := ih (t ⊔ pairS x h) (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    have h2 : t ⊔ pairS x h ⊔ cgE Z = t ⊔ cgE Z := by
      rw [sup_assoc, sup_eq_right.2 (cg_pair_le_E (hl x List.mem_cons_self) hh)]
    exact h1.trans h2.le

private theorem cg_count {Z : Finset (Fin n)} {h : Fin n} (hh : h ∈ Z) {t : Setoid (Fin n)}
    (hs : ∀ x ∈ Z, ∀ y, t x y → y = x) : nParts (t ⊔ cgE Z) + Z.card ≤ nParts t + 1 := by
  have hnd : (Z.erase h).toList.Nodup := Finset.nodup_toList _
  have h1 := cg_J_count h (Z.erase h).toList t hnd (by
    intro y hy
    have hy' := Finset.mem_toList.1 hy
    exact ⟨(Finset.mem_erase.1 hy').1, hs y (Finset.mem_erase.1 hy').2⟩)
  have h2 : numClasses (t ⊔ cgE Z) ≤ numClasses (cgJ h (Z.erase h).toList t) :=
    numClasses_anti (cg_J_le hh _ t (fun x hx => (Finset.mem_erase.1 (Finset.mem_toList.1 hx)).2))
  rw [Finset.length_toList, Finset.card_erase_of_mem hh] at h1
  have : 1 ≤ Z.card := Finset.card_pos.2 ⟨h, hh⟩
  show numClasses (t ⊔ cgE Z) + Z.card ≤ numClasses t + 1
  omega

/-! ## One busy phase -/

/-- `j` repetitions of `B`. -/
private def cgRep (B : List (Gate n)) (j : ℕ) : List (Gate n) := (List.replicate j B).flatten

private theorem cgRep_succ (B : List (Gate n)) (j : ℕ) : cgRep B (j + 1) = B ++ cgRep B j := by
  simp [cgRep, List.replicate_succ]

private theorem cg_rep {q : ℝ} (hq : 1 < q) (hn : 1 ≤ n) {Z : Finset (Fin n)} {B : List (Gate n)}
    {h0 : Fin n} (hB : CgStar Z B h0) {a : ℝ} (ha : 0 ≤ a) (t : Setoid (Fin n)) :
    advValue (theta q) (fun s => (1 + a) ^ (nParts s - 1)) B t ≤
      (1 + a) ^ (nParts (t ⊔ cgE Z) - 1) * (1 + a * theta q) ^ (nParts t - nParts (t ⊔ cgE Z)) := by
  have := expMoment n q a B t hn hq ha
  rwa [cg_joinList_eq hB t] at this

private theorem cg_phase {q : ℝ} (hq : 1 < q) (hn : 1 ≤ n) {Z : Finset (Fin n)} {B : List (Gate n)}
    {h0 : Fin n} (hB : CgStar Z B h0) {b : ℝ} (hb : 0 ≤ b) :
    ∀ (j : ℕ) (t : Setoid (Fin n)), Saturated t Z →
      advValue (theta q) (fun s => (1 + b) ^ (nParts s - 1)) (cgRep B j) t ≤
        (1 + b) ^ (nParts (t ⊔ cgE Z) - 1) *
          (1 + b * theta q ^ j) ^ (nParts t - nParts (t ⊔ cgE Z)) := by
  have h0θ := cg_theta_nonneg hq
  have h1θ := cg_theta_le_one hq
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro j
  induction j with
  | zero =>
    intro t _
    have hc1 : 1 ≤ nParts (t ⊔ cgE Z) := numClasses_pos _
    have hc2 : nParts (t ⊔ cgE Z) ≤ nParts t := numClasses_anti le_sup_left
    simp only [cgRep, List.replicate_zero, List.flatten_nil, advValue, pow_zero, mul_one]
    rw [← pow_add]
    exact le_of_eq (by congr 1; omega)
  | succ j ih =>
    intro t ht
    have hc1 : 1 ≤ nParts (t ⊔ cgE Z) := numClasses_pos _
    have hc2 : nParts (t ⊔ cgE Z) ≤ nParts t := numClasses_anti le_sup_left
    obtain ⟨c, hc⟩ : ∃ c, c = nParts (t ⊔ cgE Z) := ⟨_, rfl⟩
    rw [← hc] at hc1 hc2 ⊢
    obtain ⟨b', hb'def⟩ : ∃ b', b' = b * theta q ^ j := ⟨_, rfl⟩
    have hb' : 0 ≤ b' := hb'def ▸ mul_nonneg hb (pow_nonneg h0θ _)
    have hpos : 0 < (1 + b') ^ (c - 1) := by positivity
    rw [cgRep_succ, advValue_append]
    have hκ : 0 ≤ (1 + b) ^ (c - 1) / (1 + b') ^ (c - 1) := by positivity
    have step1 : advValue (theta q) (advValue (theta q) (fun s => (1 + b) ^ (nParts s - 1)) (cgRep B j)) B t ≤
        advValue (theta q) (fun s => (1 + b) ^ (c - 1) / (1 + b') ^ (c - 1) *
          (1 + b') ^ (nParts s - 1) + 0) B t := by
      refine cg_adv_mono_inv h0θ h1θ (fun s => Saturated s Z ∧ nParts (s ⊔ cgE Z) = c) B ?_ ?_ t
        ⟨ht, hc.symm⟩
      · intro e he s hs
        obtain ⟨he1, he2⟩ := hB.1 e he
        have hiff : e.fst ∈ Z ↔ e.snd ∈ Z := ⟨fun _ => he2, fun _ => he1⟩
        have hiff' : e.snd ∈ Z ↔ e.fst ∈ Z := hiff.symm
        refine ⟨⟨cg_sat_merge hs.1 hiff, ?_⟩, ⟨cg_sat_move hs.1 hiff, ?_⟩, ⟨cg_sat_move hs.1 hiff', ?_⟩⟩
        · rw [cg_sup_E_merge he1 he2]; exact hs.2
        · rw [cg_sup_E_move hs.1 he1 he2]; exact hs.2
        · rw [cg_sup_E_move hs.1 he2 he1]; exact hs.2
      · intro s hs
        have h1 := ih s hs.1
        rw [hs.2] at h1
        have hcs : c ≤ nParts s := hs.2 ▸ numClasses_anti le_sup_left
        refine h1.trans (le_of_eq ?_)
        have e : (1 + b') ^ (nParts s - 1) = (1 + b') ^ (c - 1) * (1 + b') ^ (nParts s - c) := by
          rw [← pow_add]; congr 1; omega
        rw [e, hb'def]
        field_simp
        ring
    refine step1.trans ?_
    rw [cg_adv_affine _ _ hκ 0 B t]
    have step3 := cg_rep hq hn hB hb' t
    rw [← hc] at step3
    have hbt : b' * theta q = b * theta q ^ (j + 1) := by rw [hb'def]; ring
    rw [hbt] at step3
    calc _ ≤ (1 + b) ^ (c - 1) / (1 + b') ^ (c - 1) *
          ((1 + b') ^ (c - 1) * (1 + b * theta q ^ (j + 1)) ^ (nParts t - c)) + 0 := by
          gcongr
      _ = _ := by field_simp; ring

/-! ## Numeric facts about the family -/


private theorem cgN_h_memXp {M r v : ℕ} : v ∈ cexXp M r ↔
    v < M + 1 ∨ ∃ c, c < M ∧ ∃ s, s < r - 1 ∧ v = 2 * M + 2 + c * r + s := by
  simp only [cexXp, cexXs, cexCs, cexU, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro (h | ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, ha, b, hb, by simp⟩
  · rintro (h | ⟨c, hc, s, hs, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c + 1, ⟨c, hc, rfl⟩, s, hs, by simp⟩

private theorem cgN_h_memYp {M r v : ℕ} : v ∈ cexYp M r ↔
    (∃ c, c < M + 1 ∧ v = M + 1 + c) ∨ ∃ c, c < M ∧ v = 2 * M + 2 + c * r + (r - 1) := by
  simp only [cexYp, cexYs, cexCs, cexU, cexY, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨c, hc, rfl⟩ | ⟨c, ⟨a, ha, rfl⟩, rfl⟩)
    · exact Or.inl ⟨c, hc, rfl⟩
    · exact Or.inr ⟨a, ha, by simp⟩
  · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact Or.inl ⟨c, hc, rfl⟩
    · exact Or.inr ⟨c + 1, ⟨c, hc, rfl⟩, by simp⟩

private theorem cgN_Xp_lt {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) : ∀ v ∈ cexXp M r, v < cexSites M r := by
  have _h1 := hM
  intro v hv
  rw [cgN_h_memXp] at hv
  have h3 : (r + 2) * M = r * M + 2 * M := by ring
  rcases hv with h | ⟨c, hc, s, hs, rfl⟩
  · simp only [cexSites]; have := Nat.mul_comm M r; omega
  · have : c * r + r ≤ M * r := by
      have := Nat.mul_le_mul_right r (show c + 1 ≤ M from hc)
      linarith
    simp only [cexSites]; have := Nat.mul_comm M r; omega

private theorem cgN_Yp_lt {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) : ∀ v ∈ cexYp M r, v < cexSites M r := by
  have _h1 := hM
  intro v hv
  rw [cgN_h_memYp] at hv
  have h3 : (r + 2) * M = r * M + 2 * M := by ring
  rcases hv with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
  · simp only [cexSites]; have := Nat.mul_comm M r; omega
  · have : c * r + r ≤ M * r := by
      have := Nat.mul_le_mul_right r (show c + 1 ≤ M from hc)
      linarith
    simp only [cexSites]; have := Nat.mul_comm M r; omega

private theorem cgN_disj {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) : ∀ v ∈ cexYp M r, v ∉ cexXp M r := by
  have _h1 := hM
  intro v hv hx
  rw [cgN_h_memYp] at hv
  rw [cgN_h_memXp] at hx
  rcases hv with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
  · rcases hx with h | ⟨c', hc', s, hs, h⟩
    · omega
    · -- M+1+c ≤ 2M+1 < 2M+2
      omega
  · rcases hx with h | ⟨c', hc', s, hs, h⟩
    · omega
    · have h1 : (c * r + (r - 1)) % r = r - 1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
      have h2 : (c' * r + s) % r = s := by
        rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
      have : c * r + (r - 1) = c' * r + s := by omega
      rw [this] at h1
      omega

private theorem cgN_cover {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) :
    ∀ v, v < cexSites M r → v ∉ cexXp M r → v ∈ cexYp M r := by
  have _h1 := hM
  intro v hv hx
  rw [cgN_h_memXp] at hx
  rw [cgN_h_memYp]
  simp only [cexSites] at hv
  have h3 : (r + 2) * M = r * M + 2 * M := by ring
  push Not at hx
  by_cases h1 : v < 2 * M + 2
  · left; exact ⟨v - (M + 1), by omega, by omega⟩
  · right
    set a := v - (2 * M + 2) with ha
    have hlt : a < M * r := by have := Nat.mul_comm M r; omega
    have hr0 : 0 < r := hr
    have hc : a / r < M := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
    have hdm := Nat.div_add_mod a r
    have hms := Nat.mod_lt a hr0
    have hv' : v = 2 * M + 2 + a / r * r + a % r := by
      have : r * (a / r) = a / r * r := Nat.mul_comm _ _
      omega
    by_cases hs : a % r < r - 1
    · exact absurd hv' (hx.2 _ hc _ hs)
    · exact ⟨a / r, hc, by omega⟩

private theorem cgN_zero_mem (M r : ℕ) : 0 ∈ cexXp M r := by
  rw [cgN_h_memXp]; left; omega

private theorem cgN_y0_mem (M r : ℕ) : cexY M 0 ∈ cexYp M r := by
  rw [cgN_h_memYp]; left; exact ⟨0, by omega, by simp [cexY]⟩

private theorem cgN_h_X {M r : ℕ} (hr : 1 ≤ r) {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ M) {i : ℕ} (hi : i < r) :
    chainSite M r c i ∈ cexXp M r := by
  rw [cgN_h_memXp]
  unfold chainSite
  by_cases h0 : i = 0
  · left; simp [h0]; omega
  · right
    have : i ≤ r := hi.le
    refine ⟨c - 1, by omega, i - 1, by omega, ?_⟩
    simp [h0, this, cexU]

private theorem cgN_h_Yr {M r : ℕ} (hr : 1 ≤ r) {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ M) :
    chainSite M r c r ∈ cexYp M r := by
  rw [cgN_h_memYp]
  right
  refine ⟨c - 1, by omega, ?_⟩
  have h0 : r ≠ 0 := by omega
  simp [chainSite, h0, cexU]

private theorem cgN_h_Yr1 {M r : ℕ} {c : ℕ} (hc2 : c ≤ M) :
    chainSite M r c (r + 1) ∈ cexYp M r := by
  rw [cgN_h_memYp]
  left
  refine ⟨c, by omega, ?_⟩
  simp [chainSite, cexY]

private theorem cgN_h_divmod {r a a' j j' : ℕ} (hj : j < r) (hj' : j' < r)
    (h : a * r + j = a' * r + j') : a = a' ∧ j = j' := by
  have h1 : (a * r + j) % r = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hj
  have h2 : (a' * r + j') % r = j' := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hj'
  have hjj : j = j' := by rw [← h1, ← h2, h]
  subst hjj
  refine ⟨?_, rfl⟩
  have hr : 0 < r := by omega
  exact Nat.eq_of_mul_eq_mul_right hr (by omega)

private theorem cgN_site_lt {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ M) :
    ∀ i, i ≤ r + 1 → chainSite M r c i < cexSites M r := by
  intro i hi
  rcases Nat.lt_or_ge i r with h | h
  · exact cgN_Xp_lt hM hr _ (cgN_h_X hr hc1 hc2 h)
  · rcases Nat.eq_or_lt_of_le h with h | h
    · subst h; exact cgN_Yp_lt hM hr _ (cgN_h_Yr hr hc1 hc2)
    · have : i = r + 1 := by omega
      subst this; exact cgN_Yp_lt hM hr _ (cgN_h_Yr1 hc2)

private theorem cgN_site_X {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ M) :
    ∀ i, i < r → chainSite M r c i ∈ cexXp M r := by
  have _h1 := hM
  intro i hi
  exact cgN_h_X hr hc1 hc2 hi

private theorem cgN_site_Yr {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ M) :
    chainSite M r c r ∈ cexYp M r := by
  have _h1 := hM
  exact cgN_h_Yr hr hc1 hc2

private theorem cgN_site_Yr1 {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ M) :
    chainSite M r c (r + 1) ∈ cexYp M r := by
  have _h1 := hM
  have _h2 := hr
  have _h3 := hc1
  exact cgN_h_Yr1 hc2

private theorem cgN_site_ne {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ M) :
    chainSite M r c r ≠ chainSite M r c (r + 1) := by
  have _h1 := hM
  have _h2 := hc1
  have h0 : r ≠ 0 := by omega
  simp only [chainSite, h0, ite_false, le_refl, ite_true, Nat.add_one_ne_zero, cexU, cexY]
  simp
  omega

/-- sites of different chains are different -/
private theorem cgN_site_inj {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) {c c' i i' : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ M)
    (hc1' : 1 ≤ c') (hc2' : c' ≤ M) (hi : i ≤ r + 1) (hi' : i' ≤ r + 1)
    (h : chainSite M r c i = chainSite M r c' i') : c = c' := by
  have _h1 := hM
  have _h2 := hi
  have _h3 := hi'
  unfold chainSite cexU cexY at h
  by_cases a0 : i = 0 <;> by_cases b0 : i' = 0 <;> simp only [a0, b0, ite_true, ite_false] at h
  · exact h
  · by_cases b1 : i' ≤ r <;> simp only [b1, ite_true, ite_false] at h <;> omega
  · by_cases a1 : i ≤ r <;> simp only [a1, ite_true, ite_false] at h <;> omega
  · by_cases a1 : i ≤ r <;> by_cases b1 : i' ≤ r <;> simp only [a1, b1, ite_true, ite_false] at h
    · obtain ⟨e, -⟩ := cgN_h_divmod (r := r) (a := c - 1) (a' := c' - 1) (j := i - 1) (j' := i' - 1)
        (by omega) (by omega) (by omega)
      omega
    · omega
    · omega
    · omega

private theorem cgN_zipper_X {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ M) :
    ∀ p ∈ zipperPairs M r c, p.1 ∈ cexXp M r ∧ p.2 ∈ cexXp M r := by
  have _h1 := hM
  intro p hp
  simp only [zipperPairs, List.mem_flatMap, List.mem_map, List.mem_range] at hp
  obtain ⟨_, ⟨s0, hs0, rfl⟩, i, hi, rfl⟩ := hp
  exact ⟨cgN_h_X hr hc1 hc2 (by omega), cgN_h_X hr hc1 hc2 (by omega)⟩


/-! ## Gates from pairs -/

private theorem cg_mem_pairGates {L : List (ℕ × ℕ)} {e : Gate n} (he : e ∈ pairGates n L) :
    ∃ p ∈ L, e.fst.val = p.1 ∧ e.snd.val = p.2 := by
  unfold pairGates at he
  obtain ⟨p, hp, h⟩ := List.mem_filterMap.1 he
  refine ⟨p, hp, ?_⟩
  split at h
  · cases h
    exact ⟨rfl, rfl⟩
  · exact absurd h (by simp)

private theorem cg_exists_gate {L : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ L)
    (h : p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) : ∃ e ∈ pairGates n L, e.fst.val = p.1 ∧ e.snd.val = p.2 := by
  refine ⟨⟨⟨p.1, h.1⟩, ⟨p.2, h.2.1⟩, fun e => h.2.2 (congrArg Fin.val e)⟩, ?_, rfl, rfl⟩
  unfold pairGates
  exact List.mem_filterMap.2 ⟨p, hp, by split <;> simp_all⟩

private theorem cg_pairGates_cons {p : ℕ × ℕ} (L : List (ℕ × ℕ)) (h : p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) :
    ∃ e : Gate n, pairGates n (p :: L) = e :: pairGates n L ∧ e.fst.val = p.1 ∧ e.snd.val = p.2 := by
  refine ⟨⟨⟨p.1, h.1⟩, ⟨p.2, h.2.1⟩, fun e => h.2.2 (congrArg Fin.val e)⟩, ?_, rfl, rfl⟩
  simp [pairGates, h]

private theorem cg_pairGates_append (L L' : List (ℕ × ℕ)) :
    pairGates n (L ++ L') = pairGates n L ++ pairGates n L' := by
  simp [pairGates, List.filterMap_append]

private theorem cg_pairGates_reverse (L : List (ℕ × ℕ)) :
    (pairGates n L).reverse = pairGates n L.reverse := by
  simp [pairGates, ← List.filterMap_reverse]

private theorem cg_pairGates_flatten_replicate (j : ℕ) (L : List (ℕ × ℕ)) :
    pairGates n (List.replicate j L).flatten = cgRep (pairGates n L) j := by
  simp [pairGates, cgRep, List.filterMap_flatten, List.map_replicate]

/-- One star: `(z, h)` for `z ∈ L`, `z ≠ h` (the body of `busyPairs`). -/
private def cgStarL (L : List ℕ) (h : ℕ) : List (ℕ × ℕ) := (L.filter (· ≠ h)).map fun z => (z, h)

/-! ## The busy phases as phases of the moment bound -/

private theorem cg_num_le {x y : ℝ} (hy : 1 ≤ y) (hxy : y ≤ x) {j1 d1 J d : ℕ} (h1 : j1 ≤ J)
    (h2 : j1 + d1 = J + d) : x ^ j1 * y ^ d1 ≤ x ^ J * y ^ d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h1
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have e1 : y ^ d1 = y ^ d * y ^ m := by rw [← pow_add]; congr 1; omega
  calc x ^ j1 * y ^ d1 = x ^ j1 * (y ^ d * y ^ m) := by rw [e1]
    _ ≤ x ^ j1 * (y ^ d * x ^ m) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx0 _)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hxy m) (pow_nonneg hy0 _)
    _ = x ^ (j1 + m) * y ^ d := by rw [pow_add]; ring

private theorem cg_phase_single {q : ℝ} (hq : 1 < q) (hn : 1 ≤ n) {Z : Finset (Fin n)}
    {B : List (Gate n)} {h0 : Fin n} (hB : CgStar Z B h0) {t : Setoid (Fin n)}
    (hs : ∀ x ∈ Z, ∀ y, t x y → y = x) (j : ℕ) :
    advValue (theta q) (fun s => (2 : ℝ) ^ (nParts s - 1)) (cgRep B j) t ≤
      2 ^ (nParts t - Z.card) * (1 + theta q ^ j) ^ (Z.card - 1) := by
  have h0θ := cg_theta_nonneg hq
  have h1θ := cg_theta_le_one hq
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsat : Saturated t Z := by
    intro x y hxy
    constructor
    · intro hx; rw [hs x hx y hxy]; exact hx
    · intro hy; have := hs y hy x (Setoid.symm' _ hxy); rw [this]; exact hy
  have h := cg_phase hq hn hB (zero_le_one' ℝ) j t hsat
  simp only [one_add_one_eq_two, one_mul] at h
  refine h.trans ?_
  have hcnt := cg_count hB.2.1 hs
  have hc1 : 1 ≤ nParts (t ⊔ cgE Z) := numClasses_pos _
  have hθj : theta q ^ j ≤ 1 := pow_le_one₀ h0θ h1θ
  have hθj0 : 0 ≤ theta q ^ j := pow_nonneg h0θ _
  have hz : 1 ≤ Z.card := Finset.card_pos.2 ⟨h0, hB.2.1⟩
  have hc2 : nParts (t ⊔ cgE Z) ≤ nParts t := numClasses_anti le_sup_left
  refine cg_num_le (by linarith) (by linarith) ?_ ?_ <;> omega

/-- The set of sites `x` below `n` whose number lies in `L`. -/
private theorem cg_star_ok {Z : Finset (Fin n)} {L : List ℕ} {h : ℕ} (hn : h < n)
    (hmem : ∀ x : Fin n, x ∈ Z ↔ x.val ∈ L) (hh : h ∈ L) :
    CgStar Z (pairGates n (cgStarL L h).reverse) ⟨h, hn⟩ := by
  refine ⟨?_, (hmem _).2 hh, ?_⟩
  · intro e he
    obtain ⟨p, hp, h1, h2⟩ := cg_mem_pairGates he
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
    refine ⟨(hmem _).2 ?_, (hmem _).2 ?_⟩
    · rw [h1]; exact (List.mem_filter.1 hz).1
    · rw [h2]; exact hh
  · intro x hx hxh
    have hxL := (hmem x).1 hx
    have hne : x.val ≠ h := fun e => hxh (Fin.ext e)
    have hp : (x.val, h) ∈ (cgStarL L h).reverse :=
      List.mem_reverse.2 (List.mem_map.2 ⟨x.val, List.mem_filter.2 ⟨hxL, by simpa using hne⟩, rfl⟩)
    obtain ⟨e, he, h1, h2⟩ := cg_exists_gate hp ⟨x.isLt, hn, hne⟩
    exact ⟨e, he, Or.inl ⟨Fin.ext h1, Fin.ext h2⟩⟩

/-! ## The wall bound `m*(W'; Y') ≥ M` -/

/-- The sites of `X'`. -/
private def cgXf (M r : ℕ) : Finset (Fin (cexSites M r)) := univ.filter fun x => x.val ∈ cexXp M r

private theorem cg_mem_Xf {M r : ℕ} (x : Fin (cexSites M r)) : x ∈ cgXf M r ↔ x.val ∈ cexXp M r := by
  simp [cgXf]

private theorem cg_noncross {A : Finset (Fin n)} {R : List (Gate n)} :
    ∀ G : List (Gate n), (∀ e ∈ G, e.fst ∉ A ∧ e.snd ∉ A) → mstarFrom (G ++ R) A = mstarFrom R A := by
  intro G
  induction G with
  | nil => intro _; rfl
  | cons e G ih =>
    intro h
    have hc : ¬ IsCross A e := by
      unfold IsCross
      have := h e List.mem_cons_self
      simp [this.1, this.2]
    rw [List.cons_append, mstarFrom_cons_of_not_cross hc]
    exact ih fun e' he' => h e' (List.mem_cons_of_mem _ he')

private theorem cg_loc {S : Fin n → Prop} {k : ℕ∞} {R : List (Gate n)} {A : Finset (Fin n)}
    (hR : ∀ A' : Finset (Fin n), (∀ x, ¬ S x → (x ∈ A' ↔ x ∈ A)) → k ≤ mstarFrom R A') :
    ∀ G : List (Gate n), (∀ e ∈ G, S e.fst ∧ S e.snd) → ∀ A' : Finset (Fin n),
      (∀ x, ¬ S x → (x ∈ A' ↔ x ∈ A)) → k ≤ mstarFrom (G ++ R) A' := by
  intro G
  induction G with
  | nil => intro _ A' hA'; exact hR A' hA'
  | cons e G ih =>
    intro hG A' hA'
    have hG' : ∀ e' ∈ G, S e'.fst ∧ S e'.snd := fun e' he' => hG e' (List.mem_cons_of_mem _ he')
    by_cases hl : IsLive A'
    · by_cases hc : IsCross A' e
      · rw [List.cons_append, mstarFrom_cons_cross hl hc]
        refine le_trans ?_ le_add_self
        refine le_min (ih hG' _ ?_) (ih hG' _ ?_)
        · intro x hx
          have hne : x ≠ e.fst ∧ x ≠ e.snd :=
            ⟨fun h => hx (h ▸ (hG e List.mem_cons_self).1), fun h => hx (h ▸ (hG e List.mem_cons_self).2)⟩
          simp [hne.1, hne.2, hA' x hx]
        · intro x hx
          have hne : x ≠ e.fst ∧ x ≠ e.snd :=
            ⟨fun h => hx (h ▸ (hG e List.mem_cons_self).1), fun h => hx (h ▸ (hG e List.mem_cons_self).2)⟩
          simp [hne.1, hne.2, hA' x hx]
      · rw [List.cons_append, mstarFrom_cons_not_cross hl hc]
        exact ih hG' A' hA'
    · rw [List.cons_append, mstarFrom_of_not_live hl]
      exact le_top

/-- The sites of chain `c`. -/
private def cgSc (M r c : ℕ) (x : Fin (cexSites M r)) : Prop := ∃ i, i ≤ r + 1 ∧ x.val = chainSite M r c i

private theorem cg_chain_split {M r : ℕ} (hr : 1 ≤ r) (c : ℕ) :
    ∃ rest, (chainPairs M r c).reverse =
      (chainSite M r c r, chainSite M r c (r + 1)) :: (chainSite M r c (r - 1), chainSite M r c r) :: rest := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  refine ⟨((List.range r').map fun i => (chainSite M (r' + 1) c i, chainSite M (r' + 1) c (i + 1))).reverse, ?_⟩
  simp [chainPairs, List.range_succ]

private theorem cg_chain_step {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ M)
    {k : ℕ∞} {R : List (Gate (cexSites M r))} {A : Finset (Fin (cexSites M r))}
    (hA : ∀ x, cgSc M r c x → (x ∈ A ↔ x.val ∈ cexYp M r))
    (hR : ∀ A' : Finset (Fin (cexSites M r)), (∀ x, ¬ cgSc M r c x → (x ∈ A' ↔ x ∈ A)) → k ≤ mstarFrom R A') :
    k + 1 ≤ mstarFrom (pairGates (cexSites M r) (chainPairs M r c).reverse ++ R) A := by
  obtain ⟨rest, hrest⟩ := cg_chain_split (M := M) hr c
  have hlt := cgN_site_lt hM hr hc1 hc2
  have hv1 : chainSite M r c r < cexSites M r ∧ chainSite M r c (r + 1) < cexSites M r ∧
      chainSite M r c r ≠ chainSite M r c (r + 1) :=
    ⟨hlt _ (by omega), hlt _ (by omega), cgN_site_ne hM hr hc1 hc2⟩
  have hX : chainSite M r c (r - 1) ∈ cexXp M r := cgN_site_X hM hr hc1 hc2 _ (by omega)
  have hY : chainSite M r c r ∈ cexYp M r := cgN_site_Yr hM hr hc1 hc2
  have hv2 : chainSite M r c (r - 1) < cexSites M r ∧ chainSite M r c r < cexSites M r ∧
      chainSite M r c (r - 1) ≠ chainSite M r c r :=
    ⟨hlt _ (by omega), hlt _ (by omega), fun e => cgN_disj hM hr _ hY (e ▸ hX)⟩
  rw [hrest]
  obtain ⟨g1, h1, h11, h12⟩ := cg_pairGates_cons (n := cexSites M r)
    (p := (chainSite M r c r, chainSite M r c (r + 1)))
    ((chainSite M r c (r - 1), chainSite M r c r) :: rest) hv1
  obtain ⟨g2, h2, h21, h22⟩ := cg_pairGates_cons (n := cexSites M r) (p := (chainSite M r c (r - 1), chainSite M r c r)) rest hv2
  rw [h1, h2, List.cons_append, List.cons_append]
  have hS1 : cgSc M r c g1.fst := ⟨r, by omega, h11⟩
  have hS1' : cgSc M r c g1.snd := ⟨r + 1, le_rfl, h12⟩
  have hS2 : cgSc M r c g2.fst := ⟨r - 1, by omega, h21⟩
  have hS2' : cgSc M r c g2.snd := ⟨r, by omega, h22⟩
  have a1 : g1.fst ∈ A := (hA _ hS1).2 (by rw [h11]; exact hY)
  have a2 : g1.snd ∈ A := (hA _ hS1').2 (by rw [h12]; exact cgN_site_Yr1 hM hr hc1 hc2)
  have a3 : g2.fst ∉ A := fun h => by
    have h' := (hA _ hS2).1 h
    rw [h21] at h'
    exact cgN_disj hM hr _ h' hX
  have a4 : g2.snd ∈ A := (hA _ hS2').2 (by rw [h22]; exact hY)
  by_cases hl : IsLive A
  · have nc1 : ¬ IsCross A g1 := by unfold IsCross; simp [a1, a2]
    have c2 : IsCross A g2 := by unfold IsCross; simp [a3, a4]
    rw [mstarFrom_cons_not_cross hl nc1]
    have hl' : IsLive A := hl
    rw [mstarFrom_cons_cross hl' c2, add_comm k 1]
    refine add_le_add_right (le_min ?_ ?_) _ <;>
    · refine cg_loc (S := cgSc M r c) hR _ ?_ _ ?_
      · intro e he
        obtain ⟨p, hp, h1, h2⟩ := cg_mem_pairGates he
        have hp' : p ∈ (chainPairs M r c).reverse := by
          rw [hrest]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp')
        exact ⟨⟨i, by simp at hi; omega, h1⟩, ⟨i + 1, by simp at hi; omega, h2⟩⟩
      · intro x hx
        have hne : x ≠ g2.fst ∧ x ≠ g2.snd :=
          ⟨fun h => hx (h ▸ hS2), fun h => hx (h ▸ hS2')⟩
        simp [hne.1, hne.2]
  · rw [mstarFrom_of_not_live hl]
    exact le_top

private theorem cg_mem_Yf {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) (x : Fin (cexSites M r)) :
    x ∈ (cgXf M r)ᶜ ↔ x.val ∈ cexYp M r := by
  rw [Finset.mem_compl, cg_mem_Xf]
  exact ⟨fun h => cgN_cover hM hr _ x.isLt h, fun h h' => cgN_disj hM hr _ h h'⟩

private theorem cg_mem_cexCs {M c : ℕ} : c ∈ cexCs M ↔ 1 ≤ c ∧ c ≤ M := by
  simp only [cexCs, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro h; exact ⟨c - 1, by omega, by omega⟩

private theorem cg_chains {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) :
    ∀ cs : List ℕ, cs.Nodup → (∀ c ∈ cs, 1 ≤ c ∧ c ≤ M) → ∀ A : Finset (Fin (cexSites M r)),
      (∀ x, (∃ c ∈ cs, cgSc M r c x) → (x ∈ A ↔ x.val ∈ cexYp M r)) →
      (cs.length : ℕ∞) ≤
        mstarFrom (pairGates (cexSites M r) (cs.flatMap (chainPairs M r)).reverse) A := by
  intro cs
  induction cs using List.reverseRecOn with
  | nil => intros; simp
  | append_singleton cs' c ih =>
    intro hnd hrng A hA
    have hc := hrng c (by simp)
    have hnd' := List.nodup_append.1 hnd
    have hcn : c ∉ cs' := fun h => hnd'.2.2 c h c (by simp) rfl
    have hsep : ∀ c' ∈ cs', ∀ x, cgSc M r c' x → ¬ cgSc M r c x := by
      rintro c' hc' x ⟨i, hi, hx⟩ ⟨i', hi', hx'⟩
      have := cgN_site_inj hM hr (hrng c' (by simp [hc'])).1 (hrng c' (by simp [hc'])).2 hc.1 hc.2 hi hi'
        (hx.symm.trans hx')
      exact hcn (this ▸ hc')
    have key := cg_chain_step hM hr hc.1 hc.2 (k := (cs'.length : ℕ∞))
      (R := pairGates (cexSites M r) (cs'.flatMap (chainPairs M r)).reverse) (A := A)
      (fun x hx => hA x ⟨c, by simp, hx⟩)
      (fun A' hA' => ih hnd'.1 (fun c' hc' => hrng c' (by simp [hc'])) A' (by
        rintro x ⟨c', hc', hx⟩
        rw [hA' x (hsep c' hc' x hx)]
        exact hA x ⟨c', by simp [hc'], hx⟩))
    simp only [List.flatMap_append, List.flatMap_singleton, List.reverse_append, cg_pairGates_append,
      List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    simpa using key

private theorem cg_wall {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) (rest : List (Gate (cexSites M r))) :
    ((M : ℕ) : ℕ∞) ≤
      mstarFrom (pairGates (cexSites M r) ((cexCs M).flatMap (zipperPairs M r)).reverse ++
        (pairGates (cexSites M r) ((cexCs M).flatMap (chainPairs M r)).reverse ++ rest)) (cgXf M r)ᶜ := by
  rw [← List.append_assoc]
  refine le_trans ?_ (le_trans le_self_add (mstarFrom_append_ge _ _ _))
  rw [cg_noncross]
  · have hnd : (cexCs M).Nodup :=
      List.Nodup.map (fun a b h => by simpa using h) (List.nodup_range)
    have := cg_chains hM hr (cexCs M) hnd (fun c hc => cg_mem_cexCs.1 hc) (cgXf M r)ᶜ
      (fun x _ => cg_mem_Yf hM hr x)
    simpa [cexCs] using this
  · intro e he
    obtain ⟨p, hp, h1, h2⟩ := cg_mem_pairGates he
    obtain ⟨c, hc, hp'⟩ := List.mem_flatMap.1 (List.mem_reverse.1 hp)
    have hc' := cg_mem_cexCs.1 hc
    have := cgN_zipper_X hM hr hc'.1 hc'.2 p hp'
    rw [Finset.mem_compl, Finset.mem_compl, not_not, not_not, cg_mem_Xf, cg_mem_Xf, h1, h2]
    exact this

/-! ## The terminal value -/

section CgClassical

open Classical

/-- The nonempty `p`-saturated sets not containing `z` (the index set of `WallUnion`). -/
private def cgSS (p : Setoid (Fin n)) (z : Fin n) : Finset (Finset (Fin n)) :=
  univ.filter (fun A : Finset (Fin n) => A.Nonempty ∧ z ∉ A ∧ Saturated p A)

private theorem cg_mem_SS {p : Setoid (Fin n)} {z : Fin n} {A : Finset (Fin n)} :
    A ∈ cgSS p z ↔ A.Nonempty ∧ z ∉ A ∧ Saturated p A := by
  simp [cgSS]

private theorem cg_card (p : Setoid (Fin n)) (z : Fin n) :
    (cgSS p z).card + 1 = 2 ^ (nParts p - 1) := by
  have : Fintype (Quotient p) := Fintype.ofFinite _
  set S0 : Finset (Finset (Fin n)) :=
    univ.filter (fun A : Finset (Fin n) => z ∉ A ∧ Saturated p A) with hS0
  have h1 : S0.card = 2 ^ (nParts p - 1) := by
    have : S0.card = ((univ : Finset (Quotient p)).erase (Quotient.mk p z)).powerset.card := by
      apply Finset.card_nbij' (fun A => A.image (Quotient.mk p))
        (fun S => univ.filter (fun x => Quotient.mk p x ∈ S))
      · intro A hA
        simp only [hS0, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hA
        simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset]
        intro c hc
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
        simp only [mem_erase, mem_univ, and_true]
        intro h
        exact hA.1 ((hA.2 x z (Quotient.exact h)).1 hx)
      · intro S hS
        simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hS
        simp only [hS0, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        refine ⟨?_, ?_⟩
        · intro h
          have := hS (by simpa using h)
          simp at this
        · intro x y hxy
          simp only [mem_filter, mem_univ, true_and, Quotient.sound hxy]
      · intro A hA
        simp only [hS0, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hA
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_image]
        constructor
        · rintro ⟨y, hy, hxy⟩
          exact (hA.2 y x (Quotient.exact hxy)).1 hy
        · intro hx
          exact ⟨x, hx, rfl⟩
      · intro S hS
        simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hS
        ext c
        simp only [mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hx
        · intro hc
          obtain ⟨x, rfl⟩ := Quotient.exists_rep c
          exact ⟨x, hc, rfl⟩
    rw [this, card_powerset, card_erase_of_mem (mem_univ _), card_univ]
    rw [nParts, Nat.card_eq_fintype_card]
  have h2 : cgSS p z = S0.erase ∅ := by
    ext A
    simp only [cg_mem_SS, hS0, mem_erase, mem_filter, mem_univ, true_and, ne_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1.ne_empty, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨nonempty_iff_ne_empty.2 h1, h2, h3⟩
  have h3 : (∅ : Finset (Fin n)) ∈ S0 := by
    simp only [hS0, mem_filter, mem_univ, true_and]
    exact ⟨by simp, fun x y _ => by simp⟩
  rw [h2, card_erase_of_mem h3, h1]
  have := Nat.one_le_two_pow (n := nParts p - 1)
  omega


private theorem cg_two_le {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) {p : Setoid (Fin (cexSites M r))}
    (hp : Saturated p (cgXf M r)) : 2 ≤ nParts p := by
  have hn : 0 < cexSites M r := by simp [cexSites]
  have : Nonempty (Fin (cexSites M r)) := ⟨⟨0, hn⟩⟩
  have hy : cexY M 0 < cexSites M r := cgN_Yp_lt hM hr _ (cgN_y0_mem M r)
  let a : Fin (cexSites M r) := ⟨0, hn⟩
  let b : Fin (cexSites M r) := ⟨cexY M 0, hy⟩
  have ha : a ∈ cgXf M r := (cg_mem_Xf a).2 (cgN_zero_mem M r)
  have hb : b ∉ cgXf M r := fun h => cgN_disj hM hr _ (cgN_y0_mem M r) ((cg_mem_Xf b).1 h)
  have hnr : ¬ p a b := fun h => hb ((hp a b h).1 ha)
  have h1 := numClasses_sup_pairS_of_not_rel hnr
  have h2 : 1 ≤ numClasses (p ⊔ pairS a b) := numClasses_pos _
  show 2 ≤ numClasses p
  omega

private theorem cg_terminal {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) {q : ℝ} (hq : 1 < q)
    {Wp : List (Gate (cexSites M r))} (hW : ((M : ℕ) : ℕ∞) ≤ mstarFrom Wp (cgXf M r)ᶜ)
    {p : Setoid (Fin (cexSites M r))} (hp : Saturated p (cgXf M r)) :
    advValue (theta q) excess Wp p ≤ theta q ^ M + (2 * 2 ^ (nParts p - 1) - 4) := by
  have h0 := cg_theta_nonneg hq
  have h1 := cg_theta_le_one hq
  have hn : 0 < cexSites M r := by simp [cexSites]
  let z : Fin (cexSites M r) := ⟨0, hn⟩
  have hz : z ∈ cgXf M r := (cg_mem_Xf z).2 (cgN_zero_mem M r)
  have hy : cexY M 0 < cexSites M r := cgN_Yp_lt hM hr _ (cgN_y0_mem M r)
  have hmem : (cgXf M r)ᶜ ∈ cgSS p z := by
    rw [cg_mem_SS]
    refine ⟨⟨⟨cexY M 0, hy⟩, (cg_mem_Yf hM hr _).2 (cgN_y0_mem M r)⟩, by simpa using hz, ?_⟩
    intro x y hxy
    rw [Finset.mem_compl, Finset.mem_compl]
    exact not_congr (hp x y hxy)
  have hU := wallUnion (cexSites M r) q Wp p z hq
  have hS : ∑ A ∈ univ.filter (fun A : Finset (Fin (cexSites M r)) => A.Nonempty ∧ z ∉ A ∧ Saturated p A),
      epow (theta q) (mstarFrom Wp A) =
      ∑ A ∈ cgSS p z, epow (theta q) (mstarFrom Wp A) := by
    unfold cgSS; rfl
  rw [hS] at hU
  refine hU.trans ?_
  rw [← Finset.add_sum_erase _ _ hmem]
  have hfirst : epow (theta q) (mstarFrom Wp (cgXf M r)ᶜ) ≤ theta q ^ M :=
    (epow_anti h0 h1 hW).trans (le_of_eq (epow_coe _ _))
  have hrest : ∑ A ∈ (cgSS p z).erase (cgXf M r)ᶜ, epow (theta q) (mstarFrom Wp A) ≤
      (((cgSS p z).erase (cgXf M r)ᶜ).card : ℝ) := by
    calc _ ≤ ∑ A ∈ (cgSS p z).erase (cgXf M r)ᶜ, (1 : ℝ) :=
          Finset.sum_le_sum fun A _ => epow_le_one h0 h1 _
      _ = _ := by simp
  have hcard := cg_card p z
  have hk := cg_two_le hM hr hp
  rw [Finset.card_erase_of_mem hmem] at hrest
  have hpowN : (2 : ℕ) ≤ 2 ^ (nParts p - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow : (2 : ℝ) ≤ 2 ^ (nParts p - 1) := by exact_mod_cast hpowN
  have hc : (((cgSS p z).card - 1 : ℕ) : ℝ) = 2 ^ (nParts p - 1) - 2 := by
    have : (cgSS p z).card = 2 ^ (nParts p - 1) - 1 := by omega
    have h3 : 1 ≤ 2 ^ (nParts p - 1) := Nat.one_le_two_pow
    rw [this, Nat.cast_sub (by omega), Nat.cast_sub h3]
    push_cast
    ring
  rw [hc] at hrest
  linarith

end CgClassical

/-! ## The processed list -/

private theorem cg_busy_rev (Q : ℕ) (Z : List ℕ) (h : ℕ) :
    (busyPairs Q Z h).reverse = (List.replicate Q (cgStarL Z h).reverse).flatten := by
  simp [busyPairs, cgStarL, List.reverse_flatten, List.map_replicate]

private theorem cg_decomp (M r Q : ℕ) : ∃ rest : List (Gate (cexSites M r)),
    (cexList M r Q).reverse =
      cgRep (pairGates (cexSites M r) (cgStarL (cexYp M r) (cexY M 0)).reverse) Q ++
        (cgRep (pairGates (cexSites M r) (cgStarL (cexXp M r) 0).reverse) Q ++
          (pairGates (cexSites M r) ((cexCs M).flatMap (zipperPairs M r)).reverse ++
            (pairGates (cexSites M r) ((cexCs M).flatMap (chainPairs M r)).reverse ++ rest))) := by
  refine ⟨pairGates (cexSites M r) (busyPairs Q (cexYs M) (cexY M 0)).reverse ++
    pairGates (cexSites M r) (busyPairs Q (cexXs M) 0).reverse, ?_⟩
  unfold cexList cexPairs
  rw [cg_pairGates_reverse]
  simp only [List.reverse_append, cg_pairGates_append, cg_busy_rev, cg_pairGates_flatten_replicate,
    List.append_assoc]

/-! ## Invariants of the two busy phases -/

private theorem cg_single_pres {Z : Finset (Fin n)} {t : Setoid (Fin n)} {a b : Fin n}
    (ha : a ∉ Z) (hb : b ∉ Z) (hs : ∀ x ∈ Z, ∀ y, t x y → y = x) :
    (∀ x ∈ Z, ∀ y, (t ⊔ joinPair a b) x y → y = x) ∧
    (∀ x ∈ Z, ∀ y, (moveTo t a b) x y → y = x) ∧
    (∀ x ∈ Z, ∀ y, (moveTo t b a) x y → y = x) := by
  have merge : (∀ x ∈ Z, ∀ y, (t ⊔ joinPair a b) x y → y = x) := by
    intro x hx y hxy
    rcases (sup_pairS_rel t a b x y).1 hxy with h | ⟨h, _⟩ | ⟨h, _⟩
    · exact hs x hx y h
    · exact absurd (hs x hx a h ▸ hx) ha
    · exact absurd (hs x hx b h ▸ hx) hb
  have mv : ∀ {u v : Fin n}, u ∉ Z → v ∉ Z → (∀ x ∈ Z, ∀ y, (moveTo t u v) x y → y = x) := by
    intro u v hu hv x hx y hxy
    have hxu : x ≠ u := fun e => hu (e ▸ hx)
    have h : t (relabel u v x) (relabel u v y) := hxy
    have hx' : relabel u v x = x := by simp [relabel, hxu]
    rw [hx'] at h
    have := hs x hx _ h
    by_cases hyu : y = u
    · subst hyu
      have e : relabel y v y = v := by simp [relabel]
      rw [e] at this
      exact absurd (this ▸ hx) hv
    · have e : relabel u v y = y := by simp [relabel, hyu]
      rw [e] at this
      exact this
  exact ⟨merge, mv ha hb, mv hb ha⟩

private theorem cg_mem_cgRep {B : List (Gate n)} {j : ℕ} {e : Gate n} (he : e ∈ cgRep B j) : e ∈ B := by
  obtain ⟨l, hl, hel⟩ := List.mem_flatten.1 he
  rw [(List.mem_replicate.1 hl).2] at hel
  exact hel

private theorem cg_sat_of_single {Z : Finset (Fin n)} {t : Setoid (Fin n)}
    (hs : ∀ x ∈ Z, ∀ y, t x y → y = x) : Saturated t Z := by
  intro x y hxy
  constructor
  · intro hx; rw [hs x hx y hxy]; exact hx
  · intro hy; have := hs y hy x (Setoid.symm' _ hxy); rw [this]; exact hy

/-- **Proposition 8(c)**: the good order. -/
theorem cexGoodOrder : CexGoodOrder := by
  intro M r Q q hM hr _hQ hq
  have h0 := cg_theta_nonneg hq
  have h1 := cg_theta_le_one hq
  have hn0 : 0 < cexSites M r := by simp [cexSites]
  have hn1 : 1 ≤ cexSites M r := hn0
  have hy : cexY M 0 < cexSites M r := cgN_Yp_lt hM hr _ (cgN_y0_mem M r)
  obtain ⟨rest, hdec⟩ := cg_decomp M r Q
  rw [hdec]
  generalize hBY : pairGates (cexSites M r) (cgStarL (cexYp M r) (cexY M 0)).reverse = BY
  generalize hBX : pairGates (cexSites M r) (cgStarL (cexXp M r) 0).reverse = BX
  have starX : CgStar (cgXf M r) BX ⟨0, hn0⟩ :=
    hBX ▸ cg_star_ok hn0 (cg_mem_Xf) (cgN_zero_mem M r)
  have starY : CgStar (cgXf M r)ᶜ BY ⟨cexY M 0, hy⟩ :=
    hBY ▸ cg_star_ok hy (cg_mem_Yf hM hr) (cgN_y0_mem M r)
  have hwall := cg_wall hM hr rest
  generalize hWp : pairGates (cexSites M r) ((cexCs M).flatMap (zipperPairs M r)).reverse ++
    (pairGates (cexSites M r) ((cexCs M).flatMap (chainPairs M r)).reverse ++ rest) = Wp at hwall ⊢
  -- sizes
  have hcX : 1 ≤ (cgXf M r).card := Finset.card_pos.2 ⟨⟨0, hn0⟩, (cg_mem_Xf _).2 (cgN_zero_mem M r)⟩
  have hcY : 1 ≤ (cgXf M r)ᶜ.card :=
    Finset.card_pos.2 ⟨⟨cexY M 0, hy⟩, (cg_mem_Yf hM hr _).2 (cgN_y0_mem M r)⟩
  have hcard : (cgXf M r).card + (cgXf M r)ᶜ.card = cexSites M r := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  -- the X' phase and the terminal value
  have hX : ∀ t : Setoid (Fin (cexSites M r)), (∀ x ∈ cgXf M r, ∀ y, t x y → y = x) →
      advValue (theta q) excess (cgRep BX Q ++ Wp) t ≤
        2 * (2 ^ (nParts t - (cgXf M r).card) * (1 + theta q ^ Q) ^ ((cgXf M r).card - 1)) +
          (theta q ^ M - 4) := by
    intro t ht
    rw [advValue_append]
    have step1 : advValue (theta q) (advValue (theta q) excess Wp) (cgRep BX Q) t ≤
        advValue (theta q) (fun s => 2 * (2 : ℝ) ^ (nParts s - 1) + (theta q ^ M - 4)) (cgRep BX Q) t := by
      refine cg_adv_mono_inv h0 h1 (fun s => Saturated s (cgXf M r)) (cgRep BX Q) ?_ ?_ t
        (cg_sat_of_single ht)
      · intro e he s hs
        obtain ⟨he1, he2⟩ := starX.1 e (cg_mem_cgRep he)
        have hiff : e.fst ∈ cgXf M r ↔ e.snd ∈ cgXf M r := ⟨fun _ => he2, fun _ => he1⟩
        exact ⟨cg_sat_merge hs hiff, cg_sat_move hs hiff, cg_sat_move hs hiff.symm⟩
      · intro s hs
        have := cg_terminal hM hr hq hwall hs
        linarith
    rw [cg_adv_affine _ _ (by norm_num) _ _ _] at step1
    have := cg_phase_single hq hn1 starX ht Q
    linarith
  -- the Y' phase
  have hsingle : ∀ t : Setoid (Fin (cexSites M r)), (∀ x ∈ cgXf M r, ∀ y, t x y → y = x) →
      (cgXf M r).card ≤ nParts t := by
    intro t ht
    have := cg_count (Z := cgXf M r) (h := ⟨0, hn0⟩) ((cg_mem_Xf _).2 (cgN_zero_mem M r)) ht
    have : Nonempty (Fin (cexSites M r)) := ⟨⟨0, hn0⟩⟩
    have h1 : 1 ≤ nParts (t ⊔ cgE (cgXf M r)) := numClasses_pos _
    omega
  obtain ⟨a', ha'⟩ : ∃ a', (cgXf M r).card = a' + 1 := ⟨(cgXf M r).card - 1, by omega⟩
  obtain ⟨b', hb'⟩ : ∃ b', (cgXf M r)ᶜ.card = b' + 1 := ⟨(cgXf M r)ᶜ.card - 1, by omega⟩
  have hnab : cexSites M r - 2 = a' + b' := by omega
  have hw0 : 0 < 1 + theta q ^ Q := by positivity
  rw [advValue_append]
  have stepY : advValue (theta q) (advValue (theta q) excess (cgRep BX Q ++ Wp)) (cgRep BY Q) ⊥ ≤
      advValue (theta q) (fun s => (2 * (1 + theta q ^ Q) ^ a' / 2 ^ a') * (2 : ℝ) ^ (nParts s - 1) +
        (theta q ^ M - 4)) (cgRep BY Q) ⊥ := by
    refine cg_adv_mono_inv h0 h1 (fun s => ∀ x ∈ cgXf M r, ∀ y, s x y → y = x) (cgRep BY Q) ?_ ?_ ⊥
      (fun x _ y h => (by simpa using h : x = y).symm)
    · intro e he s hs
      obtain ⟨he1, he2⟩ := starY.1 e (cg_mem_cgRep he)
      rw [Finset.mem_compl] at he1 he2
      exact cg_single_pres he1 he2 hs
    · intro s hs
      refine (hX s hs).trans (le_of_eq ?_)
      have hc : a' + 1 ≤ nParts s := by
        have := hsingle s hs
        omega
      have e : (2 : ℝ) ^ (nParts s - 1) = 2 ^ a' * 2 ^ (nParts s - (a' + 1)) := by
        rw [← pow_add]; congr 1; omega
      rw [ha', e]
      simp only [Nat.add_sub_cancel]
      field_simp
  refine stepY.trans ?_
  rw [cg_adv_affine _ _ (by positivity) _ _ _]
  have hphase := cg_phase_single hq hn1 starY (t := ⊥) (fun x _ y h => (by simpa using h : x = y).symm) Q
  have hbot : nParts (⊥ : Setoid (Fin (cexSites M r))) = cexSites M r := by
    rw [nParts_eq_numClasses, numClasses_bot, Fintype.card_fin]
  rw [hbot, hb'] at hphase
  have hexp : cexSites M r - (b' + 1) = a' + 1 := by omega
  rw [hexp, Nat.add_sub_cancel] at hphase
  rw [hnab]
  have hA : 0 ≤ 2 * (1 + theta q ^ Q) ^ a' / 2 ^ a' := by positivity
  have key : 2 * (1 + theta q ^ Q) ^ a' / 2 ^ a' * (2 ^ (a' + 1) * (1 + theta q ^ Q) ^ b') =
      4 * (1 + theta q ^ Q) ^ (a' + b') := by
    rw [pow_add (1 + theta q ^ Q) a' b', pow_succ]
    field_simp
    ring
  have := mul_le_mul_of_nonneg_left hphase hA
  linarith

end BlockEquilibration
