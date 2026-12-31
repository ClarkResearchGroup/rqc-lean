import Misc.Designs.Sharpenings.GridWeakAdditive.Grow
import Misc.Designs.Sharpenings.GridWeakAdditive.StripPeriod

/-!
# From several sides to the strip

Let `J` be the directions with a side, `j ∈ J`, and let at least two directions have no side. `foldMap J j` folds the
coordinate `j` onto two columns, `0, 1, 2, 3, 4, … ↦ 0, 1, 1, 0, 0, …`, and forgets the other coordinates in `J`.

* `foldMap_partner`: the layer `(j, 0)` becomes the layer across the strip, the layer `(j, 1)` and all layers of the
  other directions in `J` become the identity, and the other layers act along the strip.
* `fold_layers`: up to the last layer across the strip, `P + 1` periods become `P` periods on the strip after some first
  layers.
* **`face_small_fold`**: the bound for each starting set, with the rate `2/(q² + 1)`.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Strip

open TorusWeak (run ne hop Paired)
open Side (facePartner facePartner_self facePartner_of_ne facePartner_facePartner faceDirs InFace halfStep lineStep
  weight_le_image)

variable {D q : ℕ} {σ : ℕ → Fin D × Fin 2} {J : Finset (Fin D)} {j : Fin D}

/-- The column of the coordinate `n`: the values `0, 1, 1, 0` repeat with period four. -/
def foldCol (n : ℤ) : Bool := decide (n % 4 = 1 ∨ n % 4 = 2)

/-- Fold the coordinate `j` onto two columns and forget the other coordinates in `J`. -/
def foldMap (J : Finset (Fin D)) (j : Fin D) (y : Fin D → ℤ) : Site D :=
  (foldCol (y j), fun k => if k ∈ J then 0 else y k)

/-- The layer that `foldMap J j` makes of the layer `a`. -/
def foldLayer (J : Finset (Fin D)) (j : Fin D) (a : Fin D × Fin 2) : Site D → Site D :=
  if a.1 ∈ J then (if a = (j, 0) then across else fun x => x) else along a.1 a.2

/-- The layer of parity `0` joins the two columns, the layer of parity `1` stays in a column. -/
theorem foldCol_halfStep (p : Fin 2) (n : ℤ) :
    foldCol (halfStep p n) = if p = 0 then !foldCol n else foldCol n := by
  have h : ∀ (P Q : Prop) [Decidable P] [Decidable Q], (P ↔ ¬ Q) → decide P = !decide Q := fun P Q _ _ h => by
    rw [← decide_not]
    exact decide_eq_decide.2 h
  unfold foldCol halfStep lineStep
  fin_cases p
  · refine (h _ _ ?_).trans (ite_eq_left rfl).symm
    simp only [Fin.zero_eta, zero_ne_one, false_and, ite_false, Nat.cast_zero]
    split_ifs <;> omega
  · refine (decide_eq_decide.2 ?_).trans (ite_eq_right one_ne_zero).symm
    simp only [Fin.mk_one, true_and, Nat.cast_one]
    split_ifs <;> omega

/-- **The fold map carries layers to layers.** -/
theorem foldMap_partner (hj : j ∈ J) (a : Fin D × Fin 2) (y : Fin D → ℤ) :
    foldMap J j (facePartner J a.1 a.2 y) = foldLayer J j a (foldMap J j y) := by
  obtain ⟨i, p⟩ := a
  change foldMap J j (facePartner J i p y) = foldLayer J j (i, p) (foldMap J j y)
  unfold foldLayer
  by_cases hi : i ∈ J
  · rw [ite_eq_left hi]
    have h2 : (foldMap J j (facePartner J i p y)).2 = (foldMap J j y).2 := funext fun k => by
      change (if k ∈ J then 0 else facePartner J i p y k) = if k ∈ J then 0 else y k
      by_cases hk : k ∈ J
      · rw [ite_eq_left hk, ite_eq_left hk]
      · rw [ite_eq_right hk, ite_eq_right hk, facePartner_of_ne J p y (ne_of_mem_of_not_mem hi hk).symm]
    by_cases hij : i = j
    · subst hij
      have h1 : (foldMap J i (facePartner J i p y)).1 = if p = 0 then !foldCol (y i) else foldCol (y i) := by
        change foldCol (facePartner J i p y i) = _
        rw [facePartner_self, ite_eq_left hi, foldCol_halfStep]
      by_cases hp : p = 0
      · rw [ite_eq_left (show (i, p) = (i, 0) by rw [hp])]
        rw [ite_eq_left hp] at h1
        exact Prod.ext h1 h2
      · rw [ite_eq_right fun e => hp (congrArg Prod.snd e)]
        rw [ite_eq_right hp] at h1
        exact Prod.ext h1 h2
    · rw [ite_eq_right fun e => hij (congrArg Prod.fst e)]
      refine Prod.ext ?_ h2
      change foldCol (facePartner J i p y j) = foldCol (y j)
      rw [facePartner_of_ne J p y (Ne.symm hij)]
  · rw [ite_eq_right hi]
    have hij : j ≠ i := fun e => hi (e ▸ hj)
    refine Prod.ext ?_ (funext fun k => ?_)
    · change foldCol (facePartner J i p y j) = foldCol (y j)
      rw [facePartner_of_ne J p y hij]
    · change (if k ∈ J then 0 else facePartner J i p y k) = (along i p (foldMap J j y)).2 k
      by_cases hk : k = i
      · subst hk
        rw [along_self, ite_eq_right hi, facePartner_self, ite_eq_right hi]
        change _ = lineStep p (if k ∈ J then 0 else y k)
        rw [ite_eq_right hi]
      · rw [along_of_ne p _ hk, facePartner_of_ne J p y hk]
        rfl

theorem foldLayer_foldLayer (J : Finset (Fin D)) (j : Fin D) (a : Fin D × Fin 2) :
    Function.Involutive (foldLayer J j a) := fun x => by
  unfold foldLayer
  split_ifs
  exacts [across_across x, rfl, along_along _ _ x]

/-! ## The blocks of a period -/

/-- The two layers of block `s` have one direction and different parities. -/
private theorem order_succ (hσ : Paired D σ) (hD : 0 < D) (s : ℕ) :
    σ (2 * s + 1) = ((σ (2 * s)).1, (σ (2 * s)).2 + 1) := by
  have h : (σ (2 * s + 1)).2 ≠ (σ (2 * s)).2 := fun h =>
    GridWeak.order_ne hσ.brick (2 * s) one_pos (by omega) (Prod.ext (hσ.pair s) h)
  exact Prod.ext (hσ.pair s) (by change (σ (2 * s + 1)).2 = (σ (2 * s)).2 + 1; omega)

/-- Among `D` blocks in a row no direction occurs twice. -/
private theorem block_ne (hσ : Paired D σ) {s t : ℕ} (hst : s < t) (ht : t < s + D) :
    (σ (2 * t)).1 ≠ (σ (2 * s)).1 := by
  intro h
  by_cases h2 : (σ (2 * t)).2 = (σ (2 * s)).2
  · refine GridWeak.order_ne hσ.brick (2 * s) (k := 2 * (t - s)) (by omega) (by omega) ?_
    rw [show 2 * s + 2 * (t - s) = 2 * t by omega]
    exact Prod.ext h h2
  · refine GridWeak.order_ne hσ.brick (2 * s + 1) (k := 2 * (t - s) - 1) (by omega) (by omega) ?_
    rw [show 2 * s + 1 + (2 * (t - s) - 1) = 2 * t by omega, order_succ hσ (by omega)]
    exact Prod.ext h (by change (σ (2 * t)).2 = (σ (2 * s)).2 + 1; omega)

/-- Every direction has a block in the period. -/
private theorem exists_block (hσ : Paired D σ) (k : Fin D) : ∃ s < D, (σ (2 * s)).1 = k := by
  obtain ⟨t, ht, e⟩ := hσ.brick.2 (k, 0)
  refine ⟨t / 2, by omega, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · rw [show 2 * (t / 2) = t by omega, e]
  · rw [← hσ.pair, show 2 * (t / 2) + 1 = t by omega, e]

/-- The first layers of the blocks without a side, among the `D - 1` blocks after block `s`. -/
private def freeBlocks (J : Finset (Fin D)) (σ : ℕ → Fin D × Fin 2) (s : ℕ) : List (Fin D × Fin 2) :=
  ((List.range' (s + 1) (D - 1)).filter fun t => (σ (2 * t)).1 ∉ J).map fun t => σ (2 * t)

private theorem nodup_freeBlocks (hσ : Paired D σ) (J : Finset (Fin D)) (s : ℕ) :
    ((freeBlocks J σ s).map Prod.fst).Nodup := by
  unfold freeBlocks
  rw [List.map_map]
  refine List.Nodup.map_on (fun t ht t' ht' h => ?_) (List.Nodup.filter _ (List.nodup_range' _ (h := one_pos)))
  have h1 := List.mem_range'_1.1 (List.mem_filter.1 ht).1
  have h2 := List.mem_range'_1.1 (List.mem_filter.1 ht').1
  rcases lt_trichotomy t t' with h3 | h3 | h3
  · exact absurd h.symm (block_ne hσ h3 (by omega))
  · exact h3
  · exact absurd h (block_ne hσ h3 (by omega))

private theorem length_freeBlocks (hσ : Paired D σ) {s : ℕ} (hs : s < D) (hsJ : (σ (2 * s)).1 ∈ J) :
    (freeBlocks J σ s).length = D - J.card := by
  have h : ((freeBlocks J σ s).map Prod.fst).toFinset = Jᶜ := by
    ext i
    rw [List.mem_toFinset, mem_compl]
    unfold freeBlocks
    rw [List.map_map, List.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact of_decide_eq_true (List.mem_filter.1 ht).2
    · intro hi
      obtain ⟨t, ht, e⟩ := exists_block hσ i
      have hts : t ≠ s := fun h => hi (by rw [← e, h]; exact hsJ)
      have e' : (σ (2 * (t + D))).1 = i := by rw [show 2 * (t + D) = 2 * t + 2 * D by ring, hσ.brick.1, e]
      rcases lt_or_gt_of_ne hts with h | h
      · exact ⟨t + D, List.mem_filter.2 ⟨List.mem_range'_1.2 (by omega), decide_eq_true (by rwa [e'])⟩, e'⟩
      · exact ⟨t, List.mem_filter.2 ⟨List.mem_range'_1.2 (by omega), decide_eq_true (by rwa [e])⟩, e⟩
  rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup (nodup_freeBlocks hσ J s), h, card_compl,
    Fintype.card_fin]

/-! ## The layers after a layer across the strip -/

private theorem range_pairs {α : Type} (g : ℕ → α) (n : ℕ) : ∀ a : ℕ,
    (List.range' (2 * a) (2 * n)).map g = (List.range' a n).flatMap fun s => [g (2 * s), g (2 * s + 1)] := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro a
    rw [Nat.mul_succ, List.range'_succ, List.range'_succ, List.range'_succ, List.flatMap_cons, ← ih (a + 1)]
    rfl

private theorem range_split (t m : ℕ) :
    List.range' 0 (t + (m + 1)) = List.range' 0 t ++ t :: List.range' (t + 1) m := by
  rw [← List.range'_append_1, Nat.zero_add, List.range'_succ]

/-- The identity can be left out. -/
private theorem run_id_cons (c : ℝ) (L : List (Site D → Site D)) (F : Finset (Site D) → ℝ) :
    run c ((fun x => x) :: L) F = run c L F := funext fun A => Side.layerStep_id c (run c L F) A

private theorem foldLayer_id {a : Fin D × Fin 2} (h : a.1 ∈ J) (h' : a ≠ (j, 0)) : foldLayer J j a = fun x => x := by
  unfold foldLayer
  rw [ite_eq_left h, ite_eq_right h']

private theorem foldLayer_free {a : Fin D × Fin 2} (h : a.1 ∉ J) : foldLayer J j a = along a.1 a.2 := ite_eq_right h

private theorem foldLayer_across (hj : j ∈ J) : foldLayer J j (j, 0) = across := by
  unfold foldLayer
  rw [ite_eq_left hj, ite_eq_left rfl]

/-- The blocks with a side can be left out if their direction is not `j`. -/
private theorem run_blocks (hσ : Paired D σ) (hD : 0 < D) (c : ℝ) (F : Finset (Site D) → ℝ) : ∀ L : List ℕ,
    (∀ s ∈ L, (σ (2 * s)).1 ≠ j) →
      run c (L.flatMap fun s => [foldLayer J j (σ (2 * s)), foldLayer J j (σ (2 * s + 1))]) F =
        run c (((L.filter fun s => (σ (2 * s)).1 ∉ J).map fun s => σ (2 * s)).flatMap
          fun a => [along a.1 a.2, along a.1 (a.2 + 1)]) F
  | [], _ => rfl
  | s :: L, h => by
    have ih := run_blocks hσ hD c F L fun t ht => h t (List.mem_cons_of_mem _ ht)
    have hs := h s List.mem_cons_self
    by_cases hJ : (σ (2 * s)).1 ∈ J
    · rw [List.filter_cons_of_neg (by simpa using hJ), ← ih, List.flatMap_cons,
        foldLayer_id hJ fun e => hs (congrArg Prod.fst e),
        foldLayer_id (by rwa [hσ.pair]) fun e => hs ((hσ.pair s).symm.trans (congrArg Prod.fst e))]
      exact (run_id_cons c _ F).trans (run_id_cons c _ F)
    · rw [List.filter_cons_of_pos (by simpa using hJ), List.map_cons, List.flatMap_cons, List.flatMap_cons,
        TorusWeak.run_append, TorusWeak.run_append, ih, order_succ hσ hD s, foldLayer_free hJ,
        foldLayer_free (a := ((σ (2 * s)).1, (σ (2 * s)).2 + 1)) hJ]

private theorem range_even (s m : ℕ) : List.range' (2 * s + 1) (2 * (m + 1)) =
    (2 * s + 1) :: (List.range' (2 * (s + 1)) (2 * m) ++ [2 * s + 2 * (m + 1)]) := by
  rw [Nat.mul_succ 2 m, List.range'_succ, List.range'_1_concat]
  congr 3
  ring

private theorem range_odd (s m : ℕ) : List.range' (2 * s + 1 + 1) (2 * (m + 1)) =
    List.range' (2 * (s + 1)) (2 * m) ++ [2 * s + 2 * (m + 1), 2 * s + 1 + 2 * (m + 1)] := by
  rw [Nat.mul_succ 2 m, List.range'_1_concat, List.range'_1_concat, List.append_assoc]
  congr 1
  rw [show 2 * s + 1 + 1 + 2 * m = 2 * s + (2 * m + 2) by ring,
    show 2 * s + 1 + 1 + (2 * m + 1) = 2 * s + 1 + (2 * m + 2) by ring]
  rfl

/-- **One period after a layer across the strip.** -/
private theorem run_period (hσ : Paired D σ) (hj : j ∈ J) {s r : ℕ} (hr : r < 2) (h : σ (2 * s + r) = (j, 0)) (c : ℝ)
    (F : Finset (Site D) → ℝ) :
    run c ((List.range' (2 * s + r + 1) (2 * D)).map fun t => foldLayer J j (σ t)) F =
      run c (strip (freeBlocks J σ s)) F := by
  have hD : 0 < D := j.pos
  obtain ⟨m, hm⟩ : ∃ m, D = m + 1 := ⟨D - 1, by omega⟩
  have hsj : (σ (2 * s)).1 = j := by
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · exact congrArg Prod.fst h
    · rw [← hσ.pair, h]
  have hb : ∀ F, run c ((List.range' (2 * (s + 1)) (2 * m)).map fun t => foldLayer J j (σ t)) F =
      run c ((freeBlocks J σ s).flatMap fun a => [along a.1 a.2, along a.1 (a.2 + 1)]) F := fun F => by
    rw [range_pairs, run_blocks hσ hD c F _ fun t ht e => ?_]
    · unfold freeBlocks
      rw [show D - 1 = m by omega]
    · have h1 := List.mem_range'_1.1 ht
      exact block_ne hσ (s := s) (t := t) (by omega) (by omega) (e.trans hsj.symm)
  have hid : ∀ t, (σ t).1 = j → σ t ≠ (j, 0) → foldLayer J j (σ t) = fun x => x := fun t h1 h2 =>
    foldLayer_id (by rwa [h1]) h2
  have hac : foldLayer J j (σ (2 * s + r)) = across := by rw [h, foldLayer_across hj]
  unfold strip
  rw [TorusWeak.run_append]
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  · have h1 : foldLayer J j (σ (2 * s + 1)) = fun x => x := by
      refine hid _ (by rw [hσ.pair, hsj]) ?_
      rw [← h]
      exact GridWeak.order_ne hσ.brick (2 * s) one_pos (by omega)
    have h2 : foldLayer J j (σ (2 * s + 2 * D)) = across := (congrArg _ (hσ.brick.1 _)).trans hac
    have e := range_even s m
    rw [← hm] at e
    rw [Nat.add_zero, e, List.map_cons, h1, run_id_cons, List.map_append, TorusWeak.run_append, hb, List.map_cons, h2]
    rfl
  · have h1 : foldLayer J j (σ (2 * s + 2 * D)) = fun x => x := by
      rw [hσ.brick.1]
      refine hid _ hsj ?_
      rw [← h]
      exact (GridWeak.order_ne hσ.brick (2 * s) one_pos (by omega)).symm
    have h2 : foldLayer J j (σ (2 * s + 1 + 2 * D)) = across := by rw [hσ.brick.1, hac]
    have e := range_odd s m
    rw [← hm] at e
    rw [e, List.map_append, TorusWeak.run_append, hb, List.map_cons, List.map_cons, h1, run_id_cons, h2]
    rfl

private theorem run_periods (hσ : Paired D σ) (hj : j ∈ J) {s r : ℕ} (hr : r < 2) (h : σ (2 * s + r) = (j, 0))
    (c : ℝ) (F : Finset (Site D) → ℝ) (P : ℕ) :
    run c ((List.range' (2 * s + r + 1) (2 * D * P)).map fun t => foldLayer J j (σ t)) F =
      run c (List.replicate P (strip (freeBlocks J σ s))).flatten F := by
  induction P with
  | zero => rfl
  | succ P ih =>
    have e : (List.range' (2 * s + r + 1 + 2 * D) (2 * D * P)).map (fun t => foldLayer J j (σ t)) =
        (List.range' (2 * s + r + 1) (2 * D * P)).map fun t => foldLayer J j (σ t) := by
      rw [List.range'_eq_map_range, List.range'_eq_map_range, List.map_map, List.map_map]
      refine List.map_congr_left fun t _ => ?_
      have h1 : σ (2 * s + r + 1 + 2 * D + t) = σ (2 * s + r + 1 + t) := by
        rw [← hσ.brick.1 (2 * s + r + 1 + t)]
        congr 1
        ring
      simp only [Function.comp_apply, h1]
    rw [show 2 * D * (P + 1) = 2 * D + 2 * D * P by ring, ← List.range'_append_1, List.map_append,
      TorusWeak.run_append, e, ih, run_period hσ hj hr h, List.replicate_succ, List.flatten_cons,
      TorusWeak.run_append]

/-- **The layers on the strip.** Between two layers across the strip there is one block for each direction without a
side. -/
theorem fold_layers (hσ : Paired D σ) (hj : j ∈ J) : ∃ (l : List (Fin D × Fin 2)) (ps : List (Site D → Site D)),
    (l.map Prod.fst).Nodup ∧ l.length = D - J.card ∧ ∀ P : ℕ, ∃ qs rs : List (Site D → Site D),
      (List.range (2 * D * (P + 1))).map (fun t => foldLayer J j (σ t)) = qs ++ across :: rs ∧
        ∀ (c : ℝ) (F : Finset (Site D) → ℝ), run c (qs ++ [across]) F =
          run c (ps ++ across :: (List.replicate P (strip l)).flatten) F := by
  obtain ⟨t, ht, e⟩ := hσ.brick.2 (j, 0)
  obtain ⟨s, r, hr, rfl⟩ : ∃ s r, r < 2 ∧ t = 2 * s + r := ⟨t / 2, t % 2, Nat.mod_lt _ two_pos, by omega⟩
  have hac : foldLayer J j (σ (2 * s + r)) = across := by rw [e, foldLayer_across hj]
  have hsj : (σ (2 * s)).1 ∈ J := by
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · exact (congrArg Prod.fst e : (σ (2 * s)).1 = j) ▸ hj
    · rwa [← hσ.pair, e]
  refine ⟨freeBlocks J σ s, (List.range' 0 (2 * s + r)).map fun t => foldLayer J j (σ t), nodup_freeBlocks hσ J s,
    length_freeBlocks hσ (by omega) hsj, fun P => ⟨(List.range' 0 (2 * D * P + (2 * s + r))).map
      fun t => foldLayer J j (σ t), (List.range' (2 * D * P + (2 * s + r) + 1) (2 * D - (2 * s + r) - 1)).map
      fun t => foldLayer J j (σ t), ?_, fun c F => ?_⟩⟩
  · have h1 : foldLayer J j (σ (2 * D * P + (2 * s + r))) = across := by
      rw [add_comm, GridDBrick.order_periodic hσ.brick, hac]
    have h2 : List.range (2 * D * (P + 1)) = List.range' 0 (2 * D * P + (2 * s + r)) ++
        (2 * D * P + (2 * s + r)) :: List.range' (2 * D * P + (2 * s + r) + 1) (2 * D - (2 * s + r) - 1) := by
      rw [← range_split, List.range_eq_range']
      congr 1
      rw [Nat.mul_succ]
      omega
    rw [h2, List.map_append, List.map_cons, h1]
  · obtain ⟨g, hg⟩ : ∃ g : ℕ → Site D → Site D, g = fun t => foldLayer J j (σ t) := ⟨_, rfl⟩
    have h0 : g (2 * D * P + (2 * s + r)) = across := by
      rw [hg]
      change foldLayer J j (σ (2 * D * P + (2 * s + r))) = across
      rw [add_comm, GridDBrick.order_periodic hσ.brick, hac]
    have h1 : g (2 * s + r) = across := by
      rw [hg]
      exact hac
    have h2 : (List.range' 0 (2 * D * P + (2 * s + r))).map g ++ [across] =
        (List.range' 0 (2 * s + r)).map g ++ across :: (List.range' (2 * s + r + 1) (2 * D * P)).map g := by
      rw [← h0, ← List.map_singleton, ← List.map_append]
      have h3 := range_split (2 * D * P + (2 * s + r)) 0
      rw [List.range'_zero] at h3
      rw [← h3, h0, ← h1, ← List.map_cons, ← List.map_append, ← range_split]
      congr 2
      ring
    have h3 := congrArg (StrongKDesign.layerStep c across) (run_periods hσ hj hr e c F P)
    rw [← hg] at h3 ⊢
    rw [h2, TorusWeak.run_append, TorusWeak.run_append]
    exact congrArg (run c _) h3

/-- **A bound for each starting set, near `1 ≤ |J| ≤ D - 2` sides.** -/
theorem face_small_fold (hq : 2 ≤ q) (hσ : Paired D σ) (hJ : J.Nonempty) (hJD : J.card + 2 ≤ D) :
    ∃ C₂ : ℝ, ∀ (P : ℕ) (A : Finset (Fin D → ℤ)), 1 ≤ P → A.Nonempty → InFace J A →
      run (hop q) (faceDirs J σ 0 (2 * D * P)) ne A ≤
        C₂ * (q : ℝ) ^ A.card * ((2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * (D - J.card))) ^ P := by
  obtain ⟨j, hj⟩ := hJ
  obtain ⟨l, ps, hl, hlen, h⟩ := fold_layers hσ hj
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * (D - J.card)) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρ]
    positivity
  rw [← hρ]
  refine ⟨2 / ρ, fun P A hP hA _ => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, P = m + 1 := ⟨P - 1, by omega⟩
  obtain ⟨qs, rs, e, hrun⟩ := h m
  have key := weight_le_image hq (foldMap J j) (ps := faceDirs J σ 0 (2 * D * (m + 1)))
    (ps' := (List.range (2 * D * (m + 1))).map fun t => foldLayer J j (σ t)) ?_ e across_ne hA (θ := ρ ^ m)
    fun x _ => ?_
  · refine key.trans_eq ?_
    rw [pow_succ]
    field_simp
  · unfold faceDirs
    rw [← List.range_eq_range', List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun t _ => ⟨facePartner_facePartner J _ _, foldLayer_foldLayer J j _, foldMap_partner hj (σ t)⟩
  · rw [hrun, hρ, ← hlen]
    exact periods_after hq hl (by omega) ps m _

end StrongDesign.GridAdditive.Strip

end
