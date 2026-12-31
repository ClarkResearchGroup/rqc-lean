import Misc.Designs.Sharpenings.GridWeakAdditive.Grow
import Misc.Designs.Sharpenings.GridWeakAdditive.SideWeight

/-!
# Near sides in all directions but one

* **`face_small_one`**: with one direction without a side, forget all other directions but one. The image is the half
  plane, and the bound for one side in two dimensions applies.
* `planeLayer`: the layers on the half plane; a layer of a forgotten direction does nothing.
* `run_period`: one period on the half plane is a block across the side and a block along it, in one of the two orders.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Side

open TorusWeak (run ne hop Paired hop_pos two_hop_le)

variable {q D : ℕ} {σ : ℕ → Fin D × Fin 2}

/-! ## The layers on the half plane -/

/-- The layer `a` after all directions but `j` (with a side) and `i` (without a side) are forgotten. -/
private def planeLayer (j i : Fin D) (a : Fin D × Fin 2) : ℤ × ℤ → ℤ × ℤ :=
  if a.1 = j then cutP a.2 else if a.1 = i then freeP a.2 else fun x => x

private theorem planeLayer_involutive (j i : Fin D) (a : Fin D × Fin 2) : Function.Involutive (planeLayer j i a) := by
  intro z
  unfold planeLayer
  split_ifs
  · exact Prod.ext (halfStep_halfStep a.2 z.1) rfl
  · exact Prod.ext rfl (lineStep_lineStep a.2 z.2)
  · rfl

/-- Forgetting carries the layers near the sides to the layers on the half plane. -/
private theorem forget_partner {J : Finset (Fin D)} {j i : Fin D} (hj : j ∈ J) (hi : i ∉ J) (a : Fin D × Fin 2)
    (y : Fin D → ℤ) : (facePartner J a.1 a.2 y j, facePartner J a.1 a.2 y i) = planeLayer j i a (y j, y i) := by
  have hij : i ≠ j := fun e => hi (e ▸ hj)
  unfold planeLayer
  by_cases h1 : a.1 = j
  · rw [ite_eq_left h1, h1, facePartner_self, facePartner_of_ne J a.2 y hij, ite_eq_left hj]
    rfl
  · rw [ite_eq_right h1, facePartner_of_ne J a.2 y (Ne.symm h1)]
    by_cases h2 : a.1 = i
    · rw [ite_eq_left h2, h2, facePartner_self, ite_eq_right hi]
      rfl
    · rw [ite_eq_right h2, facePartner_of_ne J a.2 y (Ne.symm h2)]

/-! ## One period -/

/-- The two layers of block `s` have one direction and different parities. -/
private theorem order_succ (hD : 2 ≤ D) (hσ : Paired D σ) (s : ℕ) :
    σ (2 * s + 1) = ((σ (2 * s)).1, (σ (2 * s)).2 + 1) := by
  have h := (GridWeak.order_block hD hσ.brick hσ.pair s).1
  exact Prod.ext (hσ.pair s) (by change (σ (2 * s + 1)).2 = (σ (2 * s)).2 + 1; omega)

/-- The blocks of one period have different directions. -/
private theorem block_ne (hD : 2 ≤ D) (hσ : Paired D σ) {s t : ℕ} (hst : s < t) (ht : t < D) :
    (σ (2 * t)).1 ≠ (σ (2 * s)).1 := by
  intro h
  by_cases h2 : (σ (2 * t)).2 = (σ (2 * s)).2
  · refine GridWeak.order_ne hσ.brick (2 * s) (k := 2 * (t - s)) (by omega) (by omega) ?_
    rw [show 2 * s + 2 * (t - s) = 2 * t by omega]
    exact Prod.ext h h2
  · refine GridWeak.order_ne hσ.brick (2 * s + 1) (k := 2 * (t - s) - 1) (by omega) (by omega) ?_
    rw [show 2 * s + 1 + (2 * (t - s) - 1) = 2 * t by omega, order_succ hD hσ]
    exact Prod.ext h (by change (σ (2 * t)).2 = (σ (2 * s)).2 + 1; omega)

/-- Every direction has a block in the period. -/
private theorem exists_block (hσ : Paired D σ) (k : Fin D) : ∃ s < D, (σ (2 * s)).1 = k := by
  obtain ⟨t, ht, e⟩ := hσ.brick.2 (k, 0)
  refine ⟨t / 2, by omega, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · rw [show 2 * (t / 2) = t by omega, e]
  · rw [← hσ.pair, show 2 * (t / 2) + 1 = t by omega, e]

private theorem flatMap_none {α : Type} {H : ℕ → List α} : ∀ n : ℕ, (∀ s < n, H s = []) → (List.range n).flatMap H = []
  | 0, _ => rfl
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, flatMap_none n fun s hs => h s (by omega), List.flatMap_singleton,
      h n (by omega), List.append_nil]

private theorem flatMap_one {α : Type} {H : ℕ → List α} {a : ℕ} : ∀ n : ℕ, a < n → (∀ s < n, s ≠ a → H s = []) →
    (List.range n).flatMap H = H a
  | n + 1, ha, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h1 | h1
    · rw [flatMap_one n h1 fun s hs => h s (by omega), h n (by omega) (by omega), List.append_nil]
    · rw [flatMap_none n fun s hs => h s (by omega) (by omega), h1, List.nil_append]

private theorem flatMap_two {α : Type} {H : ℕ → List α} {a b : ℕ} (hab : a < b) : ∀ n : ℕ, b < n →
    (∀ s < n, s ≠ a → s ≠ b → H s = []) → (List.range n).flatMap H = H a ++ H b
  | n + 1, hb, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hb with h1 | h1
    · rw [flatMap_two hab n h1 fun s hs => h s (by omega), h n (by omega) (by omega) (by omega), List.append_nil]
    · rw [flatMap_one n (h1 ▸ hab) fun s hs h2 => h s (by omega) h2 (by omega), h1]

private theorem range_pairs {α : Type} (g : ℕ → α) (n : ℕ) :
    (List.range' 0 (2 * n)).map g = (List.range n).flatMap fun s => [g (2 * s), g (2 * s + 1)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : List.range' (0 + 2 * n) 2 = [2 * n, 2 * n + 1] := by
      rw [Nat.zero_add]
      rfl
    rw [Nat.mul_succ, ← List.range'_append_1, List.map_append, ih, e, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]
    rfl

private theorem run_flatMap_congr (c : ℝ) {G H : ℕ → List (ℤ × ℤ → ℤ × ℤ)} (l : List ℕ)
    (h : ∀ s ∈ l, ∀ f, run c (G s) f = run c (H s) f) (f : Finset (ℤ × ℤ) → ℝ) :
    run c (l.flatMap G) f = run c (l.flatMap H) f := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, TorusWeak.run_append, TorusWeak.run_append,
      ih fun t ht => h t (List.mem_cons_of_mem _ ht), h s List.mem_cons_self]

/-- One period on the half plane: the blocks of the forgotten directions do nothing. -/
private theorem run_period (hD : 2 ≤ D) (hσ : Paired D σ) {j i : Fin D} (hij : i ≠ j) (c : ℝ) :
    ∃ (p p' : Fin 2) (l : List (ℤ × ℤ → ℤ × ℤ)), (l = cutBlock p ++ freeBlock p' ∨ l = freeBlock p' ++ cutBlock p) ∧
      ∀ f, run c ((List.range' 0 (2 * D)).map fun t => planeLayer j i (σ t)) f = run c l f := by
  obtain ⟨a, ha, ea⟩ := exists_block hσ j
  obtain ⟨b, hb, eb⟩ := exists_block hσ i
  obtain ⟨G, hG⟩ : ∃ G : ℕ → List (ℤ × ℤ → ℤ × ℤ),
      G = fun s => [planeLayer j i (σ (2 * s)), planeLayer j i (σ (2 * s + 1))] := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ → List (ℤ × ℤ → ℤ × ℤ),
      H = fun s => if (σ (2 * s)).1 = j ∨ (σ (2 * s)).1 = i then G s else [] := ⟨_, rfl⟩
  have hGa : H a = cutBlock (σ (2 * a)).2 := by
    simp only [hH, hG, order_succ hD hσ, planeLayer, ea, true_or, ite_true]
    rfl
  have hGb : H b = freeBlock (σ (2 * b)).2 := by
    simp only [hH, hG, order_succ hD hσ, planeLayer, eb, or_true, ite_true, hij, ite_false]
    rfl
  have hno : ∀ s < D, s ≠ a → s ≠ b → H s = [] := fun s hs h1 h2 => by
    have h3 : (σ (2 * s)).1 ≠ j := fun e => by
      rcases lt_or_gt_of_ne h1 with h | h
      · exact block_ne hD hσ h ha (ea.trans e.symm)
      · exact block_ne hD hσ h hs (e.trans ea.symm)
    have h4 : (σ (2 * s)).1 ≠ i := fun e => by
      rcases lt_or_gt_of_ne h2 with h | h
      · exact block_ne hD hσ h hb (eb.trans e.symm)
      · exact block_ne hD hσ h hs (e.trans eb.symm)
    rw [hH]
    exact ite_eq_right (not_or.2 ⟨h3, h4⟩)
  have hGH : ∀ s ∈ List.range D, ∀ f, run c (G s) f = run c (H s) f := fun s _ f => by
    by_cases h : (σ (2 * s)).1 = j ∨ (σ (2 * s)).1 = i
    · have e : H s = G s := by
        rw [hH]
        exact ite_eq_left h
      rw [e]
    · have e : H s = [] := by
        rw [hH]
        exact ite_eq_right h
      have e2 : G s = [fun x => x, fun x => x] := by
        simp only [hG, order_succ hD hσ, planeLayer, (not_or.1 h).1, (not_or.1 h).2, ite_false]
      rw [e, e2]
      funext A
      change StrongKDesign.layerStep c (fun x => x) (StrongKDesign.layerStep c (fun x => x) f) A = f A
      rw [layerStep_id, layerStep_id]
  have key : ∀ f, run c ((List.range' 0 (2 * D)).map fun t => planeLayer j i (σ t)) f =
      run c ((List.range D).flatMap H) f := fun f => by
    rw [range_pairs, ← run_flatMap_congr c (List.range D) hGH f, hG]
  have hab : a ≠ b := fun e => hij (by rw [← eb, ← ea, e])
  refine ⟨(σ (2 * a)).2, (σ (2 * b)).2, (List.range D).flatMap H, ?_, key⟩
  rcases lt_or_gt_of_ne hab with h | h
  · left
    rw [flatMap_two h D hb hno, hGa, hGb]
  · right
    rw [flatMap_two h D ha fun s hs h1 h2 => hno s hs h2 h1, hGa, hGb]

/-! ## Many periods -/

private theorem run_periods (hσ : Paired D σ) {j i : Fin D} {c : ℝ} {l : List (ℤ × ℤ → ℤ × ℤ)}
    (h : ∀ f, run c ((List.range' 0 (2 * D)).map fun t => planeLayer j i (σ t)) f = run c l f) (P : ℕ)
    (f : Finset (ℤ × ℤ) → ℝ) : run c ((List.range' 0 (2 * D * P)).map fun t => planeLayer j i (σ t)) f =
      run c (List.replicate P l).flatten f := by
  induction P with
  | zero => rfl
  | succ P ih =>
    have e : (List.range' (0 + 2 * D) (2 * D * P)).map (fun t => planeLayer j i (σ t)) =
        (List.range' 0 (2 * D * P)).map fun t => planeLayer j i (σ t) := by
      rw [List.range'_eq_map_range, List.range'_eq_map_range, List.map_map, List.map_map]
      refine List.map_congr_left fun t _ => ?_
      have h1 : σ (0 + 2 * D + t) = σ (0 + t) := by
        rw [← GridDBrick.order_periodic hσ.brick (0 + t) 1]
        congr 1
        ring
      simp only [Function.comp_apply, h1]
    rw [show 2 * D * (P + 1) = 2 * D + 2 * D * P by ring, ← List.range'_append_1, List.map_append,
      TorusWeak.run_append, e, ih, h, List.replicate_succ, List.flatten_cons, TorusWeak.run_append]

/-- The weight on the half plane over `P` periods and `r` more layers. -/
private theorem plane_weight (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) {j i : Fin D} (hij : i ≠ j) (P r : ℕ)
    {B : Finset (ℤ × ℤ)} (h0 : ∀ z ∈ B, 0 ≤ z.1) :
    run (hop q) ((List.range' 0 (2 * D * P + r)).map fun t => planeLayer j i (σ t)) ne B ≤
      (2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * (P - 1)) := by
  have hc : 0 ≤ hop q := (hop_pos hq).le
  have h2 : 2 * hop q ≤ 1 := (two_hop_le hq).trans (by norm_num)
  rcases P with _ | P
  · rw [Nat.zero_sub, Nat.mul_zero, pow_zero]
    exact (TorusWeak.run_ne_le hc h2 _ B).trans (TorusWeak.ne_le_one B)
  · obtain ⟨p, p', l, hl, h⟩ := run_period hD hσ hij (hop q)
    rw [← List.range'_append_1, List.map_append, Nat.add_sub_cancel]
    refine (TorusWeak.run_ne_append_le hc h2 _ _ B).trans ?_
    rw [run_periods hσ h]
    rcases hl with rfl | rfl
    · exact side_weight_cut_first hq p p' P h0
    · exact side_weight_free_first hq p p' P h0

/-! ## The bound for all sets -/

private theorem face_weight (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) {J : Finset (Fin D)} {j i : Fin D}
    (hj : j ∈ J) (hi : i ∉ J) (m : ℕ) {A : Finset (Fin D → ℤ)} (hA : A.Nonempty) (hJA : InFace J A) :
    run (hop q) (faceDirs J σ 0 (2 * D * (m + 1))) ne A ≤
      2 * (q : ℝ) ^ A.card * (2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * (m - 1)) := by
  have hij : i ≠ j := fun e => hi (e ▸ hj)
  obtain ⟨t, ht, e⟩ := hσ.brick.2 (i, 0)
  have e1 : σ (0 + (2 * D * m + t)) = (i, 0) := by
    rw [show 0 + (2 * D * m + t) = t + 2 * D * m by ring, GridDBrick.order_periodic hσ.brick, e]
  have e2 : planeLayer j i (σ (0 + (2 * D * m + t))) = freeP 0 := by
    rw [e1]
    exact (ite_eq_right hij).trans (ite_eq_left rfl)
  -- the layers up to the layer `(i, 0)` of the last period
  have hsplit : List.range' 0 (2 * D * (m + 1)) = List.range' 0 (2 * D * m + t) ++
      (0 + (2 * D * m + t)) :: List.range' (0 + (2 * D * m + t) + 1) (2 * D - t - 1) := by
    rw [← List.range'_succ, List.range'_append_1]
    congr 1
    rw [Nat.mul_succ]
    omega
  refine weight_le_image hq (fun y : Fin D → ℤ => (y j, y i))
    (ps' := (List.range' 0 (2 * D * (m + 1))).map fun t => planeLayer j i (σ t))
    (qs := (List.range' 0 (2 * D * m + t)).map fun t => planeLayer j i (σ t)) (p' := freeP 0)
    (rs := (List.range' (0 + (2 * D * m + t) + 1) (2 * D - t - 1)).map fun t => planeLayer j i (σ t))
    ?_ ?_ (fun y h => lineStep_ne 0 y.2 (congrArg Prod.snd h)) hA fun x hx => ?_
  · unfold faceDirs
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun s _ => ⟨facePartner_facePartner J _ _, planeLayer_involutive j i _, forget_partner hj hi (σ s)⟩
  · rw [hsplit, List.map_append, List.map_cons, e2]
  · have e3 : ((List.range' 0 (2 * D * m + t)).map fun t => planeLayer j i (σ t)) ++ [freeP 0] =
        (List.range' 0 (2 * D * m + (t + 1))).map fun t => planeLayer j i (σ t) := by
      rw [← Nat.add_assoc, ← List.range'_append_1 (s := 0) (m := 2 * D * m + t) (n := 1), List.map_append, ← e2]
      rfl
    rw [e3]
    refine plane_weight hq hD hσ hij m (t + 1) fun z hz => ?_
    rw [mem_singleton.1 hz]
    exact hJA x hx j hj

theorem face_small_one (hq : 2 ≤ q) (hσ : Paired D σ) {J : Finset (Fin D)} (hJ : J.Nonempty) (hJD : J.card + 1 = D) :
    ∃ C₂ : ℝ, ∀ (P : ℕ) (A : Finset (Fin D → ℤ)), 1 ≤ P → A.Nonempty → InFace J A →
      run (hop q) (faceDirs J σ 0 (2 * D * P)) ne A ≤
        C₂ * (q : ℝ) ^ A.card * ((2 / ((q : ℝ) ^ 2 + 1)) ^ 2) ^ P := by
  have hJ1 := hJ.card_pos
  obtain ⟨j, hj⟩ := hJ
  obtain ⟨i, hi⟩ : ∃ i, i ∉ J := by
    by_contra! h
    have h1 : J.card = D := by rw [eq_univ_iff_forall.2 h, card_univ, Fintype.card_fin]
    omega
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 2 / ((q : ℝ) ^ 2 + 1) := ⟨_, rfl⟩
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hu0 : 0 < u := by
    rw [hu]
    positivity
  have hu1 : u ≤ 1 := by
    rw [hu, div_le_one (by positivity)]
    nlinarith only [hq2]
  refine ⟨2 * (u ^ 4)⁻¹, fun P A hP hA hJA => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, P = m + 1 := ⟨P - 1, by omega⟩
  have h1 := face_weight hq (by omega) hσ hj hi m hA hJA
  rw [← hu] at h1 ⊢
  have h2 : u ^ (2 * (m - 1)) ≤ (u ^ 4)⁻¹ * (u ^ 2) ^ (m + 1) := by
    rw [← pow_mul, inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_of_le_one hu0.le hu1 (by omega)
  calc _ ≤ 2 * (q : ℝ) ^ A.card * u ^ (2 * (m - 1)) := h1
    _ ≤ 2 * (q : ℝ) ^ A.card * ((u ^ 4)⁻¹ * (u ^ 2) ^ (m + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

end StrongDesign.GridAdditive.Side

end
