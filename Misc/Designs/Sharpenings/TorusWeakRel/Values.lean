import Misc.Designs.Sharpenings.TorusWeakRel.SetProcess
import Misc.Designs.Sharpenings.GridWeak.Conflicts

/-!
# The layers of the infinite grid, and the number of values of a coordinate

* `dirs σ a T`: the layers `σ a, …, σ (a + T - 1)` as a list of pairings of `ℤ ^ D`. `setWeight_eq` writes the weight
  of the statement as `run` along this list; `dirs_period` shifts by whole periods.
* `mass_le`: after four or more layers the total weight of a set is at most `(2 hop q) ^ v`, if some coordinate takes
  `v` values on it. One of the first two blocks (the two layers of one direction) has a direction other than this
  coordinate. In this block every value of the coordinate has a conflict. Layers before it do no harm, because a layer
  removes only sites in conflict.
-/

open Finset

noncomputable section

namespace StrongDesign.TorusWeak

open StrongKDesign (layerStep brickPartner setWeight)

/-- The standing hypotheses on the order of the layers. -/
structure Paired (D : ℕ) (σ : ℕ → Fin D × Fin 2) : Prop where
  brick : IsBrickOrder D σ
  pair : ∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1

/-! ## The factor -/

/-- The factor of one end of a conflict. -/
def hop (q : ℕ) : ℝ := (q : ℝ) / ((q : ℝ) ^ 2 + 1)

theorem hop_pos {q : ℕ} (hq : 2 ≤ q) : 0 < hop q := by
  have h : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  have h1 : 0 < (q : ℝ) ^ 2 + 1 := by positivity
  unfold hop
  exact div_pos h h1

theorem two_hop_le {q : ℕ} (hq : 2 ≤ q) : 2 * hop q ≤ 4 / 5 := by
  have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 0 ≤ 2 * (q : ℝ) - 1 := by linarith only [h]
  have h2 : 0 ≤ ((q : ℝ) - 2) * (2 * (q : ℝ) - 1) := mul_nonneg (sub_nonneg.2 h) h1
  rw [hop, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [h2]

/-! ## The layers -/

/-- The layers `σ a, …, σ (a + T - 1)` on the infinite grid. -/
def dirs {D : ℕ} (σ : ℕ → Fin D × Fin 2) (a T : ℕ) : List ((Fin D → ℤ) → Fin D → ℤ) :=
  (List.range' a T).map fun t => brickPartner (σ t).1 (σ t).2

theorem length_dirs {D : ℕ} (σ : ℕ → Fin D × Fin 2) (a T : ℕ) : (dirs σ a T).length = T := by
  simp [dirs]

theorem dirs_add {D : ℕ} (σ : ℕ → Fin D × Fin 2) (a m n : ℕ) : dirs σ a (m + n) = dirs σ a m ++ dirs σ (a + m) n := by
  unfold dirs
  rw [← List.range'_append_1, List.map_append]

theorem dirs_period {D : ℕ} {σ : ℕ → Fin D × Fin 2} (hσ : Paired D σ) (k T : ℕ) :
    dirs σ (2 * D * k) T = dirs σ 0 T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    have h : dirs σ (2 * D * k + T) 1 = dirs σ T 1 := by
      change [brickPartner (σ (2 * D * k + T)).1 (σ (2 * D * k + T)).2] = [brickPartner (σ T).1 (σ T).2]
      rw [Nat.add_comm (2 * D * k) T, GridDBrick.order_periodic hσ.brick]
    rw [dirs_add σ (2 * D * k) T 1, dirs_add σ 0 T 1, ih, h, Nat.zero_add]

theorem setWeight_eq (q : ℕ) {D : ℕ} (σ : ℕ → Fin D × Fin 2) (T : ℕ) :
    setWeight q σ T = run (hop q) (dirs σ 0 T) ne := by
  unfold setWeight run dirs
  rw [List.range_eq_range', List.foldr_map]
  rfl

theorem partner_self {D : ℕ} (i : Fin D) (p : Fin 2) (x : Fin D → ℤ) :
    brickPartner i p x i = if x i % 2 = (p.1 : ℤ) then x i + 1 else x i - 1 := Function.update_self _ _ _

theorem partner_of_ne {D : ℕ} (i : Fin D) (p : Fin 2) (x : Fin D → ℤ) {j : Fin D} (h : j ≠ i) :
    brickPartner i p x j = x j := Function.update_of_ne h _ _

private theorem partner_cases {D : ℕ} (i : Fin D) (p : Fin 2) (x : Fin D → ℤ) :
    (x i % 2 = (p.1 : ℤ) ∧ brickPartner i p x i = x i + 1) ∨
      (x i % 2 ≠ (p.1 : ℤ) ∧ brickPartner i p x i = x i - 1) := by
  have h := partner_self i p x
  by_cases h1 : x i % 2 = (p.1 : ℤ)
  · exact Or.inl ⟨h1, h.trans (ite_eq_left h1)⟩
  · exact Or.inr ⟨h1, h.trans (ite_eq_right h1)⟩

theorem pairing_brickPartner {D : ℕ} (i : Fin D) (p : Fin 2) : Pairing (brickPartner i p) := by
  refine ⟨fun x => funext fun j => ?_, fun x h => ?_⟩
  · by_cases h : j = i
    · rw [h]
      have h1 := partner_cases i p x
      have h2 := partner_cases i p (brickPartner i p x)
      have h3 : p.1 < 2 := p.2
      omega
    · rw [partner_of_ne i p _ h, partner_of_ne i p x h]
  · have h1 := partner_cases i p x
    rw [h] at h1
    omega

theorem pairing_dirs {D : ℕ} (σ : ℕ → Fin D × Fin 2) (a T : ℕ) : ∀ p ∈ dirs σ a T, Pairing p := by
  intro p hp
  obtain ⟨t, -, ht⟩ := List.mem_map.1 hp
  rw [← ht]
  exact pairing_brickPartner (σ t).1 (σ t).2

/-- A layer moves a site by at most one in every coordinate. -/
theorem abs_brickPartner_le {D : ℕ} (i : Fin D) (p : Fin 2) (x : Fin D → ℤ) (j : Fin D) :
    |brickPartner i p x j - x j| ≤ 1 := by
  by_cases h : j = i
  · rw [h, abs_le]
    have h1 := partner_cases i p x
    omega
  · rw [partner_of_ne i p x h, sub_self, abs_zero]
    exact zero_le_one

/-! ## Values of a coordinate -/

/-- The number of values of the `i`-th coordinate on `A`. -/
def vals {D : ℕ} (i : Fin D) (A : Finset (Fin D → ℤ)) : ℕ := (A.image fun x => x i).card

private theorem vals_le {D : ℕ} {i : Fin D} {A B C : Finset (Fin D → ℤ)}
    (h : ∀ x ∈ A, ∃ y, (y ∈ B ∨ y ∈ C) ∧ y i = x i) : vals i A ≤ vals i B + C.card := by
  have h1 : (A.image fun x => x i) ⊆ (B.image fun x => x i) ∪ (C.image fun x => x i) := fun v hv => by
    obtain ⟨x, hx, hxv⟩ := Finset.mem_image.1 hv
    obtain ⟨y, hy, hyx⟩ := h x hx
    have e : y i = v := hyx.trans hxv
    rcases hy with hy | hy
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨y, hy, e⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨y, hy, e⟩)
  have h2 : (C.image fun x => x i).card ≤ C.card := Finset.card_image_le
  unfold vals
  exact (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left h2 _))

/-- One layer: the conflicts of the layer give a part of the power, `f` has to give the rest. -/
private theorem step_le {V : Type} [DecidableEq V] {c : ℝ} (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (p : V → V)
    {f : Finset V → ℝ} {A : Finset V} (M : ℕ)
    (h : ∀ S, S ⊆ cf p A → f ((A \ cf p A) ∪ S ∪ S.image p) ≤ (2 * c) ^ (M - (cf p A).card)) :
    layerStep c p f A ≤ (2 * c) ^ M := by
  have h0 : 0 ≤ 2 * c := by linarith only [hc]
  have h1 := Finset.sum_le_card_nsmul (cf p A).powerset (fun S => f ((A \ cf p A) ∪ S ∪ S.image p))
    ((2 * c) ^ (M - (cf p A).card)) fun S hS => h S (Finset.mem_powerset.1 hS)
  rw [Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h1
  rw [step_eq]
  refine (mul_le_mul_of_nonneg_left h1 (pow_nonneg hc _)).trans ?_
  rw [← mul_assoc, ← mul_pow, mul_comm c 2, ← pow_add]
  exact pow_le_pow_of_le_one h0 h2 (by omega)

/-- A layer removes at most as many values as it has conflicts. -/
private theorem step_vals_le {D : ℕ} {c : ℝ} (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (p : (Fin D → ℤ) → Fin D → ℤ) (i : Fin D)
    (A : Finset (Fin D → ℤ)) : layerStep c p (fun B => (2 * c) ^ vals i B) A ≤ (2 * c) ^ vals i A := by
  refine step_le hc h2 p _ fun S _ => ?_
  refine pow_le_pow_of_le_one (by linarith only [hc]) h2 ?_
  have h : vals i A ≤ vals i ((A \ cf p A) ∪ S ∪ S.image p) + (cf p A).card := by
    refine vals_le fun x hx => ⟨x, ?_, rfl⟩
    by_cases hxC : x ∈ cf p A
    · exact Or.inr hxC
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hxC⟩)))
  exact Nat.sub_le_iff_le_add.2 h

private theorem layer_mono {V : Type} [DecidableEq V] {c : ℝ} (hc : 0 ≤ c) (p : V → V) {f g : Finset V → ℝ}
    (h : ∀ A, f A ≤ g A) (A : Finset V) : layerStep c p f A ≤ layerStep c p g A := by
  rw [step_eq, step_eq]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ => h _) (pow_nonneg hc _)

private theorem run_vals_le {D : ℕ} {c : ℝ} (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (i : Fin D)
    (ps : List ((Fin D → ℤ) → Fin D → ℤ)) :
    ∀ A : Finset (Fin D → ℤ), run c ps (fun B => (2 * c) ^ vals i B) A ≤ (2 * c) ^ vals i A := by
  induction ps with
  | nil => exact fun A => le_refl ((2 * c) ^ vals i A)
  | cons p ps ih =>
    intro A
    have h : layerStep c p (run c ps fun B => (2 * c) ^ vals i B) A ≤
        layerStep c p (fun B => (2 * c) ^ vals i B) A := layer_mono hc p ih A
    exact h.trans (step_vals_le hc h2 p i A)

/-- One block in the direction `j ≠ i`: each value of the coordinate `i` has a conflict in one of the two layers. Look
at the site with this value and the largest coordinate `j`: one of the layers pairs it upwards. -/
private theorem vals_le_conf {D : ℕ} {i j : Fin D} (hij : i ≠ j) {p p' : Fin 2} (hp : p ≠ p')
    {A S : Finset (Fin D → ℤ)} (hS : S ⊆ cf (brickPartner j p) A) :
    vals i A - (cf (brickPartner j p) A).card ≤
      (cf (brickPartner j p') ((A \ cf (brickPartner j p) A) ∪ S ∪ S.image (brickPartner j p))).card := by
  obtain ⟨B, hB⟩ : ∃ B, B = (A \ cf (brickPartner j p) A) ∪ S ∪ S.image (brickPartner j p) := ⟨_, rfl⟩
  rw [← hB]
  have h1 : vals i A ≤ vals i (cf (brickPartner j p') B) + (cf (brickPartner j p) A).card := by
    refine vals_le fun x hx => ?_
    by_cases hno : ∃ y ∈ cf (brickPartner j p) A, y i = x i
    · obtain ⟨y, hy, hyx⟩ := hno
      exact ⟨y, Or.inr hy, hyx⟩
    have hA : ∀ y ∈ A, y i = x i → brickPartner j p y ∈ A := fun y hy hyx => by
      by_contra h
      exact hno ⟨y, mem_cf.2 ⟨hy, h⟩, hyx⟩
    obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image (A.filter fun y => y i = x i) (fun y => y j)
      ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
    obtain ⟨hyA, hyx⟩ := Finset.mem_filter.1 hy
    have hle : ∀ z ∈ A, z i = x i → z j ≤ y j := fun z hz hzx => hmax z (Finset.mem_filter.2 ⟨hz, hzx⟩)
    -- the first layer pairs `y` downwards, so the second one pairs it upwards
    have h2 : brickPartner j p y j ≤ y j :=
      hle _ (hA y hyA hyx) ((partner_of_ne j p y hij).trans hyx)
    have h3 : brickPartner j p' y j = y j + 1 := by
      have h4 := partner_cases j p y
      have h5 := partner_cases j p' y
      have h6 : p.1 ≠ p'.1 := fun h => hp (Fin.ext h)
      have h7 : p.1 < 2 := p.2
      have h8 : p'.1 < 2 := p'.2
      omega
    have h4 : brickPartner j p' y i = x i := (partner_of_ne j p' y hij).trans hyx
    have h5 : brickPartner j p' y ∉ A := fun h => by
      have h6 := hle _ h h4
      omega
    refine ⟨y, Or.inl (mem_cf.2 ⟨?_, fun h => ?_⟩), hyx⟩
    · rw [hB]
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_sdiff.2 ⟨hyA, fun h => hno ⟨y, h, hyx⟩⟩))
    · rw [hB] at h
      rcases Finset.mem_union.1 h with h | h
      · rcases Finset.mem_union.1 h with h | h
        · exact h5 (Finset.mem_sdiff.1 h).1
        · exact h5 (mem_cf.1 (hS h)).1
      · obtain ⟨z, hz, hzy⟩ := Finset.mem_image.1 h
        exact hno ⟨z, hS hz, ((partner_of_ne j p z hij).symm.trans (congrFun hzy i)).trans h4⟩
  have h2 : vals i (cf (brickPartner j p') B) ≤ (cf (brickPartner j p') B).card := Finset.card_image_le
  omega

private theorem block_le {D : ℕ} {c : ℝ} (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) {σ : ℕ → Fin D × Fin 2} {a : ℕ}
    (h : (σ (a + 1)).1 = (σ a).1) (h' : (σ a).2 ≠ (σ (a + 1)).2) {i : Fin D} (hi : i ≠ (σ a).1)
    (A : Finset (Fin D → ℤ)) : run c (dirs σ a 2) (fun _ => 1) A ≤ (2 * c) ^ vals i A := by
  have e : dirs σ a 2 = [brickPartner (σ a).1 (σ a).2, brickPartner (σ (a + 1)).1 (σ (a + 1)).2] := rfl
  rw [e, h]
  change layerStep c (brickPartner (σ a).1 (σ a).2)
    (layerStep c (brickPartner (σ a).1 (σ (a + 1)).2) fun _ => 1) A ≤ _
  refine step_le hc h2 _ _ fun S hS => ?_
  rw [step_one]
  exact pow_le_pow_of_le_one (by linarith only [hc]) h2 (vals_le_conf hi h' hS)

/-- **Every value of a coordinate costs a conflict.** -/
theorem mass_le {q D : ℕ} (hq : 2 ≤ q) (hD : 2 ≤ D) {σ : ℕ → Fin D × Fin 2} (hσ : Paired D σ) {T : ℕ} (hT : 4 ≤ T)
    (i : Fin D) (A : Finset (Fin D → ℤ)) :
    run (hop q) (dirs σ 0 T) (fun _ => 1) A ≤ (2 * hop q) ^ vals i A := by
  have hc : 0 ≤ hop q := (hop_pos hq).le
  have h2 : 2 * hop q ≤ 1 := (two_hop_le hq).trans (by norm_num)
  have e1 : (σ (0 + 1)).1 = (σ 0).1 := hσ.pair 0
  have e2 : (σ (0 + 2 + 1)).1 = (σ (0 + 2)).1 := hσ.pair 1
  have p1 : (σ 0).2 ≠ (σ (0 + 1)).2 := (GridWeak.order_block hD hσ.brick hσ.pair 0).1
  have p2 : (σ (0 + 2)).2 ≠ (σ (0 + 2 + 1)).2 := (GridWeak.order_block hD hσ.brick hσ.pair 1).1
  have hne : (σ 0).1 ≠ (σ (0 + 2)).1 := (GridWeak.order_block hD hσ.brick hσ.pair 0).2
  obtain ⟨S, rfl⟩ : ∃ S, T = 2 + (2 + S) := ⟨T - 4, by omega⟩
  rw [dirs_add σ 0 2 (2 + S), run_append]
  by_cases hi : i = (σ 0).1
  · -- the second block has another direction
    have h3 : ∀ B, run (hop q) (dirs σ (0 + 2) (2 + S)) (fun _ => 1) B ≤ (2 * hop q) ^ vals i B := fun B => by
      rw [dirs_add σ (0 + 2) 2 S, run_append]
      refine le_trans (run_mono hc _ (g := fun _ => 1) (run_one_le hc h2 _) B) ?_
      exact block_le (a := 0 + 2) hc h2 e2 p2 (fun h => hne (hi.symm.trans h)) B
    exact le_trans (run_mono hc _ h3 A) (run_vals_le hc h2 i _ A)
  · refine le_trans (run_mono hc _ (g := fun _ => 1) (run_one_le hc h2 _) A) ?_
    exact block_le (a := 0) hc h2 e1 p1 hi A

end StrongDesign.TorusWeak

end
