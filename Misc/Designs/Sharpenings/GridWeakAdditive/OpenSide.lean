import Misc.Designs.Sharpenings.GridWeakAdditive.OpenMap
import Misc.Designs.Sharpenings.GridWeakAdditive.SideWeight

/-!
# The open two-dimensional grid near one side

`wt_side_le`: a box that comes near at most one side keeps at most the weight `(2/(q² + 1)) ^ (2 P)` over `P + 1`
periods, for every order of the layers in which the two layers of one direction are next to each other. The proof maps
the box to the half plane.

* `pt`: the site at the distance `x` from the side, for both ends of a direction. At the high end the parity of the
  layers across the side changes by `L` (`par`).
* `map_cut`, `map_free`: this map carries the layers of the half plane to the layers of the grid.
* `run_hlay_le`: whole periods on the half plane, from the bounds of `SideWeight`.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Side

open GridWeak (dg wt box slab cuts)
open StrongKDesign (brickPartner)
open StrongDesign.WeakRelativeLower (schedAct)
open TorusWeak (run ne hop Paired lift)

variable {q L : ℕ}

/-! ## The map of the half plane into the grid -/

/-- The digit across the side at the distance `x` from it: near the low side `x`, near the high side `L - 1 - x`. -/
private def digit (L : ℕ) (h : Bool) (x : ℤ) : ℤ := if h then (L : ℤ) - 1 - x else x

/-- The parity in the half plane of a layer across the side: near the high side it changes by `L`. -/
private def par (L : ℕ) (h : Bool) (p : Fin 2) : Fin 2 :=
  if h then ⟨(p.1 + L) % 2, Nat.mod_lt _ (by norm_num)⟩ else p

/-- The coordinates of the site `(x, y)` of the half plane: `x` in the direction `i`, `y` in the other one. -/
private def pt (L : ℕ) (h : Bool) (i : Fin 2) (v : ℤ × ℤ) : Fin 2 → ℤ := fun k => if k = i then digit L h v.1 else v.2

private theorem halfStep_eq (p : Fin 2) (x : ℤ) : halfStep p x =
    if p.1 = 1 ∧ (x = 0 ∨ x = -1) then x else if x % 2 = (p.1 : ℤ) then x + 1 else x - 1 := by
  have h : p = 1 ↔ p.1 = 1 := Fin.ext_iff
  simp only [halfStep, lineStep, h]

/-- One step across the side: the gate has both ends in the grid, or the site is at the side and stays. -/
private theorem digit_step (h : Bool) (p : Fin 2) {x b : ℤ} (hx : 0 ≤ x) (hx1 : x + 1 < L)
    (hb : b = if digit L h x % 2 = (p.1 : ℤ) then digit L h x + 1 else digit L h x - 1) :
    (0 ≤ b ∧ b < L ∧ digit L h (halfStep (par L h p) x) = b) ∨
      (¬(0 ≤ b ∧ b < L) ∧ halfStep (par L h p) x = x) := by
  have hp := p.2
  rw [halfStep_eq, hb]
  cases h
  · have e1 : ∀ y, digit L false y = y := fun _ => rfl
    have e2 : par L false p = p := rfl
    simp only [e1, e2]
    split_ifs <;> omega
  · have e1 : ∀ y, digit L true y = (L : ℤ) - 1 - y := fun _ => rfl
    have e2 : (par L true p).1 = (p.1 + L) % 2 := rfl
    simp only [e1, e2]
    split_ifs <;> omega

private theorem digit_mem (h : Bool) {x : ℤ} (hx : 0 ≤ x) (hx1 : x < L) : 0 ≤ digit L h x ∧ digit L h x < L := by
  cases h
  · exact ⟨hx, hx1⟩
  · have e1 : digit L true x = (L : ℤ) - 1 - x := rfl
    omega

private theorem digit_digit (h : Bool) (x : ℤ) : digit L h (digit L h x) = x := by
  cases h
  · rfl
  · have e1 : ∀ y, digit L true y = (L : ℤ) - 1 - y := fun _ => rfl
    rw [e1, e1]
    ring

private theorem pt_self (h : Bool) (i : Fin 2) (v : ℤ × ℤ) : pt L h i v i = digit L h v.1 := ite_eq_left rfl

private theorem pt_ne (h : Bool) {i k : Fin 2} (hk : k ≠ i) (v : ℤ × ℤ) : pt L h i v k = v.2 := ite_eq_right hk

private theorem pt_mem (h : Bool) (i : Fin 2) {v : ℤ × ℤ} (h1 : 0 ≤ v.1 ∧ v.1 < L) (h2 : 0 ≤ v.2 ∧ v.2 < L)
    (k : Fin 2) : 0 ≤ pt L h i v k ∧ pt L h i v k < L := by
  by_cases hk : k = i
  · rw [hk, pt_self]
    exact digit_mem h h1.1 h1.2
  · rw [pt_ne h hk]
    exact h2

private theorem lift_proj [NeZero L] {w : Fin 2 → ℤ} (h : ∀ k, 0 ≤ w k ∧ w k < L) :
    lift (TorusWeak.proj L 2 w) = w :=
  funext fun k => (TorusWeak.dg_proj w k).trans (Int.emod_eq_of_lt (h k).1 (h k).2)

/-- The map is injective on the part of the half plane that lies in the grid. -/
private theorem pt_inj [NeZero L] (h : Bool) {i j : Fin 2} (hij : j ≠ i) {v w : ℤ × ℤ}
    (h1 : 0 ≤ v.1 ∧ v.1 < L) (h2 : 0 ≤ v.2 ∧ v.2 < L) (h3 : 0 ≤ w.1 ∧ w.1 < L) (h4 : 0 ≤ w.2 ∧ w.2 < L)
    (e : TorusWeak.proj L 2 (pt L h i v) = TorusWeak.proj L 2 (pt L h i w)) : v = w := by
  have e1 : pt L h i v = pt L h i w := by
    rw [← lift_proj (pt_mem h i h1 h2), e, lift_proj (pt_mem h i h3 h4)]
  have e2 := congrFun e1 i
  have e3 := congrFun e1 j
  rw [pt_self, pt_self] at e2
  rw [pt_ne h hij, pt_ne h hij] at e3
  refine Prod.ext ?_ e3
  rw [← digit_digit (L := L) h v.1, e2, digit_digit]

/-- A layer across the side. -/
private theorem map_cut [NeZero L] (h : Bool) (i p : Fin 2) {v : ℤ × ℤ} (h1 : 0 ≤ v.1 ∧ v.1 + 1 < L)
    (h2 : 0 ≤ v.2 ∧ v.2 < L) : TorusWeak.proj L 2 (pt L h i (cutP (par L h p) v)) =
      opartner i p (TorusWeak.proj L 2 (pt L h i v)) := by
  have hb := TorusWeak.partner_self i p (pt L h i v)
  rw [pt_self] at hb
  unfold opartner
  rw [lift_proj (pt_mem h i ⟨h1.1, by omega⟩ h2)]
  rcases digit_step h p h1.1 h1.2 hb with ⟨h3, h4, h5⟩ | ⟨h3, h4⟩
  · rw [ite_eq_left ⟨h3, h4⟩]
    refine congrArg _ (funext fun k => ?_)
    by_cases hk : k = i
    · rw [hk, pt_self]
      exact h5
    · rw [pt_ne h hk, TorusWeak.partner_of_ne i p _ hk, pt_ne h hk]
      rfl
  · rw [ite_eq_right h3]
    have e : cutP (par L h p) v = v := Prod.ext h4 rfl
    rw [e]

/-- A layer along the side. -/
private theorem map_free [NeZero L] (h : Bool) {i j : Fin 2} (hij : j ≠ i) (p : Fin 2) {v : ℤ × ℤ}
    (h1 : 0 ≤ v.1 ∧ v.1 < L) (h2 : 0 < v.2 ∧ v.2 + 1 < L) : TorusWeak.proj L 2 (pt L h i (freeP p v)) =
      opartner j p (TorusWeak.proj L 2 (pt L h i v)) := by
  have hb := TorusWeak.partner_self j p (pt L h i v)
  rw [pt_ne h hij] at hb
  unfold opartner
  rw [lift_proj (pt_mem h i h1 ⟨h2.1.le, by omega⟩)]
  have h3 : 0 ≤ brickPartner j p (pt L h i v) j ∧ brickPartner j p (pt L h i v) j < L := by
    rw [hb]
    split_ifs <;> omega
  rw [ite_eq_left h3]
  refine congrArg _ (funext fun k => ?_)
  by_cases hk : k = i
  · rw [hk, pt_self, TorusWeak.partner_of_ne j p _ (Ne.symm hij), pt_self]
    rfl
  · have hkj : k = j := by omega
    rw [hkj, pt_ne h hij, hb]
    rfl

/-! ## The layers -/

/-- The layer `t` of the order `σ` on the half plane. -/
private def hlay (L : ℕ) (h : Bool) (i : Fin 2) (σ : ℕ → Fin 2 × Fin 2) (t : ℕ) : ℤ × ℤ → ℤ × ℤ :=
  if (σ t).1 = i then cutP (par L h (σ t).2) else freeP (σ t).2

/-- The layers of whole periods, for a sequence of period `4`. -/
private theorem range_blocks {α : Type} {g : ℕ → α} (hg : ∀ t a, g (t + 4 * a) = g t) (a P : ℕ) :
    (List.range' (4 * a) (4 * P)).map g = (List.replicate P [g 0, g 1, g 2, g 3]).flatten := by
  induction P generalizing a with
  | zero => rfl
  | succ P ih =>
    have e : List.range' (4 * a) (4 * (P + 1)) =
        [4 * a, 4 * a + 1, 4 * a + 2, 4 * a + 3] ++ List.range' (4 * (a + 1)) (4 * P) := by
      rw [show 4 * (P + 1) = 4 + 4 * P by ring, ← List.range'_append_1]
      rfl
    have h0 : g (4 * a) = g 0 := by simpa using hg 0 a
    have h1 : g (4 * a + 1) = g 1 := by rw [Nat.add_comm, hg]
    have h2 : g (4 * a + 2) = g 2 := by rw [Nat.add_comm, hg]
    have h3 : g (4 * a + 3) = g 3 := by rw [Nat.add_comm, hg]
    rw [e, List.map_append, ih, List.replicate_succ, List.flatten_cons]
    simp only [List.map_cons, List.map_nil, h0, h1, h2, h3]

private theorem par_succ (h : Bool) (p : Fin 2) : par L h (p + 1) = par L h p + 1 := by
  cases h
  · rfl
  · apply Fin.ext
    have e : ∀ p : Fin 2, (par L true p).1 = (p.1 + L) % 2 := fun _ => rfl
    have e2 : ∀ p : Fin 2, (p + 1).1 = (p.1 + 1) % 2 := fun p => by fin_cases p <;> rfl
    rw [e2, e, e, e2]
    omega

/-- One period consists of the two blocks, in one of the two orders. -/
private theorem hlay_period (h : Bool) (i : Fin 2) {σ : ℕ → Fin 2 × Fin 2} (hσ : Paired 2 σ) :
    ∃ p p' : Fin 2,
      [hlay L h i σ 0, hlay L h i σ 1, hlay L h i σ 2, hlay L h i σ 3] = cutBlock p ++ freeBlock p' ∨
      [hlay L h i σ 0, hlay L h i σ 1, hlay L h i σ 2, hlay L h i σ 3] = freeBlock p' ++ cutBlock p := by
  obtain ⟨h1, h2⟩ := GridWeak.order_block (le_refl 2) hσ.brick hσ.pair 0
  have h3 := (GridWeak.order_block (le_refl 2) hσ.brick hσ.pair 1).1
  have h4 : (σ 1).1 = (σ 0).1 := hσ.pair 0
  have h5 : (σ 3).1 = (σ 2).1 := hσ.pair 1
  change (σ 0).2 ≠ (σ 1).2 at h1
  change (σ 0).1 ≠ (σ 2).1 at h2
  change (σ 2).2 ≠ (σ 3).2 at h3
  have h6 : (σ 1).2 = (σ 0).2 + 1 := by omega
  have h7 : (σ 3).2 = (σ 2).2 + 1 := by omega
  by_cases hi : (σ 0).1 = i
  · have hi2 : (σ 2).1 ≠ i := fun e => h2 (hi.trans e.symm)
    refine ⟨par L h (σ 0).2, (σ 2).2, Or.inl ?_⟩
    simp only [hlay, h4, h5, h6, h7, ite_eq_left hi, ite_eq_right hi2, par_succ]
    rfl
  · have hi2 : (σ 2).1 = i := by omega
    refine ⟨par L h (σ 2).2, (σ 0).2, Or.inr ?_⟩
    simp only [hlay, h4, h5, h6, h7, ite_eq_right hi, ite_eq_left hi2, par_succ]
    rfl

/-- **The weight on the half plane** over whole periods. -/
private theorem run_hlay_le (hq : 2 ≤ q) (h : Bool) (i : Fin 2) {σ : ℕ → Fin 2 × Fin 2} (hσ : Paired 2 σ) (a P : ℕ)
    {A : Finset (ℤ × ℤ)} (h0 : ∀ v ∈ A, 0 ≤ v.1) :
    run (hop q) ((List.range' (4 * a) (4 * (P + 1))).map (hlay L h i σ)) ne A ≤
      (2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * P) := by
  have hg : ∀ t a, hlay L h i σ (t + 4 * a) = hlay L h i σ t := fun t a => by
    have e : σ (t + 4 * a) = σ t := GridDBrick.order_periodic hσ.brick t a
    unfold hlay
    rw [e]
  rw [range_blocks hg]
  obtain ⟨p, p', e | e⟩ := hlay_period (L := L) h i hσ
  · rw [e]
    exact side_weight_cut_first hq p p' P h0
  · rw [e]
    exact side_weight_free_first hq p p' P h0

/-! ## The box near one side -/

/-- What is reached from the box in `t` layers: at most the distance `m + t` from the side, and at most the distance
`ρ + t` from `y` along it. -/
private def reg (m y : ℤ) (ρ t : ℕ) : Set (ℤ × ℤ) :=
  {v | (0 ≤ v.1 ∧ v.1 ≤ m + t) ∧ y - ρ - t ≤ v.2 ∧ v.2 ≤ y + ρ + t}

private theorem halfStep_bound (p : Fin 2) (x : ℤ) : x - 1 ≤ halfStep p x ∧ halfStep p x ≤ x + 1 := by
  rw [halfStep_eq]
  split_ifs <;> omega

private theorem lineStep_bound (p : Fin 2) (x : ℤ) : x - 1 ≤ lineStep p x ∧ lineStep p x ≤ x + 1 := by
  unfold lineStep
  split_ifs <;> omega

private theorem hlay_mem (h : Bool) (i : Fin 2) (σ : ℕ → Fin 2 × Fin 2) {m y : ℤ} {ρ t : ℕ} (r : ℕ) {v : ℤ × ℤ}
    (hv : v ∈ reg m y ρ t) : v ∈ reg m y ρ (t + 1) ∧ hlay L h i σ r v ∈ reg m y ρ (t + 1) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hv
  have hc : ((t + 1 : ℕ) : ℤ) = t + 1 := Nat.cast_succ t
  refine ⟨⟨⟨h1, by omega⟩, by omega, by omega⟩, ?_⟩
  unfold hlay
  split
  · have h5 := halfStep_bound (par L h (σ r).2) v.1
    have h6 := halfStep_nonneg (par L h (σ r).2) h1
    exact ⟨⟨h6, by change halfStep _ v.1 ≤ _; omega⟩, by change _ ≤ v.2; omega, by change v.2 ≤ _; omega⟩
  · have h5 := lineStep_bound (σ r).2 v.2
    exact ⟨⟨h1, by change v.1 ≤ _; omega⟩, by change _ ≤ lineStep _ v.2; omega, by change lineStep _ v.2 ≤ _; omega⟩

/-- The weight on the grid of a set near a side, whose sites have distance at most `m` from the side. -/
private theorem wt_near (hq : 2 ≤ q) [NeZero L] (h : Bool) {i j : Fin 2} (hij : j ≠ i) {σ : ℕ → Fin 2 × Fin 2}
    (hσ : Paired 2 σ) (a P ρ : ℕ) {m y : ℤ} (hm : m + 4 * (P + 1) + 1 < L) (hy : 0 < y - ρ - 4 * (P + 1))
    (hy' : y + ρ + 4 * (P + 1) + 1 < L) {A : Finset (Fin (L ^ 2))}
    (hA : ∀ x ∈ A, digit L h (dg x i) ≤ m ∧ y - ρ ≤ dg x j ∧ (dg x j : ℤ) ≤ y + ρ) :
    wt (q : ℝ) (slab L 2 σ (4 * a) (4 * (P + 1))) A ≤ (2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * P) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℤ × ℤ → Fin (L ^ 2), ∀ v, φ v = TorusWeak.proj L 2 (pt L h i v) := ⟨_, fun _ => rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : Finset (ℤ × ℤ), A' = A.image fun x => (digit L h (dg x i), (dg x j : ℤ)) := ⟨_, rfl⟩
  have hdg : ∀ (x : Fin (L ^ 2)) (k : Fin 2), (0 : ℤ) ≤ dg x k ∧ (dg x k : ℤ) < L := fun x k =>
    ⟨Int.natCast_nonneg _, by exact_mod_cast GridWeak.dg_lt x k⟩
  -- `A` is the image of the set `A'` of the half plane
  have hinv : ∀ x : Fin (L ^ 2), φ (digit L h (dg x i), (dg x j : ℤ)) = x := fun x => by
    have e : pt L h i (digit L h (dg x i), (dg x j : ℤ)) = lift x := funext fun k => by
      by_cases hk : k = i
      · rw [hk, pt_self, digit_digit]
        rfl
      · have hkj : k = j := by omega
        rw [pt_ne h hk, hkj]
        rfl
    rw [hφ, e, TorusWeak.proj_lift]
  have hAA : A'.image φ = A := by
    rw [hA', image_image]
    exact (image_congr fun x _ => hinv x).trans image_id
  have hreg : ∀ v ∈ A', v ∈ reg m y ρ 0 := fun v hv => by
    rw [hA'] at hv
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
    obtain ⟨h1, h2, h3⟩ := hA x hx
    have h4 := (digit_mem h (hdg x i).1 (hdg x i).2).1
    exact ⟨⟨h4, by simpa using h1⟩, by simpa using h2, by simpa using h3⟩
  have hne : (fun B : Finset (ℤ × ℤ) => if B.image φ = ∅ then (0 : ℝ) else 1) = ne := by
    funext B
    simp [ne, image_eq_empty]
  have hlen : ((List.range' (4 * a) (4 * (P + 1))).map (hlay L h i σ)).length = 4 * (P + 1) := by
    rw [List.length_map, List.length_range']
  have hget : ∀ {α : Type} (g : ℕ → α) (t : ℕ) (ht : t < ((List.range' (4 * a) (4 * (P + 1))).map g).length),
      ((List.range' (4 * a) (4 * (P + 1))).map g)[t] = g (4 * a + t) := fun g t ht => by
    simp only [List.getElem_map, List.getElem_range', one_mul]
  -- the region stays inside the grid
  have hin : ∀ t ≤ 4 * (P + 1), ∀ v ∈ reg m y ρ t, (0 ≤ v.1 ∧ v.1 + 1 < L) ∧ 0 < v.2 ∧ v.2 + 1 < L := by
    rintro t ht v ⟨⟨h1, h2⟩, h3, h4⟩
    have ht' : (t : ℤ) ≤ 4 * (P + 1) := by exact_mod_cast ht
    exact ⟨⟨h1, by omega⟩, by omega, by omega⟩
  have key := TorusWeak.run_image (c := hop q) φ ((List.range' (4 * a) (4 * (P + 1))).map (hlay L h i σ))
    ((List.range' (4 * a) (4 * (P + 1))).map fun t => opartner (L := L) (σ t).1 (σ t).2)
    (by rw [List.length_map, List.length_map]) (reg m y ρ)
    (fun t ht v hv => by
      rw [hget]
      exact hlay_mem h i σ _ hv)
    (fun v hv w hw e => by
      rw [hlen] at hv hw
      obtain ⟨h1, h2⟩ := hin _ le_rfl v hv
      obtain ⟨h3, h4⟩ := hin _ le_rfl w hw
      rw [hφ, hφ] at e
      exact pt_inj h hij ⟨h1.1, by omega⟩ ⟨h2.1.le, by omega⟩ ⟨h3.1, by omega⟩ ⟨h4.1.le, by omega⟩ e)
    (fun t ht ht' v hv => by
      rw [hlen] at ht
      obtain ⟨h1, h2⟩ := hin t ht.le v hv
      rw [hget, hget, hφ, hφ]
      unfold hlay
      split
      · rename_i hi
        rw [hi]
        exact map_cut h i _ h1 ⟨h2.1.le, by omega⟩
      · rename_i hi
        have hj : (σ (4 * a + t)).1 = j := by omega
        rw [hj]
        exact map_free h hij _ ⟨h1.1, by omega⟩ h2)
    (fun B => if B = ∅ then (0 : ℝ) else 1) (A := A') (fun v hv => hreg v (mem_coe.1 hv))
  rw [hne, hAA] at key
  have e : wt (q : ℝ) (slab L 2 σ (4 * a) (4 * (P + 1))) A =
      run (hop q) ((List.range' (4 * a) (4 * (P + 1))).map fun t => opartner (L := L) (σ t).1 (σ t).2)
        (fun B => if B = ∅ then (0 : ℝ) else 1) A := congrFun (schedAct_slab (4 * a) (4 * (P + 1)) _) A
  rw [e, key]
  exact run_hlay_le hq h i hσ a P fun v hv => (hreg v hv).1.1

/-- **One side**, two dimensions, over whole periods. -/
theorem wt_side_le (hq : 2 ≤ q) {σ : ℕ → Fin 2 × Fin 2} (hσ : Paired 2 σ) (z : Fin (L ^ 2)) {ρ a P R : ℕ} {i : Fin 2}
    (hR : ρ + 2 * 2 * (P + 1) ≤ R) (hL : 2 * R + 2 ≤ L) (hcut : cuts z R ⊆ {i}) {A : Finset (Fin (L ^ 2))}
    (hA : A ⊆ box z ρ) :
    wt (q : ℝ) (slab L 2 σ (2 * 2 * a) (2 * 2 * (P + 1))) A ≤ (2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * P) := by
  have : NeZero L := ⟨by omega⟩
  obtain ⟨j, hij⟩ : ∃ j : Fin 2, j ≠ i := exists_ne i
  have hj : ¬(dg z j ≤ R ∨ L ≤ dg z j + R + 1) := fun h =>
    hij (mem_singleton.1 (hcut (mem_filter.2 ⟨mem_univ j, h⟩)))
  have hbox : ∀ x ∈ A, ∀ k, dg x k ≤ dg z k + ρ ∧ dg z k ≤ dg x k + ρ := fun x hx => GridWeak.mem_box.1 (hA hx)
  have hz := GridWeak.dg_lt z i
  -- the low side of the direction `i` if it is not farther than `R`, otherwise the high side
  rcases le_or_gt (dg z i) R with hi | hi
  · refine wt_near hq false hij hσ a P ρ (m := dg z i + ρ) (y := dg z j) (by omega) (by omega) (by omega)
      fun x hx => ?_
    have h1 := hbox x hx i
    have h2 := hbox x hx j
    have e : digit L false (dg x i) = dg x i := rfl
    rw [e]
    omega
  · refine wt_near hq true hij hσ a P ρ (m := (L : ℤ) - 1 - dg z i + ρ) (y := dg z j) (by omega) (by omega)
      (by omega) fun x hx => ?_
    have h1 := hbox x hx i
    have h2 := hbox x hx j
    have e : digit L true (dg x i) = (L : ℤ) - 1 - dg x i := rfl
    rw [e]
    omega

end StrongDesign.GridAdditive.Side

end
