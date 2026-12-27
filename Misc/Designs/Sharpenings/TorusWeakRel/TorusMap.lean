import Misc.Designs.Sharpenings.TorusWeakRel.Gates
import Misc.Designs.Sharpenings.TorusWeakRel.Rate
import Misc.Designs.Sharpenings.GridWeak.Boxes

/-!
# The periodic grid as a quotient of the infinite grid

`proj` reduces the coordinates of a site of the infinite grid modulo `L`; `lift` reads off the coordinates.

* `torusLayer_pairwise`, `torusLayer_partner`: for even `L` a layer of the periodic grid consists of disjoint gates that
  cover all sites, and `tpartner` exchanges the ends of each gate.
* `schedAct_tslab`: the circuit on the periodic grid as a set process.
* `schedAct_torus`: for sets in a small cube this process is the one on the infinite grid.
* `wt_tslab_le`: the weight of a set in a small box after `s` layers is at most `supWeight q σ s`.
-/

open Finset

noncomputable section

namespace StrongDesign.TorusWeak

open StrongKDesign (brickPartner setWeight torusLayer torusBrickwork nextSite)
open StrongDesign.WeakRelativeLower (schedAct)
open GridWeak (dg wt dg_equiv dg_lt dg_ext symm_val)

variable {q L D : ℕ} {σ : ℕ → Fin D × Fin 2}

/-! ## Definitions -/

/-- Reduction modulo `L`. -/
def proj (L D : ℕ) [NeZero L] (v : Fin D → ℤ) : Fin (L ^ D) :=
  finFunctionFinEquiv fun i => ⟨(v i % (L : ℤ)).toNat, by
    have h := NeZero.pos L
    have h1 := Int.emod_nonneg (v i) (by omega : (L : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (v i) (by omega : (0 : ℤ) < L)
    omega⟩

/-- The coordinates of a site as integers. -/
def lift (x : Fin (L ^ D)) : Fin D → ℤ := fun i => (dg x i : ℤ)

/-- The cube of radius `ρ` around `v` in the infinite grid. -/
def cube (v : Fin D → ℤ) (ρ : ℕ) : Finset (Fin D → ℤ) := Fintype.piFinset fun i => Finset.Icc (v i - ρ) (v i + ρ)

/-- The partner of a site in the layer `(i, p)` of the periodic grid. -/
def tpartner [NeZero L] (i : Fin D) (p : Fin 2) (x : Fin (L ^ D)) : Fin (L ^ D) := proj L D (brickPartner i p (lift x))

/-- The layers `a, …, a + s - 1` on the periodic grid. -/
def tslab (L D : ℕ) (σ : ℕ → Fin D × Fin 2) (a s : ℕ) : List (Edge (L ^ D)) :=
  (List.range' a s).flatMap fun t => torusLayer L D (σ t).1 (σ t).2

theorem torusBrickwork_eq (T : ℕ) : torusBrickwork L D T σ = tslab L D σ 0 T := by
  rw [torusBrickwork, tslab, List.range_eq_range']

/-! ## Reduction modulo `L` -/

private theorem emod_eq_iff (a b m : ℤ) : a % m = b % m ↔ m ∣ b - a :=
  (eq_comm.trans Int.emod_eq_emod_iff_emod_sub_eq_zero).trans Int.dvd_iff_emod_eq_zero.symm

private theorem two_dvd (hL : Even L) : (2 : ℤ) ∣ (L : ℤ) := by
  obtain ⟨m, hm⟩ := hL
  exact ⟨(m : ℤ), by omega⟩

theorem dg_proj [NeZero L] (v : Fin D → ℤ) (i : Fin D) : (dg (proj L D v) i : ℤ) = v i % L := by
  have h0 := NeZero.pos L
  have hL : (L : ℤ) ≠ 0 := by omega
  have h : dg (proj L D v) i = (v i % (L : ℤ)).toNat := by
    unfold proj
    exact dg_equiv _ i
  rw [h]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hL)

theorem proj_lift [NeZero L] (x : Fin (L ^ D)) : proj L D (lift x) = x := dg_ext fun i => by
  have h : ((dg (proj L D (lift x)) i : ℕ) : ℤ) = (dg x i : ℤ) % (L : ℤ) := dg_proj (lift x) i
  have h2 : dg (proj L D (lift x)) i = dg x i % L := by exact_mod_cast h
  rw [h2, Nat.mod_eq_of_lt (dg_lt x i)]

theorem proj_eq_iff [NeZero L] {v w : Fin D → ℤ} : proj L D v = proj L D w ↔ ∀ i, (L : ℤ) ∣ w i - v i := by
  constructor
  · intro h i
    have h1 : v i % (L : ℤ) = w i % (L : ℤ) := by rw [← dg_proj (L := L) v i, ← dg_proj (L := L) w i, h]
    exact (emod_eq_iff _ _ _).1 h1
  · intro h
    refine dg_ext fun i => ?_
    have h1 : v i % (L : ℤ) = w i % (L : ℤ) := (emod_eq_iff _ _ _).2 (h i)
    rw [← dg_proj (L := L) v i, ← dg_proj (L := L) w i] at h1
    exact_mod_cast h1

theorem mem_cube {v w : Fin D → ℤ} {ρ : ℕ} : w ∈ cube v ρ ↔ ∀ i, |w i - v i| ≤ ρ := by
  rw [cube, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  rw [mem_Icc, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith only [h1, h2]

theorem proj_injOn [NeZero L] (v : Fin D → ℤ) {ρ : ℕ} (h : 2 * ρ + 1 ≤ L) : Set.InjOn (proj L D) (cube v ρ) := by
  intro x hx y hy hxy
  funext i
  have h1 := abs_le.1 (mem_cube.1 (mem_coe.1 hx) i)
  have h2 := abs_le.1 (mem_cube.1 (mem_coe.1 hy) i)
  have h3 : 2 * (ρ : ℤ) + 1 ≤ (L : ℤ) := by exact_mod_cast h
  have h4 : |y i - x i| < (L : ℤ) := by
    rw [abs_lt]
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3]
  have h5 : y i - x i = 0 := Int.eq_zero_of_abs_lt_dvd (proj_eq_iff.1 hxy i) h4
  linarith only [h5]

private theorem cube_mono {v : Fin D → ℤ} {ρ ρ' : ℕ} (h : ρ ≤ ρ') : cube v ρ ⊆ cube v ρ' := fun x hx =>
  mem_cube.2 fun i => (mem_cube.1 hx i).trans (by exact_mod_cast h)

private theorem partner_mem_cube {v x : Fin D → ℤ} {ρ : ℕ} (h : x ∈ cube v ρ) (i : Fin D) (p : Fin 2) :
    brickPartner i p x ∈ cube v (ρ + 1) := mem_cube.2 fun j => by
  have h1 := abs_le.1 (mem_cube.1 h j)
  have h2 := abs_le.1 (abs_brickPartner_le i p x j)
  rw [abs_le]
  push_cast
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

/-! ## Partners -/

private theorem partner_self (i : Fin D) (p : Fin 2) (x : Fin D → ℤ) :
    brickPartner i p x i = if x i % 2 = (p.1 : ℤ) then x i + 1 else x i - 1 := Function.update_self _ _ _

private theorem partner_of_ne {i j : Fin D} (h : j ≠ i) (p : Fin 2) (x : Fin D → ℤ) : brickPartner i p x j = x j :=
  Function.update_of_ne h _ _

private theorem dvd_partner (hL : Even L) {v w : Fin D → ℤ} (h : ∀ j, (L : ℤ) ∣ w j - v j) (i : Fin D) (p : Fin 2)
    (j : Fin D) : (L : ℤ) ∣ brickPartner i p w j - brickPartner i p v j := by
  by_cases hj : j = i
  · have h1 : (L : ℤ) ∣ w i - v i := h i
    have h2 : (2 : ℤ) ∣ w i - v i := (two_dvd hL).trans h1
    have h3 : w i % 2 = v i % 2 := by omega
    rw [hj, partner_self, partner_self, h3]
    by_cases hc : v i % 2 = (p.1 : ℤ)
    · rw [ite_eq_left hc, ite_eq_left hc, show w i + 1 - (v i + 1) = w i - v i by ring]
      exact h1
    · rw [ite_eq_right hc, ite_eq_right hc, show w i - 1 - (v i - 1) = w i - v i by ring]
      exact h1
  · rw [partner_of_ne hj, partner_of_ne hj]
    exact h j

theorem proj_partner [NeZero L] (hL : Even L) (i : Fin D) (p : Fin 2) (v : Fin D → ℤ) :
    proj L D (brickPartner i p v) = tpartner i p (proj L D v) := by
  have h : ∀ j, (L : ℤ) ∣ lift (proj L D v) j - v j := proj_eq_iff.1 (proj_lift (proj L D v)).symm
  unfold tpartner
  exact proj_eq_iff.2 (dvd_partner hL h i p)

theorem nextSite_eq [NeZero L] (i : Fin D) (x : Fin (L ^ D)) :
    nextSite L D i x = proj L D (Function.update (lift x) i (lift x i + 1)) := by
  obtain ⟨u, hu⟩ : ∃ u, u = Function.update (lift x) i (lift x i + 1) := ⟨_, rfl⟩
  rw [← hu]
  refine dg_ext fun j => ?_
  have h := dg_proj (L := L) u j
  by_cases hj : j = i
  · have h1 : u i = (dg x i : ℤ) + 1 := (congrFun hu i).trans (Function.update_self _ _ _)
    rw [hj, h1] at h
    have h2 : dg (proj L D u) i = (dg x i + 1) % L := by exact_mod_cast h
    rw [hj, h2, nextSite, dg_equiv, Function.update_self]
    exact congrArg (fun a => (a + 1) % L) (symm_val x i)
  · have h1 : u j = (dg x j : ℤ) := (congrFun hu j).trans (Function.update_of_ne hj _ _)
    rw [h1] at h
    have h2 : dg (proj L D u) j = dg x j % L := by exact_mod_cast h
    rw [h2, Nat.mod_eq_of_lt (dg_lt x j), nextSite, dg_equiv, Function.update_of_ne hj]
    exact symm_val x j

/-- The partner of the first site of a gate. -/
private theorem tpartner_of_start [NeZero L] {i : Fin D} {p : Fin 2} {x : Fin (L ^ D)} (h : dg x i % 2 = p.1) :
    tpartner i p x = nextSite L D i x := by
  have hc : lift x i % 2 = (p.1 : ℤ) := by
    change ((dg x i : ℕ) : ℤ) % 2 = (p.1 : ℤ)
    omega
  rw [tpartner, nextSite_eq, brickPartner, ite_eq_left hc]

private theorem tpartner_tpartner [NeZero L] (hL : Even L) (i : Fin D) (p : Fin 2) (x : Fin (L ^ D)) :
    tpartner i p (tpartner i p x) = x := by
  have h : proj L D (brickPartner i p (brickPartner i p (lift x))) = tpartner i p (tpartner i p x) :=
    proj_partner hL i p (brickPartner i p (lift x))
  have h1 : brickPartner i p (brickPartner i p (lift x)) = lift x := (pairing_brickPartner i p).1 (lift x)
  rw [← h, h1, proj_lift]

/-- Since `L` is even, partners have different parities. -/
private theorem dg_tpartner [NeZero L] (hL : Even L) (i : Fin D) (p : Fin 2) (x : Fin (L ^ D)) :
    dg (tpartner i p x) i % 2 = p.1 ↔ ¬dg x i % 2 = p.1 := by
  obtain ⟨b, hb⟩ : ∃ b, b = brickPartner i p (lift x) i := ⟨_, rfl⟩
  have h1 : ((dg (tpartner i p x) i : ℕ) : ℤ) = b % (L : ℤ) := by
    rw [hb]
    exact dg_proj _ i
  have h2 : b = if (dg x i : ℤ) % 2 = (p.1 : ℤ) then (dg x i : ℤ) + 1 else (dg x i : ℤ) - 1 :=
    hb.trans (partner_self i p (lift x))
  have h3 : ((dg (tpartner i p x) i : ℕ) : ℤ) % 2 = b % 2 := by
    rw [h1]
    exact Int.emod_emod_of_dvd _ (two_dvd hL)
  have h4 := p.2
  clear h1 hb
  split at h2 <;> constructor <;> intro h5 <;> omega

private theorem tpartner_ne [NeZero L] (hL : Even L) (i : Fin D) (p : Fin 2) (x : Fin (L ^ D)) :
    tpartner i p x ≠ x := fun h => by
  have h1 := dg_tpartner hL i p x
  rw [h] at h1
  exact iff_not_self h1

/-! ## Layers -/

private theorem next_disjoint [NeZero L] (hL : Even L) {i : Fin D} {p : Fin 2} {x x' : Fin (L ^ D)} (hxx : x ≠ x')
    (hp : dg x i % 2 = p.1) (hp' : dg x' i % 2 = p.1) : x ≠ x' ∧ x ≠ nextSite L D i x' ∧ nextSite L D i x ≠ x' ∧
      nextSite L D i x ≠ nextSite L D i x' := by
  rw [← tpartner_of_start hp, ← tpartner_of_start hp']
  refine ⟨hxx, fun h => ?_, fun h => ?_, fun h => hxx ?_⟩
  · exact (dg_tpartner hL i p x').1 (by rw [← h]; exact hp) hp'
  · exact (dg_tpartner hL i p x).1 (by rw [h]; exact hp') hp
  · have h1 := congrArg (tpartner i p) h
    rwa [tpartner_tpartner hL, tpartner_tpartner hL] at h1

theorem torusLayer_pairwise [NeZero L] (hL : Even L) (i : Fin D) (p : Fin 2) :
    (torusLayer L D i p).Pairwise GateDisjoint := by
  unfold torusLayer
  refine (List.pairwise_lt_finRange _).filterMap _ ?_
  intro x x' hxx b hb b' hb'
  by_cases hc : (finFunctionFinEquiv.symm x i).1 % 2 = p.1 ∧ x ≠ nextSite L D i x
  · by_cases hc' : (finFunctionFinEquiv.symm x' i).1 % 2 = p.1 ∧ x' ≠ nextSite L D i x'
    · rw [dite_eq_left hc] at hb
      rw [dite_eq_left hc'] at hb'
      rw [← Option.some_inj.1 hb, ← Option.some_inj.1 hb']
      have h1 : dg x i % 2 = p.1 := by
        rw [← symm_val]
        exact hc.1
      have h2 : dg x' i % 2 = p.1 := by
        rw [← symm_val]
        exact hc'.1
      exact next_disjoint hL hxx.ne h1 h2
    · rw [dite_eq_right hc'] at hb'
      cases hb'
  · rw [dite_eq_right hc] at hb
    cases hb

theorem mem_torusLayer [NeZero L] {i : Fin D} {p : Fin 2} {e : Edge (L ^ D)} :
    e ∈ torusLayer L D i p ↔ dg e.1.1 i % 2 = p.1 ∧ e.1.2 = nextSite L D i e.1.1 := by
  unfold torusLayer
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, -, hx⟩
    by_cases hc : (finFunctionFinEquiv.symm x i).1 % 2 = p.1 ∧ x ≠ nextSite L D i x
    · rw [dite_eq_left hc] at hx
      rw [← Option.some_inj.1 hx]
      refine ⟨?_, rfl⟩
      have h1 := hc.1
      rw [symm_val] at h1
      exact h1
    · rw [dite_eq_right hc] at hx
      cases hx
  · rintro ⟨h1, h2⟩
    have hc : (finFunctionFinEquiv.symm e.1.1 i).1 % 2 = p.1 ∧ e.1.1 ≠ nextSite L D i e.1.1 := by
      refine ⟨?_, fun h => e.2 (h.trans h2.symm)⟩
      rw [symm_val]
      exact h1
    refine ⟨e.1.1, List.mem_finRange _, ?_⟩
    rw [dite_eq_left hc]
    exact congrArg some (Subtype.ext (Prod.ext rfl h2.symm))

theorem torusLayer_partner [NeZero L] (hL : Even L) (i : Fin D) (p : Fin 2) :
    (∀ e ∈ torusLayer L D i p, tpartner i p e.1.1 = e.1.2 ∧ tpartner i p e.1.2 = e.1.1) ∧
      ∀ x, ∃ e ∈ torusLayer L D i p, x = e.1.1 ∨ x = e.1.2 := by
  have h1 : ∀ e ∈ torusLayer L D i p, tpartner i p e.1.1 = e.1.2 := fun e he =>
    (tpartner_of_start (mem_torusLayer.1 he).1).trans (mem_torusLayer.1 he).2.symm
  have key : ∀ y : Fin (L ^ D), dg y i % 2 = p.1 →
      ∃ e ∈ torusLayer L D i p, y = e.1.1 ∧ tpartner i p y = e.1.2 := fun y hy =>
    ⟨⟨(y, tpartner i p y), (tpartner_ne hL i p y).symm⟩, mem_torusLayer.2 ⟨hy, tpartner_of_start hy⟩, rfl, rfl⟩
  refine ⟨fun e he => ⟨h1 e he, ?_⟩, fun x => ?_⟩
  · rw [← h1 e he, tpartner_tpartner hL]
  · by_cases hx : dg x i % 2 = p.1
    · obtain ⟨e, he, h2, -⟩ := key x hx
      exact ⟨e, he, Or.inl h2⟩
    · obtain ⟨e, he, -, h2⟩ := key (tpartner i p x) ((dg_tpartner hL i p x).2 hx)
      rw [tpartner_tpartner hL] at h2
      exact ⟨e, he, Or.inr h2⟩

/-! ## The set process -/

/-- The circuit on the periodic grid as a set process. -/
theorem schedAct_tslab [NeZero L] (hL : Even L) (a s : ℕ) (f : Finset (Fin (L ^ D)) → ℝ) :
    schedAct (q : ℝ) (tslab L D σ a s) f =
      run (hop q) ((List.range' a s).map fun t => tpartner (σ t).1 (σ t).2) f := by
  refine schedAct_layers (q := (q : ℝ)) (fun t => torusLayer L D (σ t).1 (σ t).2)
    (fun t => tpartner (σ t).1 (σ t).2) (fun t => ⟨torusLayer_pairwise hL _ _, (torusLayer_partner hL _ _).1, ?_⟩)
    (List.range' a s) f
  intro x hx
  obtain ⟨e, he, h⟩ := (torusLayer_partner hL (σ t).1 (σ t).2).2 x
  exact (h.elim (hx e he).1 (hx e he).2).elim

private theorem getElem_layers {α : Type} (g : ℕ → α) (a s t : ℕ) (ht : t < ((List.range' a s).map g).length) :
    ((List.range' a s).map g)[t] = g (a + t) := by
  simp only [List.getElem_map, List.getElem_range', one_mul]

/-- **The weight on the periodic grid is the weight on the infinite grid**, for sets in a small cube. -/
theorem schedAct_torus [NeZero L] (hL : Even L) (a s : ℕ) {v : Fin D → ℤ} {ρ : ℕ} (h : 2 * (ρ + s) + 1 ≤ L)
    (f : Finset (Fin (L ^ D)) → ℝ) {A : Finset (Fin D → ℤ)} (hA : A ⊆ cube v ρ) :
    schedAct (q : ℝ) (tslab L D σ a s) f (A.image (proj L D)) =
      run (hop q) (dirs σ a s) (fun B => f (B.image (proj L D))) A := by
  have hd : ∀ (t : ℕ) (ht : t < (dirs σ a s).length),
      (dirs σ a s)[t] = brickPartner (σ (a + t)).1 (σ (a + t)).2 := fun t ht =>
    getElem_layers (fun t => brickPartner (σ t).1 (σ t).2) a s t ht
  rw [schedAct_tslab hL]
  refine run_image (proj L D) (dirs σ a s) ((List.range' a s).map fun t => tpartner (σ t).1 (σ t).2) ?_
    (fun t => (↑(cube v (ρ + t)) : Set (Fin D → ℤ))) ?_ ?_ ?_ f (coe_subset.2 hA)
  · rw [length_dirs, List.length_map, List.length_range']
  · intro t ht x hx
    have h1 : x ∈ cube v (ρ + t) := mem_coe.1 hx
    have h2 : x ∈ cube v (ρ + (t + 1)) := cube_mono (by omega) h1
    have h3 : (dirs σ a s)[t] x ∈ cube v (ρ + (t + 1)) := by
      rw [hd t ht]
      exact partner_mem_cube h1 _ _
    exact ⟨mem_coe.2 h2, mem_coe.2 h3⟩
  · rw [length_dirs]
    exact proj_injOn v h
  · intro t ht ht' x _
    have h2 := getElem_layers (fun t => tpartner (L := L) (σ t).1 (σ t).2) a s t ht'
    exact (congrArg (proj L D) (congrFun (hd t ht) x)).trans
      ((proj_partner hL _ _ x).trans (congrFun h2 (proj L D x)).symm)

/-- The box of radius `ρ` around `x` on the periodic grid. -/
def tbox [NeZero L] (x : Fin (L ^ D)) (ρ : ℕ) : Finset (Fin (L ^ D)) := (cube (lift x) ρ).image (proj L D)

theorem wt_tslab_le [NeZero L] (hq : 2 ≤ q) (hL : Even L) (hσ : Paired D σ) (k s : ℕ) {x : Fin (L ^ D)} {ρ : ℕ}
    (h : 2 * (ρ + s) + 1 ≤ L) {A : Finset (Fin (L ^ D))} (hA : A ⊆ tbox x ρ) :
    wt q (tslab L D σ (2 * D * k) s) A ≤ supWeight q σ s := by
  obtain ⟨A', hA', hAA⟩ : ∃ A' : Finset (Fin D → ℤ), A' ⊆ cube (lift x) ρ ∧ A = A'.image (proj L D) := by
    refine ⟨(cube (lift x) ρ).filter fun u => proj L D u ∈ A, filter_subset _ _, ?_⟩
    ext y
    rw [mem_image]
    constructor
    · intro hy
      have h1 : y ∈ (cube (lift x) ρ).image (proj L D) := hA hy
      obtain ⟨u, hu, hy'⟩ := mem_image.1 h1
      exact ⟨u, mem_filter.2 ⟨hu, by rw [hy']; exact hy⟩, hy'⟩
    · rintro ⟨u, hu, rfl⟩
      exact (mem_filter.1 hu).2
  have hf : (fun B : Finset (Fin D → ℤ) => if B.image (proj L D) = ∅ then (0 : ℝ) else 1) = ne := by
    funext B
    by_cases hB : B = ∅
    · simp [ne, hB]
    · simp [ne, hB]
  have h1 : wt q (tslab L D σ (2 * D * k) s) (A'.image (proj L D)) =
      run (hop q) (dirs σ (2 * D * k) s) (fun B => if B.image (proj L D) = ∅ then (0 : ℝ) else 1) A' :=
    schedAct_torus (q := q) (σ := σ) hL (2 * D * k) s h (fun B => if B = ∅ then (0 : ℝ) else 1) hA'
  rw [hf, dirs_period hσ, ← setWeight_eq] at h1
  rw [hAA, h1]
  exact setWeight_le_sup hq σ s A'

end StrongDesign.TorusWeak

end
