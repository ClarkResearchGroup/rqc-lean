import Misc.Designs.Sharpenings.TorusWeakRel.TorusMap

/-!
# Boxes and shells of the periodic grid

`torusGeom`: brickwork on the periodic grid of even side has everything that the shell argument uses of a circuit
(`GridWeak.ShellGeom`). The box of radius `ρ` around `x` is `tbox x ρ`, and two sites are adjacent if one of them is
`nextSite` of the other in some direction.

The shells are connected because the shells of the infinite grid are (`eq_corner`): every site of a shell is joined to
the corner `x + b (1, …, 1)` by raising the coordinates one after the other, while some other coordinate stays far from
the centre.
-/

open Finset

noncomputable section

namespace StrongDesign.TorusWeak

open StrongKDesign (torusLayer nextSite)
open GridWeak (dg ShellGeom)

variable {L D : ℕ} {σ : ℕ → Fin D × Fin 2}

/-! ## Adjacency -/

/-- One of the sites is the next one of the other in some direction. -/
private abbrev TAdj (x y : Fin (L ^ D)) : Prop := ∃ i : Fin D, y = nextSite L D i x ∨ x = nextSite L D i y

/-- Equal sites stay equal if the same number is added to a coordinate. -/
private theorem proj_update [NeZero L] {v w : Fin D → ℤ} (h : proj L D v = proj L D w) (i : Fin D) (s : ℤ) :
    proj L D (Function.update v i (v i + s)) = proj L D (Function.update w i (w i + s)) := by
  have h1 := proj_eq_iff.1 h
  refine proj_eq_iff.2 fun j => ?_
  by_cases hj : j = i
  · rw [hj, Function.update_self, Function.update_self, add_sub_add_right_eq_sub]
    exact h1 i
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    exact h1 j

private theorem next_proj [NeZero L] (i : Fin D) (v : Fin D → ℤ) :
    nextSite L D i (proj L D v) = proj L D (Function.update v i (v i + 1)) :=
  (nextSite_eq i (proj L D v)).trans (proj_update (proj_lift (proj L D v)) i 1)

/-- The neighbours of `proj v` come from the neighbours of `v`. -/
private theorem tadj_proj [NeZero L] {v : Fin D → ℤ} {y : Fin (L ^ D)} (h : TAdj (proj L D v) y) :
    ∃ (i : Fin D) (s : ℤ), (s = 1 ∨ s = -1) ∧ y = proj L D (Function.update v i (v i + s)) := by
  obtain ⟨i, h | h⟩ := h
  · exact ⟨i, 1, Or.inl rfl, h.trans (next_proj i v)⟩
  · refine ⟨i, -1, Or.inr rfl, ?_⟩
    have h1 : proj L D v = proj L D (Function.update (lift y) i (lift y i + 1)) := h.trans (nextSite_eq i y)
    have h2 := proj_update h1 i (-1)
    have h3 : Function.update (Function.update (lift y) i (lift y i + 1)) i
        (Function.update (lift y) i (lift y i + 1) i + -1) = lift y := by
      rw [Function.update_self, Function.update_idem, add_neg_cancel_right, Function.update_eq_self]
    rw [h2, h3, proj_lift]

private theorem ne_next [NeZero L] (hL : Even L) (i : Fin D) (x : Fin (L ^ D)) : x ≠ nextSite L D i x := fun h => by
  have h0 : proj L D (lift x) = proj L D (Function.update (lift x) i (lift x i + 1)) :=
    (proj_lift x).trans (h.trans (nextSite_eq i x))
  have h1 := proj_eq_iff.1 h0 i
  rw [Function.update_self, add_sub_cancel_left] at h1
  have h2 : (1 : ℤ) = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd h1 ?_
    rw [abs_one]
    obtain ⟨r, hr⟩ := hL
    have h3 := NeZero.pos L
    omega
  exact one_ne_zero h2

/-- The edge from `x` to the next site in the direction `i` is a gate of every period. -/
private theorem next_gate [NeZero L] (hL : Even L) (hσ : Paired D σ) (k : ℕ) (i : Fin D) (x : Fin (L ^ D)) :
    ∃ t, (2 * D * k ≤ t ∧ t < 2 * D * k + 2 * D) ∧
      ∃ e ∈ torusLayer L D (σ t).1 (σ t).2, edgeSym e = s(x, nextSite L D i x) := by
  obtain ⟨t, ht, hta⟩ := hσ.brick.2 (i, ⟨dg x i % 2, Nat.mod_lt _ (by norm_num)⟩)
  have h1 : σ (t + 2 * D * k) = (i, ⟨dg x i % 2, Nat.mod_lt _ (by norm_num)⟩) :=
    (GridDBrick.order_periodic hσ.brick t k).trans hta
  refine ⟨t + 2 * D * k, ⟨Nat.le_add_left _ _, by omega⟩, ⟨(x, nextSite L D i x), ne_next hL i x⟩, ?_, rfl⟩
  rw [h1]
  exact mem_torusLayer.2 ⟨rfl, rfl⟩

private theorem tadj_gate [NeZero L] (hL : Even L) (hσ : Paired D σ) (k : ℕ) {x y : Fin (L ^ D)} (h : TAdj x y) :
    ∃ t, (2 * D * k ≤ t ∧ t < 2 * D * k + 2 * D) ∧
      ∃ e ∈ torusLayer L D (σ t).1 (σ t).2, edgeSym e = s(x, y) := by
  obtain ⟨i, h | h⟩ := h
  · obtain ⟨t, ht, e, he, hs⟩ := next_gate hL hσ k i x
    exact ⟨t, ht, e, he, by rw [hs, ← h]⟩
  · obtain ⟨t, ht, e, he, hs⟩ := next_gate hL hσ k i y
    exact ⟨t, ht, e, he, by rw [hs, ← h, Sym2.eq_swap]⟩

/-- Sites whose coordinates differ by one step without reduction modulo `L`. -/
private theorem eq_next [NeZero L] {i : Fin D} {x y : Fin (L ^ D)} (h1 : ∀ j, j ≠ i → dg x j = dg y j)
    (h2 : dg x i + 1 = dg y i) : y = nextSite L D i x := by
  have h : Function.update (lift x) i (lift x i + 1) = lift y := by
    funext j
    by_cases hj : j = i
    · rw [hj, Function.update_self]
      change (dg x i : ℤ) + 1 = (dg y i : ℤ)
      exact_mod_cast h2
    · rw [Function.update_of_ne hj]
      change (dg x j : ℤ) = (dg y j : ℤ)
      rw [h1 j hj]
  rw [nextSite_eq, h, proj_lift]

private theorem exists_tpar [NeZero L] (x : Fin (L ^ D)) :
    ∃ y : Fin (L ^ D), x.1 ≠ 0 → y.1 < x.1 ∧ TAdj x y := by
  by_cases hx : x.1 ≠ 0
  · obtain ⟨y, hy, i, h1, h2⟩ := GridWeak.exists_par x hx
    refine ⟨y, fun _ => ⟨hy, i, h2.imp (fun h => ?_) fun h => ?_⟩⟩
    · exact eq_next h1 h
    · exact eq_next (fun j hj => (h1 j hj).symm) h
  · exact ⟨x, fun h => absurd h hx⟩

/-! ## Boxes -/

private theorem mem_tbox_iff [NeZero L] {x y : Fin (L ^ D)} {ρ : ℕ} :
    y ∈ tbox x ρ ↔ ∃ v : Fin D → ℤ, (∀ i, |v i - lift x i| ≤ ρ) ∧ proj L D v = y := by
  unfold tbox
  rw [mem_image]
  exact ⟨fun ⟨v, hv, h⟩ => ⟨v, mem_cube.1 hv, h⟩, fun ⟨v, hv, h⟩ => ⟨v, mem_cube.2 hv, h⟩⟩

private theorem self_mem_tbox [NeZero L] (x : Fin (L ^ D)) : x ∈ tbox x 0 := by
  refine mem_tbox_iff.2 ⟨lift x, fun i => ?_, proj_lift x⟩
  have h : |lift x i - lift x i| = 0 := by rw [sub_self, abs_zero]
  exact h.trans_le (Nat.cast_nonneg 0)

private theorem tbox_mono [NeZero L] (x : Fin (L ^ D)) {ρ ρ' : ℕ} (h : ρ ≤ ρ') : tbox x ρ ⊆ tbox x ρ' := by
  intro y hy
  obtain ⟨v, hv, hvy⟩ := mem_tbox_iff.1 hy
  exact mem_tbox_iff.2 ⟨v, fun i => (hv i).trans (by exact_mod_cast h), hvy⟩

private theorem tbox_step [NeZero L] {x y z : Fin (L ^ D)} {ρ : ℕ} (h : TAdj x y) (hx : x ∈ tbox z ρ) :
    y ∈ tbox z (ρ + 1) := by
  obtain ⟨v, hv, hvx⟩ := mem_tbox_iff.1 hx
  rw [← hvx] at h
  obtain ⟨i, s, hs, hy⟩ := tadj_proj h
  refine mem_tbox_iff.2 ⟨Function.update v i (v i + s), fun j => ?_, hy.symm⟩
  have h1 := abs_le.1 (hv j)
  refine abs_le.2 ?_
  by_cases hj : j = i
  · rw [hj] at h1 ⊢
    rw [Function.update_self]
    constructor <;> omega
  · rw [Function.update_of_ne hj]
    constructor <;> omega

private theorem card_tbox_le [NeZero L] (x : Fin (L ^ D)) (ρ : ℕ) : (tbox x ρ).card ≤ (2 * ρ + 1) ^ D := by
  unfold tbox
  refine card_image_le.trans ?_
  rw [cube, Fintype.card_piFinset]
  refine (prod_le_pow_card _ _ (2 * ρ + 1) fun i _ => ?_).trans (by rw [card_univ, Fintype.card_fin])
  change (Icc (lift x i - (ρ : ℤ)) (lift x i + (ρ : ℤ))).card ≤ 2 * ρ + 1
  rw [Int.card_Icc]
  omega

/-! ## Shells of the infinite grid -/

section Shell

variable {α : Type} {c : Fin D → ℤ} {a b : ℕ} {g : (Fin D → ℤ) → α}

/-- Raising the coordinate `j` to its largest value in the box, while the coordinate `i` is far from the centre. -/
private theorem eq_raise (hg : ∀ (v : Fin D → ℤ) (i j : Fin D), i ≠ j → (∀ k, |v k - c k| ≤ b) →
      (a : ℤ) < |v i - c i| → v j + 1 ≤ c j + b → g v = g (Function.update v j (v j + 1)))
    {i j : Fin D} (hij : i ≠ j) (m : ℕ) : ∀ u : Fin D → ℤ, (∀ k, |u k - c k| ≤ b) → (a : ℤ) < |u i - c i| →
      u j + (m : ℤ) = c j + b → g u = g (Function.update u j (c j + b)) := by
  induction m with
  | zero =>
    intro u _ _ h
    have h0 : c j + (b : ℤ) = u j := by omega
    rw [h0, Function.update_eq_self]
  | succ m ih =>
    intro u hu hi h
    have h1 : u j + 1 ≤ c j + (b : ℤ) := by omega
    have hu' : ∀ k, |Function.update u j (u j + 1) k - c k| ≤ b := fun k => by
      by_cases hk : k = j
      · rw [hk, Function.update_self]
        have h2 := abs_le.1 (hu j)
        exact abs_le.2 ⟨by omega, by omega⟩
      · rw [Function.update_of_ne hk]
        exact hu k
    have hi' : (a : ℤ) < |Function.update u j (u j + 1) i - c i| := by
      rw [Function.update_of_ne hij]
      exact hi
    have hj' : Function.update u j (u j + 1) j + (m : ℤ) = c j + b := by
      rw [Function.update_self]
      omega
    have h2 := ih (Function.update u j (u j + 1)) hu' hi' hj'
    rw [Function.update_idem] at h2
    exact (hg u i j hij hu hi h1).trans h2

/-- A function that is constant along the edges of the shell has everywhere the value of the corner. -/
private theorem eq_corner (hD : 2 ≤ D) (hab : a < b)
    (hg : ∀ (v : Fin D → ℤ) (i j : Fin D), i ≠ j → (∀ k, |v k - c k| ≤ b) →
      (a : ℤ) < |v i - c i| → v j + 1 ≤ c j + b → g v = g (Function.update v j (v j + 1)))
    {u : Fin D → ℤ} (hu : ∀ k, |u k - c k| ≤ b) {i : Fin D} (hi : (a : ℤ) < |u i - c i|) :
    g u = g fun k => c k + b := by
  have key : ∀ i j : Fin D, i ≠ j → ∀ v : Fin D → ℤ, (∀ k, |v k - c k| ≤ b) → (a : ℤ) < |v i - c i| →
      g v = g (Function.update v j (c j + b)) := fun i j hij v hv hvi => by
    have h1 := abs_le.1 (hv j)
    exact eq_raise hg hij (c j + b - v j).toNat v hv hvi (by omega)
  have hcb : ∀ k, |c k + (b : ℤ) - c k| = b := fun k => by rw [add_sub_cancel_left, Nat.abs_cast]
  have hw : ∀ (s : Finset (Fin D)) (k : Fin D), |(if k ∈ s then c k + (b : ℤ) else u k) - c k| ≤ b := fun s k => by
    by_cases hk : k ∈ s
    · rw [ite_eq_left hk]
      exact (hcb k).le
    · rw [ite_eq_right hk]
      exact hu k
  -- raise all coordinates but `i`
  have hs : ∀ s : Finset (Fin D), i ∉ s → g u = g fun k => if k ∈ s then c k + (b : ℤ) else u k := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _
      refine congrArg g (funext fun k => ?_)
      exact (ite_eq_right (notMem_empty k)).symm
    | insert j s hj ih =>
      intro his
      rw [mem_insert, not_or] at his
      have h1 : (a : ℤ) < |(if i ∈ s then c i + (b : ℤ) else u i) - c i| := by
        rw [ite_eq_right his.2]
        exact hi
      refine (ih his.2).trans ((key i j his.1 (fun k => if k ∈ s then c k + (b : ℤ) else u k) (hw s) h1).trans ?_)
      refine congrArg g (funext fun k => ?_)
      change Function.update (fun k => if k ∈ s then c k + (b : ℤ) else u k : Fin D → ℤ) j (c j + b) k =
        if k ∈ insert j s then c k + (b : ℤ) else u k
      by_cases hk : k = j
      · rw [hk, Function.update_self, ite_eq_left (mem_insert_self j s)]
      · rw [Function.update_of_ne hk]
        change (if k ∈ s then c k + (b : ℤ) else u k) = if k ∈ insert j s then c k + (b : ℤ) else u k
        by_cases hks : k ∈ s
        · have h2 : k ∈ insert j s := mem_insert_of_mem hks
          rw [ite_eq_left hks, ite_eq_left h2]
        · have h2 : k ∉ insert j s := fun h => (mem_insert.1 h).elim hk hks
          rw [ite_eq_right hks, ite_eq_right h2]
  -- then raise `i`
  obtain ⟨j, hji⟩ : ∃ j : Fin D, j ≠ i := by
    have : Nontrivial (Fin D) := Fin.nontrivial_iff_two_le.2 hD
    exact exists_ne i
  have h1 : (a : ℤ) < |(if j ∈ univ.erase i then c j + (b : ℤ) else u j) - c j| := by
    rw [ite_eq_left (mem_erase.2 ⟨hji, mem_univ j⟩), hcb j]
    exact_mod_cast hab
  refine (hs (univ.erase i) (notMem_erase i univ)).trans
    ((key j i hji (fun k => if k ∈ univ.erase i then c k + (b : ℤ) else u k) (hw (univ.erase i)) h1).trans ?_)
  refine congrArg g (funext fun k => ?_)
  change Function.update (fun k => if k ∈ univ.erase i then c k + (b : ℤ) else u k : Fin D → ℤ) i (c i + b) k =
    c k + (b : ℤ)
  by_cases hk : k = i
  · rw [hk, Function.update_self]
  · rw [Function.update_of_ne hk]
    exact ite_eq_left (mem_erase.2 ⟨hk, mem_univ k⟩)

end Shell

/-! ## Shells of the periodic grid -/

private theorem proj_mem_shell [NeZero L] {x : Fin (L ^ D)} {a b : ℕ} (hab : a < b) (hb : 2 * b + 2 ≤ L)
    {v : Fin D → ℤ} (hv : ∀ k, |v k - lift x k| ≤ b) {i : Fin D} (hi : (a : ℤ) < |v i - lift x i|) :
    proj L D v ∈ tbox x b \ tbox x a := by
  refine mem_sdiff.2 ⟨mem_tbox_iff.2 ⟨v, hv, rfl⟩, fun h => ?_⟩
  obtain ⟨w, hw, hwv⟩ := mem_tbox_iff.1 h
  have hw' : ∀ k, |w k - lift x k| ≤ b := fun k => (hw k).trans (by exact_mod_cast hab.le)
  have h0 : 2 * b + 1 ≤ L := by omega
  have h1 : w = v := proj_injOn (lift x) h0 (mem_coe.2 (mem_cube.2 hw')) (mem_coe.2 (mem_cube.2 hv)) hwv
  rw [h1] at hw
  exact absurd (hw i) (not_le.2 hi)

private theorem shell_tbox [NeZero L] (hD : 2 ≤ D) (x : Fin (L ^ D)) {a b : ℕ} (hab : a < b) (hb : 2 * b + 2 ≤ L) :
    (tbox x b \ tbox x a).Nonempty ∧ ∀ f : Fin (L ^ D) → Fin (L ^ D),
      (∀ u ∈ tbox x b \ tbox x a, ∀ v ∈ tbox x b \ tbox x a, TAdj u v → f u = f v) →
        ∀ u ∈ tbox x b \ tbox x a, ∀ v ∈ tbox x b \ tbox x a, f u = f v := by
  have hD0 : 0 < D := by omega
  constructor
  · have h1 : ∀ k, |lift x k + (b : ℤ) - lift x k| = b := fun k => by rw [add_sub_cancel_left, Nat.abs_cast]
    have h2 : (a : ℤ) < (b : ℤ) := by exact_mod_cast hab
    exact ⟨proj L D fun k => lift x k + (b : ℤ), proj_mem_shell (v := fun k => lift x k + (b : ℤ)) (i := ⟨0, hD0⟩)
      hab hb (fun k => (h1 k).le) (h2.trans_eq (h1 ⟨0, hD0⟩).symm)⟩
  · intro f hf
    have hg : ∀ (v : Fin D → ℤ) (i j : Fin D), i ≠ j → (∀ k, |v k - lift x k| ≤ b) → (a : ℤ) < |v i - lift x i| →
        v j + 1 ≤ lift x j + b → f (proj L D v) = f (proj L D (Function.update v j (v j + 1))) :=
      fun v i j hij hv hi hj => by
        have hv' : ∀ k, |Function.update v j (v j + 1) k - lift x k| ≤ b := fun k => by
          by_cases hk : k = j
          · rw [hk, Function.update_self]
            have h2 := abs_le.1 (hv j)
            exact abs_le.2 ⟨by omega, by omega⟩
          · rw [Function.update_of_ne hk]
            exact hv k
        have hi' : (a : ℤ) < |Function.update v j (v j + 1) i - lift x i| := by
          rw [Function.update_of_ne hij]
          exact hi
        exact hf _ (proj_mem_shell hab hb hv hi) _ (proj_mem_shell hab hb hv' hi') ⟨j, Or.inl (next_proj j v).symm⟩
    have key : ∀ y ∈ tbox x b \ tbox x a, f y = f (proj L D fun k => lift x k + (b : ℤ)) := fun y hy => by
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hy
      obtain ⟨v, hv, hvy⟩ := mem_tbox_iff.1 h1
      obtain ⟨i, hi⟩ : ∃ i, (a : ℤ) < |v i - lift x i| := by
        by_contra h
        exact h2 (mem_tbox_iff.2 ⟨v, fun k => not_lt.1 fun hk => h ⟨k, hk⟩, hvy⟩)
      rw [← hvy]
      exact eq_corner (g := fun v => f (proj L D v)) hD hab hg hv hi
    exact fun u hu v hv => (key u hu).trans (key v hv).symm

/-! ## The structure -/

/-- The periodic grid. -/
def torusGeom [NeZero L] (hL : Even L) (hD : 2 ≤ D) (hσ : Paired D σ) : ShellGeom (L ^ D) D L (2 * D) where
  lay := fun t => torusLayer L D (σ t).1 (σ t).2
  box := tbox
  adj := TAdj
  adj_symm := by
    intro x y h
    obtain ⟨i, h⟩ := h
    exact ⟨i, h.symm⟩
  lay_pairwise := fun _ => torusLayer_pairwise hL _ _
  lay_adj := fun _ _ he => ⟨_, Or.inl (mem_torusLayer.1 he).2⟩
  adj_gate := by
    intro k x y h
    exact tadj_gate hL hσ k h
  self_mem := self_mem_tbox
  mono := by
    intro x ρ ρ' h
    exact tbox_mono x h
  step := by
    intro x y z ρ h hx
    exact tbox_step h hx
  card_le := card_tbox_le
  pow_le := le_rfl
  shell := by
    intro x a b hab hb
    exact shell_tbox hD x hab hb
  par := fun x => (exists_tpar x).choose
  par_lt := fun x hx => ((exists_tpar x).choose_spec hx).1
  par_adj := fun x hx => ((exists_tpar x).choose_spec hx).2

theorem torusGeom_lay [NeZero L] (hL : Even L) (hD : 2 ≤ D) (hσ : Paired D σ) :
    (torusGeom hL hD hσ).lay = fun t => torusLayer L D (σ t).1 (σ t).2 := rfl

theorem torusGeom_box [NeZero L] (hL : Even L) (hD : 2 ≤ D) (hσ : Paired D σ) :
    (torusGeom hL hD hσ).box = tbox := rfl

end StrongDesign.TorusWeak

end
