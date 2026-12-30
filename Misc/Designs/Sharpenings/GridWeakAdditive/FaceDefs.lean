import Misc.Designs.Sharpenings.GridWeakAdditive.OpenMap

/-!
# The set process near several sides: definitions

* `facePartner J`, `faceDirs J`: the layers on the sites `y : Fin D → ℤ` with a side `y i = 0` in each direction
  `i ∈ J`. For `J = ∅` this is the infinite grid.
* `InFace J A`: all sites of `A` have `y i ≥ 0` for `i ∈ J`.
* `FaceBound q D β`: near `m` sides, `1 ≤ m < D`, every set keeps at most the weight `C β ^ (2 (D - m) P)` over `P`
  periods.
* `shiftOrder s σ`: the order `σ` with other parities.
* `run_mono_on`, `run_congr_on`: comparison of weights on the sets that the layers can reach.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Side

open StrongKDesign (layerStep brickPartner)
open TorusWeak (run ne hop Paired dirs cf step_eq mem_cf)

variable {D : ℕ}

/-- The partner of `y` in the layer `(i, p)`, with a side in each direction of `J`. At a side a site without a gate is
its own partner. -/
def facePartner (J : Finset (Fin D)) (i : Fin D) (p : Fin 2) (y : Fin D → ℤ) : Fin D → ℤ :=
  Function.update y i (if i ∈ J then halfStep p (y i) else lineStep p (y i))

/-- The layers `σ a, …, σ (a + T - 1)` near the sides `J`. -/
def faceDirs (J : Finset (Fin D)) (σ : ℕ → Fin D × Fin 2) (a T : ℕ) : List ((Fin D → ℤ) → Fin D → ℤ) :=
  (List.range' a T).map fun t => facePartner J (σ t).1 (σ t).2

/-- The sites of `A` lie on the inner side of all sides. -/
def InFace (J : Finset (Fin D)) (A : Finset (Fin D → ℤ)) : Prop := ∀ y ∈ A, ∀ i ∈ J, 0 ≤ y i

/-- Near `|J|` sides, `1 ≤ |J| < D`, the weight falls at least by the factor `β ^ 2` per period for each of the other
directions, with one constant for all starting sets. -/
def FaceBound (q D : ℕ) (β : ℝ) : Prop :=
  ∀ σ : ℕ → Fin D × Fin 2, Paired D σ → ∀ J : Finset (Fin D), J.Nonempty → J.card < D → ∃ C : ℝ, 0 < C ∧
    ∀ (P : ℕ) (A : Finset (Fin D → ℤ)), InFace J A →
      run (hop q) (faceDirs J σ 0 (2 * D * P)) ne A ≤ C * (β ^ (2 * (D - J.card))) ^ P

/-- The order `σ` with the parities of the direction `i` shifted by `s i`. -/
def shiftOrder (s : Fin D → Fin 2) (σ : ℕ → Fin D × Fin 2) (t : ℕ) : Fin D × Fin 2 := ((σ t).1, (σ t).2 + s (σ t).1)

theorem paired_shiftOrder (s : Fin D → Fin 2) {σ : ℕ → Fin D × Fin 2} (hσ : Paired D σ) :
    Paired D (shiftOrder s σ) := by
  refine ⟨⟨fun t => ?_, fun a => ?_⟩, fun t => hσ.pair t⟩
  · unfold shiftOrder
    rw [hσ.brick.1]
  · obtain ⟨t, ht, e⟩ := hσ.brick.2 (a.1, a.2 - s a.1)
    refine ⟨t, ht, ?_⟩
    unfold shiftOrder
    rw [e]
    exact Prod.ext rfl (sub_add_cancel _ _)

theorem facePartner_self (J : Finset (Fin D)) (i : Fin D) (p : Fin 2) (y : Fin D → ℤ) :
    facePartner J i p y i = if i ∈ J then halfStep p (y i) else lineStep p (y i) := Function.update_self _ _ _

theorem facePartner_of_ne (J : Finset (Fin D)) {i j : Fin D} (p : Fin 2) (y : Fin D → ℤ) (h : j ≠ i) :
    facePartner J i p y j = y j := Function.update_of_ne h _ _

theorem facePartner_facePartner (J : Finset (Fin D)) (i : Fin D) (p : Fin 2) :
    Function.Involutive (facePartner J i p) := fun y => funext fun j => by
  by_cases h : j = i
  · subst h
    rw [facePartner_self, facePartner_self]
    split
    · exact halfStep_halfStep p (y j)
    · exact lineStep_lineStep p (y j)
  · rw [facePartner_of_ne J p _ h, facePartner_of_ne J p _ h]

theorem facePartner_nonneg {J : Finset (Fin D)} (i : Fin D) (p : Fin 2) {y : Fin D → ℤ} (h : ∀ j ∈ J, 0 ≤ y j) :
    ∀ j ∈ J, 0 ≤ facePartner J i p y j := fun j hj => by
  by_cases hji : j = i
  · subst hji
    rw [facePartner_self, ite_eq_left hj]
    exact halfStep_nonneg p (h j hj)
  · rw [facePartner_of_ne J p y hji]
    exact h j hj

/-- Without sides these are the layers of the infinite grid. -/
theorem faceDirs_empty (σ : ℕ → Fin D × Fin 2) (a T : ℕ) : faceDirs ∅ σ a T = dirs σ a T := by
  have h : ∀ (i : Fin D) (p : Fin 2), facePartner ∅ i p = brickPartner i p := fun i p => by
    funext y
    simp only [facePartner, brickPartner, lineStep, notMem_empty, ite_false]
  unfold faceDirs dirs
  simp only [h]

theorem length_faceDirs (J : Finset (Fin D)) (σ : ℕ → Fin D × Fin 2) (a T : ℕ) : (faceDirs J σ a T).length = T := by
  rw [faceDirs, List.length_map, List.length_range']

theorem faceDirs_add (J : Finset (Fin D)) (σ : ℕ → Fin D × Fin 2) (a m n : ℕ) :
    faceDirs J σ a (m + n) = faceDirs J σ a m ++ faceDirs J σ (a + m) n := by
  unfold faceDirs
  rw [← List.map_append, List.range'_append_1]

theorem faceDirs_period (J : Finset (Fin D)) {σ : ℕ → Fin D × Fin 2} (hσ : Paired D σ) (k T : ℕ) :
    faceDirs J σ (2 * D * k) T = faceDirs J σ 0 T := by
  unfold faceDirs
  rw [List.range'_eq_map_range, List.range'_eq_map_range, List.map_map, List.map_map]
  refine List.map_congr_left fun t _ => ?_
  have h : σ (2 * D * k + t) = σ (0 + t) := by
    rw [add_comm, Nat.zero_add, GridDBrick.order_periodic hσ.brick]
  simp only [Function.comp_apply, h]

/-! ## Comparison on the sets that can be reached -/

section On

variable {V : Type} [DecidableEq V]

theorem run_mono_on {c : ℝ} (hc : 0 ≤ c) {I : V → Prop} : ∀ (ps : List (V → V)), (∀ p ∈ ps, ∀ x, I x → I (p x)) →
    ∀ {f g : Finset V → ℝ}, (∀ A : Finset V, (∀ x ∈ A, I x) → f A ≤ g A) → ∀ A : Finset V, (∀ x ∈ A, I x) →
      run c ps f A ≤ run c ps g A
  | [], _, _, _, h, A, hA => h A hA
  | p :: ps, hp, f, g, h, A, hA => by
    change layerStep c p (run c ps f) A ≤ layerStep c p (run c ps g) A
    rw [step_eq, step_eq]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun S hS => ?_) (pow_nonneg hc _)
    have hSA : ∀ x ∈ S, I x := fun x hx => hA x (mem_cf.1 (mem_powerset.1 hS hx)).1
    refine run_mono_on hc ps (fun p' h' => hp p' (List.mem_cons_of_mem _ h')) h _ fun x hx => ?_
    rcases mem_union.1 hx with hx | hx
    · rcases mem_union.1 hx with hx | hx
      · exact hA x (mem_sdiff.1 hx).1
      · exact hSA x hx
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      exact hp p List.mem_cons_self y (hSA y hy)

theorem run_congr_on {c : ℝ} (hc : 0 ≤ c) {I : V → Prop} (ps : List (V → V)) (hp : ∀ p ∈ ps, ∀ x, I x → I (p x))
    {f g : Finset V → ℝ} (h : ∀ A : Finset V, (∀ x ∈ A, I x) → f A = g A) (A : Finset V) (hA : ∀ x ∈ A, I x) :
    run c ps f A = run c ps g A :=
  le_antisymm (run_mono_on hc ps hp (fun B hB => (h B hB).le) A hA)
    (run_mono_on hc ps hp (fun B hB => (h B hB).ge) A hA)

/-- A layer without gates does nothing. -/
theorem layerStep_id (c : ℝ) (f : Finset V → ℝ) (A : Finset V) : layerStep c (fun x => x) f A = f A := by
  have h : cf (fun x => x) A = ∅ := by
    unfold cf
    exact filter_eq_empty_iff.2 fun x hx h => h hx
  rw [step_eq, h]
  simp

end On

theorem faceDirs_nonneg (J : Finset (Fin D)) (σ : ℕ → Fin D × Fin 2) (a T : ℕ) : ∀ p ∈ faceDirs J σ a T,
    ∀ y : Fin D → ℤ, (∀ j ∈ J, 0 ≤ y j) → ∀ j ∈ J, 0 ≤ p y j := fun p hp y hy => by
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hp
  exact facePartner_nonneg _ _ hy

end StrongDesign.GridAdditive.Side

end
