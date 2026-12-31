import Misc.Designs.Sharpenings.GridWeakAdditive.FaceDefs
import Misc.Designs.Sharpenings.GridWeakAdditive.Reverse

/-!
# Boxes on the open grid near any number of sides

* `wt_box_eq`: the weight of a set in a box on the open grid is the weight of a set near the sides that the box comes
  close to.
* **`exists_class_bound`**: the weight over `P` periods, by the number of these sides.

The map `flip` of the model near the sides to the grid replaces the distance from a high side by the coordinate
(`map_layer`, `wt_map`).
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Side

open BlockEquilibration (eta)
open GridWeak (dg wt box slab cuts)
open StrongKDesign (brickPartner)
open TorusWeak (run ne hop Paired decayRate lift)

variable {q D L : ℕ} {σ : ℕ → Fin D × Fin 2}

/-! ## One coordinate -/

/-- The digit across the side at the distance `x` from it: near the low side `x`, near the high side `L - 1 - x`. -/
private def digit (L : ℕ) (h : Bool) (x : ℤ) : ℤ := if h then (L : ℤ) - 1 - x else x

/-- The parity in the half plane of a layer across the side: near the high side it changes by `L`. -/
private def par (L : ℕ) (h : Bool) (p : Fin 2) : Fin 2 :=
  if h then ⟨(p.1 + L) % 2, Nat.mod_lt _ (by norm_num)⟩ else p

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

private theorem halfStep_bound (p : Fin 2) (x : ℤ) : x - 1 ≤ halfStep p x ∧ halfStep p x ≤ x + 1 := by
  rw [halfStep_eq]
  split_ifs <;> omega

private theorem lineStep_bound (p : Fin 2) (x : ℤ) : x - 1 ≤ lineStep p x ∧ lineStep p x ≤ x + 1 := by
  unfold lineStep
  split_ifs <;> omega

/-! ## The map to the grid -/

/-- In each direction `k` with `h k = true` the coordinate `x` becomes `L - 1 - x`. -/
private def flip (L : ℕ) (h : Fin D → Bool) (v : Fin D → ℤ) : Fin D → ℤ := fun k => digit L (h k) (v k)

/-- The change of the parities: `L` modulo 2 at each high side. -/
private def sh (L : ℕ) (h : Fin D → Bool) (k : Fin D) : Fin 2 :=
  if h k then ⟨L % 2, Nat.mod_lt _ (by norm_num)⟩ else 0

private theorem add_sh (h : Fin D → Bool) (k : Fin D) (p : Fin 2) : p + sh L h k = par L (h k) p := by
  unfold sh par
  split
  · apply Fin.ext
    rw [Fin.val_add]
    exact Nat.add_mod_mod _ _ _
  · exact add_zero p

private theorem flip_flip (h : Fin D → Bool) (v : Fin D → ℤ) : flip L h (flip L h v) = v :=
  funext fun k => digit_digit (h k) (v k)

private theorem lift_proj_of [NeZero L] {w : Fin D → ℤ} (h : ∀ k, 0 ≤ w k ∧ w k < L) :
    lift (TorusWeak.proj L D w) = w :=
  funext fun k => (TorusWeak.dg_proj w k).trans (Int.emod_eq_of_lt (h k).1 (h k).2)

private theorem lift_flip [NeZero L] (h : Fin D → Bool) {v : Fin D → ℤ} (h1 : ∀ k, 0 ≤ v k ∧ v k + 1 < L) :
    lift (TorusWeak.proj L D (flip L h v)) = flip L h v :=
  lift_proj_of fun k => digit_mem (h k) (h1 k).1 (by have := (h1 k).2; omega)

/-- One layer: a gate goes to a gate, and a site without a gate to a site without a gate. -/
private theorem map_layer [NeZero L] {J : Finset (Fin D)} (h : Fin D → Bool) (i : Fin D) (p : Fin 2)
    {v : Fin D → ℤ} (h1 : ∀ k, 0 ≤ v k ∧ v k + 1 < L) (h2 : ∀ k, k ∉ J → 0 < v k) :
    TorusWeak.proj L D (flip L h (facePartner J i (par L (h i) p) v)) =
      opartner i p (TorusWeak.proj L D (flip L h v)) := by
  have hs : facePartner J i (par L (h i) p) v = Function.update v i (halfStep (par L (h i) p) (v i)) := by
    unfold facePartner
    split
    · rfl
    · rename_i hi
      have h3 := h2 i hi
      have h4 : ¬(par L (h i) p = 1 ∧ (v i = 0 ∨ v i = -1)) := by omega
      rw [halfStep, ite_eq_right h4]
  have hb : brickPartner i p (flip L h v) i =
      if digit L (h i) (v i) % 2 = (p.1 : ℤ) then digit L (h i) (v i) + 1 else digit L (h i) (v i) - 1 :=
    TorusWeak.partner_self i p (flip L h v)
  unfold opartner
  rw [lift_flip h h1, hs]
  rcases digit_step (h i) p (h1 i).1 (h1 i).2 hb with ⟨h3, h4, h5⟩ | ⟨h3, h4⟩
  · rw [ite_eq_left ⟨h3, h4⟩]
    refine congrArg _ (funext fun k => ?_)
    by_cases hk : k = i
    · subst hk
      rw [← h5]
      change digit L (h k) (Function.update v k _ k) = _
      rw [Function.update_self]
    · rw [TorusWeak.partner_of_ne i p _ hk]
      change digit L (h k) (Function.update v i _ k) = digit L (h k) (v k)
      rw [Function.update_of_ne hk]
  · rw [ite_eq_right h3, h4, Function.update_eq_self]

/-! ## The region that can be reached -/

/-- The sites on the inner side of the sides `J`, at most the distance `r` from `c` in each direction. -/
private def zone (J : Finset (Fin D)) (c : Fin D → ℤ) (r : ℕ) : Set (Fin D → ℤ) :=
  {v | ∀ k, (c k - r ≤ v k ∧ v k ≤ c k + r) ∧ (k ∈ J → 0 ≤ v k)}

private theorem zone_step {J : Finset (Fin D)} {c : Fin D → ℤ} {r : ℕ} (i : Fin D) (p : Fin 2) {v : Fin D → ℤ}
    (hv : v ∈ zone J c r) : v ∈ zone J c (r + 1) ∧ facePartner J i p v ∈ zone J c (r + 1) := by
  have hr : ((r + 1 : ℕ) : ℤ) = r + 1 := Nat.cast_succ r
  refine ⟨fun k => ⟨by have := (hv k).1; omega, (hv k).2⟩, fun k =>
    ⟨?_, facePartner_nonneg i p (fun j hj => (hv j).2 hj) k⟩⟩
  have h1 := (hv k).1
  by_cases hk : k = i
  · subst hk
    rw [facePartner_self]
    have h2 := halfStep_bound p (v k)
    have h3 := lineStep_bound p (v k)
    split <;> omega
  · rw [facePartner_of_ne J p v hk]
    omega

/-- The region stays inside the grid. -/
private theorem zone_in {J : Finset (Fin D)} {c : Fin D → ℤ} {r R : ℕ} (hr : r ≤ R) (hL : 2 * R + 2 ≤ L)
    (hc1 : ∀ k ∈ J, c k ≤ R) (hc2 : ∀ k, k ∉ J → R < c k ∧ c k + R + 1 < L) {v : Fin D → ℤ} (hv : v ∈ zone J c r) :
    (∀ k, 0 ≤ v k ∧ v k + 1 < L) ∧ ∀ k, k ∉ J → 0 < v k := by
  have h2 : ∀ k, k ∉ J → 0 < v k ∧ v k + 1 < L := fun k hk => by
    have h3 := (hv k).1
    have h4 := hc2 k hk
    omega
  refine ⟨fun k => ?_, fun k hk => (h2 k hk).1⟩
  by_cases hk : k ∈ J
  · have h3 := hv k
    have h4 := hc1 k hk
    have h5 := h3.2 hk
    omega
  · have h3 := h2 k hk
    omega

/-! ## The weight in a box -/

private theorem getElem_layer {α : Type} (g : ℕ → α) (a s t : ℕ) (ht : t < ((List.range' a s).map g).length) :
    ((List.range' a s).map g)[t] = g (a + t) := by
  simp only [List.getElem_map, List.getElem_range', one_mul]

/-- The weight on the grid of a set near `c`, where `c` is near the sides `J` and away from all others. -/
private theorem wt_map [NeZero L] {J : Finset (Fin D)} (h : Fin D → Bool) {c : Fin D → ℤ} {ρ a s R : ℕ}
    (hR : ρ + s ≤ R) (hL : 2 * R + 2 ≤ L) (hc1 : ∀ k ∈ J, c k ≤ R)
    (hc2 : ∀ k, k ∉ J → R < c k ∧ c k + R + 1 < L) {A : Finset (Fin (L ^ D))}
    (hA : ∀ x ∈ A, ∀ k, c k - ρ ≤ flip L h (lift x) k ∧ flip L h (lift x) k ≤ c k + ρ) :
    InFace J (A.image fun x => flip L h (lift x)) ∧ wt (q : ℝ) (slab L D σ a s) A =
      run (hop q) (faceDirs J (shiftOrder (sh L h) σ) a s) ne (A.image fun x => flip L h (lift x)) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin D → ℤ) → Fin (L ^ D), ∀ v, φ v = TorusWeak.proj L D (flip L h v) := ⟨_, fun _ => rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : Finset (Fin D → ℤ), A' = A.image fun x => flip L h (lift x) := ⟨_, rfl⟩
  rw [← hA']
  have hAA : A'.image φ = A := by
    rw [hA', image_image]
    refine (image_congr fun x _ => ?_).trans image_id
    change φ (flip L h (lift x)) = x
    rw [hφ, flip_flip, TorusWeak.proj_lift]
  have hreg : ∀ v ∈ A', v ∈ zone J c (ρ + 0) := fun v hv k => by
    rw [hA'] at hv
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
    exact ⟨hA x hx k, fun _ => (digit_mem (h k) (Int.natCast_nonneg _) (by exact_mod_cast GridWeak.dg_lt x k)).1⟩
  have hne : (fun B : Finset (Fin D → ℤ) => if B.image φ = ∅ then (0 : ℝ) else 1) = ne := by
    funext B
    simp [ne, image_eq_empty]
  have hlen : (faceDirs J (shiftOrder (sh L h) σ) a s).length = s := length_faceDirs _ _ _ _
  have hd : ∀ (t : ℕ) (ht : t < (faceDirs J (shiftOrder (sh L h) σ) a s).length),
      (faceDirs J (shiftOrder (sh L h) σ) a s)[t] =
        facePartner J (σ (a + t)).1 (par L (h (σ (a + t)).1) (σ (a + t)).2) := fun t ht => by
    rw [← add_sh]
    exact getElem_layer (fun t => facePartner J (shiftOrder (sh L h) σ t).1 (shiftOrder (sh L h) σ t).2) a s t ht
  have key := TorusWeak.run_image (c := hop q) φ (faceDirs J (shiftOrder (sh L h) σ) a s)
    ((List.range' a s).map fun t => opartner (L := L) (σ t).1 (σ t).2)
    (by rw [hlen, List.length_map, List.length_range']) (fun t => zone J c (ρ + t))
    (fun t ht v hv => by
      rw [hd t ht]
      exact zone_step _ _ hv)
    (fun v hv w hw e => by
      rw [hlen] at hv hw
      have h1 := (zone_in hR hL hc1 hc2 hv).1
      have h2 := (zone_in hR hL hc1 hc2 hw).1
      rw [hφ, hφ] at e
      rw [← flip_flip (L := L) h v, ← lift_flip h h1, e, lift_flip h h2, flip_flip])
    (fun t ht ht' v hv => by
      rw [hlen] at ht
      obtain ⟨h1, h2⟩ := zone_in (by omega) hL hc1 hc2 hv
      rw [hd t, getElem_layer (fun t => opartner (L := L) (σ t).1 (σ t).2) a s t ht', hφ, hφ]
      exact map_layer h _ _ h1 h2)
    (fun B => if B = ∅ then (0 : ℝ) else 1) (A := A') (fun v hv => hreg v (mem_coe.1 hv))
  rw [hne, hAA] at key
  exact ⟨fun v hv k hk => (hreg v hv k).2 hk, (congrFun (schedAct_slab a s _) A).trans key⟩

/-- In each direction with a side the coordinate becomes the distance from the side. At a high side the parities change
if `L` is odd. -/
theorem wt_box_eq (hσ : Paired D σ) (z : Fin (L ^ D)) {ρ a P R : ℕ} (hR : ρ + 2 * D * P ≤ R) (hL : 2 * R + 2 ≤ L)
    {A : Finset (Fin (L ^ D))} (hA : A ⊆ box z ρ) : ∃ (s : Fin D → Fin 2) (A' : Finset (Fin D → ℤ)),
      InFace (cuts z R) A' ∧ wt (q : ℝ) (slab L D σ (2 * D * a) (2 * D * P)) A =
        run (hop q) (faceDirs (cuts z R) (shiftOrder s σ) 0 (2 * D * P)) ne A' := by
  have : NeZero L := ⟨by omega⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin D → Bool, ∀ k, h k = decide (L ≤ dg z k + R + 1) := ⟨_, fun _ => rfl⟩
  have hcut : ∀ k, k ∈ cuts z R ↔ dg z k ≤ R ∨ L ≤ dg z k + R + 1 := fun k =>
    ⟨fun hk => (mem_filter.1 hk).2, fun hk => mem_filter.2 ⟨mem_univ k, hk⟩⟩
  have hf : ∀ (x : Fin (L ^ D)) (k : Fin D), (L ≤ dg z k + R + 1 ∧ flip L h (lift x) k = (L : ℤ) - 1 - dg x k) ∨
      (¬L ≤ dg z k + R + 1 ∧ flip L h (lift x) k = dg x k) := fun x k => by
    by_cases hk : L ≤ dg z k + R + 1
    · refine Or.inl ⟨hk, ?_⟩
      change digit L (h k) (dg x k) = _
      rw [hh, decide_eq_true hk]
      rfl
    · refine Or.inr ⟨hk, ?_⟩
      change digit L (h k) (dg x k) = _
      rw [hh, decide_eq_false hk]
      rfl
  have key := wt_map (q := q) (σ := σ) (J := cuts z R) h (c := flip L h (lift z)) (a := 2 * D * a) (A := A) hR hL
    (fun k hk => by
      have h1 := (hcut k).1 hk
      have h2 := hf z k
      omega)
    (fun k hk => by
      have h1 : ¬(dg z k ≤ R ∨ L ≤ dg z k + R + 1) := fun h1 => hk ((hcut k).2 h1)
      have h2 := hf z k
      omega)
    (fun x hx k => by
      have h1 := GridWeak.mem_box.1 (hA hx) k
      have h2 := hf z k
      have h3 := hf x k
      omega)
  refine ⟨sh L h, _, key.1, ?_⟩
  rw [key.2, faceDirs_period _ (paired_shiftOrder _ hσ)]

/-! ## The bound by the number of sides -/

/-- Fewer than `D` sides, for one order of the layers. -/
private theorem exists_face_const (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) {β : ℝ} (hβ : decayRate q σ < β)
    (hF : FaceBound q D β) (s : Fin D → Fin 2) (J : Finset (Fin D)) : ∃ C : ℝ, 0 ≤ C ∧ (J.card ≠ D →
      ∀ (P : ℕ) (A : Finset (Fin D → ℤ)), InFace J A →
        run (hop q) (faceDirs J (shiftOrder s σ) 0 (2 * D * P)) ne A ≤ C * β ^ (2 * (D - J.card) * P)) := by
  have hs := paired_shiftOrder s hσ
  by_cases hJ : J.card = D
  · exact ⟨0, le_rfl, fun h => absurd hJ h⟩
  have hJD : J.card < D := lt_of_le_of_ne ((card_le_univ J).trans_eq (Fintype.card_fin D)) hJ
  rcases J.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨C, hC, h⟩ := TorusWeak.exists_sup_le hq hD hs (β := β) (by rwa [decayRate_eq_of_paired hs hσ])
    refine ⟨C, hC.le, fun _ P A _ => ?_⟩
    rw [faceDirs_empty, ← TorusWeak.setWeight_eq, card_empty, Nat.sub_zero]
    exact (TorusWeak.setWeight_le_sup hq _ _ A).trans (h _)
  · obtain ⟨C, hC, h⟩ := hF _ hs J hne hJD
    refine ⟨C, hC.le, fun _ P A hA => ?_⟩
    rw [pow_mul]
    exact h P A hA

/-- A side in every direction: at least one conflict for each pair of layers. -/
private theorem wt_corner_le (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) (z : Fin (L ^ D)) {ρ a P R : ℕ}
    (hR : ρ + 2 * D * P ≤ R) (hL : 2 * R + 2 ≤ L) {A : Finset (Fin (L ^ D))} (hA : A ⊆ box z ρ) :
    wt (q : ℝ) (slab L D σ (2 * D * a) (2 * D * P)) A ≤ eta q ^ (D * P) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · rw [Nat.mul_zero, Nat.mul_zero, pow_zero]
    change (if A = ∅ then (0 : ℝ) else 1) ≤ 1
    split_ifs
    exacts [zero_le_one, le_rfl]
  · have h1 : 2 * D ≤ 2 * D * P := Nat.le_mul_of_pos_right _ hP
    rw [Nat.mul_assoc 2 D P] at hR h1 ⊢
    rw [Nat.mul_assoc 2 D a]
    exact (GridWeak.wt_le_mwt hq1 _ A).trans
      (GridWeak.mwt_blocks_any hq1 hD hσ.brick hσ.pair z (by omega) hL (D * P) (D * a) ρ A hA hR)

/-- **The weight by the number of sides near the box**: `C β ^ (2 (D - m) P)` near `m < D` sides, and `eta q ^ (D P)`
in a corner. -/
theorem exists_class_bound (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) {β : ℝ} (hβ : decayRate q σ < β)
    (hF : FaceBound q D β) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (L a P ρ R : ℕ) (z : Fin (L ^ D)) (A : Finset (Fin (L ^ D))),
      ρ + 2 * D * P ≤ R → 2 * R + 2 ≤ L → A ⊆ box z ρ → wt (q : ℝ) (slab L D σ (2 * D * a) (2 * D * P)) A ≤
        if (cuts z R).card = D then eta q ^ (D * P) else C * β ^ (2 * (D - (cuts z R).card) * P) := by
  have hβ0 : 0 < β := (TorusWeak.decayRate_pos hq hD hσ).trans hβ
  choose C hC h using exists_face_const hq hD hσ hβ hF
  have hK : ∀ s J, C s J ≤ 1 + ∑ s, ∑ J, C s J := fun s J => by
    have h1 : C s J ≤ ∑ J, C s J := single_le_sum (fun J _ => hC s J) (mem_univ J)
    have h2 : ∑ J, C s J ≤ ∑ s, ∑ J, C s J :=
      single_le_sum (f := fun s => ∑ J, C s J) (fun s _ => sum_nonneg fun J _ => hC s J) (mem_univ s)
    linarith only [h1, h2]
  refine ⟨1 + ∑ s, ∑ J, C s J, le_add_of_nonneg_right (sum_nonneg fun s _ => sum_nonneg fun J _ => hC s J),
    fun L a P ρ R z A hR hL hA => ?_⟩
  split_ifs with hc
  · exact wt_corner_le hq hD hσ z hR hL hA
  · obtain ⟨s, A', h1, h2⟩ := wt_box_eq (q := q) (a := a) hσ z hR hL hA
    rw [h2]
    exact (h s _ hc P A' h1).trans (mul_le_mul_of_nonneg_right (hK s _) (pow_nonneg hβ0.le _))

end StrongDesign.GridAdditive.Side

end
