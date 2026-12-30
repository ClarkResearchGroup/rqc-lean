import Misc.Designs.Sharpenings.TorusWeakRel.TorusMap
import Misc.Designs.Sharpenings.TorusWeakRel.Rate
import Designs.Graphs.GridDBrick

/-!
# Brickwork in reversed order

Read backwards, whole periods of brickwork are brickwork with another order of the layers, `revOrder σ`. It satisfies
the same conditions as `σ`. All orders that satisfy them have the same weights and the same decay rate, because the
infinite grid has symmetries that carry one order into the other.

* `paired_revOrder`: the reversed order has the two layers of each direction next to each other.
* `schedAct_slab_reverse`, `schedAct_tslab_reverse`: the gates in reversed order, on the open and on the periodic grid.
* `supWeight_eq_of_paired`, `decayRate_eq_of_paired`: the rate does not depend on the order.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive

open GridWeak (slab order_ne)
open TorusWeak (Paired tslab supWeight decayRate)
open StrongDesign.WeakRelativeLower (gateAct schedAct)
open StrongKDesign (brickPartner setWeight torusLayer)
open StrongDesign.TorusWeak (dirs run ne hop setWeight_eq run_image length_dirs torusLayer_pairwise torusLayer_partner)
open BlockEquilibration (Crosses pullback relabel)

variable {q L D : ℕ} {σ τ : ℕ → Fin D × Fin 2}

/-- The order of the layers of brickwork read backwards from the end of a period. -/
def revOrder (σ : ℕ → Fin D × Fin 2) (t : ℕ) : Fin D × Fin 2 := σ (2 * D - 1 - t % (2 * D))

theorem paired_revOrder (hσ : Paired D σ) : Paired D (revOrder σ) := by
  have hD : ∀ t : ℕ, 0 < D := fun _ => Fin.pos (σ 0).1
  refine ⟨⟨fun t => ?_, fun a => ?_⟩, fun s => ?_⟩
  · unfold revOrder
    rw [Nat.add_mod_right]
  · obtain ⟨t, ht, h⟩ := hσ.brick.2 a
    refine ⟨2 * D - 1 - t, by omega, ?_⟩
    unfold revOrder
    rw [Nat.mod_eq_of_lt (by omega : 2 * D - 1 - t < 2 * D), show 2 * D - 1 - (2 * D - 1 - t) = t by omega]
    exact h
  · have hr := Nat.mod_lt s (hD 0)
    have h0 : (2 * s) % (2 * D) = 2 * (s % D) := Nat.mul_mod_mul_left 2 s D
    have h1 : (2 * s + 1) % (2 * D) = 2 * (s % D) + 1 := by
      rw [Nat.add_mod, h0, Nat.mod_eq_of_lt (by omega : 1 < 2 * D), Nat.mod_eq_of_lt (by omega)]
    unfold revOrder
    rw [h0, h1, show 2 * D - 1 - (2 * (s % D) + 1) = 2 * (D - 1 - s % D) by omega,
      show 2 * D - 1 - 2 * (s % D) = 2 * (D - 1 - s % D) + 1 by omega]
    exact (hσ.pair _).symm

/-! ## Reversed lists of gates -/

private theorem mem_pullback' {n : ℕ} (A : Finset (Fin n)) (u v x : Fin n) :
    x ∈ pullback A u v ↔ (if x = u then v else x) ∈ A := by
  simp [pullback, relabel, Function.update_apply]

/-- Gates with disjoint supports commute. -/
private theorem gateAct_comm {n : ℕ} (r : ℝ) {e e' : Edge n} (h : GateDisjoint e e') (F : Finset (Fin n) → ℝ) :
    gateAct r e (gateAct r e' F) = gateAct r e' (gateAct r e F) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc : ∀ (A : Finset (Fin n)) (a b u v : Fin n), a ≠ u → b ≠ u →
      (Crosses (pullback A u v) (a, b) ↔ Crosses A (a, b)) := fun A a b u v ha hb => by
    simp only [Crosses, mem_pullback', ite_eq_right ha, ite_eq_right hb]
  have hp : ∀ (A : Finset (Fin n)) (a b u v : Fin n), a ≠ u → a ≠ v → b ≠ u → b ≠ v →
      pullback (pullback A a b) u v = pullback (pullback A u v) a b := fun A a b u v hau hav hbu hbv => by
    ext x
    simp only [mem_pullback']
    refine iff_of_eq (congrArg (· ∈ A) ?_)
    by_cases hxa : x = a
    · have hxu : x ≠ u := hxa ▸ hau
      simp only [ite_eq_right hxu, ite_eq_left hxa, ite_eq_right hbu]
    · by_cases hxu : x = u
      · simp only [ite_eq_left hxu, ite_eq_right hxa, ite_eq_right hav.symm]
      · simp only [ite_eq_right hxu, ite_eq_right hxa]
  funext A
  unfold gateAct
  simp only [hc A _ _ _ _ h1 h3, hc A _ _ _ _ h2 h4, hc A _ _ _ _ h1.symm h2.symm, hc A _ _ _ _ h3.symm h4.symm]
  rw [hp A _ _ _ _ h1 h2 h3 h4, hp A _ _ _ _ h2 h1 h4 h3, hp A _ _ _ _ h3 h4 h1 h2,
    hp A _ _ _ _ h4 h3 h2 h1]
  ring

/-- A layer of disjoint gates acts in the same way in either order. -/
private theorem schedAct_reverse_of_pairwise {n : ℕ} (r : ℝ) {G : List (Edge n)} (hG : G.Pairwise GateDisjoint)
    (F : Finset (Fin n) → ℝ) : schedAct r G.reverse F = schedAct r G F := by
  refine (List.reverse_perm G).foldr_eq' (fun e he e' he' z => ?_) F
  rcases eq_or_ne e e' with h | h
  · rw [h]
  · have hsym : Std.Symm (GateDisjoint (n := n)) :=
      ⟨fun _ _ d => ⟨d.1.symm, d.2.2.1.symm, d.2.1.symm, d.2.2.2.symm⟩⟩
    exact gateAct_comm r (hG.forall (List.mem_reverse.1 he') (List.mem_reverse.1 he) h.symm) z

private theorem schedAct_append' {n : ℕ} (r : ℝ) (G H : List (Edge n)) (F : Finset (Fin n) → ℝ) :
    schedAct r (G ++ H) F = schedAct r G (schedAct r H F) := List.foldr_append

private theorem schedAct_flatMap_reverse {n : ℕ} (r : ℝ) (lay : ℕ → List (Edge n))
    (h : ∀ t, (lay t).Pairwise GateDisjoint) (l : List ℕ) (F : Finset (Fin n) → ℝ) :
    schedAct r (l.flatMap fun t => (lay t).reverse) F = schedAct r (l.flatMap lay) F := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, schedAct_append', schedAct_append', ih,
      schedAct_reverse_of_pairwise r (h t)]

/-- The layers of a whole number of periods, read backwards. -/
private theorem order_reverse (hσ : IsBrickOrder D σ) {P t : ℕ} (ht : t < 2 * D * P) :
    σ (2 * D * P - 1 - t) = revOrder σ t := by
  have hD : 0 < 2 * D := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.zero_mul] at ht
    exact Nat.not_lt_zero _ ht
  have hr := Nat.mod_lt t hD
  have hk : t / (2 * D) < P := Nat.div_lt_of_lt_mul ht
  have hsum : 2 * D * P - 1 - t = (2 * D - 1 - t % (2 * D)) + 2 * D * (P - 1 - t / (2 * D)) := by
    have h1 := Nat.div_add_mod t (2 * D)
    have h2 : 2 * D * P = 2 * D * (P - 1 - t / (2 * D)) + 2 * D * (t / (2 * D)) + 2 * D := by
      conv_lhs => rw [show P = (P - 1 - t / (2 * D)) + t / (2 * D) + 1 by omega]
      ring
    omega
  rw [hsum, GridDBrick.order_periodic hσ]
  rfl

private theorem schedAct_reverse_layers {n : ℕ} (r : ℝ) (hσ : IsBrickOrder D σ) (lay : Fin D × Fin 2 → List (Edge n))
    (h : ∀ a, (lay a).Pairwise GateDisjoint) (P : ℕ) (F : Finset (Fin n) → ℝ) :
    schedAct r ((List.range' 0 (2 * D * P)).flatMap fun t => lay (σ t)).reverse F =
      schedAct r ((List.range' 0 (2 * D * P)).flatMap fun t => lay (revOrder σ t)) F := by
  have e : ((List.range' 0 (2 * D * P)).flatMap fun t => lay (σ t)).reverse =
      (List.range' 0 (2 * D * P)).flatMap fun t => (lay (revOrder σ t)).reverse := by
    rw [List.reverse_flatMap, List.reverse_range', List.flatMap_map, ← List.range_eq_range']
    refine List.flatMap_congr fun t ht => ?_
    simp only [Function.comp_apply, Nat.zero_add]
    rw [order_reverse hσ (List.mem_range.1 ht)]
  rw [e]
  exact schedAct_flatMap_reverse r _ (fun t => h _) _ F

theorem schedAct_slab_reverse (hσ : Paired D σ) (P : ℕ) (f : Finset (Fin (L ^ D)) → ℝ) (A : Finset (Fin (L ^ D))) :
    schedAct (q : ℝ) (slab L D σ 0 (2 * D * P)).reverse f A =
      schedAct (q : ℝ) (slab L D (revOrder σ) 0 (2 * D * P)) f A :=
  congrFun (schedAct_reverse_layers (q : ℝ) hσ.brick (fun a => brickLayer L D a.1 a.2)
    (fun _ => GridDBrick.brickLayer_pairwise _ _) P f) A

theorem schedAct_tslab_reverse [NeZero L] (hL : Even L) (hσ : Paired D σ) (P : ℕ) (f : Finset (Fin (L ^ D)) → ℝ)
    (A : Finset (Fin (L ^ D))) : schedAct (q : ℝ) (tslab L D σ 0 (2 * D * P)).reverse f A =
      schedAct (q : ℝ) (tslab L D (revOrder σ) 0 (2 * D * P)) f A :=
  congrFun (schedAct_reverse_layers (q : ℝ) hσ.brick (fun a => torusLayer L D a.1 a.2)
    (fun _ => torusLayer_pairwise hL _ _) P f) A

/-! ## Symmetries of the infinite grid -/

/-- The direction of the `s`-th pair of layers runs through all directions. -/
private theorem bijective_dir (hσ : Paired D σ) : Function.Bijective fun s : Fin D => (σ (2 * s.1)).1 := by
  refine Finite.injective_iff_bijective.1 fun s s' h => ?_
  have hbij : Function.Bijective fun t : Fin (2 * D) => σ t.1 :=
    (Fintype.bijective_iff_surjective_and_card _).2
      ⟨fun a => (hσ.brick.2 a).elim fun t ht => ⟨⟨t, ht.1⟩, ht.2⟩, by simp [mul_comm]⟩
  have hs := s.2
  have hs' := s'.2
  have hne : (σ (2 * s'.1 + 1)).2 ≠ (σ (2 * s'.1)).2 := fun h2 =>
    order_ne hσ.brick (2 * s'.1) one_pos (by omega) (Prod.ext (hσ.pair s'.1) h2)
  have key : ∀ t (ht : t < 2 * D), σ (2 * s.1) = σ t → 2 * s.1 = t := fun t ht e =>
    congrArg Fin.val (hbij.1 (a₁ := ⟨2 * s.1, by omega⟩) (a₂ := ⟨t, ht⟩) e)
  have h' : (σ (2 * s.1)).1 = (σ (2 * s'.1)).1 := h
  apply Fin.ext
  by_cases hp : (σ (2 * s.1)).2 = (σ (2 * s'.1)).2
  · have := key (2 * s'.1) (by omega) (Prod.ext h' hp)
    omega
  · have hp' : (σ (2 * s.1)).2 = (σ (2 * s'.1 + 1)).2 := by omega
    have := key (2 * s'.1 + 1) (by omega) (Prod.ext (h'.trans (hσ.pair s'.1).symm) hp')
    omega

/-- A permutation of the directions with shifts by at most one carries the layers of one order into the other. -/
private theorem exists_intertwine (hσ : Paired D σ) (hτ : Paired D τ) :
    ∃ φ : (Fin D → ℤ) ≃ (Fin D → ℤ), ∀ t x,
      φ (brickPartner (σ t).1 (σ t).2 x) = brickPartner (τ t).1 (τ t).2 (φ x) := by
  obtain ⟨eσ, heσ⟩ : ∃ e : Fin D ≃ Fin D, ∀ s, e s = (σ (2 * s.1)).1 :=
    ⟨Equiv.ofBijective _ (bijective_dir hσ), fun _ => rfl⟩
  obtain ⟨eτ, heτ⟩ : ∃ e : Fin D ≃ Fin D, ∀ s, e s = (τ (2 * s.1)).1 :=
    ⟨Equiv.ofBijective _ (bijective_dir hτ), fun _ => rfl⟩
  obtain ⟨π, hπ⟩ : ∃ π : Fin D ≃ Fin D, π = eσ.symm.trans eτ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin D → ℤ, ∀ s, δ s = if (σ (2 * s.1)).2 = (τ (2 * s.1)).2 then 0 else 1 :=
    ⟨_, fun _ => rfl⟩
  let φ : (Fin D → ℤ) ≃ (Fin D → ℤ) :=
    (Equiv.arrowCongr π (Equiv.refl ℤ)).trans (Equiv.addRight fun j => δ (eτ.symm j))
  have hφ : ∀ x j, φ x j = x (π.symm j) + δ (eτ.symm j) := fun _ _ => rfl
  refine ⟨φ, fun t x => ?_⟩
  have hD : 0 < 2 * D := by
    have := Fin.pos (σ 0).1
    omega
  have hm := Nat.mod_lt t hD
  obtain ⟨s, hs⟩ : ∃ s : Fin D, s.1 = t % (2 * D) / 2 := ⟨⟨t % (2 * D) / 2, by omega⟩, rfl⟩
  have hred : ∀ ρ : ℕ → Fin D × Fin 2, Paired D ρ → ρ t = ρ (t % (2 * D)) := fun ρ hρ => by
    conv_lhs => rw [← Nat.mod_add_div t (2 * D)]
    exact GridDBrick.order_periodic hρ.brick _ _
  have hblock : ∀ ρ : ℕ → Fin D × Fin 2, Paired D ρ →
      (ρ t).1 = (ρ (2 * s.1)).1 ∧ (ρ t).2.1 = ((ρ (2 * s.1)).2.1 + t % (2 * D) % 2) % 2 := fun ρ hρ => by
    have h2 := (ρ (2 * s.1)).2.2
    rcases Nat.mod_two_eq_zero_or_one (t % (2 * D)) with h | h
    · have e : ρ t = ρ (2 * s.1) := (hred ρ hρ).trans (congrArg ρ (by omega))
      rw [e, h]
      exact ⟨rfl, by omega⟩
    · have e : ρ t = ρ (2 * s.1 + 1) := (hred ρ hρ).trans (congrArg ρ (by omega))
      have hs' := s.2
      have hne : (ρ (2 * s.1 + 1)).2 ≠ (ρ (2 * s.1)).2 := fun h3 =>
        order_ne hρ.brick (2 * s.1) one_pos (by omega) (Prod.ext (hρ.pair s.1) h3)
      have h4 := (ρ (2 * s.1 + 1)).2.2
      rw [e, h]
      exact ⟨hρ.pair s.1, by omega⟩
  obtain ⟨hσ1, hσ2⟩ := hblock σ hσ
  obtain ⟨hτ1, hτ2⟩ := hblock τ hτ
  have hi : (σ t).1 = eσ s := hσ1.trans (heσ s).symm
  have hk : (τ t).1 = π (σ t).1 := by
    rw [hi, hπ, Equiv.trans_apply, Equiv.symm_apply_apply, heτ]
    exact hτ1
  have hsk : eτ.symm (π (σ t).1) = s := by
    rw [← hk, Equiv.symm_apply_eq, heτ]
    exact hτ1
  have hpar : ((τ t).2.1 : ℤ) = (((σ t).2.1 : ℤ) + δ s) % 2 := by
    have h1 := (σ (2 * s.1)).2.2
    have h2 := (τ (2 * s.1)).2.2
    rw [hδ]
    split
    · rename_i h
      rw [h] at hσ2
      omega
    · rename_i h
      have h3 : (σ (2 * s.1)).2.1 ≠ (τ (2 * s.1)).2.1 := fun h' => h (Fin.ext h')
      omega
  have hδ01 : δ s = 0 ∨ δ s = 1 := by
    rw [hδ]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  funext j
  rw [hk]
  by_cases hj : j = π (σ t).1
  · rw [hj, hφ, Equiv.symm_apply_apply, hsk, StrongDesign.TorusWeak.partner_self,
      StrongDesign.TorusWeak.partner_self, hφ, Equiv.symm_apply_apply, hsk]
    have h1 := (σ t).2.2
    by_cases hc : x (σ t).1 % 2 = ((σ t).2.1 : ℤ)
    · have hc' : (x (σ t).1 + δ s) % 2 = ((τ t).2.1 : ℤ) := by omega
      rw [ite_eq_left hc, ite_eq_left hc']
      ring
    · have hc' : ¬(x (σ t).1 + δ s) % 2 = ((τ t).2.1 : ℤ) := by omega
      rw [ite_eq_right hc, ite_eq_right hc']
      ring
  · have hj' : π.symm j ≠ (σ t).1 := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
    rw [StrongDesign.TorusWeak.partner_of_ne _ _ _ hj, hφ, hφ, StrongDesign.TorusWeak.partner_of_ne _ _ _ hj']

/-- **The weights do not depend on the order of the layers.** -/
theorem supWeight_eq_of_paired (hσ : Paired D σ) (hτ : Paired D τ) (T : ℕ) : supWeight q σ T = supWeight q τ T := by
  obtain ⟨φ, hφ⟩ := exists_intertwine hσ hτ
  have key : ∀ A : Finset (Fin D → ℤ), setWeight q τ T (A.image φ) = setWeight q σ T A := fun A => by
    have hne : (fun B : Finset (Fin D → ℤ) => ne (B.image φ)) = ne := by
      funext B
      simp [ne, image_eq_empty]
    have hget : ∀ (ρ : ℕ → Fin D × Fin 2) (t : ℕ) (ht : t < (dirs ρ 0 T).length),
        (dirs ρ 0 T)[t] = brickPartner (ρ t).1 (ρ t).2 := fun ρ t ht => by
      simp only [dirs, List.getElem_map, List.getElem_range', one_mul, Nat.zero_add]
    have h := run_image (c := hop q) φ (dirs σ 0 T) (dirs τ 0 T) (by rw [length_dirs, length_dirs])
      (fun _ => Set.univ) (fun _ _ _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩) φ.injective.injOn
      (fun t ht ht' x _ => by rw [hget σ t ht, hget τ t ht']; exact hφ t x) ne (A := A) (Set.subset_univ _)
    rw [hne] at h
    rw [setWeight_eq, setWeight_eq]
    exact h
  have hsurj : Function.Surjective fun A : Finset (Fin D → ℤ) => A.image φ := fun B =>
    ⟨B.image φ.symm, by simp [image_image]⟩
  exact hsurj.iSup_congr _ key

theorem decayRate_eq_of_paired (hσ : Paired D σ) (hτ : Paired D τ) : decayRate q σ = decayRate q τ := by
  unfold decayRate
  simp only [supWeight_eq_of_paired hσ hτ]

end StrongDesign.GridAdditive

end
