import Designs.LowerBounds.RelativeDepth.Proof
import Misc.Designs.Sharpenings.GridSpeed.Particle
import Misc.Designs.Sharpenings.GridWeak.Conflicts

/-!
# The gates at a corner of the grid

A layer of type `(i, 1)` has no gate at the corner whose coordinates are all `0`. So this site has a gate in only half
of the layers.
-/

open Finset

noncomputable section

namespace StrongDesign.GridBounds

open StrongDesign (brickLayer brickwork IsBrickOrder)
open StrongKDesign (siteGates)
open GridWeak (dg)

variable {L D : ℕ}

theorem exists_corner (hL : 1 ≤ L) : ∃ u : Fin (L ^ D), ∀ i, dg u i = 0 :=
  ⟨finFunctionFinEquiv fun _ : Fin D => (⟨0, by omega⟩ : Fin L),
    fun i => GridWeak.dg_equiv (fun _ : Fin D => (⟨0, by omega⟩ : Fin L)) i⟩

/-- A layer of type `(i, 1)` has no gate at the corner, and a layer of type `(i, 0)` at most one. -/
theorem siteGates_corner_layer {u : Fin (L ^ D)} (hu : ∀ i, dg u i = 0) (i : Fin D) (p : Fin 2) :
    siteGates u (brickLayer L D i p) ≤ if p = 0 then 1 else 0 := by
  split_ifs with hp
  · exact StrongKDesign.siteGates_le_one u (GridDBrick.brickLayer_pairwise i p)
  · have hp1 : p.1 = 1 := (by decide : ∀ r : Fin 2, r ≠ 0 → r.1 = 1) p hp
    have h0 : siteGates u (brickLayer L D i p) = 0 := by
      refine List.countP_eq_zero.2 fun e he => ?_
      obtain ⟨h1, h2, h3⟩ := GridWeak.of_gate he
      rw [decide_eq_true_eq]
      rintro (h | h)
      · rw [h, hu i] at h1
        omega
      · have h4 := hu i
        rw [← h, h3, GridWeak.dg_st_self _ _ h2] at h4
        omega
    exact h0.le

/-- The number of gates at the corner is at most the number of layers of parity `0`. -/
theorem siteGates_corner_le_count {u : Fin (L ^ D)} (hu : ∀ i, dg u i = 0) (σ : ℕ → Fin D × Fin 2) (T : ℕ) :
    siteGates u (brickwork L D T σ) ≤ Nat.count (fun t => (σ t).2 = 0) T := by
  induction T with
  | zero => simp [brickwork, siteGates]
  | succ T ih =>
    have h : siteGates u (brickwork L D (T + 1) σ) =
        siteGates u (brickwork L D T σ) + siteGates u (brickLayer L D (σ T).1 (σ T).2) := by
      unfold brickwork
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact List.countP_append
    have h2 := siteGates_corner_layer hu (σ T).1 (σ T).2
    rw [h, Nat.count_succ]
    exact Nat.add_le_add ih h2

/-- A period has at most `D` layers of parity `0`. -/
theorem count_parity_add_period_le {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (s : ℕ) :
    Nat.count (fun t => (σ t).2 = 0) (s + 2 * D) ≤ Nat.count (fun t => (σ t).2 = 0) s + D := by
  have key : ∀ S : Finset ℕ, (∀ k ∈ S, k < 2 * D ∧ (σ (s + k)).2 = 0) → S.card ≤ D := by
    intro S hS
    have hinj : Set.InjOn (fun k => (σ (s + k)).1) (S : Set ℕ) := by
      intro k hk l hl hkl
      have hk' := hS k (Finset.mem_coe.1 hk)
      have hl' := hS l (Finset.mem_coe.1 hl)
      have h3 : σ (s + k) = σ (s + l) := Prod.ext hkl (hk'.2.trans hl'.2.symm)
      exact GridSpeed.layer_injOn hσ s (Finset.mem_coe.2 (Finset.mem_range.2 hk'.1))
        (Finset.mem_coe.2 (Finset.mem_range.2 hl'.1)) h3
    calc S.card = (S.image fun k => (σ (s + k)).1).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin D)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = D := by rw [Finset.card_univ, Fintype.card_fin]
  rw [Nat.count_add]
  refine Nat.add_le_add_left ?_ _
  rw [Nat.count_eq_card_filter_range]
  refine key _ fun k hk => ?_
  rw [Finset.mem_filter, Finset.mem_range] at hk
  exact hk

/-- At most half of the layers have parity `0`, up to one period. -/
theorem two_mul_count_parity_le {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (T : ℕ) :
    2 * Nat.count (fun t => (σ t).2 = 0) T ≤ T + 2 * D := by
  have hD : 0 < D := Fin.pos (σ 0).1
  induction T using Nat.strong_induction_on with
  | _ T ih =>
    by_cases h : T < 2 * D
    · have h1 : Nat.count (fun t => (σ t).2 = 0) T ≤ Nat.count (fun t => (σ t).2 = 0) (0 + 2 * D) :=
        Nat.count_monotone _ (by omega)
      have h2 := count_parity_add_period_le hσ 0
      have h3 : Nat.count (fun t => (σ t).2 = 0) 0 = 0 := Nat.count_zero _
      omega
    · obtain ⟨s, rfl⟩ : ∃ s, T = s + 2 * D := ⟨T - 2 * D, by omega⟩
      have h1 := ih s (by omega)
      have h2 := count_parity_add_period_le hσ s
      omega

/-- The corner has a gate in at most half of the layers, up to one period. -/
theorem two_mul_siteGates_corner_le {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (T : ℕ) {u : Fin (L ^ D)}
    (hu : ∀ i, dg u i = 0) : 2 * siteGates u (brickwork L D T σ) ≤ T + 2 * D := by
  have h1 := siteGates_corner_le_count hu σ T
  have h2 := two_mul_count_parity_le hσ T
  omega

end StrongDesign.GridBounds

end
