import Misc.Designs.Sharpenings.GridWeakAdditive.StripEnds
import Misc.Designs.Sharpenings.GridWeakAdditive.StripValues

/-!
# The first layer of a block on the strip

Let `t` bound the total weight of the sets with a conflict in the second layer of a block of direction `i`, and let the
sets that are closed under the first layer have at most the total weight `T` and the weight `ω` of the nonempty sets.
`K` is the number of conflicts in the first layer.

* **`closed_tot_le`**: a nonempty set that is closed under the first layer has at most the total weight `t²`.
* `open_pair_le`: a set with a gate of the first layer and with conflicts, factor `(2 c) ^ K`.
* `open_none_le`: a set without such a gate. Exactly one outcome of the first layer is empty.
* **`tot_le`**: every nonempty set has at most the total weight `oneStep c t`.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Strip

open TorusWeak (cf mem_cf)

variable {D : ℕ} {c t T ω : ℝ} {i : Fin D} {p : Fin 2} {l : List (Fin D × Fin 2)} {X : Finset (Site D)}

/-- **The total weight of a set that is closed under the first layer.** -/
theorem closed_tot_le (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (hi : Fresh i l)
    (ht : ∀ Y : Finset (Site D), (cf (along i (p + 1)) Y).Nonempty → hval c 1 i (p + 1) l Y ≤ t)
    (hX : Closed (along i p) X) (h : X.Nonempty) : val c 1 ((i, p) :: l) X ≤ t ^ 2 := by
  obtain ⟨m, M, hm⟩ := closed_ends hX h
  have h0 : ∀ Y : Finset (Site D), 0 ≤ hval c 1 i (p + 1) l Y := hval_nonneg hc zero_le_one i (p + 1) l
  have hs : ∀ n, (slice i X n).Nonempty → hval c 1 i (p + 1) l (slice i X n) ≤ t := fun n hn =>
    ht _ (by rwa [cf_slice])
  have hL := hs m hm.slice_left
  have hR := hs M hm.slice_right
  rw [val_ends (one_mul 1) hi hX hm, sq]
  calc _ ≤ hval c 1 i (p + 1) l (slice i X m) * hval c 1 i (p + 1) l (slice i X M) :=
        mul_le_of_le_one_right (mul_nonneg (h0 _) (h0 _)) (hval_le_one hc h2 i (p + 1) l _)
    _ ≤ t * t := mul_le_mul hL hR (h0 _) ((h0 _).trans hL)

/-- The outcomes of the first layer are closed under it. So the first layer can be applied once more. -/
private theorem val_cons_outcome (c θ : ℝ) (i : Fin D) (p : Fin 2) (l : List (Fin D × Fin 2))
    (X : Finset (Site D)) : val c θ ((i, p) :: l) X = c ^ (cf (along i p) X).card *
      ∑ S ∈ (cf (along i p) X).powerset, val c θ ((i, p) :: l) (outcome (along i p) X S) := by
  rw [val_cons]
  exact congrArg _ (sum_congr rfl fun S _ => (val_closed c θ i p l (closed_outcome (along_along i p) X S)).symm)

private theorem gap_cons_outcome (c : ℝ) (i : Fin D) (p : Fin 2) (l : List (Fin D × Fin 2)) (X : Finset (Site D)) :
    gap c ((i, p) :: l) X = c ^ (cf (along i p) X).card *
      ∑ S ∈ (cf (along i p) X).powerset, gap c ((i, p) :: l) (outcome (along i p) X S) := by
  unfold gap
  rw [val_cons_outcome c 1, val_cons_outcome c 0, sum_sub_distrib, mul_sub]

/-- A set that contains a gate of the first layer: no outcome is empty. -/
theorem open_pair_le (hc : 0 ≤ c)
    (hT : ∀ Y : Finset (Site D), Closed (along i p) Y → Y.Nonempty → val c 1 ((i, p) :: l) Y ≤ T)
    (hω : ∀ Y : Finset (Site D), Closed (along i p) Y → Y.Nonempty → gap c ((i, p) :: l) Y ≤ ω)
    (h : ∃ x ∈ X, along i p x ∈ X) :
    val c 1 ((i, p) :: l) X ≤ (2 * c) ^ (cf (along i p) X).card * T ∧
      gap c ((i, p) :: l) X ≤ (2 * c) ^ (cf (along i p) X).card * ω := by
  obtain ⟨x, hx, hx'⟩ := h
  have hcl : ∀ S, Closed (along i p) (outcome (along i p) X S) := closed_outcome (along_along i p) X
  have hne : ∀ S, (outcome (along i p) X S).Nonempty := fun S => ⟨x, mem_outcome.2 (Or.inl ⟨hx, hx'⟩)⟩
  have key : ∀ (F : Finset (Site D) → ℝ) (b : ℝ), (∀ S, F S ≤ b) → c ^ (cf (along i p) X).card *
      ∑ S ∈ (cf (along i p) X).powerset, F S ≤ (2 * c) ^ (cf (along i p) X).card * b := fun F b hF => by
    have h1 := sum_le_card_nsmul (cf (along i p) X).powerset F b fun S _ => hF S
    rw [card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h1
    calc _ ≤ c ^ (cf (along i p) X).card * (2 ^ (cf (along i p) X).card * b) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hc _)
      _ = _ := by rw [mul_pow]; ring
  rw [val_cons_outcome, gap_cons_outcome]
  exact ⟨key _ _ fun S => hT _ (hcl S) (hne S), key _ _ fun S => hω _ (hcl S) (hne S)⟩

/-- A set without a gate of the first layer: exactly one outcome is empty. -/
theorem open_none_le (hc : 0 ≤ c)
    (hT : ∀ Y : Finset (Site D), Closed (along i p) Y → Y.Nonempty → val c 1 ((i, p) :: l) Y ≤ T)
    (hω : ∀ Y : Finset (Site D), Closed (along i p) Y → Y.Nonempty → gap c ((i, p) :: l) Y ≤ ω)
    (h : ∀ x ∈ X, along i p x ∉ X) :
    val c 1 ((i, p) :: l) X ≤ c ^ X.card * (1 + (2 ^ X.card - 1) * T) ∧
      gap c ((i, p) :: l) X ≤ c ^ X.card * ((2 ^ X.card - 1) * ω) := by
  have hcf : cf (along i p) X = X := filter_true_of_mem h
  have hcl : ∀ S, Closed (along i p) (outcome (along i p) X S) := closed_outcome (along_along i p) X
  have hne : ∀ S, S ≠ ∅ → (outcome (along i p) X S).Nonempty := fun S hS => by
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hS
    exact ⟨x, mem_outcome.2 (Or.inr (Or.inl hx))⟩
  have h0 : outcome (along i p) X ∅ = ∅ := by
    unfold outcome
    rw [hcf, sdiff_self, image_empty, union_empty, union_empty]
    rfl
  have key : ∀ (F : Finset (Site D) → ℝ) (b : ℝ), (∀ S, S ≠ ∅ → F S ≤ b) →
      ∑ S ∈ X.powerset, F S ≤ F ∅ + (2 ^ X.card - 1) * b := fun F b hF => by
    have h1 := sum_le_card_nsmul (X.powerset.erase ∅) F b fun S hS => hF S (ne_of_mem_erase hS)
    rw [card_erase_of_mem (empty_mem_powerset X), card_powerset, nsmul_eq_mul,
      Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h1
    rw [← add_sum_erase _ F (empty_mem_powerset X)]
    exact add_le_add_right h1 _
  have hg : gap c ((i, p) :: l) (∅ : Finset (Site D)) = 0 := by
    unfold gap
    rw [val_empty, val_empty, sub_self]
  rw [val_cons_outcome, gap_cons_outcome, hcf]
  have k1 := key (fun S => val c 1 ((i, p) :: l) (outcome (along i p) X S)) T fun S hS => hT _ (hcl S) (hne S hS)
  have k2 := key (fun S => gap c ((i, p) :: l) (outcome (along i p) X S)) ω fun S hS => hω _ (hcl S) (hne S hS)
  simp only [h0, val_empty, hg, zero_add] at k1 k2
  exact ⟨mul_le_mul_of_nonneg_left k1 (pow_nonneg hc _), mul_le_mul_of_nonneg_left k2 (pow_nonneg hc _)⟩

/-- The bound of `open_none_le` for the total weight decreases with the number of conflicts. -/
private theorem conflict_anti {s : ℝ} (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (hs : 0 ≤ s) (h : (1 - c) * s ≤ c) {m K : ℕ}
    (hK : m ≤ K) : c ^ K * (1 + (2 ^ K - 1) * s) ≤ c ^ m * (1 + (2 ^ m - 1) * s) := by
  induction K, hK using Nat.le_induction with
  | base => exact le_refl _
  | succ K _ ih =>
    refine le_trans ?_ ih
    have h1 : 0 ≤ (1 - 2 * c) * (2 ^ K * s) := mul_nonneg (by linarith only [h2]) (by positivity)
    have h3 : c * (1 + (2 ^ (K + 1) - 1) * s) ≤ 1 + (2 ^ K - 1) * s := by
      rw [pow_succ]
      linarith only [h1, h, h2]
    calc c ^ (K + 1) * (1 + (2 ^ (K + 1) - 1) * s) = c ^ K * (c * (1 + (2 ^ (K + 1) - 1) * s)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (pow_nonneg hc _)

/-- **The total weight of a nonempty set after one more block.** -/
theorem tot_le (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (hi : Fresh i l)
    (ht : ∀ Y : Finset (Site D), (cf (along i (p + 1)) Y).Nonempty → hval c 1 i (p + 1) l Y ≤ t)
    (ht1 : (1 - c) * t ^ 2 ≤ c) (h : X.Nonempty) : val c 1 ((i, p) :: l) X ≤ oneStep c t := by
  have hT : ∀ Y : Finset (Site D), Closed (along i p) Y → Y.Nonempty → val c 1 ((i, p) :: l) Y ≤ t ^ 2 :=
    fun Y => closed_tot_le hc h2 hi ht
  have hω : ∀ Y : Finset (Site D), Closed (along i p) Y → Y.Nonempty → gap c ((i, p) :: l) Y ≤ 1 := fun Y _ _ =>
    (sub_le_self _ (val_nonneg hc (le_refl 0) _ _)).trans (val_le_one hc h2 _ _)
  have h1 : t ^ 2 ≤ oneStep c t := by
    unfold oneStep
    linarith only [ht1]
  by_cases hp : ∃ x ∈ X, along i p x ∈ X
  · refine (open_pair_le hc hT hω hp).1.trans (le_trans ?_ h1)
    exact mul_le_of_le_one_left (sq_nonneg t) (pow_le_one₀ (by linarith only [hc]) h2)
  · refine (open_none_le hc hT hω fun x hx hx' => hp ⟨x, hx, hx'⟩).1.trans ?_
    refine (conflict_anti hc h2 (sq_nonneg t) ht1 h.card_pos).trans (le_of_eq ?_)
    unfold oneStep
    ring

end StrongDesign.GridAdditive.Strip

end
