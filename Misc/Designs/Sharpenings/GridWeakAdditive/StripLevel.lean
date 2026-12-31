import Misc.Designs.Sharpenings.GridWeakAdditive.StripClosed
import Misc.Designs.Sharpenings.GridWeakAdditive.StripTotal

/-!
# One more block on the strip

* **`level_cons`**: the bounds of `Level` for the blocks of `l` and the inequalities `StepNum` give the bounds of
  `Level` with one more block in front.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Strip

open TorusWeak (cf mem_cf)
open private conflict_anti from Misc.Designs.Sharpenings.GridWeakAdditive.StripTotal

variable {D : ℕ} {c a z A B δ δ' ω : ℝ} {i : Fin D} {l : List (Fin D × Fin 2)}

/-- The number of nonempty outcomes, with the weight of each, decreases with the number of conflicts. -/
private theorem count_anti (hc : 0 ≤ c) (h : c ≤ 2 / 5) {K : ℕ} (hK : 2 ≤ K) :
    c ^ K * (2 ^ K - 1) ≤ 3 * c ^ 2 := by
  induction K, hK using Nat.le_induction with
  | base => exact le_of_eq (by ring)
  | succ K hK ih =>
    refine le_trans ?_ ih
    have h4 : (4 : ℝ) ≤ 2 ^ K := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ K := pow_le_pow_right₀ one_le_two hK
    have h1 : 0 ≤ (2 / 5 - c) * (2 * 2 ^ K - 1) := mul_nonneg (by linarith only [h]) (by linarith only [h4])
    have h3 : c * (2 ^ (K + 1) - 1) ≤ 2 ^ K - 1 := by
      rw [pow_succ]
      linarith only [h1, h4]
    calc c ^ (K + 1) * (2 ^ (K + 1) - 1) = c ^ K * (c * (2 ^ (K + 1) - 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (pow_nonneg hc _)

/-- The difference of the squares, from bounds for the total weight and for the weight of the nonempty sets. -/
private theorem sq_sub_sq_le (hc : 0 ≤ c) (l : List (Fin D × Fin 2)) (X : Finset (Site D)) {v g : ℝ}
    (hv : val c 1 l X ≤ v) (hg : gap c l X ≤ g) : val c 1 l X ^ 2 - val c 0 l X ^ 2 ≤ 2 * v * g := by
  have h0 := val_nonneg hc (le_refl 0) l X
  have h1 := val_zero_le hc l X
  have hg0 : 0 ≤ gap c l X := sub_nonneg.2 h1
  calc val c 1 l X ^ 2 - val c 0 l X ^ 2 = (val c 1 l X + val c 0 l X) * gap c l X := by unfold gap; ring
    _ ≤ 2 * v * g := mul_le_mul (by linarith only [h1, hv]) hg hg0 (by linarith only [h0, h1, hv])

/-- The difference of the squares for a set with a conflict in the first layer of the new block. -/
private theorem open_sq_le (hn : StepNum c a z δ δ' ω) (hi : Fresh i l) (hl : Level c a z A B δ l) {p : Fin 2}
    {X : Finset (Site D)} (hX : ¬ Closed (along i p) X) (hne : X.Nonempty) :
    val c 1 ((i, p) :: l) X ^ 2 - val c 0 ((i, p) :: l) X ^ 2 ≤ δ' := by
  have hc := hn.c_pos.le
  have h2 : 2 * c ≤ 1 := by linarith only [hn.c_le]
  have hω : 0 ≤ ω := (mul_nonneg (by positivity) hn.δ_nonneg).trans hn.gap_lines
  have hT : ∀ Y : Finset (Site D), Closed (along i p) Y → Y.Nonempty →
      val c 1 ((i, p) :: l) Y ≤ oneStep c a ^ 2 := fun Y =>
    closed_tot_le hc h2 hi fun Y hY => hval_le_oneStep hc h2 hi hl.tot hn.a_le hY
  have hG : ∀ Y : Finset (Site D), Closed (along i p) Y → Y.Nonempty → gap c ((i, p) :: l) Y ≤ ω := fun Y =>
    closed_gap_le hn hi hl
  by_cases hp : ∃ x ∈ X, along i p x ∈ X
  · -- a gate of the first layer
    obtain ⟨h1, h3⟩ := open_pair_le hc hT hG hp
    have hK : (cf (along i p) X).card ≠ 0 := fun h0 => hX fun x hx => by
      by_contra h
      have h5 : x ∈ cf (along i p) X := mem_cf.2 ⟨hx, h⟩
      rw [card_eq_zero.1 h0] at h5
      exact notMem_empty x h5
    have hr : (2 * c) ^ (cf (along i p) X).card ≤ 2 * c := pow_le_of_le_one (by linarith only [hc]) h2 hK
    refine (sq_sub_sq_le hc _ X (h1.trans (mul_le_mul_of_nonneg_right hr (sq_nonneg _)))
      (h3.trans (mul_le_mul_of_nonneg_right hr hω))).trans (le_trans (le_of_eq ?_) hn.open_pair)
    ring
  · obtain ⟨h1, h3⟩ := open_none_le hc hT hG fun x hx hx' => hp ⟨x, hx, hx'⟩
    rcases Nat.lt_or_ge X.card 2 with hK | hK
    · -- one site
      obtain ⟨x, rfl⟩ := card_eq_one.1 (le_antisymm (Nat.le_of_lt_succ hK) hne.card_pos)
      rw [val_one_cons (one_mul 1) hi, val_one_cons (zero_mul 0) hi, hl.one_tot, hl.one_emp]
      exact hn.site
    · -- at least two sites, all in conflict
      have h4 : c ^ X.card * ((2 ^ X.card - 1) * ω) ≤ 3 * c ^ 2 * ω := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (count_anti hc hn.c_le hK) hω
      refine (sq_sub_sq_le hc _ X (h1.trans (conflict_anti hc h2 (sq_nonneg _) hn.tot_le hK))
        (h3.trans h4)).trans (le_trans (le_of_eq ?_) hn.open_none)
      ring

/-- **The bounds after one more block.** -/
theorem level_cons (hn : StepNum c a z δ δ' ω) (hi : Fresh i l) (hl : Level c a z A B δ l) (p : Fin 2) :
    Level c (oneStep c (oneStep c a)) (oneStep c (oneStep c z)) (twoStep c (oneStep c a) (twoStep c a A))
      (twoStep c (oneStep c z) (twoStep c z B)) δ' ((i, p) :: l) := by
  have hc := hn.c_pos.le
  have h2 : 2 * c ≤ 1 := by linarith only [hn.c_le]
  refine ⟨fun Y hY => ?_, fun Y hY => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · exact tot_le hc h2 hi (fun Y hY => hval_le_oneStep hc h2 hi hl.tot hn.a_le hY) hn.tot_le hY
  · by_cases hX : Closed (along i p) Y
    · exact closed_sq_le hn hi hl hX hY
    · exact open_sq_le hn hi hl hX hY
  · rw [val_one_cons (one_mul 1) hi, hl.one_tot]
  · rw [val_one_cons (zero_mul 0) hi, hl.one_emp]
  · rw [val_two_cons (one_mul 1) hi, hl.one_tot, hl.two_tot]
  · rw [val_two_cons (zero_mul 0) hi, hl.one_emp, hl.two_emp]

end StrongDesign.GridAdditive.Strip

end
