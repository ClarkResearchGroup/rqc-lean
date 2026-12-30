import Designs.Strong.Relative.MatchingDesign
import Designs.Weak.Relative.HigherMoments.Matchings.CrossingGain
import Designs.Weak.Relative.HigherMoments.Merging.CappedCuts
import Designs.Weak.Relative.HigherMoments.Merging.LevelRecursion

/-!
# The recursion in the number of copies for random matchings

This file applies the general recursion in the number of copies (`start_of_capGain`) to random matchings: after
`s = O(k + log n)` layers the squared norm after the twirls of the blocks of any partition `P` is at most
`exp (C k + crossPot P)` times the squared norm after the global twirl. `C` and the implicit constant depend on
`q` only.

## Main results

* `card_compl_le_sepRho`: a largest block contains all but at most `sepRho P` sites. `restCap_le_sepRho`: so
  `restCap m B P ≤ sepRho P` for a largest block `B`.
* `crossPot_le`: the potential is at most `1 + 2 sepRho P`.
* `dropChan_matchOut`, `capGain_matchOut`: the average over random matchings satisfies the hypotheses of the general
  recursion with the gain `1 / 2000`.
* **`exists_hsN_partCE_matchOut_le`**: the bound after `C (k + log n)` layers.

**Proof idea.** One layer lowers the exponent by a constant times `sepRho P`, the average number of sites outside of the
block of a site (`hsN_partCE_matchOut_succ_le`). This is at least the number of sites outside of a largest block, hence
at least `restCap m B P`.
-/

open Matrix Finset
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## A partition with few separated pairs has a large block -/

/-- The number of sites in disjoint blocks inside `S`. -/
theorem sum_card_le_of_disjoint {L : List (Finset (Fin n))} (hL : L.Pairwise Disjoint) :
    ∀ S : Finset (Fin n), (∀ A ∈ L, A ⊆ S) → (L.map fun A => (A.card : ℝ)).sum ≤ S.card := by
  induction L with
  | nil =>
    intro S _
    rw [List.map_nil, List.sum_nil]
    exact Nat.cast_nonneg _
  | cons A L ih =>
    intro S hS
    obtain ⟨hA, hL'⟩ := List.pairwise_cons.1 hL
    have h1 := ih hL' (S \ A) fun B hB =>
      subset_sdiff.2 ⟨hS B (List.mem_cons_of_mem _ hB), (hA B hB).symm⟩
    have h2 : ((S \ A).card : ℝ) + A.card = S.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (hS A List.mem_cons_self)
    rw [List.map_cons, List.sum_cons]
    linarith only [h1, h2]

/-- The contribution of a block to the potential is at most `1`. -/
theorem log_potZ_le_one (a : ℕ) : Real.log (potZ a) ≤ 1 := by
  rw [Real.log_le_iff_le_exp (potZ_pos a)]
  exact (potZ_le a).trans (by linarith only [Real.exp_one_gt_d9])

/-- The contribution of a block to the potential is at most its size. -/
theorem log_potZ_le_card (a : ℕ) : Real.log (potZ a) ≤ a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [log_potZ_zero, Nat.cast_zero]
  · exact (log_potZ_le_one a).trans (by exact_mod_cast ha)

/-- If a block contains all but `r` sites, then the potential is at most `1 + r`. -/
theorem potPhi_le_of_block {P : List (Finset (Fin n))} (hP : ValidP P) {B : Finset (Fin n)} (hB : B ∈ P) :
    potPhi P ≤ 1 + (Bᶜ).card := by
  have hperm : P.Perm (B :: P.erase B) := List.perm_cons_erase hB
  obtain ⟨hdis, hL⟩ := List.pairwise_cons.1 (hP.perm hperm).1
  have h1 := sum_card_le_of_disjoint hL Bᶜ fun A hA => subset_compl_iff_disjoint_right.2 (hdis A hA).symm
  have h2 : potPhi (P.erase B) ≤ ((P.erase B).map fun A => (A.card : ℝ)).sum :=
    List.sum_le_sum fun A _ => log_potZ_le_card A.card
  rw [iter_potPhi_perm hperm, potPhi_cons]
  linarith only [h1, h2, log_potZ_le_one B.card]

/-- **A largest block** contains all but at most `sepRho P` sites. -/
theorem card_compl_le_sepRho {P : List (Finset (Fin n))} (hP : ValidP P) (hn : 1 ≤ n) {B : Finset (Fin n)}
    (hmax : ∀ A ∈ P, A.card ≤ B.card) : ((Bᶜ).card : ℝ) ≤ sepRho P := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold sepRho
  rw [le_div_iff₀ hn0]
  have hrow : ∀ x : Fin n, ((Bᶜ).card : ℝ) ≤ ∑ y, sepInd P x y := by
    intro x
    obtain ⟨A, hA, hx⟩ := hP.2 x
    have h1 : (Bᶜ).card ≤ (Aᶜ).card := by
      rw [card_compl, card_compl]
      exact Nat.sub_le_sub_left (hmax A hA) _
    have h2 : ∀ y ∈ Aᶜ, (1 : ℝ) ≤ sepInd P x y := by
      intro y hy
      refine le_of_eq (sepInd_eq_one ?_).symm
      rintro ⟨C, hC, hxC, hyC⟩
      exact mem_compl.1 hy (iter_eq_of_mem hP hA hC hx hxC ▸ hyC)
    calc ((Bᶜ).card : ℝ) ≤ (Aᶜ).card := by exact_mod_cast h1
      _ = ∑ _y ∈ Aᶜ, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ y ∈ Aᶜ, sepInd P x y := sum_le_sum h2
      _ ≤ ∑ y, sepInd P x y :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => sepInd_nonneg P x y
  calc ((Bᶜ).card : ℝ) * n = ∑ _x : Fin n, ((Bᶜ).card : ℝ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ sepSum P (fun x : Fin n => x) := sum_le_sum fun x _ => hrow x

theorem sepRho_le (P : List (Finset (Fin n))) : sepRho P ≤ n := by
  unfold sepRho
  refine div_le_of_le_mul₀ (Nat.cast_nonneg n) (Nat.cast_nonneg n) ?_
  calc sepSum P (fun x : Fin n => x) ≤ ∑ _x : Fin n, ∑ _y : Fin n, (1 : ℝ) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => sepInd_le_one P x y
    _ = n * n := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem crossPot_nonneg (P : List (Finset (Fin n))) : 0 ≤ crossPot P := by
  unfold crossPot
  linarith only [potPhi_nonneg P, sepRho_nonneg P]

/-- The potential is at most `1 + 2 sepRho P`. -/
theorem crossPot_le {P : List (Finset (Fin n))} (hP : ValidP P) (hn : 1 ≤ n) : crossPot P ≤ 1 + 2 * sepRho P := by
  obtain ⟨B, hB, hmax⟩ := hP.exists_largest hn
  unfold crossPot
  linarith only [potPhi_le_of_block hP hB, card_compl_le_sepRho hP hn hmax, sepRho_nonneg P]

/-- The sum of `min(|A|, m)` over the blocks other than a largest block is at most `sepRho P`. -/
theorem restCap_le_sepRho {P : List (Finset (Fin n))} (hP : ValidP P) (hn : 1 ≤ n) {B : Finset (Fin n)} (hB : B ∈ P)
    (hmax : ∀ A ∈ P, A.card ≤ B.card) (m : ℕ) : (restCap m B P : ℝ) ≤ sepRho P := by
  obtain ⟨hdis, hL⟩ := List.pairwise_cons.1 (hP.perm (List.perm_cons_erase hB)).1
  have h1 := sum_card_le_of_disjoint hL Bᶜ fun A hA => subset_compl_iff_disjoint_right.2 (hdis A hA).symm
  have h2 : (restCap m B P : ℝ) ≤ ((P.erase B).map fun A => (A.card : ℝ)).sum := by
    unfold restCap
    rw [Nat.cast_list_sum, List.map_map]
    exact List.sum_le_sum fun A _ => by
      show ((min A.card m : ℕ) : ℝ) ≤ A.card
      exact_mod_cast min_le_left _ _
  exact (h2.trans h1).trans (card_compl_le_sepRho hP hn hmax)

/-! ## Random matchings as an instance of the general recursion -/

/-- Removing `h` copies commutes with the average over `s` random matchings. -/
theorem dropCopies_matchOut (h t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (s : ℕ)
    (Y : Matrix (PReg n q (h + t) 0 × α) (PReg n q (h + t) 0 × α) ℂ) :
    dropCopies h t α (matchOut (h + t) 0 α n s Y) =
      matchOut t 0 ((Fin h → Reg n q) × α) n s (dropCopies h t α Y) := by
  rw [matchOut_apply, matchOut_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [LinearMap.map_smul_of_tower, dropCopies_chanList]

/-- The average over `s` random matchings is positive, is absorbed by the global twirl and commutes with the removal of
copies. -/
theorem dropChan_matchOut (s : ℕ) : DropChan fun t α _ _ => matchOut (q := q) t 0 α n s where
  pos t α _ _ _ hY := posSemidef_matchOut t 0 α s hY
  haar t α _ _ Y := haarCE_matchOut t 0 α s Y
  drop h t α _ _ Y := dropCopies_matchOut h t α s Y

/-- **The gain of one random matching** for the potential `crossPot` is `1 / 2000`, for every cap `m`. -/
theorem capGain_matchOut (hq : 2 ≤ q) (hn : 1 ≤ n) (m s : ℕ) :
    CapGain m (1 / 2000) crossPot crossPot
      (fun t α _ _ => matchOut (q := q) t 0 α n s) fun t α _ _ => matchOut t 0 α n (s + 1) := by
  intro t α _ _ Y _ b N hN h P hP B hB hmax
  refine (hsN_partCE_matchOut_succ_le t α hq hn Y s zero_le_one le_rfl hN (by simpa only [one_mul] using h) hP).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hN.le)
  linarith only [restCap_le_sepRho hP hn hB hmax m]

/-- **The recursion in the number of copies.** There is a constant `C > 0`, which depends on `q` only, such that for
`k⁸ ≤ qⁿ` any `s ≥ C (k + log n)` random matchings bring the squared norm after the twirls of the blocks of any
partition `P` to at most `exp (C k + crossPot P)` times the squared norm after the global twirl. -/
theorem exists_hsN_partCE_matchOut_le (hq : 2 ≤ q) : ∃ C : ℝ, 0 < C ∧ ∀ n k s : ℕ, 4 ≤ n → 1 ≤ k → k ^ 8 ≤ q ^ n →
    C * (k + Real.log n) ≤ s → ∀ t ≤ k, ∀ (α : Type) [Fintype α] [DecidableEq α]
      (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ), Y.PosSemidef → ∀ P, ValidP P →
      hsN (partCE t α P (matchOut t 0 α n s Y)) ≤
        Real.exp (C * k + crossPot P) * hsN (haarCE t 0 α Y) := by
  have hlq := log_natCast_ge hq
  refine ⟨2 * 10 ^ 6 * Real.log q, by linarith only [hlq], fun n k s hn hk hkn hs t ht α _ _ Y hY P hP => ?_⟩
  have h1 := start_of_capGain (N := s) (ψ := fun _ => crossPot)
    (Ψ := fun s t α _ _ => matchOut t 0 α n s) hq hn hk hkn (le_pow_capLen hq k)
    (by norm_num : (0 : ℝ) < 1 / 2000) (by norm_num) (fun _ P _ => crossPot_nonneg P) dropChan_matchOut
    (fun j _ => capGain_matchOut hq (by omega) _ j) (by linarith only [hs]) ht α hY hP
  refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hsN_nonneg _))
  have h2 : 0 ≤ Real.log q * k := mul_nonneg (by linarith only [hlq]) (Nat.cast_nonneg k)
  linarith only [h2]

end StrongKDesign

end
