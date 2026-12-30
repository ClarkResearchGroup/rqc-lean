import Designs.Weak.Relative.HigherMoments.Merging.CappedCopies
import Designs.Weak.Relative.HigherMoments.Merging.InitialCost
import Designs.Weak.Relative.HigherMoments.Merging.Iterate
import Designs.Weak.Relative.HigherMoments.Merging.LowerCopies

/-!
# Channels that act in the same way on every number of copies

Let `Ψ 0, Ψ 1, …` be channels that act in the same way on every number of copies (`j` random gates, `j` random
matchings, `j` steps of a circuit with independent steps). This file defines the property of one step that the recursion
in the number of copies uses (`Merging/LevelRecursion.lean`), proves that a largest block of a partition is large if the
other blocks are small, and contains the last part of the argument, from an exponential bound for all partitions to the
partition into single sites.

## Main results

* `CopyMaps n q`: one linear map for every number of copies and every reference.
* `DropChan Ψ`: the channel is positive, is absorbed by the global twirl, and commutes with `dropCopies`.
* `CapGain m g ψ ψ' Ψ Ψ'`: the step from `Ψ`, with the potential `ψ`, to `Ψ'`, with the potential `ψ'`, lowers an
  exponential bound on the squared norms after the twirls of the blocks of a partition `P` by the factor
  `exp (-g · restCap m B P)`, where `B` is a largest block.
* `two_mul_sq_le_pow_card_of_restCap`: a largest block `B` with `4 restCap m B P ≤ n` has `2 k² ≤ q^|B|`.
* `dropCopies_chanList`: removing copies commutes with the gates of a circuit.
* `exists_removal`: the number of copies that are removed for a given threshold.
* **`hsN_partCE_singlesP_le_of_scales`**: from the bound `exp (B + potPhi P)` to the factor `1 + ε` at the
  partition into single sites, for steps with different rates on different scales;
  `hsN_partCE_singlesP_le_of_start` is the case of a single rate.
-/

open Matrix Finset
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- A linear map on the matrices of `t` copies with reference `α`, for all `t` and `α`. -/
abbrev CopyMaps (n q : ℕ) := ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α],
  Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ →ₗ[ℂ] Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ

/-- The maps `Ψ` are positive, are absorbed by the global Haar twirl and commute with the removal of any number of
copies. -/
structure DropChan (Ψ : CopyMaps n q) : Prop where
  pos : ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
    Y.PosSemidef → (Ψ t α Y).PosSemidef
  haar : ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
    haarCE t 0 α (Ψ t α Y) = haarCE t 0 α Y
  drop : ∀ (h t : ℕ) (α : Type) [Fintype α] [DecidableEq α]
    (Y : Matrix (PReg n q (h + t) 0 × α) (PReg n q (h + t) 0 × α) ℂ),
    dropCopies h t α (Ψ (h + t) α Y) = Ψ t ((Fin h → Reg n q) × α) (dropCopies h t α Y)

/-- The step from `Ψ` to `Ψ'` has the gain `g` for the potentials `ψ` and `ψ'`: if the squared norms after `Ψ` and the
twirls of the blocks are at most `exp (b + ψ P) N` for all partitions `P`, then after `Ψ'` they are at most
`exp (b + ψ' P - g · restCap m B P) N`, where `B` is a largest block of `P`. -/
def CapGain (m : ℕ) (g : ℝ) (ψ ψ' : List (Finset (Fin n)) → ℝ) (Ψ Ψ' : CopyMaps n q) : Prop :=
  ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
    Y.PosSemidef → ∀ b N : ℝ, 0 < N → (∀ P, ValidP P → hsN (partCE t α P (Ψ t α Y)) ≤ Real.exp (b + ψ P) * N) →
    ∀ P, ValidP P → ∀ B ∈ P, (∀ A ∈ P, A.card ≤ B.card) →
      hsN (partCE t α P (Ψ' t α Y)) ≤ Real.exp (b + ψ' P - g * restCap m B P) * N

/-! ## Large blocks -/

/-- A block with at least three quarters of the sites is large enough for the removal of copies. -/
theorem two_mul_sq_le_pow_card {k d : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) (hk : k ^ 8 ≤ q ^ n) (hd : d ≤ k)
    {B : Finset (Fin n)} (hB : 4 * (Bᶜ).card ≤ n) : 2 * d ^ 2 ≤ q ^ B.card := by
  have hcard : B.card + (Bᶜ).card = n := by
    rw [card_add_card_compl, Fintype.card_fin]
  by_contra hlt
  have h1 : (q ^ B.card) ^ 4 < (2 * d ^ 2) ^ 4 := Nat.pow_lt_pow_left (not_le.1 hlt) (by norm_num)
  have h2 : (2 * d ^ 2) ^ 4 ≤ q ^ 4 * q ^ n := by
    calc (2 * d ^ 2) ^ 4 = 2 ^ 4 * d ^ 8 := by ring
      _ ≤ q ^ 4 * q ^ n := Nat.mul_le_mul (Nat.pow_le_pow_left hq 4) ((Nat.pow_le_pow_left hd 8).trans hk)
  have h3 : q ^ 4 * q ^ n ≤ (q ^ B.card) ^ 4 := by
    rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact absurd (h1.trans_le (h2.trans h3)) (lt_irrefl _)

/-- If no block has more than `m` sites, then `restCap m B P` is at least the number of sites outside of
`B`. -/
theorem card_compl_le_restCap {m : ℕ} {P : List (Finset (Fin n))} (hP : ValidP P) {B : Finset (Fin n)}
    (hm : ∀ A ∈ P, A.card ≤ m) : (Bᶜ).card ≤ restCap m B P := by
  have h1 : (P.erase B).map (fun A => min A.card m) = (P.erase B).map Finset.card :=
    List.map_congr_left fun A hA => min_eq_left (hm A (List.mem_of_mem_erase hA))
  unfold restCap
  rw [h1]
  refine card_le_sum_card_of_cover _ _ fun x hx => ?_
  obtain ⟨A, hA, hxA⟩ := hP.2 x
  refine ⟨A, (List.mem_erase_of_ne ?_).2 hA, hxA⟩
  rintro rfl
  exact mem_compl.1 hx hxA

/-- **A largest block is large enough for the removal of copies**, if `restCap m B P ≤ n / 4`. -/
theorem two_mul_sq_le_pow_card_of_restCap {k m : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) (hk : k ^ 8 ≤ q ^ n)
    (hm : 2 * k ^ 2 ≤ q ^ m) {P : List (Finset (Fin n))} (hP : ValidP P) {B : Finset (Fin n)}
    (hmax : ∀ A ∈ P, A.card ≤ B.card) (hr : 4 * restCap m B P ≤ n) : 2 * k ^ 2 ≤ q ^ B.card := by
  rcases Nat.le_total m B.card with h | h
  · exact hm.trans (Nat.pow_le_pow_right (by omega) h)
  · have h1 := card_compl_le_restCap (B := B) hP fun A hA => (hmax A hA).trans h
    exact two_mul_sq_le_pow_card hq hn hk le_rfl (by omega)

/-- A partition of at least one site has a largest block. -/
theorem ValidP.exists_largest {P : List (Finset (Fin n))} (hP : ValidP P) (hn : 1 ≤ n) :
    ∃ B ∈ P, ∀ A ∈ P, A.card ≤ B.card := by
  obtain ⟨A₀, hA₀, -⟩ := hP.2 ⟨0, hn⟩
  obtain ⟨B, hB, hmax⟩ := exists_max_image P.toFinset Finset.card ⟨A₀, List.mem_toFinset.2 hA₀⟩
  exact ⟨B, List.mem_toFinset.1 hB, fun A hA => hmax A (List.mem_toFinset.2 hA)⟩

/-! ## Copies -/

/-- Removing copies commutes with the gates of a circuit. -/
theorem dropCopies_chanList (h t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (l : List (Edge n))
    (Y : Matrix (PReg n q (h + t) 0 × α) (PReg n q (h + t) 0 × α) ℂ) :
    dropCopies h t α (chanList (h + t) 0 α l Y) =
      chanList t 0 ((Fin h → Reg n q) × α) l (dropCopies h t α Y) := by
  induction l generalizing Y with
  | nil => rw [chanList_nil, chanList_nil]
  | cons e l ih => rw [chanList_cons, chanList_cons, ih, dropCopies_gateCE]

/-- The number of copies that are removed for the threshold `T`. -/
theorem exists_removal {k d T : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) (hT : 1 ≤ T) :
    ∃ h t, d = h + t ∧ 1 ≤ h ∧ h ≤ k / T + 1 ∧ d ≤ T * h := by
  have h1 : k < T * (k / T + 1) := Nat.lt_mul_div_succ k hT
  rcases Nat.le_total d (k / T + 1) with h | h
  · exact ⟨d, 0, rfl, hd, h, Nat.le_mul_of_pos_left d hT⟩
  · exact ⟨k / T + 1, d - (k / T + 1), by omega, Nat.le_add_left 1 _, le_rfl, by omega⟩

/-! ## From the bound at the start to single sites -/

/-- **From the bound at the start to the partition into single sites, for a system of scales.** Let `Z 0, …, Z N` be
positive semidefinite matrices with the same global twirl as `Y`. If the squared norms of `Z 0` after the twirls of the
blocks of `P` are at most `exp (B + potPhi P)` times that of the global twirl, and every step improves exponential
bounds at the rates `r l` of the scales `l ≤ J`, then `N ≥ 120 (B + log (1/ε)) / r 0 + 600 (J + 1) X` steps give the
factor `1 + ε` at the partition into single sites. -/
theorem hsN_partCE_singlesP_le_of_scales {t N J : ℕ} {α : Type} [Fintype α] [DecidableEq α] (hq : 2 ≤ q) (hn : 1 ≤ n)
    {R : ℕ → ℕ} {r : ℕ → ℝ} {X : ℝ} (hR : RateScales n J R r X)
    {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    {Z : ℕ → Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hZ : ∀ j, (Z j).PosSemidef)
    (hhaar : ∀ j, haarCE t 0 α (Z j) = haarCE t 0 α Y) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : ∀ P, ValidP P → hsN (partCE t α P (Z 0)) ≤ Real.exp (B + potPhi P) * hsN (haarCE t 0 α Y))
    (hstep : ∀ j < N, ∀ l ≤ J, StepGain (r l) (2 * R l) (fun P => hsN (partCE t α P (Z j)))
      fun P => hsN (partCE t α P (Z (j + 1))))
    (hN : 120 * (B / r 0 + Real.log (1 / ε) / r 0) + 600 * ((J + 1) * X) ≤ N) :
    hsN (partCE t α (singlesP n) (Z N)) ≤ (1 + ε) * hsN (haarCE t 0 α Y) := by
  have hH0 := hsN_nonneg (haarCE t 0 α Y)
  rcases hH0.eq_or_lt with h00 | h00
  · have h := hsN_partCE_le_pow α (by omega : 1 ≤ q) (le_refl t) (validP_singlesP n) (hZ N)
    rw [hhaar, ← h00, mul_zero] at h
    rw [← h00, mul_zero]
    exact h
  obtain ⟨F, hF⟩ : ∃ F : ℕ → List (Finset (Fin n)) → ℝ, F = fun j P =>
      (hsN (haarCE t 0 α Y))⁻¹ * hsN (partCE t α P (Z j)) + 0 := ⟨_, rfl⟩
  -- partitions with one block
  have hF1 : ∀ j P, ValidP P → nBlocks P = 1 → F j P ≤ 1 := by
    intro j P hP hP1
    have h2 := hsN_partCE_le α hq (le_refl t) hP (hZ j)
    rw [hP1, Nat.sub_self, pow_zero, one_mul, hhaar] at h2
    rw [hF]
    show (hsN (haarCE t 0 α Y))⁻¹ * hsN (partCE t α P (Z j)) + 0 ≤ 1
    rw [add_zero, inv_mul_le_iff₀ h00, mul_one]
    exact h2
  -- the start
  have hF0 : ∀ P, ValidP P → F 0 P ≤ Real.exp (B + potPhi P) := by
    intro P hP
    rw [hF]
    show (hsN (haarCE t 0 α Y))⁻¹ * hsN (partCE t α P (Z 0)) + 0 ≤ _
    rw [add_zero, inv_mul_le_iff₀ h00, mul_comm (hsN (haarCE t 0 α Y))]
    exact h0 P hP
  -- the gain of a step
  have hFs : ∀ j < N, ∀ l ≤ J, StepGain (r l) (2 * R l) (F j) (F (j + 1)) := by
    intro j hj l hl
    rw [hF]
    exact (hstep j hj l hl).affine (inv_pos.2 h00).le 0
  have h := singlesP_le_of_start hn hR hF1 hB hF0 hFs hε hε1 hN
  rw [hF] at h
  have h' : (hsN (haarCE t 0 α Y))⁻¹ * hsN (partCE t α (singlesP n) (Z N)) ≤ 1 + ε :=
    le_of_eq_of_le (add_zero _).symm h
  rwa [inv_mul_le_iff₀ h00, mul_comm (hsN (haarCE t 0 α Y))] at h'

/-- **From the bound at the start to the partition into single sites.** Let `X 0, …, X N` be positive semidefinite
matrices with the same global twirl as `Y`. If the squared norms of `X 0` after the twirls of the blocks of `P` are at
most `exp (B + potPhi P)` times that of the global twirl, and every step improves exponential bounds at the rate `r`,
then `N ≥ (120 (B + log (1/ε)) + 600 (1 + log n)) / r` steps give the factor `1 + ε` at the partition into single sites.
-/
theorem hsN_partCE_singlesP_le_of_start {t N : ℕ} {α : Type} [Fintype α] [DecidableEq α] (hq : 2 ≤ q) (hn : 1 ≤ n)
    {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    {X : ℕ → Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hX : ∀ j, (X j).PosSemidef)
    (hhaar : ∀ j, haarCE t 0 α (X j) = haarCE t 0 α Y) {B r ε : ℝ} (hB : 0 ≤ B) (hr : 0 < r) (hr1 : r ≤ 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : ∀ P, ValidP P →
      hsN (partCE t α P (X 0)) ≤ Real.exp (B + potPhi P) * hsN (haarCE t 0 α Y))
    (hstep : ∀ j < N, StepGain r 2 (fun P => hsN (partCE t α P (X j))) fun P => hsN (partCE t α P (X (j + 1))))
    (hN : 120 * ((B + Real.log (1 / ε)) / r) + 600 * ((1 + Real.log n) / r) ≤ N) :
    hsN (partCE t α (singlesP n) (X N)) ≤ (1 + ε) * hsN (haarCE t 0 α Y) := by
  refine hsN_partCE_singlesP_le_of_scales hq hn (RateScales.single hn hr hr1) hX hhaar hB hε hε1 h0
    (fun j hj l hl => ?_) (le_of_eq_of_le ?_ hN)
  · obtain rfl : l = 0 := by omega
    rw [ite_eq_left rfl, mul_one]
    exact hstep j hj
  · rw [Nat.cast_zero]
    ring

end StrongKDesign

end
