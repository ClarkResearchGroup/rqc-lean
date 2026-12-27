import Designs.Strong.Relative.DegreeDecay.Matchings.Convolution

/-!
# The uniform distribution on a double coset

Let `H` be a subgroup of a finite group `G` and `c ∈ G`. For independent uniform `h, h' ∈ H` the product `h c h'` has
the distribution `cosetW H c g = #{(h, h') | h c h' = g} / |H|²`.

* `sum_cosetW_smul`: averages for this distribution are averages over `h` and `h'`;
* `sum_cosetW_sq_le`: `∑ g, (cosetW H c g)² ≤ |H ∩ c H c⁻¹| / |H|²`;
* `cosetF H c = cosetW H c - 1 / |G|`: the difference from the uniform distribution, with sum `0`.
-/

open Finset

noncomputable section

namespace StrongKDesign

namespace PermSpaces

open scoped Classical in
/-- The number of pairs `(h, h')` in `H` with `h c h' = g`. -/
def cosetCount {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (c g : G) : ℕ :=
  (univ.filter fun p : H × H => (p.1 : G) * c * p.2 = g).card

open scoped Classical in
/-- `H ∩ c H c⁻¹`. -/
def cosetInter {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (c : G) : Finset G :=
  univ.filter fun k => k ∈ H ∧ c⁻¹ * k * c ∈ H

variable {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (c : G)

theorem mem_cosetInter {k : G} : k ∈ cosetInter H c ↔ k ∈ H ∧ c⁻¹ * k * c ∈ H := by
  classical
  simp [cosetInter]

/-- The distribution of `h c h'`. -/
def cosetW (g : G) : ℝ := cosetCount H c g / (Nat.card H : ℝ) ^ 2

/-- The difference between the distribution of `h c h'` and the uniform distribution. -/
def cosetF (g : G) : ℝ := cosetW H c g - (Fintype.card G : ℝ)⁻¹

theorem card_pos' : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos

open scoped Classical in
/-- Averages for `cosetW` are averages over `h` and `h'`. -/
theorem sum_cosetCount_smul {E : Type*} [AddCommMonoid E] (F : G → E) :
    ∑ g, cosetCount H c g • F g = ∑ h : H, ∑ h' : H, F ((h : G) * c * h') := by
  classical
  rw [← Fintype.sum_prod_type' fun (h h' : H) => F ((h : G) * c * h'),
    ← Finset.sum_fiberwise (univ : Finset (H × H)) (fun p => (p.1 : G) * c * p.2)]
  refine sum_congr rfl fun g _ => ?_
  rw [Finset.sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2], sum_const, cosetCount]
  all_goals congr!

theorem sum_cosetCount : ∑ g, (cosetCount H c g : ℝ) = (Nat.card H : ℝ) ^ 2 := by
  classical
  have h := sum_cosetCount_smul H c fun _ => (1 : ℝ)
  simp only [nsmul_eq_mul, mul_one, sum_const, card_univ] at h
  rw [h, Nat.card_eq_fintype_card]
  ring

theorem sum_cosetW : ∑ g, cosetW H c g = 1 := by
  unfold cosetW
  rw [← sum_div, sum_cosetCount, div_self (pow_pos (card_pos' H) 2).ne']

theorem sum_cosetF : ∑ g, cosetF H c g = 0 := by
  unfold cosetF
  rw [sum_sub_distrib, sum_cosetW, sum_const, card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), sub_self]

/-- The distribution is invariant under right multiplication by `H`. -/
theorem cosetCount_mul_right {h : G} (hh : h ∈ H) (g : G) : cosetCount H c (g * h) = cosetCount H c g := by
  classical
  unfold cosetCount
  refine card_bij (fun p _ => (p.1, p.2 * (⟨h, hh⟩ : H)⁻¹)) (fun p hp => ?_) (fun p _ p' _ he => ?_) fun p hp => ?_
  · rw [mem_filter] at hp ⊢
    refine ⟨mem_univ _, ?_⟩
    show (p.1 : G) * c * ((p.2 : G) * h⁻¹) = g
    rw [← mul_assoc, hp.2, mul_inv_cancel_right]
  · obtain ⟨h1, h2⟩ := Prod.mk.inj he
    exact Prod.ext h1 (mul_right_cancel h2)
  · rw [mem_filter] at hp
    refine ⟨(p.1, p.2 * ⟨h, hh⟩), ?_, ?_⟩
    · rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      show (p.1 : G) * c * ((p.2 : G) * h) = g * h
      rw [← mul_assoc, hp.2]
    · exact Prod.ext rfl (mul_inv_cancel_right _ _)

theorem cosetF_mul_right {h : G} (hh : h ∈ H) (g : G) : cosetF H c (g * h) = cosetF H c g := by
  unfold cosetF cosetW
  rw [cosetCount_mul_right H c hh]

/-- A product `g = h c h'` has at most `|H ∩ c H c⁻¹|` representations. -/
theorem cosetCount_le (g : G) : cosetCount H c g ≤ (cosetInter H c).card := by
  classical
  unfold cosetCount
  rcases (univ.filter fun p : H × H => (p.1 : G) * c * p.2 = g).eq_empty_or_nonempty with h | ⟨p₀, hp₀⟩
  · rw [h, card_empty]
    exact Nat.zero_le _
  have h0 := (mem_filter.1 hp₀).2
  refine card_le_card_of_injOn (fun p => ((p₀.1 : G))⁻¹ * p.1) (fun p hp => ?_) fun p hp p' hp' he => ?_
  · have h1 : (p.1 : G) * c * p.2 = g := (mem_filter.1 (mem_coe.1 hp)).2
    refine mem_coe.2 ((mem_cosetInter H c).2 ⟨H.mul_mem (H.inv_mem p₀.1.2) p.1.2, ?_⟩)
    have h2 : c⁻¹ * (((p₀.1 : G))⁻¹ * p.1) * c = (p₀.2 : G) * (p.2 : G)⁻¹ := by
      have h3 : (p.1 : G) * c = g * (p.2 : G)⁻¹ := by rw [← h1, mul_inv_cancel_right]
      calc c⁻¹ * (((p₀.1 : G))⁻¹ * p.1) * c = c⁻¹ * ((p₀.1 : G))⁻¹ * ((p.1 : G) * c) := by group
        _ = c⁻¹ * ((p₀.1 : G))⁻¹ * ((p₀.1 : G) * c * p₀.2 * (p.2 : G)⁻¹) := by rw [h3, h0]
        _ = (p₀.2 : G) * (p.2 : G)⁻¹ := by group
    rw [h2]
    exact H.mul_mem p₀.2.2 (H.inv_mem p.2.2)
  · have h1 : (p.1 : G) * c * p.2 = g := (mem_filter.1 (mem_coe.1 hp)).2
    have h2 : (p'.1 : G) * c * p'.2 = g := (mem_filter.1 (mem_coe.1 hp')).2
    have h3 : (p.1 : G) = p'.1 := mul_left_cancel he
    rw [← h2, h3] at h1
    exact Prod.ext (Subtype.ext h3) (Subtype.ext (mul_left_cancel h1))

/-- `∑ g, (cosetW H c g)² ≤ |H ∩ c H c⁻¹| / |H|²`. -/
theorem sum_cosetW_sq_le : ∑ g, cosetW H c g ^ 2 ≤ (cosetInter H c).card / (Nat.card H : ℝ) ^ 2 := by
  have hH := pow_pos (card_pos' H) 2
  calc ∑ g, cosetW H c g ^ 2 ≤ ∑ g, (cosetInter H c).card / (Nat.card H : ℝ) ^ 2 * cosetW H c g := by
        refine sum_le_sum fun g _ => ?_
        rw [sq]
        refine mul_le_mul_of_nonneg_right ?_ (by unfold cosetW; positivity)
        exact div_le_div_of_nonneg_right (by exact_mod_cast cosetCount_le H c g) hH.le
    _ = _ := by rw [← mul_sum, sum_cosetW, mul_one]

theorem sum_cosetF_sq_le : ∑ g, cosetF H c g ^ 2 ≤ (cosetInter H c).card / (Nat.card H : ℝ) ^ 2 := by
  refine le_trans ?_ (sum_cosetW_sq_le H c)
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h : ∑ g, cosetF H c g ^ 2 = ∑ g, cosetW H c g ^ 2 - (Fintype.card G : ℝ)⁻¹ := by
    have h1 : ∀ g, cosetF H c g ^ 2 = cosetW H c g ^ 2 - 2 * (Fintype.card G : ℝ)⁻¹ * cosetW H c g +
        ((Fintype.card G : ℝ)⁻¹) ^ 2 := fun g => by
      unfold cosetF
      ring
    rw [sum_congr rfl fun g _ => h1 g, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_cosetW, sum_const, card_univ,
      nsmul_eq_mul]
    field_simp <;> ring
  rw [h]
  linarith only [inv_pos.2 hG]

end PermSpaces

end StrongKDesign
