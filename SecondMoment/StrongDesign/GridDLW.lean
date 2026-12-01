import Mathlib.Analysis.MeanInequalities

/-!
# Discrete Loomis–Whitney inequality

For a finite set `A` of functions `Fin (D + 2) → α` and the coordinate projections `proj a₀ i x = update x i a₀`
(coordinate `i` reset to a fixed value `a₀`), `|A|^(D+1) ≤ ∏_i |proj a₀ i '' A|`.

## Main results

* `StrongDesign.GridD.holder_pow`: if `x_t ^ k ≤ ∏_{i<k} b_{i,t}` for every `t`, then
  `(∑_t x_t) ^ k ≤ ∏_{i<k} ∑_t b_{i,t}` (Hölder's inequality with `k` equal exponents, from weighted AM–GM).
* `StrongDesign.GridD.loomisWhitney`: `|A|^(D+1) ≤ ∏_{i < D+2} |proj a₀ i '' A|`.
* `StrongDesign.GridD.loomisWhitney'`: for `1 ≤ D` and nonempty `A ⊆ (Fin D → α)`, `|A|^(D-1) ≤ ∏_i |proj a₀ i '' A|`.

The proof is the usual induction on the dimension: slice `A` along the last coordinate, apply the inequality to the
slices, bound each slice by the projection along the last coordinate, and sum with Hölder.
-/

open Finset

noncomputable section

namespace StrongDesign.GridD

/-- Hölder's inequality with `k` equal exponents, in power form. -/
theorem holder_pow {τ : Type*} (T : Finset τ) {k : ℕ} (hk : 1 ≤ k) (x : τ → ℝ) (b : Fin k → τ → ℝ)
    (hx : ∀ t ∈ T, 0 ≤ x t) (hb : ∀ i, ∀ t ∈ T, 0 ≤ b i t) (h : ∀ t ∈ T, x t ^ k ≤ ∏ i, b i t) :
    (∑ t ∈ T, x t) ^ k ≤ ∏ i, ∑ t ∈ T, b i t := by
  by_cases h0 : ∃ i, ∑ t ∈ T, b i t = 0
  · obtain ⟨i, hi⟩ := h0
    have hbi : ∀ t ∈ T, b i t = 0 := (Finset.sum_eq_zero_iff_of_nonneg (hb i)).1 hi
    have hx0 : ∀ t ∈ T, x t = 0 := by
      intro t ht
      have hp : ∏ j, b j t = 0 := Finset.prod_eq_zero (mem_univ i) (hbi t ht)
      have h1 := h t ht
      rw [hp] at h1
      have h2 : x t ^ k = 0 := le_antisymm h1 (pow_nonneg (hx t ht) k)
      exact (pow_eq_zero_iff (by omega)).1 h2
    rw [Finset.sum_eq_zero hx0, zero_pow (by omega)]
    exact Finset.prod_nonneg fun j _ => Finset.sum_nonneg (hb j)
  push Not at h0
  have hB : ∀ i, 0 < ∑ t ∈ T, b i t := fun i => lt_of_le_of_ne (Finset.sum_nonneg (hb i)) (h0 i).symm
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  set w : ℝ := (k : ℝ)⁻¹ with hw
  set G : ℝ := ∏ i, (∑ t ∈ T, b i t) ^ w with hG
  have hG0 : 0 ≤ G := Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hB i).le _
  have step : ∀ t ∈ T, x t ≤ G * ∑ i, w * (b i t / ∑ t ∈ T, b i t) := by
    intro t ht
    have amgm := Real.geom_mean_le_arith_mean_weighted (univ : Finset (Fin k)) (fun _ => w)
      (fun i => b i t / ∑ t ∈ T, b i t) (fun _ _ => by positivity)
      (by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hw]; field_simp)
      (fun i _ => div_nonneg (hb i t ht) (hB i).le)
    have h1 : x t ≤ (∏ i, b i t) ^ w := by
      calc x t = (x t ^ k) ^ w := (Real.pow_rpow_inv_natCast (hx t ht) (by omega)).symm
        _ ≤ (∏ i, b i t) ^ w := Real.rpow_le_rpow (pow_nonneg (hx t ht) k) (h t ht) (by positivity)
    have h2 : (∏ i, b i t) ^ w = G * ∏ i, (b i t / ∑ t ∈ T, b i t) ^ w := by
      rw [← Real.finsetProd_rpow _ _ (fun i _ => hb i t ht), hG, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Real.div_rpow (hb i t ht) (hB i).le]
      have : (∑ t ∈ T, b i t) ^ w ≠ 0 := (Real.rpow_pos_of_pos (hB i) _).ne'
      field_simp
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left amgm hG0)
  have hsum : ∑ t ∈ T, x t ≤ G := by
    calc ∑ t ∈ T, x t ≤ ∑ t ∈ T, G * ∑ i, w * (b i t / ∑ t ∈ T, b i t) := Finset.sum_le_sum step
      _ = G * ∑ i, w * ((∑ t ∈ T, b i t) / ∑ t ∈ T, b i t) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, Finset.sum_div]
      _ = G := by
          have e : ∀ i, w * ((∑ t ∈ T, b i t) / ∑ t ∈ T, b i t) = w := fun i => by
            rw [div_self (hB i).ne', mul_one]
          rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, hw, mul_inv_cancel₀ hk0, mul_one]
  calc (∑ t ∈ T, x t) ^ k ≤ G ^ k := pow_le_pow_left₀ (Finset.sum_nonneg hx) hsum k
    _ = ∏ i, ∑ t ∈ T, b i t := by
        rw [hG, ← Finset.prod_pow]
        exact Finset.prod_congr rfl fun i _ => Real.rpow_inv_natCast_pow (hB i).le (by omega)

variable {α : Type*} [DecidableEq α]

/-- The coordinate projection: coordinate `i` is reset to `a₀`. -/
def proj {m : ℕ} (a₀ : α) (i : Fin m) (x : Fin m → α) : Fin m → α := Function.update x i a₀

/-- The slice of `S` at last coordinate `t`, as a set of functions of the other coordinates. -/
def slice {m : ℕ} (S : Finset (Fin (m + 1) → α)) (t : α) : Finset (Fin m → α) :=
  (S.filter fun x => x (Fin.last m) = t).image Fin.init

theorem card_eq_sum_slice [Fintype α] {m : ℕ} (S : Finset (Fin (m + 1) → α)) :
    S.card = ∑ t, (slice S t).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x (Fin.last m)) (t := univ) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold slice
  rw [Finset.card_image_of_injOn]
  intro x hx y hy hxy
  rw [mem_coe, mem_filter] at hx hy
  rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y]
  rw [hxy, hx.2, hy.2]

theorem card_slice_le {m : ℕ} (a₀ : α) (A : Finset (Fin (m + 1) → α)) (t : α) :
    (slice A t).card ≤ (A.image (proj a₀ (Fin.last m))).card := by
  calc (slice A t).card ≤ ((A.image (proj a₀ (Fin.last m))).image Fin.init).card := by
        refine card_le_card fun y hy => ?_
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
        exact mem_image.2 ⟨proj a₀ (Fin.last m) x, mem_image_of_mem _ (mem_filter.1 hx).1,
          by simp [proj, Fin.init_update_last]⟩
    _ ≤ _ := card_image_le

theorem slice_proj {m : ℕ} (a₀ : α) (A : Finset (Fin (m + 1) → α)) (i : Fin m) (t : α) :
    slice (A.image (proj a₀ i.castSucc)) t = (slice A t).image (proj a₀ i) := by
  have hne : Fin.last m ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
  ext y
  simp only [slice, mem_image, mem_filter, proj]
  constructor
  · rintro ⟨z, ⟨⟨x, hx, rfl⟩, hz⟩, rfl⟩
    refine ⟨Fin.init x, ⟨x, ⟨hx, ?_⟩, rfl⟩, ?_⟩
    · rwa [Function.update_of_ne hne] at hz
    · rw [Fin.init_update_castSucc]
  · rintro ⟨z, ⟨x, ⟨hx, hxt⟩, rfl⟩, rfl⟩
    refine ⟨Function.update x i.castSucc a₀, ⟨⟨x, hx, rfl⟩, ?_⟩, Fin.init_update_castSucc x i a₀⟩
    rw [Function.update_of_ne hne]; exact hxt

theorem lw_two (a₀ : α) (A : Finset (Fin 2 → α)) :
    A.card ≤ (A.image (proj a₀ 0)).card * (A.image (proj a₀ 1)).card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun x => (proj a₀ 0 x, proj a₀ 1 x)) ?_ ?_
  · intro x hx
    simp only [coe_product, Set.mem_prod, mem_coe]
    exact ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
  · intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    funext j
    fin_cases j
    · have := congrFun hxy.2 0
      simpa [proj] using this
    · have := congrFun hxy.1 1
      simpa [proj] using this

/-- Discrete Loomis–Whitney inequality: `|A|^(D+1) ≤ ∏_{i < D+2} |proj a₀ i '' A|`. -/
theorem loomisWhitney [Fintype α] (a₀ : α) : ∀ (D : ℕ) (A : Finset (Fin (D + 2) → α)),
    (A.card : ℝ) ^ (D + 1) ≤ ∏ i, ((A.image (proj a₀ i)).card : ℝ)
  | 0, A => by
    show (A.card : ℝ) ^ 1 ≤ ∏ i : Fin 2, _
    rw [pow_one, Fin.prod_univ_two]
    exact_mod_cast lw_two a₀ A
  | D + 1, A => by
    set M : ℝ := ((A.image (proj a₀ (Fin.last (D + 2)))).card : ℝ) with hMdef
    have hM : ∀ t, ((slice A t).card : ℝ) ≤ M := fun t => by
      rw [hMdef]; exact_mod_cast card_slice_le a₀ A t
    have e3 : ∏ i : Fin (D + 2), (if i = 0 then M else 1) = M := by simp
    let b : Fin (D + 2) → α → ℝ := fun i t =>
      (if i = 0 then M else 1) * (((slice A t).image (proj a₀ i)).card : ℝ)
    have hyp : ∀ t ∈ (univ : Finset α), ((slice A t).card : ℝ) ^ (D + 2) ≤ ∏ i, b i t := by
      intro t _
      have h1 := loomisWhitney a₀ D (slice A t)
      simp only [b]
      rw [Finset.prod_mul_distrib, e3]
      calc ((slice A t).card : ℝ) ^ (D + 2) = (slice A t).card * (slice A t).card ^ (D + 1) := by ring
        _ ≤ M * ∏ i, (((slice A t).image (proj a₀ i)).card : ℝ) :=
          mul_le_mul (hM t) h1 (by positivity) (by positivity)
    have key := holder_pow (univ : Finset α) (k := D + 2) (by omega) (fun t => ((slice A t).card : ℝ)) b
      (fun t _ => by positivity) (fun i t _ => by positivity) hyp
    have e1 : ∑ t, ((slice A t).card : ℝ) = A.card := by exact_mod_cast (card_eq_sum_slice A).symm
    have e2 : ∀ i : Fin (D + 2), ∑ t, b i t =
        (if i = 0 then M else 1) * ((A.image (proj a₀ i.castSucc)).card : ℝ) := by
      intro i
      simp only [b, ← Finset.mul_sum]
      congr 1
      rw [card_eq_sum_slice (A.image (proj a₀ i.castSucc))]
      push_cast
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [slice_proj]
    simp only [e1, e2, Finset.prod_mul_distrib, e3] at key
    rw [Fin.prod_univ_castSucc]
    linarith

/-- Loomis–Whitney for `1 ≤ D` and nonempty `A`: `|A|^(D-1) ≤ ∏_i |proj a₀ i '' A|`. -/
theorem loomisWhitney' [Fintype α] (a₀ : α) {D : ℕ} (hD : 1 ≤ D) (A : Finset (Fin D → α)) (hA : A.Nonempty) :
    (A.card : ℝ) ^ (D - 1) ≤ ∏ i, ((A.image (proj a₀ i)).card : ℝ) := by
  obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  rcases D with _ | D
  · show (A.card : ℝ) ^ 0 ≤ ∏ i : Fin 1, _
    rw [pow_zero, Fin.prod_univ_one]
    exact_mod_cast card_pos.2 (hA.image (proj a₀ 0))
  · simpa using loomisWhitney a₀ D A

end StrongDesign.GridD
