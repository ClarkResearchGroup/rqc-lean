import Designs.KCopies.Step1EntropyGrows.Production

/-!
# The distance to a conditional expectation at a time inside a sweep

Estimate (27) of `Notes/strong_designs_unified.pdf`. Let `F₀, …, F_{M−1}` be conditional expectations applied in this
order to `ρ ≻ 0`, `ρ_m = sweepState F ρ m`, and let `E` be a conditional expectation that commutes with `F_j` for
`j ∉ S`. Leaving out the updates in `S` gives states `p_m` whose distance to `E p_m` does not grow, and `p_m` differs
from `ρ_m` by the changes made by the updates in `S`.

## Main results

* `sqrt_qjs_prefix_le`: `√JS(ρ_m, E ρ_m) ≤ √JS(ρ, E ρ) + 2 ∑_{j ∈ S, j < m} √JS(ρ_j, ρ_{j+1})`;
* `qjs_prefix_le`: `JS(ρ_m, E ρ_m) ≤ D(ρ‖E ρ) + 4 |S| ∑_{j ∈ S, j < M} D(ρ_j‖F_j ρ_j)`.
-/

noncomputable section

namespace StrongKDesign

open Rqc
open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

theorem sqrt_qjs_prefix_le (F : ℕ → Mat →ₗ[ℂ] Mat) {M : ℕ} (hF : ∀ j < M, IsCondExp (F j))
    {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) (S : Finset ℕ)
    (hcomm : ∀ j < M, j ∉ S → ∀ X, E (F j X) = F j (E X)) {ρ : Mat} (hρ : ρ.PosDef) {m : ℕ} (hm : m ≤ M) :
    √(qjs (sweepState F ρ m) (E (sweepState F ρ m))) ≤ √(qjs ρ (E ρ)) +
      2 * ∑ j ∈ S.filter (· < m), √(qjs (sweepState F ρ j) (sweepState F ρ (j + 1))) := by
  have hst := sweepState_posDef_trace F hF hρ
  -- the state with the updates in `S` left out
  have key : ∀ m ≤ M, ∃ p : Mat, p.PosDef ∧ √(qjs p (E p)) ≤ √(qjs ρ (E ρ)) ∧
      √(qjs (sweepState F ρ m) p) ≤
        ∑ j ∈ S.filter (· < m), √(qjs (sweepState F ρ j) (sweepState F ρ (j + 1))) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨ρ, hρ, le_rfl, ?_⟩
      show √(qjs ρ ρ) ≤ _
      rw [qjs_self_eq_zero, Real.sqrt_zero]
      exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    | succ m ih =>
      intro hm
      have hmM : m < M := hm
      obtain ⟨p, hp, h1, h2⟩ := ih hmM.le
      have hRm := (hst m hmM.le).1
      have hRm1 := (hst (m + 1) hm).1
      have hFm := hF m hmM
      by_cases hS : m ∈ S
      · refine ⟨p, hp, h1, ?_⟩
        have e : S.filter (· < m + 1) = insert m (S.filter (· < m)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨h3, h4⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 h4 with h5 | h5
            · exact Or.inr ⟨h3, h5⟩
            · exact Or.inl h5
          · rintro (rfl | ⟨h3, h4⟩)
            · exact ⟨hS, Nat.lt_succ_self _⟩
            · exact ⟨h3, h4.trans (Nat.lt_succ_self _)⟩
        rw [e, Finset.sum_insert (by simp)]
        have h3 := sqrt_qjs_triangle hRm1 hRm hp
        rw [qjs_comm (sweepState F ρ (m + 1)) (sweepState F ρ m)] at h3
        linarith
      · refine ⟨F m p, hFm.posDef hp, ?_, ?_⟩
        · rw [hcomm m hmM hS]
          exact (Real.sqrt_le_sqrt (qjs_map_le_of_unital (F m) hFm.posSemidef hFm.trace hFm.map_one hp
            (hE.posDef hp))).trans h1
        · have e : S.filter (· < m + 1) = S.filter (· < m) := by
            refine Finset.filter_congr fun j hj => ?_
            have : j ≠ m := fun h => hS (h ▸ hj)
            omega
          rw [e]
          exact (Real.sqrt_le_sqrt (qjs_map_le_of_unital (F m) hFm.posSemidef hFm.trace hFm.map_one hRm hp)).trans h2
  obtain ⟨p, hp, h1, h2⟩ := key m hm
  have hR := (hst m hm).1
  have h3 := sqrt_qjs_triangle hR hp (hE.posDef hR)
  have h4 := sqrt_qjs_triangle hp (hE.posDef hp) (hE.posDef hR)
  have h5 : √(qjs (E p) (E (sweepState F ρ m))) ≤ √(qjs (sweepState F ρ m) p) := by
    rw [qjs_comm (sweepState F ρ m) p]
    exact Real.sqrt_le_sqrt (qjs_map_le_of_unital E hE.posSemidef hE.trace hE.map_one hp hR)
  linarith

/-- **Estimate (27)**, with the entropy produced by the updates in `S`. -/
theorem qjs_prefix_le (F : ℕ → Mat →ₗ[ℂ] Mat) {M : ℕ} (hF : ∀ j < M, IsCondExp (F j))
    {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) (S : Finset ℕ) (hSM : ∀ j ∈ S, j < M)
    (hcomm : ∀ j < M, j ∉ S → ∀ X, E (F j X) = F j (E X)) {ρ : Mat} (hρ : ρ.PosDef) {m : ℕ} (hm : m ≤ M) :
    qjs (sweepState F ρ m) (E (sweepState F ρ m)) ≤ Drel ρ (E ρ) +
      4 * S.card * ∑ j ∈ S, Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
  have hst := sweepState_posDef_trace F hF hρ
  have hJ : ∀ j ∈ S, 0 ≤ qjs (sweepState F ρ j) (sweepState F ρ (j + 1)) ∧
      2 * qjs (sweepState F ρ j) (sweepState F ρ (j + 1)) ≤
        Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
    intro j hj
    have h1 := hst j (hSM j hj).le
    have h2 := hst (j + 1) (hSM j hj)
    have htr : (sweepState F ρ j).trace.re = (sweepState F ρ (j + 1)).trace.re := by rw [h1.2, h2.2]
    exact ⟨qjs_nonneg_of_trace_re_eq h1.1 h2.1 htr, two_mul_qjs_le_Drel h1.1 h2.1 htr⟩
  have hEρ := hE.posDef hρ
  have h0tr : ρ.trace.re = (E ρ).trace.re := by rw [hE.trace]
  have h00 := qjs_nonneg_of_trace_re_eq hρ hEρ h0tr
  have h01 := two_mul_qjs_le_Drel hρ hEρ h0tr
  have hRm := (hst m hm).1
  have hm0 : 0 ≤ qjs (sweepState F ρ m) (E (sweepState F ρ m)) :=
    qjs_nonneg_of_trace_re_eq hRm (hE.posDef hRm) (by rw [hE.trace])
  set Q := ∑ j ∈ S, √(qjs (sweepState F ρ j) (sweepState F ρ (j + 1))) with hQ
  have h1 : √(qjs (sweepState F ρ m) (E (sweepState F ρ m))) ≤ √(qjs ρ (E ρ)) + 2 * Q := by
    refine (sqrt_qjs_prefix_le F hF hE S hcomm hρ hm).trans ?_
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (· < m) S)
      (f := fun j => √(qjs (sweepState F ρ j) (sweepState F ρ (j + 1)))) fun _ _ _ => Real.sqrt_nonneg _
    linarith
  have h2 : Q ^ 2 ≤ S.card * ∑ j ∈ S, qjs (sweepState F ρ j) (sweepState F ρ (j + 1)) := by
    refine sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun j hj => Real.sq_sqrt (hJ j hj).1
  have h3 : ∑ j ∈ S, qjs (sweepState F ρ j) (sweepState F ρ (j + 1)) ≤
      1 / 2 * ∑ j ∈ S, Drel (sweepState F ρ j) (F j (sweepState F ρ j)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => by linarith [(hJ j hj).2]
  have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [Real.sq_sqrt hm0] at h4
  have h5 := Real.sq_sqrt h00
  have h6 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) S.card)
  nlinarith only [h4, h5, h2, h6, h01, sq_nonneg (√(qjs ρ (E ρ)) - 2 * Q)]

end StrongKDesign
