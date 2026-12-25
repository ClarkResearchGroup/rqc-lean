import RqcLean.Analysis.Sums
import RqcLean.Entropy.Chi2
import RqcLean.Entropy.DPI

/-!
# States of a sweep of conditional expectations

Let `F₀, …, F_{M−1}` be conditional expectations on `Matrix ι ι ℂ` (`IsCondExp`), applied in this order to a
positive definite `ρ`: `ρ₀ = ρ`, `ρ_{j+1} = F_j ρ_j`. This file has the objects used to bound the entropy that such a
sweep produces (Eisert notes, Lemma 4.2); the bound is `sum_qjs_sweep_le_vnEntropy_of_overlap`
(`StrongKDesign/Tools/SweepProductionJS.lean`).

## Main definitions

* `sweepState F ρ j`: the state `ρ_j`;
* `sweepNonComm F M i`: the `j < M` for which `F_j` does not commute with `F_i` (as linear maps);
* `sweepComp G j n = G_{j+n−1} ∘ ⋯ ∘ G_j`.

## Main results

* `sweepState_posDef_trace`: `ρ_j ≻ 0` and `tr ρ_j = tr ρ`;
* `sweepComp_props`: a composition of conditional expectations is positive, unital and trace preserving;
  `sweepComp_comm`: it commutes with every map that commutes with its factors.

Bounds on `Σ_i D(ρ_M‖F_i ρ_M)` by the BKM metric are in `Misc/Designs/StrongKDesign/Tools/SweepProduction.lean`.
-/

noncomputable section

namespace StrongKDesign

open Rqc
open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-! ## Sweeps -/

section Sweep

/-- The state after the first `j` updates of the sweep: `ρ₀ = ρ`, `ρ_{j+1} = F_j ρ_j`. -/
def sweepState (F : ℕ → Mat →ₗ[ℂ] Mat) (ρ : Mat) : ℕ → Mat
  | 0 => ρ
  | j + 1 => F j (sweepState F ρ j)

/-- `sweepComp G j n = G_{j+n−1} ∘ ⋯ ∘ G_{j+1} ∘ G_j` (apply `G_j` first). -/
def sweepComp (G : ℕ → Mat →ₗ[ℂ] Mat) : ℕ → ℕ → Mat →ₗ[ℂ] Mat
  | _, 0 => LinearMap.id
  | j, n + 1 => sweepComp G (j + 1) n ∘ₗ G j

/-- The updates `j < M` whose map does not commute with `F_i` (as linear maps). -/
def sweepNonComm (F : ℕ → Mat →ₗ[ℂ] Mat) (M i : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun j => F i ∘ₗ F j ≠ F j ∘ₗ F i) (Classical.decPred _) (Finset.range M)

omit [Fintype ι] [DecidableEq ι] in
theorem mem_sweepNonComm {F : ℕ → Mat →ₗ[ℂ] Mat} {M i j : ℕ} :
    j ∈ sweepNonComm F M i ↔ j < M ∧ F i ∘ₗ F j ≠ F j ∘ₗ F i := by
  unfold sweepNonComm
  exact (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).trans (and_congr_left' Finset.mem_range)

omit [Fintype ι] [DecidableEq ι] in
theorem comm_of_not_mem_sweepNonComm {F : ℕ → Mat →ₗ[ℂ] Mat} {M i l : ℕ} (hl : l < M)
    (h : l ∉ sweepNonComm F M i) (X : Mat) : F i (F l X) = F l (F i X) := by
  rw [mem_sweepNonComm] at h
  exact LinearMap.congr_fun (not_not.mp fun hne => h ⟨hl, hne⟩) X

/-- The states of a sweep of conditional expectations starting at `ρ ≻ 0` are positive definite and have the
trace of `ρ`. -/
theorem sweepState_posDef_trace (F : ℕ → Mat →ₗ[ℂ] Mat) {M : ℕ} (hF : ∀ j < M, IsCondExp (F j)) {ρ : Mat}
    (hρ : ρ.PosDef) (j : ℕ) (hj : j ≤ M) :
    (sweepState F ρ j).PosDef ∧ (sweepState F ρ j).trace = ρ.trace := by
  induction j with
  | zero => exact ⟨hρ, rfl⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    exact ⟨(hF j (by omega)).posDef h1, ((hF j (by omega)).trace _).trans h2⟩

/-- A composition of conditional expectations is positive, trace preserving and unital. -/
theorem sweepComp_props (G : ℕ → Mat →ₗ[ℂ] Mat) (n : ℕ) :
    ∀ j : ℕ, (∀ l, j ≤ l → l < j + n → IsCondExp (G l)) →
      (∀ X : Mat, X.PosSemidef → (sweepComp G j n X).PosSemidef) ∧
        (∀ X : Mat, (sweepComp G j n X).trace = X.trace) ∧ sweepComp G j n 1 = 1 := by
  induction n with
  | zero => intro j _; exact ⟨fun X hX => hX, fun X => rfl, rfl⟩
  | succ n ih =>
    intro j hG
    have hj : IsCondExp (G j) := hG j le_rfl (by omega)
    obtain ⟨h1, h2, h3⟩ := ih (j + 1) fun l hl1 hl2 => hG l (by omega) (by omega)
    refine ⟨fun X hX => h1 _ (hj.posSemidef X hX), fun X => (h2 _).trans (hj.trace X), ?_⟩
    show sweepComp G (j + 1) n (G j 1) = 1
    rw [hj.map_one, h3]

omit [Fintype ι] [DecidableEq ι] in
/-- A map commuting with every factor commutes with the composition. -/
theorem sweepComp_comm (G : ℕ → Mat →ₗ[ℂ] Mat) (E : Mat →ₗ[ℂ] Mat) (n : ℕ) :
    ∀ j : ℕ, (∀ l, j ≤ l → l < j + n → ∀ X, E (G l X) = G l (E X)) →
      ∀ X, E (sweepComp G j n X) = sweepComp G j n (E X) := by
  induction n with
  | zero => intro j _ X; rfl
  | succ n ih =>
    intro j hG X
    show E (sweepComp G (j + 1) n (G j X)) = sweepComp G (j + 1) n (G j (E X))
    rw [ih (j + 1) (fun l hl1 hl2 => hG l (by omega) (by omega)), hG j le_rfl (by omega)]

end Sweep

end StrongKDesign

end
