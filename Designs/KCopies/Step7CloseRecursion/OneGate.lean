import Designs.KCopies.Step6DefectShrinks.Scaled
import Designs.KCopies.Step7CloseRecursion.Count
import Designs.Constants.PairDefectBasic

/-!
# The one-step inequality for a single gate

`bellHq_gateStep`: the scaled Bell defect `H_A = q^{|A|} (h_A + β g_A)` satisfies `SetChain.GateStep` for a gate twirl
on any pair, with the constants of `Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/MixedDecay.lean`.
This is estimate (30) of `Notes/strong_designs_unified.pdf`. The per-gate estimates are in
`Designs/KCopies/Step6DefectShrinks/Crossing.lean`.
-/

noncomputable section

open Matrix
open scoped Kronecker ComplexOrder

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

variable {n q r r' k : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- **The one-step inequality for a single gate.** -/
theorem bellHq_gateStep (hq : 2 ≤ q) (hrk : (r + 1) + (r' + 1) ≤ k) (e : Edge n) {ρ : LatM} (hρ : ρ.PosDef) (L : ℕ) :
    SetChain.GateStep e.1.1 e.1.2 (stepLam q (1 / 8)) (sdCS q k r r') L
      (fun A => bellHq α sdR (stepBeta (sdB0 q k) 36) A (gateCE (r + 1) (r' + 1) α e ρ))
      (fun A => bellHq α sdR (stepBeta (sdB0 q k) 36) A ρ)
      (fun S => Rqc.Drel ρ (latIndepCE (r + 1) (r' + 1) α S ρ)) := by
  intro A hA _
  have hq1 : 1 ≤ q := by omega
  have hR : (0 : ℝ) ≤ sdR := by linarith [one_le_sdR]
  have hmR : (2 : ℝ) ^ (96 + 1) ≤ 1 + sdR := by unfold sdR; norm_num
  have hδ : 12 / ((96 : ℕ) : ℝ) ≤ 1 / 8 := by norm_num
  have ht : (0 : ℝ) < 1 / 65 := by norm_num
  have hK : bellK0 r r' ≤ k := by
    unfold bellK0
    exact_mod_cast hrk
  have hlog := log_nonneg_of_two_le hq
  have hB0 : 16 * bellK0 r r' * Real.log q ≤ 1 / 8 * sdB0 q k := by
    unfold sdB0
    nlinarith
  have hB := sdB0_nonneg hq k
  have hβ : 0 ≤ stepBeta (sdB0 q k) 36 A.card := stepBeta_nonneg hB (by norm_num) A.card
  obtain ⟨hM, hP⟩ := stepBeta_cond (r := r) (r' := r') (δ := 1 / 8) (t := 1 / 65) (N := 36) hq (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hB0 hA
  have hκ : stepKappa q r r' sdR (1 / 65) (stepBeta (sdB0 q k) 36) A.card ≤ sdCS q k r r' :=
    stepKappa_le hq hR ht hB (by norm_num) hA
  have hQ : (0 : ℝ) ≤ (q : ℝ) ^ A.card := by positivity
  -- a crossing pair `(a, b)`, `a ∈ A`, `b ∉ A`
  have key : ∀ a b : Fin n, a ∈ A → b ∉ A →
      bellHG α sdR (stepBeta (sdB0 q k) 36 A.card) A (gateCE (r + 1) (r' + 1) α e ρ) ≤
        crossB α sdR (1 / 8) (1 / 65) (stepBeta (sdB0 q k) 36) A ρ (a, b) →
      bellHq α sdR (stepBeta (sdB0 q k) 36) A (gateCE (r + 1) (r' + 1) α e ρ) ≤
        stepLam q (1 / 8) / 2 * (bellHq α sdR (stepBeta (sdB0 q k) 36) (A.erase a) ρ +
          bellHq α sdR (stepBeta (sdB0 q k) 36) (insert b A) ρ) +
        sdCS q k r r' * Rqc.Drel ρ (latIndepCE (r + 1) (r' + 1) α (insert b A) ρ) := by
    intro a b ha hb h
    have h1 := mul_le_mul_of_nonneg_left h hQ
    rw [crossB_scale hq1 (p := (a, b)) ha hb] at h1
    have h2 := mul_le_mul_of_nonneg_right hκ (Drel_latIndepCE_nonneg (insert b A) hρ)
    unfold bellHq at h1 ⊢
    linarith
  constructor
  · intro hx
    have hx' : e.1.1 ∈ A ↔ e.1.2 ∈ A := not_not.1 hx
    have hnc : (e.1.1 ∈ A ∧ e.1.2 ∈ A) ∨ (e.1.1 ∉ A ∧ e.1.2 ∉ A) := by tauto
    show bellHq α sdR (stepBeta (sdB0 q k) 36) A (gateCE (r + 1) (r' + 1) α e ρ) ≤
      bellHq α sdR (stepBeta (sdB0 q k) 36) A ρ
    rw [bellHq_eq, bellHq_eq]
    refine mul_le_mul_of_nonneg_left ?_ hQ
    have h1 := bellH_gateCE_le hq hR e hnc hρ
    have h2 := mul_le_mul_of_nonneg_left (bellG_gateCE_le hq e hnc hρ) hβ
    linarith
  · intro hx
    unfold SetChain.Cross at hx
    by_cases h1 : e.1.1 ∈ A
    · have h2 : e.1.2 ∉ A := fun h => hx ⟨fun _ => h, fun _ => h1⟩
      have hc := bellHG_gateCE_cross_estimate (α := α) hq hR e h1 h2 hρ (m := 96) (by norm_num) hmR ht hβ hδ
        (βM := stepBeta (sdB0 q k) 36 (A.card - 1)) (βP := stepBeta (sdB0 q k) 36 (A.card + 1))
        (by rw [crossLam_insert h2]; exact hM) (by rw [crossLam_insert h2]; exact hP)
      rw [crossLam_insert h2] at hc
      have h3 := key e.1.1 e.1.2 h1 h2 hc
      have e1 : insert e.1.1 (insert e.1.2 A) = insert e.1.2 A :=
        Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h1)
      simp only [SetChain.pull_fst h1, SetChain.pull_snd h2, e1]
      linarith
    · have h2 : e.1.2 ∈ A := by tauto
      have hc := bellHG_gateCE_cross_estimate' (α := α) hq hR e h2 h1 hρ (m := 96) (by norm_num) hmR ht hβ hδ
        (βM := stepBeta (sdB0 q k) 36 (A.card - 1)) (βP := stepBeta (sdB0 q k) 36 (A.card + 1))
        (by rw [crossLam_insert h1]; exact hM) (by rw [crossLam_insert h1]; exact hP)
      rw [crossLam_insert h1] at hc
      have h3 := key e.1.2 e.1.1 h2 h1 hc
      have e1 : insert e.1.1 (insert e.1.2 A) = insert e.1.1 A := by rw [Finset.insert_eq_of_mem h2]
      simp only [SetChain.pull_comm e.1.1 e.1.2, SetChain.pull_fst h2, SetChain.pull_snd h1, e1]
      linarith

end StrongKDesign

end
