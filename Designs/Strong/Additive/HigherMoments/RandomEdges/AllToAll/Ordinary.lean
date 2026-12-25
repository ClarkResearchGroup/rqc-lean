import Designs.Strong.Additive.HigherMoments.RandomEdges.AllToAll.OneState
import Designs.Constants.PolynomialBounds
import RqcLean.Analysis.RelaxRec

/-!
# Uniformly random pairs: the ordinary sectors at rate `n k log k`

In the sectors `p = 0` or `p' = 0`, `1 ≤ p + p' ≤ k`, for `n ≥ 36 log(2k)`, after `C n k log(2k) log(2nk/t)` gates on
uniformly random pairs, `C = allToAllOrdC q γ`, the relative entropy of the averaged state to its Haar average is at
most `t`, for every state with any reference. No seed is needed.

## Main results

* **`allToAll_Drel_ordinary`**.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The coefficient of `n k log(2k) log(2nk/t)` in the number of gates for the ordinary sectors. -/
def allToAllOrdC (q : ℕ) (γ : ℝ) : ℝ := (1 + 24 * staticC q γ) * (1 + Real.log q) + 1

theorem allToAllOrdC_pos {q : ℕ} (hq : 2 ≤ q) (γ : ℝ) : 0 < allToAllOrdC q γ := by
  have := staticC_nonneg (by omega : 1 ≤ q) γ
  have := log_nonneg_of_two_le hq
  unfold allToAllOrdC
  positivity

/-- **Ordinary sectors of uniformly random pairs.** For `q ≥ 2`, `γ > 0`, `k ≥ 2`, `n ≥ max 2 (36 log(2k))`,
`0 < t ≤ 1` and `PathGapGe q k γ` there is `N₀ ≤ allToAllOrdC q γ · n k log(2k) log(2nk/t)` such that after `T ≥ N₀`
gates, in every ordinary sector and for every positive definite state, the relative entropy to the Haar average is at
most `t`. -/
theorem allToAll_Drel_ordinary (q : ℕ) (γ : ℝ) (hq : 2 ≤ q) (hγ : 0 < γ) :
    ∀ (k n : ℕ) (t : ℝ), 2 ≤ k → 2 ≤ n → 0 < t → t ≤ 1 → PathGapGe q k γ →
      36 * Real.log (2 * k) ≤ n →
      ∃ N₀ : ℕ, (N₀ : ℝ) ≤ allToAllOrdC q γ * n * k * Real.log (2 * k) * Real.log (2 * n * k / t) ∧
        ∀ T, N₀ ≤ T → ∀ p p', (p = 0 ∨ p' = 0) → 1 ≤ p + p' → p + p' ≤ k →
          ∀ (α : Type) [Fintype α] [DecidableEq α]
            (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ), ρ ∈ Rqc.stateSet (PReg n q p p' × α) →
              ρ.PosDef →
              Rqc.Drel (annChanW p p' α (reW (⊤ : SimpleGraph (Fin n))) T ρ)
                (haarCE p p' α (annChanW p p' α (reW (⊤ : SimpleGraph (Fin n))) T ρ)) ≤ t := by
  have hq1 : 1 ≤ q := by omega
  set c₀ : ℝ := 24 * staticC q γ with hc₀
  have hc₀0 : 0 ≤ c₀ := mul_nonneg (by norm_num) (staticC_nonneg hq1 γ)
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hD : allToAllOrdC q γ = (1 + c₀) * (1 + Real.log q) + 1 := rfl
  set D := allToAllOrdC q γ
  intro k n t hk hn2 ht ht1 hgap hnC
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hw1 : ∑ e, reW (⊤ : SimpleGraph (Fin n)) e = 1 := by rw [me_reW_top hn2]; exact sum_unifW hn2
  set L := Real.log (2 * k) with hLdef
  set Λ := Real.log (2 * n * k / t) with hΛdef
  have hL1 : 1 ≤ L := one_le_log_two_mul hk
  have h8 : (4 : ℝ) ≤ 2 * n * k / t := by
    rw [le_div_iff₀ ht]
    nlinarith
  have hΛ1 : 1 ≤ Λ := by
    have h := one_le_log_two_mul (le_refl 2)
    refine h.trans (Real.log_le_log (by norm_num) ?_)
    push_cast
    linarith
  set B := pfW q k with hBdef
  have hM := pfW_le_twelve_log hq hk
  rw [← hBdef, ← hLdef] at hM
  have hB1 : 1 ≤ B := le_trans (by norm_num) (le_max_left 5 _)
  have hn : 3 * B ≤ n := by
    have h2 : (3 : ℝ) * B ≤ n := by linarith
    exact_mod_cast h2
  set c : ℝ := 2 * (staticC q γ * k * B * n) with hcdef
  have hs0 := staticC_nonneg hq1 γ
  have hc0 : 0 ≤ c := by positivity
  have hkL : 1 ≤ (k : ℝ) * L := by nlinarith
  have hnkL : 1 ≤ (n : ℝ) * (k * L) := by nlinarith
  have hcle : 1 + c ≤ (1 + c₀) * (n * (k * L)) := by
    have h1 : c ≤ c₀ * (n * (k * L)) := by
      have h2 : 0 ≤ 2 * staticC q γ * k * n := by positivity
      have h3 := mul_le_mul_of_nonneg_left hM h2
      have e1 : c = 2 * staticC q γ * k * n * B := by rw [hcdef]; ring
      have e2 : c₀ * (n * (k * L)) = 2 * staticC q γ * k * n * (12 * L) := by rw [hc₀]; ring
      rw [e1, e2]
      exact h3
    linarith
  set X : ℝ := 2 * (k : ℝ) * (n : ℝ) * Real.log q with hXdef
  have hX : 0 < X := by positivity
  have hXt : Real.log (X / t) ≤ (1 + Real.log q) * Λ := by
    have e : X / t = 2 * n * k / t * Real.log q := by rw [hXdef]; ring
    rw [e, Real.log_mul (by positivity) hlq.ne', ← hΛdef]
    have h1 := Real.log_le_self hlq.le
    nlinarith
  set N₀ := ⌈(1 + c) * ((1 + Real.log q) * Λ)⌉₊ with hN₀
  refine ⟨N₀, ?_, ?_⟩
  · have h0 : 0 ≤ (1 + c) * ((1 + Real.log q) * Λ) := by positivity
    have h1 := (Nat.ceil_lt_add_one h0).le
    have h2 : (1 + c) * ((1 + Real.log q) * Λ) ≤ (1 + c₀) * (n * (k * L)) * ((1 + Real.log q) * Λ) :=
      mul_le_mul_of_nonneg_right hcle (by positivity)
    have h3 : 1 ≤ (n : ℝ) * (k * L) * Λ := by nlinarith
    have h4 : (N₀ : ℝ) ≤ D * (n * (k * L) * Λ) := by
      refine h1.trans ?_
      have e : D * (n * (k * L) * Λ) =
          (1 + c₀) * (n * (k * L)) * ((1 + Real.log q) * Λ) + n * (k * L) * Λ := by
        rw [hD]; ring
      rw [e]
      exact add_le_add h2 h3
    exact h4.trans (le_of_eq (by ring))
  · intro T hT p p' hs hr hpk α _ _ ρ hρ hpd
    set σ : ℕ → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ := fun s =>
      annChanW p p' α (reW (⊤ : SimpleGraph (Fin n))) s ρ with hσ
    have hpds : ∀ s, (σ s).PosDef := fun s => posDef_annChanW p p' α _ (reW_nonneg _) hw1 s hpd
    have htrs : ∀ s, (σ s).trace.re = 1 := fun s => by
      simp only [hσ]
      rw [trace_annChanW p p' α _ hw1]
      exact hρ.2
    have hsucc : ∀ s, σ (s + 1) = avgGateCEw p p' α (reW (⊤ : SimpleGraph (Fin n))) (σ s) := fun s =>
      annChanW_succ p p' α _ s ρ
    set x : ℕ → ℝ := fun s => Rqc.Drel (σ s) (haarCE p p' α (σ s)) with hxdef
    have hE := isCondExp_haarCE (n := n) (q := q) p p' α
    have hx0 : 0 ≤ x 0 := hE.Drel_nonneg_of_posDef (hpds 0)
    have hxX : x 0 ≤ X := by
      refine (Drel_haarCE_le_index_n p p' α hq1 (hpds 0) (htrs 0)).trans ?_
      have hpk' : ((n * (p + p') : ℕ) : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
        rw [mul_comm (k : ℝ)]
        exact_mod_cast Nat.mul_le_mul_left n hpk
      rw [hXdef]
      nlinarith [mul_le_mul_of_nonneg_right hpk' hlq.le]
    have hstep : ∀ s < T, x (s + 1) ≤ c * (x s - x (s + 1)) + 0 := by
      intro s _
      have h1 : x (s + 1) ≤ x s := by
        have h := Drel_haarCE_avgGateCEw_le p p' α (reW (⊤ : SimpleGraph (Fin n))) (reW_nonneg _) hw1 (hpds s) (htrs s)
        have h0 := gAvgW_nonneg p p' α (reW (⊤ : SimpleGraph (Fin n))) (reW_nonneg _) (hpds s) (htrs s)
        rw [← hsucc] at h
        exact h.trans (by linarith)
      have h2 : x s ≤ 2 * staticYH p p' α B (σ s) :=
        Drel_haarCE_le_two_mul_staticYH (B := B) hq hs hpk le_rfl hn (hpds s) (htrs s)
      have h3 := staticYH_le_drop (B := B) hq1 hγ hgap hr hpk hB1 hn (hpds s) (htrs s)
      rw [← hsucc] at h3
      change staticYH p p' α B (σ s) ≤ staticC q γ * k * B * n * (x s - x (s + 1)) at h3
      rw [hcdef]
      linarith
    have hNbig : (1 + c) * Real.log (X / t) ≤ T := by
      refine (mul_le_mul_of_nonneg_left hXt (by linarith)).trans ?_
      exact (Nat.le_ceil _).trans (by exact_mod_cast hT)
    have h := Rqc.relax_rec_le_target hc0 le_rfl hX ht hx0 hxX hNbig hstep
    rwa [add_zero] at h

end StrongKDesign

end
