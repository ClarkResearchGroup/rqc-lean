import Designs.Strong.Additive.HigherMoments.RandomEdges.AllToAll.OneState
import RqcLean.Analysis.RelaxRec

/-!
# Uniformly random pairs: the ordinary sectors at rate `n k log k`

In the sectors `p = 0` or `p' = 0`, `1 ≤ p + p' ≤ k`, after `(1 + 2 c n) log(2nk log q / t)` gates on uniformly random
pairs the relative entropy of the averaged state to its Haar average is at most `t`, for every state with any reference.
Here `c = O(k log(2k))` is a constant with `StaticLe n q k B c`. No seed is needed.

## Main results

* **`allToAll_Drel_ordinary`**.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Ordinary sectors of uniformly random pairs**: after `T ≥ (1 + 2 c n) log(2nk log q / t)` gates the relative entropy
to the Haar average is at most `t`, for every positive definite state. -/
theorem allToAll_Drel_ordinary {n q k B p p' T : ℕ} {c t : ℝ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hB : pfW q k ≤ B)
    (hn : 3 * B ≤ n) (hc : 0 ≤ c) (hstat : StaticLe n q k B c) (ht : 0 < t)
    (hT : (1 + 2 * c * n) * Real.log (2 * n * k * Real.log q / t) ≤ T) (hs : p = 0 ∨ p' = 0) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (α : Type) [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (htr : ρ.trace.re = 1) (hpd : ρ.PosDef) :
    Rqc.Drel (annChanW p p' α (reW (⊤ : SimpleGraph (Fin n))) T ρ)
      (haarCE p p' α (annChanW p p' α (reW (⊤ : SimpleGraph (Fin n))) T ρ)) ≤ t := by
  have hq1 : 1 ≤ q := by omega
  have hB5 : 5 ≤ B := (le_max_left 5 _).trans hB
  have hn2 : 2 ≤ n := by omega
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hw1 : ∑ e, reW (⊤ : SimpleGraph (Fin n)) e = 1 := by rw [me_reW_top hn2]; exact sum_unifW hn2
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set σ : ℕ → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ := fun s =>
    annChanW p p' α (reW (⊤ : SimpleGraph (Fin n))) s ρ with hσ
  have hpds : ∀ s, (σ s).PosDef := fun s => posDef_annChanW p p' α _ (reW_nonneg _) hw1 s hpd
  have htrs : ∀ s, (σ s).trace.re = 1 := fun s => by
    simp only [hσ]
    rw [trace_annChanW p p' α _ hw1]
    exact htr
  have hsucc : ∀ s, σ (s + 1) = avgGateCEw p p' α (reW (⊤ : SimpleGraph (Fin n))) (σ s) := fun s =>
    annChanW_succ p p' α _ s ρ
  set x : ℕ → ℝ := fun s => Rqc.Drel (σ s) (haarCE p p' α (σ s)) with hxdef
  have hx0 : 0 ≤ x 0 := (isCondExp_haarCE (n := n) (q := q) p p' α).Drel_nonneg_of_posDef (hpds 0)
  have hxX : x 0 ≤ 2 * n * k * Real.log q := by
    refine (Drel_haarCE_le_index_n p p' α hq1 (hpds 0) (htrs 0)).trans ?_
    have hpk' : ((n * (p + p') : ℕ) : ℝ) ≤ (n : ℝ) * k := by exact_mod_cast Nat.mul_le_mul_left n hpk
    linarith only [mul_le_mul_of_nonneg_right hpk' hlq.le]
  have hstep : ∀ s < T, x (s + 1) ≤ 2 * c * n * (x s - x (s + 1)) + 0 := by
    intro s _
    have h1 : x (s + 1) ≤ x s := by
      have h := Drel_haarCE_avgGateCEw_le p p' α (reW (⊤ : SimpleGraph (Fin n))) (reW_nonneg _) hw1 (hpds s) (htrs s)
      have h0 := gAvgW_nonneg p p' α (reW (⊤ : SimpleGraph (Fin n))) (reW_nonneg _) (hpds s) (htrs s)
      rw [← hsucc] at h
      exact h.trans (by linarith)
    have h2 : x s ≤ 2 * staticYH p p' α B (σ s) :=
      Drel_haarCE_le_two_mul_staticYH (B := B) hq hs hpk hB hn (hpds s) (htrs s)
    have h3 := hstat.staticYH_le_drop hc hr hpk hn2 (hpds s) (htrs s)
    rw [← hsucc] at h3
    change staticYH p p' α B (σ s) ≤ c * n * (x s - x (s + 1)) at h3
    linarith
  have h := Rqc.relax_rec_le_target (by positivity) le_rfl (by positivity) ht hx0 hxX hT hstep
  rwa [add_zero] at h

end StrongKDesign

end
