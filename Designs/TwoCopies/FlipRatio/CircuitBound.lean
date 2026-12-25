import Designs.TwoCopies.ConnectedBlocks.CircuitDesign

/-!
# From ratios of the label chain to the circuit

* `ratio_of_compare`: if the probabilities `P_S(σ, τ)` of reaching `τ` from two starting labels of the parity of `τ`
  differ at most by the factor `c`, then `P_S(σ, τ)/π_s(τ)` lies between `c` and `1/c`, because its average over `σ`
  is `1`.
* `momentBetween_of_kernel_ratio`: two-sided bounds on the ratios `P_S(σ, τ)/π_s(τ)` give the same bounds on the second
  moment of the circuit in the completely positive order, for every schedule that touches all sites.
-/

open Finset Matrix
open scoped ComplexOrder

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

theorem ratio_of_compare {q c : ℝ} (hq : 1 < q) (hc : 0 < c) {S : List (Gate n)} {τ : Config n}
    (h : ∀ σ σ', parity σ = parity τ → parity σ' = parity τ → c * schedKernel q S σ τ ≤ schedKernel q S σ' τ)
    (σ : Config n) (hσ : parity σ = parity τ) :
    c ≤ schedKernel q S σ τ / sectorWeight q τ ∧ schedKernel q S σ τ / sectorWeight q τ ≤ 1 / c := by
  have hw := sectorWeight_pos hq τ
  have hπ := piWeight_pos hq τ
  set P := ∑ y : Config n with parity y = parity τ, piWeight q y with hP
  have hPpos : 0 < P := Finset.sum_pos (fun y _ => piWeight_pos hq y) ⟨τ, by simp⟩
  have hsP : sectorWeight q τ * P = piWeight q τ := div_mul_cancel₀ _ hPpos.ne'
  have hst : ∑ y : Config n with parity y = parity τ, piWeight q y * schedKernel q S y τ = piWeight q τ := by
    rw [← sched_stationary hq S τ, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h'
    · rfl
    · rw [sched_parity hq S h', mul_zero]
  have hlo : c * piWeight q τ ≤ schedKernel q S σ τ * P := by
    rw [← hst, hP, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    have := mul_le_mul_of_nonneg_left (h y σ (Finset.mem_filter.1 hy).2 hσ) (piWeight_pos hq y).le
    linarith only [this]
  have hup : c * (schedKernel q S σ τ * P) ≤ piWeight q τ := by
    rw [← hst, hP, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    have := mul_le_mul_of_nonneg_left (h σ y hσ (Finset.mem_filter.1 hy).2) (piWeight_pos hq y).le
    linarith only [this]
  rw [← hsP] at hlo hup
  constructor
  · rw [le_div_iff₀ hw]
    exact le_of_mul_le_mul_right (by linarith only [hlo]) hPpos
  · rw [div_le_div_iff₀ hw hc]
    exact le_of_mul_le_mul_right (by linarith only [hup]) hPpos

/-- Ratio bounds for the label chain give moment bounds for the circuit. -/
theorem momentBetween_of_kernel_ratio {q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) {S : List (Gate n)}
    (hcov : ∀ k, ∃ e ∈ S, k = e.fst ∨ k = e.snd) {a b : ℝ}
    (h : ∀ σ τ : Config n, parity σ = parity τ →
      a ≤ schedKernel (q : ℝ) S σ τ / sectorWeight (q : ℝ) τ ∧
      schedKernel (q : ℝ) S σ τ / sectorWeight (q : ℝ) τ ≤ b) :
    MomentBetween (q := q) S a b := by
  intro R _ _ X hX
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  rw [circuitMoment_eq hq hcov, haarMoment_eq hn hq]
  have hlo : ∀ σ τ, 0 ≤ schedKernel (q : ℝ) S σ τ - a * sectorKernel (q : ℝ) σ τ := by
    intro σ τ
    unfold sectorKernel
    split_ifs with hp
    · have := (h σ τ hp).1
      rw [le_div_iff₀ (sectorWeight_pos hq' τ)] at this
      linarith only [this]
    · rw [sched_parity hq' S hp]
      simp
  have hup : ∀ σ τ, 0 ≤ b * sectorKernel (q : ℝ) σ τ - schedKernel (q : ℝ) S σ τ := by
    intro σ τ
    unfold sectorKernel
    split_ifs with hp
    · have := (h σ τ hp).2
      rw [div_le_iff₀ (sectorWeight_pos hq' τ)] at this
      linarith only [this]
    · rw [sched_parity hq' S hp]
      simp
  constructor
  · have e := mp_lin X 1 a (schedKernel (q : ℝ) S) (sectorKernel (q : ℝ))
    rw [Complex.ofReal_one, one_smul] at e
    rw [e]
    exact posSemidef_measurePrepare hq _ (fun σ τ => by simpa using hlo σ τ) hX
  · have e := mp_lin X b 1 (sectorKernel (q : ℝ)) (schedKernel (q : ℝ) S)
    rw [Complex.ofReal_one, one_smul] at e
    rw [e]
    exact posSemidef_measurePrepare hq _ (fun σ τ => by simpa using hup σ τ) hX

end BlockEquilibration

end
