import Designs.TwoCopies.VoterReduction.MixedTypes
import Designs.TwoCopies.Criteria.RandomEdgeReduction

/-!
# Two queries in opposite directions: the bound row by row

`Theorem1Mixed` bounds the advantage of an experiment for one schedule by the largest total variation distance over all
starting strings. For a random schedule the average over schedules has to be taken before the largest starting string is
chosen. This is possible because the weight that an experiment gives to each starting string does not depend on the
schedule.

## Main results

* `OppositeRows`: for every experiment there are weights `p_s ≥ 0` with sum `1`, such that for every schedule that touches
  every site the advantage is at most `∑_{s ≠ 0} p_s TV(K(s, ·), K_H(s, ·))`.
* `oppositeRows`: this holds for every pair of queries in opposite directions.
-/

open MeasureTheory Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign

variable {n q : ℕ} [NeZero q]

/-- The advantage of every experiment is bounded by an average over starting strings of the distance between the rows of
the circuit kernel and of the Haar kernel, with weights that do not depend on the schedule. -/
def OppositeRows (n q : ℕ) [NeZero q] (Q₁ Q₂ : Query) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
    ∃ p : PString n q → ℝ, (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 ∧
      ∀ (L : ℕ) (S : Fin L → Edge n), EveryTouched S →
        advantage S Q₁ Q₂ x ≤
          ∑ s, if s = 0 then 0 else p s * tv (circuitKernel (q := q) (schedFor Q₂ S) s) (haarKernel s)

section Generic

variable {Q₁ Q₂ : Query} {Mf : PString n q → Matrix (Reg n q) (Reg n q) ℂ → Matrix (Reg n q) (Reg n q) ℂ}

/-- The weights of the starting strings, and the bound, for one base case. -/
theorem advantage_le_rows (C : MixedCase n q Q₁ Q₂ Mf) (hMc : ∀ s, Continuous (Mf s))
    (hMu : ∀ s U, U ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ) → Mf s U * (Mf s U)ᴴ = 1)
    (covH : Cov (haar (Reg n q)) (fun s (U : UG (Reg n q)) => Mf s (U : Matrix (Reg n q) (Reg n q) ℂ)) haarKernel)
    {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    ∃ p : PString n q → ℝ, (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 ∧
      ∀ (L : ℕ) (S : Fin L → Edge n) (KS : Matrix (PString n q) (PString n q) ℝ),
        (∀ s', KS 0 s' = if s' = 0 then 1 else 0) →
        Cov (gateMeasure q L) (fun s g => Mf s (circuit S g)) KS →
        advantage S Q₁ Q₂ x ≤ ∑ s, if s = 0 then 0 else p s * tv (KS s) (haarKernel s) := by
  have hrowH : ∀ s : PString n q, ∑ s', haarKernel s s' = 1 := fun s =>
    covH.row_sum (fun s t i k j l => integrable_cov_entry (haar (Reg n q)) _ _
      ((hMc s).comp continuous_subtype_val) ((hMc t).comp continuous_subtype_val) i k j l)
      (fun s U => hMu s _ U.2) s
  refine ⟨fun s => (C.R α x.V s * x.ρ * (C.R α x.V s)ᴴ).trace.re, fun s => ?_, sum_weights_eq_one C covH hrowH x, ?_⟩
  · exact (accept_term_bounds C x s 0).1.trans (accept_term_bounds C x s 0).2
  intro L S KS hKS0 covS
  have hrowS : ∀ s : PString n q, ∑ s', KS s s' = 1 := fun s =>
    covS.row_sum (fun s t i k j l => integrable_cov_entry _ _ _ ((hMc s).comp (continuous_circuit S))
      ((hMc t).comp (continuous_circuit S)) i k j l) (fun s g => hMu s _ (circuit_mem_unitary S g)) s
  rw [advantage_eq C S KS covS covH x]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  split_ifs with hs
  · subst hs
    have h0 : ∀ s' : PString n q, KS 0 s' - haarKernel (0 : PString n q) s' = 0 := by
      intro s'
      rw [hKS0]
      simp [haarKernel]
    simp only [h0, zero_mul, Finset.sum_const_zero, abs_zero, le_refl]
  · exact abs_sum_mul_le (fun s' => KS s s' - haarKernel s s') _ _
      (by simp only [Finset.sum_sub_distrib, hrowS, hrowH, sub_self])
      (fun s' => (accept_term_bounds C x s s').1) (fun s' => (accept_term_bounds C x s s').2)

end Generic

/-- The bound for `(Q₁, Q₂)` gives the one for the complex conjugate queries. -/
theorem OppositeRows.map_cq {Q₁ Q₂ : Query} (h : OppositeRows n q Q₁ Q₂) : OppositeRows n q (cq Q₁) (cq Q₂) := by
  intro α _ _ x
  obtain ⟨p, hp0, hp1, hp⟩ := h α (conjExp x)
  refine ⟨p, hp0, hp1, fun L S hS => ?_⟩
  have e := advantage_conjExp S (cq Q₁) (cq Q₂) x
  rw [cq_cq, cq_cq] at e
  have e2 : schedFor (cq Q₂) S = schedFor Q₂ S := by cases Q₂ <;> rfl
  rw [← e, e2]
  exact hp L S hS

section Base

variable (hq : 2 ≤ q) (hn : 1 ≤ n)
include hq hn

theorem oppositeRows_fwd_adj : OppositeRows n q .fwd .adj := by
  intro α _ _ x
  obtain ⟨p, h0, h1, h⟩ := advantage_le_rows caseA continuous_tw1 (fun s _ hU => tw1_mul_conjTranspose hU s)
    (covHaar1 haarPauliTwirl hq hn) x
  exact ⟨p, h0, h1, fun L S hS => h L S _ (fun s' => circuitKernel_row_zero S s')
    (covCirc1 circuitPauliTwirl hq S hS)⟩

theorem oppositeRows_adj_fwd : OppositeRows n q .adj .fwd := by
  intro α _ _ x
  obtain ⟨p, h0, h1, h⟩ := advantage_le_rows caseB continuous_tw2 (fun s _ hU => tw2_mul_conjTranspose hU s)
    (covHaar2 haarPauliTwirl hq hn) x
  exact ⟨p, h0, h1, fun L S hS => h L S _ (fun s' => circuitKernel_row_zero (rev S) s')
    (covCirc2 circuitPauliTwirl hq S hS)⟩

theorem oppositeRows_fwd_conj : OppositeRows n q .fwd .conj := by
  intro α _ _ x
  obtain ⟨p, h0, h1, h⟩ := advantage_le_rows caseC continuous_tw2 (fun s _ hU => tw2_mul_conjTranspose hU s)
    (covHaar2 haarPauliTwirl hq hn) x
  exact ⟨p, h0, h1, fun L S hS => h L S _ (fun s' => circuitKernel_row_zero (rev S) s')
    (covCirc2 circuitPauliTwirl hq S hS)⟩

theorem oppositeRows_trans_adj : OppositeRows n q .trans .adj := by
  intro α _ _ x
  obtain ⟨p, h0, h1, h⟩ := advantage_le_rows caseE continuous_tw1 (fun s _ hU => tw1_mul_conjTranspose hU s)
    (covHaar1 haarPauliTwirl hq hn) x
  exact ⟨p, h0, h1, fun L S hS => h L S _ (fun s' => circuitKernel_row_zero S s')
    (covCirc1 circuitPauliTwirl hq S hS)⟩

/-- For two queries in opposite directions the advantage is bounded row by row, with weights that do not depend on the
schedule. -/
theorem oppositeRows {Q₁ Q₂ : Query} (hQ : Q₁.forward ≠ Q₂.forward) : OppositeRows n q Q₁ Q₂ := by
  cases Q₁ <;> cases Q₂ <;> simp only [Query.forward, ne_eq, not_true_eq_false] at hQ
  · exact oppositeRows_fwd_adj hq hn
  · exact oppositeRows_fwd_conj hq hn
  · exact oppositeRows_trans_adj hq hn
  · exact (oppositeRows_adj_fwd hq hn).map_cq
  · exact oppositeRows_adj_fwd hq hn
  · exact (oppositeRows_trans_adj hq hn).map_cq
  · exact (oppositeRows_fwd_conj hq hn).map_cq
  · exact (oppositeRows_fwd_adj hq hn).map_cq

end Base

end StrongDesign

end
