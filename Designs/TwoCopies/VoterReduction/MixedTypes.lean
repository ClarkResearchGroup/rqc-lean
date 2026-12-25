import Designs.TwoCopies.VoterReduction.MixedCaseCE
import Designs.TwoCopies.VoterReduction.MixedConj
import Designs.TwoCopies.VoterReduction.MixedZero

/-!
# Strong designs: Theorem 1 for mixed types

Main result: `StrongDesign.theorem1Mixed_of : HaarPauliTwirl → CircuitPauliTwirl → Theorem1Mixed`.

For one forward and one backward query, every experiment has advantage at most `tauFor S Q₂`, and an experiment
on the ancilla `Reg n q` attains it.

Proof. For `n ≥ 1` the four base cases `(U, U†)`, `(U†, U)`, `(U, Ū)`, `(Uᵀ, U†)` follow from `mixed_of_case`
(files `MixedCaseAB`, `MixedCaseCE`), with the covariance forms of the twirl lemmas (`MixedCov`). The other four
pairs are the complex conjugates `(Q₁, Q₂) ↦ (cq Q₁, cq Q₂)` of these, with the conjugate experiment
(`MixedConj`). For `n = 0` the phases cancel and the advantage is `0 = τ` (`MixedZero`).
-/

open MeasureTheory Matrix
open scoped Kronecker

noncomputable section

namespace StrongDesign

/-- The two assertions of Theorem 1 for one pair of queries. -/
def MixedStmt {n q : ℕ} [NeZero q] {L : ℕ} (S : Fin L → Edge n) (Q₁ Q₂ : Query) : Prop :=
  (∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), advantage S Q₁ Q₂ x ≤ tauFor (q := q) S Q₂) ∧
  ∃ x : Experiment n q (Reg n q), advantage S Q₁ Q₂ x = tauFor (q := q) S Q₂

theorem tauFor_cq {n q : ℕ} [NeZero q] {L : ℕ} (S : Fin L → Edge n) (Q : Query) :
    tauFor (q := q) S (cq Q) = tauFor (q := q) S Q := by
  cases Q <;> rfl

/-- The statement for `(Q₁, Q₂)` gives the one for `(cq Q₁, cq Q₂)`. -/
theorem MixedStmt.map_cq {n q : ℕ} [NeZero q] {L : ℕ} {S : Fin L → Edge n} {Q₁ Q₂ : Query}
    (h : MixedStmt (q := q) S Q₁ Q₂) : MixedStmt (q := q) S (cq Q₁) (cq Q₂) := by
  refine ⟨fun α _ _ x => ?_, ?_⟩
  · have e := advantage_conjExp S (cq Q₁) (cq Q₂) x
    rw [cq_cq, cq_cq] at e
    rw [tauFor_cq, ← e]
    exact h.1 α _
  · obtain ⟨x, hx⟩ := h.2
    refine ⟨conjExp x, ?_⟩
    rw [advantage_conjExp, tauFor_cq]
    exact hx

section Base

variable {n q : ℕ} [NeZero q]

theorem mixed_fwd_adj (hH : HaarPauliTwirl) (hC : CircuitPauliTwirl) (hq : 2 ≤ q) (hn : 1 ≤ n) {L : ℕ}
    (S : Fin L → Edge n) (hS : EveryTouched S) : MixedStmt (q := q) S .fwd .adj :=
  mixed_of_case caseA continuous_tw1 (fun s _ hU => tw1_mul_conjTranspose hU s) hq hn S (circuitKernel S)
    (fun s' => circuitKernel_row_zero S s') (covCirc1 hC hq S hS) (covHaar1 hH hq hn)

theorem mixed_adj_fwd (hH : HaarPauliTwirl) (hC : CircuitPauliTwirl) (hq : 2 ≤ q) (hn : 1 ≤ n) {L : ℕ}
    (S : Fin L → Edge n) (hS : EveryTouched S) : MixedStmt (q := q) S .adj .fwd :=
  mixed_of_case caseB continuous_tw2 (fun s _ hU => tw2_mul_conjTranspose hU s) hq hn S (circuitKernel (rev S))
    (fun s' => circuitKernel_row_zero (rev S) s') (covCirc2 hC hq S hS) (covHaar2 hH hq hn)

theorem mixed_fwd_conj (hH : HaarPauliTwirl) (hC : CircuitPauliTwirl) (hq : 2 ≤ q) (hn : 1 ≤ n) {L : ℕ}
    (S : Fin L → Edge n) (hS : EveryTouched S) : MixedStmt (q := q) S .fwd .conj :=
  mixed_of_case caseC continuous_tw2 (fun s _ hU => tw2_mul_conjTranspose hU s) hq hn S (circuitKernel (rev S))
    (fun s' => circuitKernel_row_zero (rev S) s') (covCirc2 hC hq S hS) (covHaar2 hH hq hn)

theorem mixed_trans_adj (hH : HaarPauliTwirl) (hC : CircuitPauliTwirl) (hq : 2 ≤ q) (hn : 1 ≤ n) {L : ℕ}
    (S : Fin L → Edge n) (hS : EveryTouched S) : MixedStmt (q := q) S .trans .adj :=
  mixed_of_case caseE continuous_tw1 (fun s _ hU => tw1_mul_conjTranspose hU s) hq hn S (circuitKernel S)
    (fun s' => circuitKernel_row_zero S s') (covCirc1 hC hq S hS) (covHaar1 hH hq hn)

end Base

/-- Theorem 1 for mixed query types, from the two Pauli twirl lemmas. -/
theorem theorem1Mixed_of (hH : HaarPauliTwirl) (hC : CircuitPauliTwirl) : Theorem1Mixed := by
  intro n q _ hq L S hS Q₁ Q₂ hmix
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun α _ _ x => ?_, ?_⟩
    · rw [tauFor_zero, advantage_zero_of_zero S Q₁ Q₂ hmix x]
    · refine ⟨mkExp (fun z => omega0 0 q z / cc 0 q) sum_omega0 1 (one_mem _), ?_⟩
      rw [tauFor_zero, advantage_zero_of_zero S Q₁ Q₂ hmix]
  · have hn' : 1 ≤ n := hn
    cases Q₁ <;> cases Q₂ <;> simp only [Query.forward, ne_eq, not_true_eq_false] at hmix
    · exact mixed_fwd_adj hH hC hq hn' S hS
    · exact mixed_fwd_conj hH hC hq hn' S hS
    · exact mixed_trans_adj hH hC hq hn' S hS
    · exact (mixed_adj_fwd hH hC hq hn' S hS).map_cq
    · exact mixed_adj_fwd hH hC hq hn' S hS
    · exact (mixed_trans_adj hH hC hq hn' S hS).map_cq
    · exact (mixed_fwd_conj hH hC hq hn' S hS).map_cq
    · exact (mixed_fwd_adj hH hC hq hn' S hS).map_cq

end StrongDesign
