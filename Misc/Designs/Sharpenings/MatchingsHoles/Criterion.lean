import Designs.TwoCopies.SupportCoupling.Criterion

/-!
# Two queries in opposite directions: the averaged support chain

`Designs/TwoCopies/SupportCoupling/Criterion.lean` couples two support chains for every schedule, so the average over
the schedules stands outside the distance. Here it stands inside: only the averaged law of the final support matters.

## Main results

* `OppositeForm`: for every experiment there are coefficients `0 ≤ c s s' ≤ p s`, `∑ p s = 1`, that do not depend on the
  schedule, such that the difference of the acceptance probabilities is `∑ (K(s, s') - K_H(s, s')) c s s'`.
* `RandomSchedule.advantage_opposite_le_osc`: if, for every test function `g` with values in `[0, 1]`, the averaged
  value of `g` at the end of the support chain depends on the nonempty starting set by at most `d`, then the advantage is
  at most `d`.
-/

open MeasureTheory Matrix Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign

open Graphical

variable {n q : ℕ}

/-- The signed difference of the acceptance probabilities for one schedule and for a Haar random unitary. -/
def acceptDiff {L : ℕ} (S : Fin L → Edge n) (Q₁ Q₂ : Query) {α : Type} [Fintype α] [DecidableEq α]
    (x : Experiment n q α) : ℝ :=
  (∫ g, accept Q₁ Q₂ x (circuit S g) ∂gateMeasure q L) -
    ∫ U, accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q)

/-- The difference of the acceptance probabilities as a linear function of the kernel of the schedule. -/
def OppositeForm (n q : ℕ) [NeZero q] (Q₁ Q₂ : Query) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
    ∃ (p : PString n q → ℝ) (c : PString n q → PString n q → ℝ), ∑ s, p s = 1 ∧ (∀ s s', 0 ≤ c s s' ∧ c s s' ≤ p s) ∧
      ∀ (L : ℕ) (S : Fin L → Edge n), EveryTouched S → acceptDiff S Q₁ Q₂ x =
        ∑ s, ∑ s', (circuitKernel (q := q) (schedFor Q₂ S) s s' - haarKernel s s') * c s s'

section Generic

variable [NeZero q] {Q₁ Q₂ : Query}
  {Mf : PString n q → Matrix (Reg n q) (Reg n q) ℂ → Matrix (Reg n q) (Reg n q) ℂ}

/-- One base case. -/
theorem acceptDiff_form (C : MixedCase n q Q₁ Q₂ Mf) (hMc : ∀ s, Continuous (Mf s))
    (hMu : ∀ s U, U ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ) → Mf s U * (Mf s U)ᴴ = 1)
    (covH : Cov (haar (Reg n q)) (fun s (U : UG (Reg n q)) => Mf s (U : Matrix (Reg n q) (Reg n q) ℂ)) haarKernel)
    (hS : ∀ (L : ℕ) (S : Fin L → Edge n), EveryTouched S →
      Cov (gateMeasure q L) (fun s g => Mf s (circuit S g)) (circuitKernel (q := q) (schedFor Q₂ S))) :
    OppositeForm n q Q₁ Q₂ := by
  intro α _ _ x
  have hrowH : ∀ s : PString n q, ∑ s', haarKernel s s' = 1 := fun s =>
    covH.row_sum (fun s t i k j l => integrable_cov_entry (haar (Reg n q)) _ _
      ((hMc s).comp continuous_subtype_val) ((hMc t).comp continuous_subtype_val) i k j l)
      (fun s U => hMu s _ U.2) s
  refine ⟨fun s => (C.R α x.V s * x.ρ * (C.R α x.V s)ᴴ).trace.re, _, sum_weights_eq_one C covH hrowH x,
    accept_term_bounds C x, fun L S hS' => ?_⟩
  have h1 := integral_re_trace_output C x x.E (gateMeasure q L) (fun g => circuit S g) (continuous_circuit S) _
    (hS L S hS')
  have h2 := integral_re_trace_output C x x.E (haar (Reg n q))
    (fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ)) continuous_subtype_val haarKernel covH
  change (∫ g, (x.E * output Q₁ Q₂ x (circuit S g)).trace.re ∂gateMeasure q L) -
    ∫ U : UG (Reg n q), (x.E * output Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ)).trace.re ∂haar (Reg n q) = _
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s' _ => (sub_mul _ _ _).symm

end Generic

/-- The form for `(Q₁, Q₂)` gives the one for the complex conjugate queries. -/
theorem OppositeForm.map_cq [NeZero q] {Q₁ Q₂ : Query} (h : OppositeForm n q Q₁ Q₂) :
    OppositeForm n q (cq Q₁) (cq Q₂) := by
  intro α _ _ x
  obtain ⟨p, c, h1, hc, hp⟩ := h α (conjExp x)
  refine ⟨p, c, h1, hc, fun L S hS => ?_⟩
  have e : acceptDiff S (cq Q₁) (cq Q₂) x = acceptDiff S Q₁ Q₂ (conjExp x) := by
    have e1 : ∀ U, accept Q₁ Q₂ (conjExp x) U = accept (cq Q₁) (cq Q₂) x U := fun U => by
      have := accept_conjExp (cq Q₁) (cq Q₂) x U
      rwa [cq_cq, cq_cq] at this
    unfold acceptDiff
    simp only [e1]
  have e2 : schedFor (cq Q₂) S = schedFor Q₂ S := by cases Q₂ <;> rfl
  rw [e, e2]
  exact hp L S hS

section Base

variable [NeZero q] (hq : 2 ≤ q) (hn : 1 ≤ n)
include hq hn

theorem oppositeForm_fwd_adj : OppositeForm n q .fwd .adj :=
  acceptDiff_form caseA continuous_tw1 (fun s _ hU => tw1_mul_conjTranspose hU s) (covHaar1 haarPauliTwirl hq hn)
    fun _ S hS => covCirc1 circuitPauliTwirl hq S hS

theorem oppositeForm_adj_fwd : OppositeForm n q .adj .fwd :=
  acceptDiff_form caseB continuous_tw2 (fun s _ hU => tw2_mul_conjTranspose hU s) (covHaar2 haarPauliTwirl hq hn)
    fun _ S hS => covCirc2 circuitPauliTwirl hq S hS

theorem oppositeForm_fwd_conj : OppositeForm n q .fwd .conj :=
  acceptDiff_form caseC continuous_tw2 (fun s _ hU => tw2_mul_conjTranspose hU s) (covHaar2 haarPauliTwirl hq hn)
    fun _ S hS => covCirc2 circuitPauliTwirl hq S hS

theorem oppositeForm_trans_adj : OppositeForm n q .trans .adj :=
  acceptDiff_form caseE continuous_tw1 (fun s _ hU => tw1_mul_conjTranspose hU s) (covHaar1 haarPauliTwirl hq hn)
    fun _ S hS => covCirc1 circuitPauliTwirl hq S hS

theorem oppositeForm {Q₁ Q₂ : Query} (hQ : Q₁.forward ≠ Q₂.forward) : OppositeForm n q Q₁ Q₂ := by
  cases Q₁ <;> cases Q₂ <;> simp only [Query.forward, ne_eq, not_true_eq_false] at hQ
  · exact oppositeForm_fwd_adj hq hn
  · exact oppositeForm_fwd_conj hq hn
  · exact oppositeForm_trans_adj hq hn
  · exact (oppositeForm_adj_fwd hq hn).map_cq
  · exact oppositeForm_adj_fwd hq hn
  · exact (oppositeForm_trans_adj hq hn).map_cq
  · exact (oppositeForm_fwd_conj hq hn).map_cq
  · exact (oppositeForm_fwd_adj hq hn).map_cq

end Base

/-! ## From strings to supports -/

/-- The value of a test function of the final string only depends on its mean over the strings with the same support. -/
theorem exists_test_support [NeZero q] (hq : 2 ≤ q) {a : PString n q → ℝ} {b : ℝ} (ha : ∀ s, 0 ≤ a s ∧ a s ≤ b) :
    ∃ g : Finset (Fin n) → ℝ, (∀ A, 0 ≤ g A ∧ g A ≤ b) ∧ ∀ μ : Finset (Fin n) → ℝ,
      ∑ s, μ (supp s) / ((q : ℝ) ^ 2 - 1) ^ (supp s).card * a s = ∑ A, μ A * g A := by
  have hD : ∀ A : Finset (Fin n), 0 < ((q : ℝ) ^ 2 - 1) ^ A.card := fun A => pow_pos (sq_sub_one_pos hq) _
  refine ⟨fun A => (∑ s with supp s = A, a s) / ((q : ℝ) ^ 2 - 1) ^ A.card, fun A => ⟨?_, ?_⟩, fun μ => ?_⟩
  · exact div_nonneg (sum_nonneg fun s _ => (ha s).1) (hD A).le
  · rw [div_le_iff₀ (hD A)]
    refine (sum_le_card_nsmul _ _ b fun s _ => (ha s).2).trans_eq ?_
    rw [nsmul_eq_mul, card_fiber, mul_comm]
  · rw [← sum_fiberwise univ (fun s : PString n q => supp s)]
    refine sum_congr rfl fun A _ => ?_
    rw [sum_congr rfl (fun s hs => by rw [(mem_filter.1 hs).2] :
      ∀ s ∈ univ.filter (fun s : PString n q => supp s = A), μ (supp s) / ((q : ℝ) ^ 2 - 1) ^ (supp s).card * a s =
        μ A / ((q : ℝ) ^ 2 - 1) ^ A.card * a s), ← mul_sum]
    ring

/-- The stationary law, integrated against the final value of a test function. -/
theorem sum_pihat_mul (q : ℕ) (S : List (Edge n)) (g : Finset (Fin n) → ℝ) :
    ∑ A, pihat q n A * suppEx q S (fun φ => g (φ A)) = ∑ A, pihat q n A * g A := by
  have h : ∀ A, suppEx q S (fun φ => g (φ A)) = ∑ B, suppKernel q S.get A B * g B := fun A =>
    (suppKernel_sum q S.get A g).symm
  simp only [h, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← pihat_stationary q S.get B, sum_mul]
  exact sum_congr rfl fun A _ => (mul_assoc _ _ _).symm

/-- **The averaged support-chain criterion.** -/
theorem RandomSchedule.advantage_opposite_le_osc [NeZero q] (hq : 2 ≤ q) (hn : 1 ≤ n) (X : RandomSchedule n)
    (hX : ∀ ω, EveryTouched (X.sched ω).get) {Q₁ Q₂ : Query} (hQ : Q₁.forward ≠ Q₂.forward) {d : ℝ}
    (hd : ∀ g : Finset (Fin n) → ℝ, (∀ A, 0 ≤ g A ∧ g A ≤ 1) → ∀ V W : Finset (Fin n), V.Nonempty → W.Nonempty →
      |(X.orient Q₂).mean (fun S => suppEx q S fun φ => g (φ V)) -
        (X.orient Q₂).mean (fun S => suppEx q S fun φ => g (φ W))| ≤ d)
    {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) : X.advantage Q₁ Q₂ x ≤ d := by
  obtain ⟨p, c, hp1, hc, hform⟩ := oppositeForm hq hn hQ α x
  have hp0 : ∀ s, 0 ≤ p s := fun s => (hc s 0).1.trans (hc s 0).2
  have e1 : X.advantage Q₁ Q₂ x = |∑ s, ∑ s', ∑ ω, X.prob ω *
      ((circuitKernel (q := q) (schedFor Q₂ (X.sched ω).get) s s' - haarKernel s s') * c s s')| := by
    have h1 : X.advantage Q₁ Q₂ x = |∑ ω, X.prob ω * acceptDiff (X.sched ω).get Q₁ Q₂ x| := by
      unfold RandomSchedule.advantage RandomSchedule.mean acceptDiff
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, X.sum_prob, one_mul]
    rw [h1]
    congr 1
    calc ∑ ω, X.prob ω * acceptDiff (X.sched ω).get Q₁ Q₂ x
        = ∑ ω, ∑ s, ∑ s', X.prob ω *
          ((circuitKernel (q := q) (schedFor Q₂ (X.sched ω).get) s s' - haarKernel s s') * c s s') := by
          refine sum_congr rfl fun ω _ => ?_
          rw [hform _ _ (hX ω), mul_sum]
          exact sum_congr rfl fun s _ => mul_sum _ _ _
      _ = _ := by
          rw [sum_comm]
          exact sum_congr rfl fun s _ => sum_comm
  rw [e1]
  have key : ∀ s, |∑ s', ∑ ω, X.prob ω *
      ((circuitKernel (q := q) (schedFor Q₂ (X.sched ω).get) s s' - haarKernel s s') * c s s')| ≤ p s * d := by
    intro s
    by_cases hs : s = 0
    · subst hs
      have h0 : ∀ ω s', circuitKernel (q := q) (schedFor Q₂ (X.sched ω).get) 0 s' -
          haarKernel (0 : PString n q) s' = 0 := by
        intro ω s'
        rw [circuitKernel_row_zero]
        simp [haarKernel]
      have hd0 : 0 ≤ d := by
        refine le_trans (abs_nonneg _) (hd (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) univ univ ?_ ?_) <;>
          exact ⟨⟨0, hn⟩, mem_univ _⟩
      simp only [h0, zero_mul, mul_zero, sum_const_zero, abs_zero]
      exact mul_nonneg (hp0 0) hd0
    have hV : (supp s).Nonempty := nonempty_iff_ne_empty.2 fun h => hs ((supp_eq_empty_iff s).1 h)
    obtain ⟨g, hg, hsum⟩ := exists_test_support hq (hc s)
    -- in terms of the support chain
    have e2 : ∑ s', ∑ ω, X.prob ω *
        ((circuitKernel (q := q) (schedFor Q₂ (X.sched ω).get) s s' - haarKernel s s') * c s s') =
        (X.orient Q₂).mean (fun S => suppEx q S fun φ => g (φ (supp s))) - ∑ A, pihat q n A * g A := by
      rw [sum_comm, ← X.mean_lastSched Q₂ fun S => suppEx q S fun φ => g (φ (supp s))]
      have h2 : ∀ ω, ∑ s', X.prob ω *
          ((circuitKernel (q := q) (schedFor Q₂ (X.sched ω).get) s s' - haarKernel s s') * c s s') =
          X.prob ω * (suppEx q (lastSched Q₂ (X.sched ω)) (fun φ => g (φ (supp s))) - ∑ A, pihat q n A * g A) := by
        intro ω
        rw [← mul_sum]
        congr 1
        simp only [supportLumping n q hq _ _ (everyTouched_schedFor (hX ω) Q₂) s, haarKernel_eq hq s _ hs, sub_mul,
          sum_sub_distrib, hsum]
        congr 1
        rw [suppKernel_get_ofFn, ofFn_schedFor]
        exact suppKernel_sum q _ _ g
      simp only [h2, mul_sub, sum_sub_distrib, ← sum_mul, X.sum_prob, one_mul]
      rfl
    have e3 : ∑ A, pihat q n A * g A =
        ∑ A, pihat q n A * (X.orient Q₂).mean fun S => suppEx q S fun φ => g (φ A) := by
      rw [← RandomSchedule.mean_const (X.orient Q₂) (∑ A, pihat q n A * g A)]
      simp only [← RandomSchedule.mean_const_mul, ← RandomSchedule.mean_sum]
      congr 1
      funext S
      exact (sum_pihat_mul q S g).symm
    -- normalize the test function
    have hscale : ∀ W : Finset (Fin n), W.Nonempty →
        |(X.orient Q₂).mean (fun S => suppEx q S fun φ => g (φ (supp s))) -
          (X.orient Q₂).mean (fun S => suppEx q S fun φ => g (φ W))| ≤ p s * d := by
      intro W hW
      rcases (hp0 s).eq_or_lt with h0 | hpos
      · have hg0 : ∀ A, g A = 0 := fun A => le_antisymm ((hg A).2.trans_eq h0.symm) (hg A).1
        simp only [hg0, sub_self, abs_zero, ← h0, zero_mul, le_refl]
      · have h3 := hd (fun A => g A / p s) (fun A => ⟨div_nonneg (hg A).1 hpos.le, (div_le_one hpos).2 (hg A).2⟩)
          (supp s) W hV hW
        have h4 : ∀ A, g A = p s * (g A / p s) := fun A => (mul_div_cancel₀ _ hpos.ne').symm
        have h5 : ∀ V : Finset (Fin n), (X.orient Q₂).mean (fun S => suppEx q S fun φ => g (φ V)) =
            p s * (X.orient Q₂).mean (fun S => suppEx q S fun φ => g (φ V) / p s) := fun V => by
          rw [← RandomSchedule.mean_const_mul]
          congr 1
          funext S
          rw [← suppEx_const_mul]
          congr 1
          funext φ
          exact h4 _
        rw [h5, h5, ← mul_sub, abs_mul, abs_of_pos hpos]
        exact mul_le_mul_of_nonneg_left h3 hpos.le
    rw [e2, e3]
    set G : Finset (Fin n) → ℝ := fun A => (X.orient Q₂).mean fun S => suppEx q S fun φ => g (φ A) with hG
    have e4 : G (supp s) - ∑ A, pihat q n A * G A = ∑ A, pihat q n A * (G (supp s) - G A) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_pihat hq hn, one_mul]
    change |G (supp s) - ∑ A, pihat q n A * G A| ≤ _
    rw [e4]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h6 : ∀ A, |pihat q n A * (G (supp s) - G A)| ≤ pihat q n A * (p s * d) := by
      intro A
      rw [abs_mul, abs_of_nonneg (pihat_nonneg hq hn A)]
      rcases A.eq_empty_or_nonempty with rfl | hA
      · simp [pihat]
      · exact mul_le_mul_of_nonneg_left (hscale A hA) (pihat_nonneg hq hn A)
    refine (sum_le_sum fun A _ => h6 A).trans_eq ?_
    rw [← sum_mul, sum_pihat hq hn, one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun s _ => key s).trans_eq ?_)
  rw [← sum_mul, hp1, one_mul]

end StrongDesign

end
