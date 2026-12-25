import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.StartBound

/-!
# Unrolling the one-step recursion along the process

Section 5.1 of `Notes/13_12_single_log_middle_any_graph.tex`, the inequality labelled `e:unroll1`. If `H` satisfies the one-step
inequality (b) of Theorem 3 and `D` the source bound (c), then at an active state `s = (A, Γ, m)` with `Good Γ A`,

  `H(t+1, A) ≤ Q H(t) (s) + λ b_L |∂A|/(2E) + c_S c_D ∑_f j(t, f) σ_f(s)`,

where `Q H(t)` is the process operator applied to `s ↦ H(t, s.A)`; steps that reach size `L` are bounded by `b_L`.

## Main results

* `unroll_one`: the inequality above.
* `source_le`: the bookkeeping of the source terms in the induction on time.
-/

noncomputable section

namespace StrongKDesign.SetChain

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Exchange of a double sum over crossing edges and kept edges. -/
theorem sum_bd_sum_insert {E : ℝ} (hE : E ≠ 0) (j : Sym2 V → ℝ) (s : State V) :
    ∑ p ∈ bd G s.1, ∑ f ∈ insert s(p.1, p.2) s.2.1, j f = E * ∑ f, j f * sig G E f s := by
  have e1 : ∀ p : V × V, ∑ f ∈ insert s(p.1, p.2) s.2.1, j f =
      ∑ f, if f ∈ insert s(p.1, p.2) s.2.1 then j f else 0 := fun p => by
    rw [← sum_filter]; congr 1; ext f; simp
  simp_rw [e1]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, sig]
  field_simp

/-- **One step along the process** (`e:unroll1` in the note). -/
theorem unroll_one {lam E bL cS cD : ℝ} {L : ℕ} (hE : 0 < E) (hlam : 0 ≤ lam) (hbL : 0 ≤ bL)
    (hcS : 0 ≤ cS) {H D : ℕ → Finset V → ℝ} {j : ℕ → Sym2 V → ℝ}
    {Good : Finset (Sym2 V) → Finset V → Prop}
    (hHempty : ∀ t, H t ∅ = 0) (hHL : ∀ t A, A.card = L → H t A ≤ bL)
    (hstep : ∀ t A, 1 ≤ A.card → A.card < L →
      H (t + 1) A ≤ (1 - (bd G A).card / E) * H t A
        + lam / (2 * E) * ∑ p ∈ bd G A, (H t (A.erase p.1) + H t (insert p.2 A))
        + cS / E * ∑ p ∈ bd G A, D t (insert p.2 A))
    (hGoodD : ∀ t Γ S, Good Γ S → D t S ≤ cD * ∑ f ∈ Γ, j t f)
    (hGoodStep : ∀ Γ A p, Good Γ A → p ∈ bd G A →
      Good (insert s(p.1, p.2) Γ) (insert p.2 A) ∧ Good (insert s(p.1, p.2) Γ) (A.erase p.1))
    (t : ℕ) {s : State V} (hs : Good s.2.1 s.1) (hA1 : 1 ≤ s.1.card) (hAL : s.1.card < L) :
    H (t + 1) s.1 ≤ Q G lam E L (fun s' => H t s'.1) s + lam * bL * (bd G s.1).card / (2 * E)
      + cS * cD * ∑ f, j t f * sig G E f s := by
  have hc : 0 ≤ lam / (2 * E) := div_nonneg hlam (by linarith)
  have hminus : ∀ p ∈ bd G s.1, H t (s.1.erase p.1) = ind L (minus s p).1 * H t (minus s p).1 := by
    intro p hp
    show H t (s.1.erase p.1) = ind L (s.1.erase p.1) * H t (s.1.erase p.1)
    unfold ind
    by_cases h1 : 1 ≤ (s.1.erase p.1).card
    · rw [ite_eq_left ⟨h1, lt_of_le_of_lt card_erase_le hAL⟩, one_mul]
    · have : s.1.erase p.1 = ∅ := card_eq_zero.mp (by omega)
      rw [this, hHempty, mul_zero]
  have hplus : ∀ p ∈ bd G s.1, H t (insert p.2 s.1) ≤ ind L (plus s p).1 * H t (plus s p).1 + bL := by
    intro p hp
    show H t (insert p.2 s.1) ≤ ind L (insert p.2 s.1) * H t (insert p.2 s.1) + bL
    have hc' : (insert p.2 s.1).card = s.1.card + 1 := card_insert_of_notMem (mem_bd.mp hp).2.1
    unfold ind
    by_cases h1 : (insert p.2 s.1).card < L
    · rw [ite_eq_left ⟨by omega, h1⟩, one_mul]; linarith
    · rw [ite_eq_right (fun h => h1 h.2), zero_mul, zero_add]
      exact hHL t _ (by omega)
  have hpair : ∑ p ∈ bd G s.1, (H t (s.1.erase p.1) + H t (insert p.2 s.1))
      ≤ ∑ p ∈ bd G s.1, (ind L (minus s p).1 * H t (minus s p).1 + ind L (plus s p).1 * H t (plus s p).1)
        + (bd G s.1).card * bL := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    rw [hminus p hp]
    have := hplus p hp
    linarith
  have hD : ∑ p ∈ bd G s.1, D t (insert p.2 s.1) ≤ cD * (E * ∑ f, j t f * sig G E f s) := by
    rw [← sum_bd_sum_insert hE.ne' (j t) s, mul_sum]
    exact sum_le_sum fun p hp => hGoodD t _ _ (hGoodStep _ _ _ hs hp).1
  have h1 := hstep t s.1 hA1 hAL
  have h2 := mul_le_mul_of_nonneg_left hpair hc
  have h3 := mul_le_mul_of_nonneg_left hD (div_nonneg hcS hE.le)
  have e3 : cS / E * (cD * (E * ∑ f, j t f * sig G E f s)) = cS * cD * ∑ f, j t f * sig G E f s := by
    field_simp
  have e2 : lam / (2 * E) * ((bd G s.1).card * bL) = lam * bL * (bd G s.1).card / (2 * E) := by ring
  rw [Q_apply]
  linarith

/-- Bookkeeping of the source terms in the induction on time. -/
theorem source_le {κ : Type*} [Fintype κ] (a : ℕ → κ → ℝ) (P Qp sg : κ → ℝ) {om : ℝ} (hom : 0 ≤ om)
    (ha : ∀ t f, 0 ≤ a t f) (hP : ∀ f, om * sg f + om * Qp f ≤ P f) (hQ : ∀ f, 0 ≤ Qp f) (T : ℕ) :
    om * ∑ t ∈ range T, om ^ t * ∑ f, a t f * Qp f + ∑ t ∈ range (T + 1), om ^ (t + 1) * ∑ f, a t f * sg f
      ≤ ∑ t ∈ range (T + 1), om ^ t * ∑ f, a t f * P f := by
  rw [sum_range_succ, sum_range_succ, mul_sum, ← add_assoc, ← sum_add_distrib]
  have hlast : om ^ (T + 1) * ∑ f, a T f * sg f ≤ om ^ T * ∑ f, a T f * P f := by
    have e : om ^ (T + 1) * ∑ f, a T f * sg f = om ^ T * ∑ f, a T f * (om * sg f) := by
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun f _ => by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_ (ha T f))
      (pow_nonneg hom T)
    linarith [hP f, mul_nonneg hom (hQ f)]
  have hrest : ∑ t ∈ range T, (om * (om ^ t * ∑ f, a t f * Qp f) + om ^ (t + 1) * ∑ f, a t f * sg f)
      ≤ ∑ t ∈ range T, om ^ t * ∑ f, a t f * P f := by
    refine sum_le_sum fun t _ => ?_
    have e : om * (om ^ t * ∑ f, a t f * Qp f) + om ^ (t + 1) * ∑ f, a t f * sg f
        = om ^ t * ∑ f, a t f * (om * sg f + om * Qp f) := by
      simp only [mul_sum]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun f _ => by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hP f) (ha t f))
      (pow_nonneg hom t)
  linarith

end StrongKDesign.SetChain
