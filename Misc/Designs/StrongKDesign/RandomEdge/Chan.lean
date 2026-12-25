import Designs.KCopies.Averages.RandomEdge
import Designs.KCopies.Step2GatesToRegion.BlockAsRegion

/-!
# The averaged channel of i.i.d. random edges: decay from a static inequality

Setting of `Designs/KCopies/Averages/RandomEdge.lean`: `E = haarCE`, `Φ = Σ_e w_e E_e` (`avgGateCEw`), `x(ρ) = D(ρ‖Eρ)`,
`g_w(ρ) = Σ_e w_e D(ρ‖E_e ρ)` (`gAvgW`).

## Main results

* `Drel_haarCE_annChanW_le_exp`: if `x ≤ A g_w` on all states, then `x(Φ^T ρ) ≤ exp(−T/A) x(ρ)`;
* `parErrLe_iidLawW_of_static` (final reduction): if `x ≤ A g_w` on every positive definite state of trace one of
  the sector `(p, p')` (any reference `α`) and `T ≥ A log(n (p + p') log q / ε²)`, then
  `ParErrLe (iidLawW n q w T) p p' ε`; `weakErrLe_iidLawW_of_static`: all sectors `(p, 0)`, `p ≤ k`.
-/

open Matrix

open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## One averaged gate: the step lemma -/

section Step

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (w : Edge n → ℝ)

/-- If `x ≤ A g_w` at every positive definite state of trace one, then `x(Φ^T ρ) ≤ exp(−T/A) x(ρ)`. -/
theorem Drel_haarCE_annChanW_le_exp (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {A : ℝ} (hA : 0 < A)
    (hstat : ∀ σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ, σ.PosDef → σ.trace.re = 1 →
      Rqc.Drel σ (haarCE p p' α σ) ≤ A * gAvgW p p' α w σ)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) (T : ℕ) :
    Rqc.Drel (annChanW p p' α w T ρ) (haarCE p p' α (annChanW p p' α w T ρ)) ≤
      Real.exp (-(T : ℝ) / A) * Rqc.Drel ρ (haarCE p p' α ρ) := by
  have hE := isCondExp_haarCE (n := n) (q := q) p p' α
  induction T with
  | zero => simp [annChanW_zero]
  | succ T ih =>
    have hpd := posDef_annChanW p p' α w hw0 hw1 T hρ
    have htrT : (annChanW p p' α w T ρ).trace.re = 1 := by rw [trace_annChanW p p' α w hw1]; exact htr
    set σ := annChanW p p' α w T ρ with hσ
    have hstep := Drel_haarCE_avgGateCEw_le p p' α w hw0 hw1 hpd htrT
    have hx := hstat σ hpd htrT
    have hx0 : 0 ≤ Rqc.Drel σ (haarCE p p' α σ) :=
      Rqc.Drel_nonneg hpd.posSemidef (hE.posDef hpd) htrT (by rw [hE.trace]; exact htrT)
    have hexp : 1 - 1 / A ≤ Real.exp (-1 / A) := by
      have := Real.add_one_le_exp (-1 / A)
      have h2 : -1 / A = -(1 / A) := by ring
      rw [h2] at this ⊢
      linarith
    have hlin : Rqc.Drel σ (haarCE p p' α σ) - gAvgW p p' α w σ ≤
        (1 - 1 / A) * Rqc.Drel σ (haarCE p p' α σ) := by
      have : Rqc.Drel σ (haarCE p p' α σ) / A ≤ gAvgW p p' α w σ := by
        rw [div_le_iff₀ hA]; linarith
      have h3 : (1 - 1 / A) * Rqc.Drel σ (haarCE p p' α σ) =
          Rqc.Drel σ (haarCE p p' α σ) - Rqc.Drel σ (haarCE p p' α σ) / A := by ring
      linarith
    rw [annChanW_succ]
    have hcast : Real.exp (-((T + 1 : ℕ) : ℝ) / A) = Real.exp (-1 / A) * Real.exp (-(T : ℝ) / A) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hcast]
    calc _ ≤ (1 - 1 / A) * Rqc.Drel σ (haarCE p p' α σ) := hstep.trans hlin
      _ ≤ Real.exp (-1 / A) * Rqc.Drel σ (haarCE p p' α σ) := mul_le_mul_of_nonneg_right hexp hx0
      _ ≤ Real.exp (-1 / A) * (Real.exp (-(T : ℝ) / A) * Rqc.Drel ρ (haarCE p p' α ρ)) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = _ := by ring

end Step

/-! ## Pinsker plus density, and the final reduction -/

section Reduction

/-- **Final reduction.** Let `w` be a probability vector on the ordered pairs, `A > 0`, `ε > 0`, and suppose the
static inequality `D(ρ‖Eρ) ≤ A Σ_e w_e D(ρ‖E_e ρ)` holds for every reference system `α` and every positive
definite state `ρ` of trace one in the sector `(p, p')`. Then `T ≥ A log(n (p + p') log q / ε²)` gates give
`ParErrLe (iidLawW n q w T) p p' ε`. (Proof: `x(Φ^T ρ) ≤ exp(−T/A) x(ρ) ≤ exp(−T/A) · 2 n (p + p') log q ≤ 2 ε²`,
then Pinsker.) -/
theorem parErrLe_iidLawW_of_static (hq : 1 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    (p p' : ℕ) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε)
    (hstat : ∀ (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ), ρ.PosDef → ρ.trace.re = 1 →
        Rqc.Drel ρ (haarCE p p' α ρ) ≤ A * gAvgW p p' α w ρ)
    {T : ℕ} (hT : A * Real.log (((n * (p + p' : ℕ) : ℕ) : ℝ) * Real.log q / ε ^ 2) ≤ T) :
    ParErrLe (iidLawW n q w T) p p' ε := by
  refine parErrLe_iidLawW_of_Drel w hw0 hw1 T p p' hε.le ?_
  intro α _ _ σ hσ hσpd
  have htr : σ.trace.re = 1 := hσ.2
  have hdec := Drel_haarCE_annChanW_le_exp p p' α w hw0 hw1 hA (hstat α) hσpd htr T
  have hidx := Drel_haarCE_le_index_n p p' α hq hσpd htr
  set N : ℝ := ((n * (p + p') : ℕ) : ℝ) * Real.log q with hN
  have hN0 : 0 ≤ N := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  have hε2 : 0 < ε ^ 2 := by positivity
  have hexp : Real.exp (-(T : ℝ) / A) * N ≤ ε ^ 2 := by
    rcases hN0.eq_or_lt with h0 | hpos
    · rw [← h0]; simp [hε2.le]
    · have h1 : Real.log (N / ε ^ 2) ≤ (T : ℝ) / A := by
        rw [le_div_iff₀ hA, mul_comm]; exact hT
      have h2 : Real.exp (-(T : ℝ) / A) ≤ (N / ε ^ 2)⁻¹ := by
        have h3 : Real.exp (-(T : ℝ) / A) ≤ Real.exp (-Real.log (N / ε ^ 2)) :=
          Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
        rwa [Real.exp_neg, Real.exp_log (div_pos hpos hε2)] at h3
      calc Real.exp (-(T : ℝ) / A) * N ≤ (N / ε ^ 2)⁻¹ * N := mul_le_mul_of_nonneg_right h2 hpos.le
        _ = ε ^ 2 := by rw [inv_div, div_mul_cancel₀ _ hpos.ne']
  have hid2 : Rqc.Drel σ (haarCE p p' α σ) ≤ 2 * N := by rw [hN]; linarith
  calc _ ≤ Real.exp (-(T : ℝ) / A) * Rqc.Drel σ (haarCE p p' α σ) := hdec
    _ ≤ Real.exp (-(T : ℝ) / A) * (2 * N) := mul_le_mul_of_nonneg_left hid2 (Real.exp_pos _).le
    _ = 2 * (Real.exp (-(T : ℝ) / A) * N) := by ring
    _ ≤ 2 * ε ^ 2 := by linarith

/-- **Final reduction, weak designs**: if the static inequality holds in every sector `(p, 0)` with `p ≤ k`, then
`T ≥ A log(n k log q / ε²)` gates give `ParErrLe (iidLawW n q w T) p 0 ε` for every `p ≤ k`. -/
theorem weakErrLe_iidLawW_of_static (hq : 1 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) (k : ℕ) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε)
    (hstat : ∀ p ≤ k, ∀ (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg n q p 0 × α) (PReg n q p 0 × α) ℂ), ρ.PosDef → ρ.trace.re = 1 →
        Rqc.Drel ρ (haarCE p 0 α ρ) ≤ A * gAvgW p 0 α w ρ)
    {T : ℕ} (hT : A * Real.log (((n * k : ℕ) : ℝ) * Real.log q / ε ^ 2) ≤ T) :
    ∀ p ≤ k, ParErrLe (iidLawW n q w T) p 0 ε := by
  intro p hp
  refine parErrLe_iidLawW_of_static hq hw0 hw1 p 0 hA hε (hstat p hp) ?_
  have hlq := Real.log_natCast_nonneg q
  have hxy : ((n * (p + 0 : ℕ) : ℕ) : ℝ) * Real.log q / ε ^ 2 ≤ ((n * k : ℕ) : ℝ) * Real.log q / ε ^ 2 := by
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hlq) (by positivity)
    exact_mod_cast Nat.mul_le_mul_left n (by omega)
  have hx0 : 0 ≤ ((n * (p + 0 : ℕ) : ℕ) : ℝ) * Real.log q / ε ^ 2 := by positivity
  have hlog : Real.log (((n * (p + 0 : ℕ) : ℕ) : ℝ) * Real.log q / ε ^ 2) ≤
      max 0 (Real.log (((n * k : ℕ) : ℝ) * Real.log q / ε ^ 2)) := by
    rcases hx0.eq_or_lt with h | h
    · rw [← h]; simp
    · exact (Real.log_le_log h hxy).trans (le_max_right _ _)
  refine le_trans (mul_le_mul_of_nonneg_left hlog hA.le) ?_
  rcases le_total 0 (Real.log (((n * k : ℕ) : ℝ) * Real.log q / ε ^ 2)) with h | h
  · rw [max_eq_right h]; exact hT
  · rw [max_eq_left h, mul_zero]; exact Nat.cast_nonneg T

end Reduction

end StrongKDesign
