import ExactEntropy.Fluct.Process
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.PosDef
import ExactEntropy.Walk.Process

/-!
# `0 ≤ S_t ≤ log d`

The von Neumann entropy of `ρ_t = X_t / tr X_t` lies in `[0, log d]` pointwise (for every `B`: the eigenvalues of
`X_t = W_t†W_t` are nonnegative; if they all vanish, `S_t = 0` by Lean's `x/0 = 0`), hence so does its mean.
-/

open MeasureTheory Real
open scoped ComplexOrder

namespace Final

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- `X_t` is positive semidefinite (hence its eigenvalues are nonnegative). -/
private theorem EB_eig_nonneg (t : ℕ) (U : Fin t → Rqc.UG d) (i : Fin d) :
    0 ≤ Fluct.eig B t U i := by
  have hPSD : (Walk.X B t U).PosSemidef := by
    unfold Walk.X
    rw [Matrix.star_eq_conjTranspose]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  exact hPSD.eigenvalues_nonneg i

/-- `S = Σᵢ negMulLog (pᵢ)` with `pᵢ = eigᵢ / Σ eig`. -/
private theorem EB_S_eq_sum_negMulLog (t : ℕ) (U : Fin t → Rqc.UG d) :
    Fluct.S B t U = ∑ i, Real.negMulLog (Fluct.eig B t U i / ∑ j, Fluct.eig B t U j) := by
  unfold Fluct.S
  simp_rw [Real.negMulLog, neg_mul]
  rw [Finset.sum_neg_distrib]

/-- **Entropy is at most `log` of the ambient dimension.** For `p : Fin d → ℝ` a probability
vector (`0 ≤ p`, `Σ p = 1`), `Σᵢ negMulLog (pᵢ) ≤ log d`, via the concave Jensen inequality for
`negMulLog` applied with the uniform weights `1/d` and points `d • p`. -/
private theorem EB_entropy_le_log {d : ℕ} (hd : 0 < d) (p : Fin d → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ∑ i, Real.negMulLog (p i) ≤ Real.log d := by
  have hdR0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdne : (d : ℝ) ≠ 0 := hdR0.ne'
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin d)), (0 : ℝ) ≤ 1 / (d : ℝ) :=
    fun i _ => by positivity
  have hw1 : ∑ _i : Fin d, (1 : ℝ) / (d : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hxmem : ∀ i ∈ (Finset.univ : Finset (Fin d)), (d : ℝ) * p i ∈ Set.Ici (0 : ℝ) :=
    fun i _ => mul_nonneg hdR0.le (hp0 i)
  have hjensen := Real.concaveOn_negMulLog.le_map_sum hw0 hw1 hxmem
  simp only [smul_eq_mul] at hjensen
  -- `hjensen : Σᵢ (1/d) * negMulLog (d * pᵢ) ≤ negMulLog (Σᵢ (1/d) * (d * pᵢ))`
  have hsumx : ∑ i, (1 : ℝ) / d * ((d : ℝ) * p i) = 1 := by
    have e : ∀ i : Fin d, (1 : ℝ) / d * ((d : ℝ) * p i) = p i := fun i => by field_simp
    rw [Finset.sum_congr rfl (fun i _ => e i), hp1]
  rw [hsumx, Real.negMulLog_one] at hjensen
  have hterm : ∀ i : Fin d, (1 : ℝ) / d * Real.negMulLog ((d : ℝ) * p i)
      = p i * ((1 / d) * Real.negMulLog (d : ℝ)) + Real.negMulLog (p i) := by
    intro i
    rw [Real.negMulLog_mul]
    field_simp
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, ← Finset.sum_mul,
    hp1, one_mul] at hjensen
  have hlogd : (1 : ℝ) / d * Real.negMulLog (d : ℝ) = -Real.log (d : ℝ) := by
    show (1 : ℝ) / d * (-(d : ℝ) * Real.log (d : ℝ)) = -Real.log (d : ℝ)
    field_simp
  rw [hlogd] at hjensen
  linarith

theorem S_nonneg (t : ℕ) (U : Fin t → Rqc.UG d) : 0 ≤ Fluct.S B t U := by
  rw [EB_S_eq_sum_negMulLog]
  apply Finset.sum_nonneg
  intro i _
  set s := ∑ j, Fluct.eig B t U j with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ => EB_eig_nonneg B t U j
  rcases hs0.eq_or_lt with h0 | hspos
  · have heig0 : Fluct.eig B t U i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => EB_eig_nonneg B t U j)).1 h0.symm i
        (Finset.mem_univ i)
    simp [heig0]
  · have hle : Fluct.eig B t U i / s ≤ 1 := by
      rw [div_le_one hspos]
      exact Finset.single_le_sum (fun j _ => EB_eig_nonneg B t U j) (Finset.mem_univ i)
    have hge : 0 ≤ Fluct.eig B t U i / s := div_nonneg (EB_eig_nonneg B t U i) hs0
    exact Real.negMulLog_nonneg hge hle

theorem S_le_log (t : ℕ) (U : Fin t → Rqc.UG d) : Fluct.S B t U ≤ Real.log d := by
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · subst hd0
    simp [Fluct.S]
  · rw [EB_S_eq_sum_negMulLog]
    set s := ∑ j, Fluct.eig B t U j with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ => EB_eig_nonneg B t U j
    rcases hs0.eq_or_lt with h0 | hspos
    · have heig0 : ∀ i, Fluct.eig B t U i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => EB_eig_nonneg B t U j)).1 h0.symm i
          (Finset.mem_univ i)
      have hz : ∑ i, Real.negMulLog (Fluct.eig B t U i / s) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        simp [heig0 i]
      rw [hz]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
      exact Real.log_nonneg hd1
    · exact EB_entropy_le_log hdpos (fun i => Fluct.eig B t U i / s)
        (fun i => div_nonneg (EB_eig_nonneg B t U i) hs0)
        (by rw [← Finset.sum_div, div_self hspos.ne'])

theorem integral_S_nonneg (t : ℕ) : 0 ≤ ∫ U, Fluct.S B t U ∂(Walk.P t) :=
  integral_nonneg (fun U => S_nonneg B t U)

theorem integral_S_le_log (t : ℕ) : ∫ U, Fluct.S B t U ∂(Walk.P t) ≤ Real.log d := by
  by_cases hI : Integrable (fun U => Fluct.S B t U) (Walk.P t)
  · have h := integral_mono hI (integrable_const (Real.log (d : ℝ))) (fun U => S_le_log B t U)
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h
  · rw [integral_undef hI]
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · subst hd0
      simp
    · exact Real.log_nonneg (by exact_mod_cast hdpos)

end Final

#print axioms Final.S_nonneg
#print axioms Final.S_le_log
#print axioms Final.integral_S_nonneg
#print axioms Final.integral_S_le_log
