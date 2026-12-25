import RqcLean.Entropy.Chi2
import RqcLean.Matrix.Positive.Loewner

/-!
# The BKM path formula for the relative entropy

For positive definite `ρ, τ` of equal trace, with `ρ_t = τ + t(ρ − τ)` (`t ∈ [0, 1]`),

  `D(ρ‖τ) = ∫₀¹ (1 − t) ‖ρ − τ‖²_{ρ_t} dt`,

where `‖X‖²_ω = bkm ω X` is the squared BKM norm (Gao–Junge–LaRacuente–Li, arXiv 2209.11684, eq. (2.5)).

Proof: the path formula `log_diff_eq_iint` gives `D(ρ‖τ) = ∫₀¹ ⟨ρ, ρ − τ⟩_{ρ_t} dt`, and
`ρ = ρ_t + (1 − t)(ρ − τ)` with `⟨ρ_t, ρ − τ⟩_{ρ_t} = re tr(ρ − τ) = 0` (`bkmInner_self_left`). The path formula
is stated for `Fin d`; the general finite index type is reached by reindexing along `Fin (card ι) ≃ ι`, under
which resolvents, traces and hence `bkm` and the resolvent form of `D` are invariant.

## Main results

* `posDef_path`: `τ + t(ρ − τ) ≻ 0` for `ρ, τ ≻ 0` and `t ∈ [0, 1]`;
* `exists_common_shift_psd`: a uniform lower bound `τ + s(ρ − τ) ⪰ c` (`c > 0`) along the segment (`Fin d`);
* `integral_res_sub_eq_bkm_path`: the formula in resolvent form for `Fin d`;
* `trace_submatrix_equiv'`, `resolventAt_submatrix`, `bkmInner_submatrix`, `bkm_submatrix`: invariance under
  reindexing by an equivalence;
* `Drel_eq_integral_bkm`: the formula, with integrability of the integrand, for any finite index type.
-/

noncomputable section

namespace Rqc

open Matrix MeasureTheory Set
open scoped ComplexOrder

/-- A point of the segment between two positive definite matrices is positive definite. -/
theorem posDef_path {ι : Type*} [Fintype ι] {ρ τ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (hτ : τ.PosDef) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : (τ + t • (ρ - τ)).PosDef := by
  have e : τ + t • (ρ - τ) = (1 - t) • τ + t • ρ := by module
  rw [e]
  rcases (sub_nonneg.2 ht.2).eq_or_lt with h0 | h0
  · obtain rfl : t = 1 := by linarith
    simpa using hρ
  · exact (hτ.smul h0).add_posSemidef (hρ.posSemidef.smul ht.1)

section FinPath

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- A uniform positive lower bound along the segment `τ + s(ρ − τ)`, `s ∈ [0, 1]`. -/
theorem exists_common_shift_psd {ρ τ : Mat} (hρ : ρ.PosDef) (hτ : τ.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc (0:ℝ) 1, (τ + s • (ρ - τ) - c • (1 : Mat)).PosSemidef := by
  obtain ⟨a, ha, hA⟩ := exists_shift_psd hρ
  obtain ⟨b, hb, hB⟩ := exists_shift_psd hτ
  refine ⟨min a b, lt_min ha hb, fun s hs => ?_⟩
  have e : τ + s • (ρ - τ) - min a b • (1 : Mat)
      = (1 - s) • (τ - b • (1 : Mat)) + s • (ρ - a • (1 : Mat))
        + ((1 - s) * (b - min a b) + s * (a - min a b)) • (1 : Mat) := by module
  rw [e]
  have h1 : 0 ≤ 1 - s := by linarith [hs.2]
  refine ((hB.smul h1).add (hA.smul hs.1)).add (PosSemidef.one.smul ?_)
  have := mul_nonneg h1 (sub_nonneg.2 (min_le_right a b))
  have := mul_nonneg hs.1 (sub_nonneg.2 (min_le_left a b))
  linarith

/-- **BKM path formula, resolvent form** (`Fin d`): for `ρ, τ ≻ 0` of equal trace,
`∫₀^∞ re tr(ρ(R_τ − R_ρ)) du = ∫₀¹ (1 − t) ‖ρ − τ‖²_{τ + t(ρ−τ)} dt`, and the right integrand is integrable. -/
theorem integral_res_sub_eq_bkm_path {ρ τ : Mat} (hρ : ρ.PosDef) (hτ : τ.PosDef) (htr : ρ.trace = τ.trace) :
    IntervalIntegrable (fun t => (1 - t) * bkm (τ + t • (ρ - τ)) (ρ - τ)) volume 0 1 ∧
    ∫ u in Ioi (0:ℝ), (ρ * (resolventAt τ u - resolventAt ρ u)).trace.re
      = ∫ t in (0:ℝ)..1, (1 - t) * bkm (τ + t • (ρ - τ)) (ρ - τ) := by
  obtain ⟨c, hc, hΩ⟩ := exists_common_shift_psd hρ hτ
  have hpt : ∀ s ∈ Icc (0:ℝ) 1, ∫ u in Ioi (0:ℝ), resolventPhi ρ τ (ρ - τ) s u
      = (1 - s) * bkm (τ + s • (ρ - τ)) (ρ - τ) := by
    intro s hs
    have hPD : (τ + s • (ρ - τ)).PosDef := posDef_path hρ hτ hs
    have e1 : ∫ u in Ioi (0:ℝ), resolventPhi ρ τ (ρ - τ) s u = bkmInner (τ + s • (ρ - τ)) ρ (ρ - τ) := by
      unfold bkmInner resolventPhi
      rw [hρ.isHermitian.eq]
    have e2 : τ + s • (ρ - τ) + (1 - s) • (ρ - τ) = ρ := by module
    have h := bkmInner_add_left hPD (τ + s • (ρ - τ)) ((1 - s) • (ρ - τ)) (ρ - τ)
    rw [e2, bkmInner_self_left hPD, bkmInner_smul_left hPD, trace_sub, htr, sub_self, Complex.zero_re,
      zero_add] at h
    rw [e1, h]
    rfl
  have hD := log_diff_eq_iint (N := ρ) hc hΩ
  rw [add_sub_cancel] at hD
  have hint : IntegrableOn (fun s => ∫ u in Ioi (0:ℝ), resolventPhi ρ τ (ρ - τ) s u) (Ioc 0 1) :=
    (integrable_phi hc hΩ).integral_prod_left
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hint.congr_fun (fun s hs => hpt s (Ioc_subset_Icc_self hs)) measurableSet_Ioc
  · rw [← re_trace_mul_mlog_sub_eq_integral ρ hτ hρ, hD]
    exact intervalIntegral.integral_congr fun s hs => hpt s (by rwa [uIcc_of_le zero_le_one] at hs)

end FinPath

section Transport

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
local notation "Mat" => Matrix ι ι ℂ

omit [DecidableEq ι] [DecidableEq κ] in
/-- the trace is invariant under reindexing by an equivalence -/
theorem trace_submatrix_equiv' (A : Mat) : (A.submatrix e e).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => A i i)

/-- resolvents commute with reindexing by an equivalence -/
theorem resolventAt_submatrix (A : Mat) (u : ℝ) :
    resolventAt (A.submatrix e e) u = (resolventAt A u).submatrix e e := by
  unfold resolventAt
  rw [← inv_submatrix_equiv]
  congr 1
  ext i j
  simp [Matrix.one_apply]

/-- the BKM inner product is invariant under reindexing by an equivalence -/
theorem bkmInner_submatrix (ω X Y : Mat) :
    bkmInner (ω.submatrix e e) (X.submatrix e e) (Y.submatrix e e) = bkmInner ω X Y := by
  unfold bkmInner
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  simp only [resolventAt_submatrix, conjTranspose_submatrix, submatrix_mul_equiv, trace_submatrix_equiv']

/-- the BKM norm is invariant under reindexing by an equivalence -/
theorem bkm_submatrix (ω X : Mat) : bkm (ω.submatrix e e) (X.submatrix e e) = bkm ω X :=
  bkmInner_submatrix e ω X X

end Transport

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- **BKM path formula** (Gao–Junge–LaRacuente–Li, eq. (2.5)): for `ρ, τ ≻ 0` with `tr ρ = tr τ`,
`D(ρ‖τ) = ∫₀¹ (1 − t) ‖ρ − τ‖²_{τ + t(ρ−τ)} dt`, and the integrand is integrable on `[0, 1]`. -/
theorem Drel_eq_integral_bkm {ρ τ : Mat} (hρ : ρ.PosDef) (hτ : τ.PosDef) (htr : ρ.trace = τ.trace) :
    IntervalIntegrable (fun t => (1 - t) * bkm (τ + t • (ρ - τ)) (ρ - τ)) volume 0 1 ∧
    Drel ρ τ = ∫ t in (0:ℝ)..1, (1 - t) * bkm (τ + t • (ρ - τ)) (ρ - τ) := by
  set e := (Fintype.equivFin ι).symm
  have hρ' := hρ.submatrix e.injective
  have hτ' := hτ.submatrix e.injective
  have htr' : (ρ.submatrix e e).trace = (τ.submatrix e e).trace := by
    rw [trace_submatrix_equiv', trace_submatrix_equiv', htr]
  obtain ⟨h1, h2⟩ := integral_res_sub_eq_bkm_path hρ' hτ' htr'
  have hf : (fun t : ℝ => (1 - t) * bkm (τ.submatrix e e + t • (ρ.submatrix e e - τ.submatrix e e))
      (ρ.submatrix e e - τ.submatrix e e)) = fun t => (1 - t) * bkm (τ + t • (ρ - τ)) (ρ - τ) := by
    funext t
    have ea : τ.submatrix e e + t • (ρ.submatrix e e - τ.submatrix e e) = (τ + t • (ρ - τ)).submatrix e e := by
      ext i j; simp
    have eb : ρ.submatrix e e - τ.submatrix e e = (ρ - τ).submatrix e e := by
      ext i j; simp
    rw [ea, eb, bkm_submatrix]
  rw [hf] at h1 h2
  refine ⟨h1, ?_⟩
  rw [← h2]
  unfold Drel
  rw [re_trace_mul_mlog_sub_eq_integral ρ hτ hρ]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  simp only [Matrix.mul_sub, trace_sub, Complex.sub_re, resolventAt_submatrix, submatrix_mul_equiv,
    trace_submatrix_equiv']

end General

end Rqc

end
