import RqcLean.Entropy.Tangent
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Algebra.Order.Chebyshev

/-!
# χ²-type bounds and contraction in the BKM norm

All statements are for `Matrix ι ι ℂ` with `ι` any finite index type; `R_ω(u) = (ω + u)⁻¹` is `resolventAt ω u`,
`⟨X, Y⟩_ω = bkmInner ω X Y` and `‖X‖²_ω = bkm ω X` (`RqcLean/Entropy/Tangent.lean`). For states `ρ, ω`,
`bkm ω (ρ − ω)` is the quantum χ²-divergence of Gao–Rouzé (arXiv 2102.04146, §2.3).

* **Scalar integrals**: `integral_mul_inv_mul_inv_self : ∫₀^∞ a (a+u)⁻² du = 1` and
  `integral_mul_inv3_add : ∫₀^∞ u (a+u)⁻²(b+u)⁻¹ + ∫₀^∞ u (b+u)⁻²(a+u)⁻¹ = ∫₀^∞ (a+u)⁻¹(b+u)⁻¹`.
* `bkmInner_self_left : ⟨ω, Y⟩_ω = re tr Y` (that is, `Γ_ω⁻¹ ω = 1`).
* `two_mul_integral_res3 : 2 ∫₀^∞ u re tr(R X R X R) du = ‖X‖²_ω` for Hermitian `X`.
* The pointwise identity `mul_resolventAt_sub_eq`:
  `ρ (R_ω − R_ρ) = ω R_ω X R_ω + u R_ω X R_ρ X R_ω`, `X = ρ − ω`.
* **R5 (χ² ≤ 2C·D)** `bkm_sub_le_Drel`: for `ρ, ω ≻ 0` with `re tr ρ = re tr ω` and `ρ ≤ C ω` (`C ≥ 1`),
  `‖ρ − ω‖²_ω ≤ 2C · D(ρ‖ω)`. This is the case `σ = ω` of Gao–Rouzé Lemma 2.4 (and the lower bound of their
  Lemma 2.2 with `k(C) ≥ 1/(2C)`). The proof needs no derivative of the logarithm: the integrand of
  `D(ρ‖ω) = ∫₀^∞ re tr ρ(R_ω − R_ρ)` is, by the pointwise identity, a term integrating to `re tr X = 0` plus
  `u re tr(R_ω X R_ρ X R_ω) ≥ C⁻¹ u re tr(R_ω X R_ω X R_ω)`, and the last integrates to `‖X‖²_ω / (2C)`.
  The upper bound `Drel_le_bkm : D(ρ‖ω) ≤ ‖ρ − ω‖²_ω` comes from the tangent inequality.
* **R3 (contraction in the BKM norm)** `bkm_map_le`: a map `T` that commutes with the two-sided multiplication
  `X ↦ f(ω) X f(ω)` for every real function `f` (for instance a conditional expectation onto an algebra that
  contains `ω`) and contracts the Hilbert–Schmidt norm by `c` (`‖T X‖²_HS ≤ c ‖X‖²_HS`) contracts the BKM norm by
  the same factor: `‖T X‖²_ω ≤ c ‖X‖²_ω`. `bkm_map_le_of_commute` states the hypothesis as bimodularity over the
  commutant of a set `G` containing `ω` in its commutant. `bkmInner_map_comm` moves such a map, when it is
  Hilbert–Schmidt self-adjoint, from one side of `⟨·,·⟩_ω` to the other.
* **BKM norm of a sum**: `bkm_sum_le : ‖Σ_{k∈s} Z_k‖²_ω ≤ |s| Σ_{k∈s} ‖Z_k‖²_ω` (from the triangle inequality
  `sqrt_bkm_sum_le`); `bkm_zero_right`, `bkm_neg`.
-/

noncomputable section

namespace Rqc

open Matrix MeasureTheory Set Filter Topology
open scoped ComplexOrder

section Scalar

/-- `∫₀^∞ a (a+u)⁻² du = 1` for `a > 0` -/
theorem integral_mul_inv_mul_inv_self {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi (0:ℝ), a * ((a + u)⁻¹ * (a + u)⁻¹) = 1 := by
  have hderiv : ∀ x ∈ Ici (0:ℝ),
      HasDerivAt (fun u : ℝ => -a * (a + u)⁻¹) (a * ((a + x)⁻¹ * (a + x)⁻¹)) x := by
    intro x hx
    have hx : (0:ℝ) ≤ x := hx
    have hne : a + x ≠ 0 := (by linarith : (0:ℝ) < a + x).ne'
    have h := (((hasDerivAt_id' x).const_add a).inv hne).const_mul (-a)
    convert h using 1
    simp only [div_eq_mul_inv, ← inv_pow]
    ring
  have hlim : Tendsto (fun u : ℝ => -a * (a + u)⁻¹) atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ => (a + u)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left atTop a tendsto_id : Tendsto (fun u : ℝ => a + u) atTop atTop)
    simpa using h0.const_mul (-a)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    ((integrableOn_inv_mul_inv ha ha).const_mul a) hlim
  rw [h, add_zero, zero_sub, neg_mul, neg_neg, mul_inv_cancel₀ ha.ne']

/-- `u ↦ u (a+u)⁻²(b+u)⁻¹` is integrable on `(0, ∞)` for `a, b > 0` -/
theorem integrableOn_mul_inv3 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => u * ((a + u)⁻¹ * (a + u)⁻¹ * (b + u)⁻¹)) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_inv_mul_inv ha hb)
    (by fun_prop : Measurable fun u : ℝ => u * ((a + u)⁻¹ * (a + u)⁻¹ * (b + u)⁻¹)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
  have hu : (0:ℝ) < u := hu
  have hau : 0 < a + u := by linarith
  have hbu : 0 < b + u := by linarith
  have h1 : u * (a + u)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hau]; linarith
  have hnn : 0 ≤ u * ((a + u)⁻¹ * (a + u)⁻¹ * (b + u)⁻¹) :=
    mul_nonneg hu.le (mul_nonneg (mul_nonneg (inv_nonneg.2 hau.le) (inv_nonneg.2 hau.le)) (inv_nonneg.2 hbu.le))
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  calc u * ((a + u)⁻¹ * (a + u)⁻¹ * (b + u)⁻¹) = (u * (a + u)⁻¹) * ((a + u)⁻¹ * (b + u)⁻¹) := by ring
    _ ≤ 1 * ((a + u)⁻¹ * (b + u)⁻¹) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (inv_nonneg.2 hau.le) (inv_nonneg.2 hbu.le))
    _ = (a + u)⁻¹ * (b + u)⁻¹ := one_mul _

/-- `∫₀^∞ u (a+u)⁻²(b+u)⁻¹ du + ∫₀^∞ u (b+u)⁻²(a+u)⁻¹ du = ∫₀^∞ (a+u)⁻¹(b+u)⁻¹ du` for `a, b > 0`: the
difference of the integrands is the derivative of `−u (a+u)⁻¹(b+u)⁻¹`. -/
theorem integral_mul_inv3_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ u in Ioi (0:ℝ), u * ((a + u)⁻¹ * (a + u)⁻¹ * (b + u)⁻¹))
      + ∫ u in Ioi (0:ℝ), u * ((b + u)⁻¹ * (b + u)⁻¹ * (a + u)⁻¹)
      = ∫ u in Ioi (0:ℝ), (a + u)⁻¹ * (b + u)⁻¹ := by
  have I0 := integrableOn_inv_mul_inv ha hb
  have I1 := integrableOn_mul_inv3 ha hb
  have I2 := integrableOn_mul_inv3 hb ha
  have I01 : IntegrableOn (fun u : ℝ => (a + u)⁻¹ * (b + u)⁻¹ - u * ((a + u)⁻¹ * (a + u)⁻¹ * (b + u)⁻¹))
      (Ioi 0) := I0.sub I1
  have I012 : IntegrableOn (fun u : ℝ => (a + u)⁻¹ * (b + u)⁻¹ - u * ((a + u)⁻¹ * (a + u)⁻¹ * (b + u)⁻¹)
      - u * ((b + u)⁻¹ * (b + u)⁻¹ * (a + u)⁻¹)) (Ioi 0) := I01.sub I2
  have hderiv : ∀ x ∈ Ici (0:ℝ), HasDerivAt (fun u : ℝ => u * ((a + u)⁻¹ * (b + u)⁻¹))
      ((a + x)⁻¹ * (b + x)⁻¹ - x * ((a + x)⁻¹ * (a + x)⁻¹ * (b + x)⁻¹)
        - x * ((b + x)⁻¹ * (b + x)⁻¹ * (a + x)⁻¹)) x := by
    intro x hx
    have hx : (0:ℝ) ≤ x := hx
    have hax : a + x ≠ 0 := (by linarith : (0:ℝ) < a + x).ne'
    have hbx : b + x ≠ 0 := (by linarith : (0:ℝ) < b + x).ne'
    have hA := ((hasDerivAt_id' x).const_add a).inv hax
    have hB := ((hasDerivAt_id' x).const_add b).inv hbx
    have h := (hasDerivAt_id' x).mul (hA.mul hB)
    convert h using 1
    simp only [div_eq_mul_inv, ← inv_pow, Pi.mul_apply, Pi.inv_apply]
    ring
  have hlim : Tendsto (fun u : ℝ => u * ((a + u)⁻¹ * (b + u)⁻¹)) atTop (𝓝 0) := by
    have hb0 : Tendsto (fun u : ℝ => (b + u)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left atTop b tendsto_id : Tendsto (fun u : ℝ => b + u) atTop atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb0 ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with u hu
      have hau : 0 < a + u := by linarith
      have hbu : 0 < b + u := by linarith
      exact mul_nonneg hu (mul_nonneg (inv_nonneg.2 hau.le) (inv_nonneg.2 hbu.le))
    · filter_upwards [eventually_ge_atTop 0] with u hu
      have hau : 0 < a + u := by linarith
      have hbu : 0 < b + u := by linarith
      have h1 : u * (a + u)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hau]; linarith
      calc u * ((a + u)⁻¹ * (b + u)⁻¹) = (u * (a + u)⁻¹) * (b + u)⁻¹ := by ring
        _ ≤ 1 * (b + u)⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hbu.le)
        _ = (b + u)⁻¹ := one_mul _
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv I012 hlim
  rw [integral_sub I01 I2, integral_sub I0 I1] at h
  simp only [zero_mul, sub_zero] at h
  linarith

end Scalar

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- `⟨ω, Y⟩_ω = re tr Y` for `ω ≻ 0`, i.e. `Γ_ω⁻¹ ω = ∫₀^∞ (ω+u)⁻¹ ω (ω+u)⁻¹ du = 1`. -/
theorem bkmInner_self_left {ω : Mat} (hω : ω.PosDef) (Y : Mat) : bkmInner ω ω Y = Y.trace.re := by
  have hpt : ∀ u ∈ Ioi (0:ℝ), (ωᴴ * (resolventAt ω u * Y * resolventAt ω u)).trace.re
      = ∑ i, (((hω.isHermitian.eigenvectorUnitary : Mat)ᴴ * Y *
          (hω.isHermitian.eigenvectorUnitary : Mat)) i i).re *
          (hω.isHermitian.eigenvalues i * ((hω.isHermitian.eigenvalues i + u)⁻¹ *
            (hω.isHermitian.eigenvalues i + u)⁻¹)) := by
    intro u hu
    rw [hω.isHermitian.eq, re_trace_mul_res_sandwich ω Y hω (le_of_lt hu), eig_conj_self hω.isHermitian]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [diagonal_apply_eq, Complex.re_ofReal_mul]; ring
    · intro j _ hji
      rw [diagonal_apply_ne _ (Ne.symm hji), zero_mul, Complex.zero_re, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  unfold bkmInner
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_finsetSum]
  · have hi : ∀ i, ∫ u in Ioi (0:ℝ), (((hω.isHermitian.eigenvectorUnitary : Mat)ᴴ * Y *
          (hω.isHermitian.eigenvectorUnitary : Mat)) i i).re *
          (hω.isHermitian.eigenvalues i * ((hω.isHermitian.eigenvalues i + u)⁻¹ *
            (hω.isHermitian.eigenvalues i + u)⁻¹))
        = (((hω.isHermitian.eigenvectorUnitary : Mat)ᴴ * Y *
          (hω.isHermitian.eigenvectorUnitary : Mat)) i i).re := by
      intro i
      rw [integral_const_mul, integral_mul_inv_mul_inv_self (hω.eigenvalues_pos i), mul_one]
    simp only [hi]
    have htr : ((hω.isHermitian.eigenvectorUnitary : Mat)ᴴ * Y *
        (hω.isHermitian.eigenvectorUnitary : Mat)).trace = Y.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, eig_unitary' hω.isHermitian, Matrix.one_mul]
    rw [← htr, Matrix.trace, Complex.re_sum]
    rfl
  · intro i _
    exact ((integrableOn_inv_mul_inv (hω.eigenvalues_pos i) (hω.eigenvalues_pos i)).const_mul _).const_mul _

/-- eigen-sum form of `re tr(R X R X R)`, `R = (ω+u)⁻¹`, in the eigenbasis `V` of `ω ≻ 0`, with
`Y = Vᴴ X V` -/
theorem re_trace_res3_eq {ω : Mat} (hω : ω.PosDef) (X : Mat) {u : ℝ} (hu : 0 ≤ u) :
    (resolventAt ω u * X * resolventAt ω u * X * resolventAt ω u).trace.re
      = ∑ i, ∑ j, (((hω.isHermitian.eigenvectorUnitary : Mat)ᴴ * X *
          (hω.isHermitian.eigenvectorUnitary : Mat)) i j *
          ((hω.isHermitian.eigenvectorUnitary : Mat)ᴴ * X * (hω.isHermitian.eigenvectorUnitary : Mat)) j i).re *
          ((hω.isHermitian.eigenvalues i + u)⁻¹ * (hω.isHermitian.eigenvalues i + u)⁻¹ *
            (hω.isHermitian.eigenvalues j + u)⁻¹) := by
  have hpos : ∀ k, 0 < hω.isHermitian.eigenvalues k + u := fun k => by linarith [hω.eigenvalues_pos k]
  have e1 : resolventAt ω u * X * resolventAt ω u * X * resolventAt ω u
      = (resolventAt ω u * X) * (resolventAt ω u * X * resolventAt ω u) := by
    simp only [Matrix.mul_assoc]
  rw [e1, re_trace_mul_res_sandwich (resolventAt ω u * X) X hω hu]
  have e2 : (hω.isHermitian.eigenvectorUnitary : Mat)ᴴ * (resolventAt ω u * X) *
      (hω.isHermitian.eigenvectorUnitary : Mat)
      = diagonal (fun k => (((hω.isHermitian.eigenvalues k + u)⁻¹ : ℝ) : ℂ)) *
        ((hω.isHermitian.eigenvectorUnitary : Mat)ᴴ * X * (hω.isHermitian.eigenvectorUnitary : Mat)) := by
    rw [res_eig hω.isHermitian u (fun k => (hpos k).ne')]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (hω.isHermitian.eigenvectorUnitary : Mat)ᴴ (hω.isHermitian.eigenvectorUnitary : Mat),
      eig_unitary hω.isHermitian, Matrix.one_mul]
  rw [e2]
  have hre : ∀ (r : ℝ) (z w : ℂ), ((r : ℂ) * z * w).re = r * (z * w).re := fun r z w => by
    rw [mul_assoc, Complex.re_ofReal_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [diagonal_mul, hre]
  ring

/-- `u ↦ u re tr(R X R X R)` is integrable on `(0, ∞)` for `ω ≻ 0` -/
theorem integrableOn_mul_re_trace_res3 {ω : Mat} (hω : ω.PosDef) (X : Mat) :
    IntegrableOn (fun u : ℝ =>
      u * (resolventAt ω u * X * resolventAt ω u * X * resolventAt ω u).trace.re) (Ioi 0) := by
  refine IntegrableOn.congr_fun (integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ =>
      (integrableOn_mul_inv3 (hω.eigenvalues_pos i) (hω.eigenvalues_pos j)).const_mul
        (((hω.isHermitian.eigenvectorUnitary : Mat)ᴴ * X * (hω.isHermitian.eigenvectorUnitary : Mat)) i j *
          ((hω.isHermitian.eigenvectorUnitary : Mat)ᴴ * X *
            (hω.isHermitian.eigenvectorUnitary : Mat)) j i).re)
    (fun u hu => ?_) measurableSet_Ioi
  rw [re_trace_res3_eq hω X (le_of_lt hu), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `2 ∫₀^∞ u re tr(R X R X R) du = ‖X‖²_ω` for Hermitian `X` and `ω ≻ 0`, `R = (ω+u)⁻¹`. -/
theorem two_mul_integral_res3 {ω : Mat} (hω : ω.PosDef) {X : Mat} (hX : X.IsHermitian) :
    2 * ∫ u in Ioi (0:ℝ), u * (resolventAt ω u * X * resolventAt ω u * X * resolventAt ω u).trace.re
      = bkm ω X := by
  set V : Mat := (hω.isHermitian.eigenvectorUnitary : Mat) with hV
  set w : ι → ℝ := hω.isHermitian.eigenvalues with hw
  set Y : Mat := Vᴴ * X * V with hY
  have hwpos : ∀ k, 0 < w k := hω.eigenvalues_pos
  set c : ι → ι → ℝ := fun i j => (Y i j * Y j i).re with hc
  have hcs : ∀ i j, c i j = c j i := fun i j => by simp only [hc]; rw [mul_comm]
  have hint : ∀ i j, IntegrableOn (fun u : ℝ => c i j * (u * ((w i + u)⁻¹ * (w i + u)⁻¹ * (w j + u)⁻¹)))
      (Ioi 0) := fun i j => (integrableOn_mul_inv3 (hwpos i) (hwpos j)).const_mul _
  -- left side as a double sum
  have hL : ∫ u in Ioi (0:ℝ), u * (resolventAt ω u * X * resolventAt ω u * X * resolventAt ω u).trace.re
      = ∑ i, ∑ j, c i j * ∫ u in Ioi (0:ℝ), u * ((w i + u)⁻¹ * (w i + u)⁻¹ * (w j + u)⁻¹) := by
    have hpt : ∀ u ∈ Ioi (0:ℝ),
        u * (resolventAt ω u * X * resolventAt ω u * X * resolventAt ω u).trace.re
          = ∑ i, ∑ j, c i j * (u * ((w i + u)⁻¹ * (w i + u)⁻¹ * (w j + u)⁻¹)) := by
      intro u hu
      rw [re_trace_res3_eq hω X (le_of_lt hu), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hc, hY, hV, hw]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact integral_const_mul _ _
  -- right side as a double sum
  have hR : bkm ω X = ∑ i, ∑ j, c i j * ∫ u in Ioi (0:ℝ), (w i + u)⁻¹ * (w j + u)⁻¹ := by
    have hpt : ∀ u ∈ Ioi (0:ℝ), (Xᴴ * (resolventAt ω u * X * resolventAt ω u)).trace.re
        = ∑ i, ∑ j, c i j * ((w i + u)⁻¹ * (w j + u)⁻¹) := by
      intro u hu
      rw [hX.eq, re_trace_mul_res_sandwich X X hω (le_of_lt hu)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [hc, hY, hV, hw]
      ring
    unfold bkm bkmInner
    have hint' : ∀ i j, IntegrableOn (fun u : ℝ => c i j * ((w i + u)⁻¹ * (w j + u)⁻¹)) (Ioi 0) :=
      fun i j => (integrableOn_inv_mul_inv (hwpos i) (hwpos j)).const_mul _
    rw [setIntegral_congr_fun measurableSet_Ioi hpt,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint' i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint' i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact integral_const_mul _ _
  rw [hL, hR, two_mul]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hcs j i, ← mul_add, integral_mul_inv3_add (hwpos i) (hwpos j)]

/-- algebraic core of `mul_resolventAt_sub_eq`: if `R`, `S` invert `ω + u`, `ρ + u`, then
`ρ (R − S) = ω R (ρ−ω) R + u R (ρ−ω) S (ρ−ω) R`. -/
theorem mul_inv_sub_inv_eq_aux {ω ρ R S : Mat} (u : ℝ) (hR1 : R * (ω + u • (1 : Mat)) = 1)
    (hR2 : (ω + u • (1 : Mat)) * R = 1) (hS1 : S * (ρ + u • (1 : Mat)) = 1)
    (hS2 : (ρ + u • (1 : Mat)) * S = 1) :
    ρ * (R - S) = ω * (R * (ρ - ω) * R) + u • (R * (ρ - ω) * S * (ρ - ω) * R) := by
  obtain ⟨A, rfl⟩ : ∃ A : Mat, ω = A - u • (1 : Mat) := ⟨ω + u • (1 : Mat), by abel⟩
  obtain ⟨B, rfl⟩ : ∃ B : Mat, ρ = B - u • (1 : Mat) := ⟨ρ + u • (1 : Mat), by abel⟩
  simp only [sub_add_cancel] at hR1 hR2 hS1 hS2
  have e : B - u • (1 : Mat) - (A - u • (1 : Mat)) = B - A := by abel
  rw [e]
  have hAR : ∀ M : Mat, A * (R * M) = M := fun M => by rw [← Matrix.mul_assoc, hR2, Matrix.one_mul]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc, hR1, hR2, hS1, hS2, hAR]
  module

/-- **Pointwise identity** for the relative-entropy integrand: with `R = (ω+u)⁻¹`, `S = (ρ+u)⁻¹`, `X = ρ − ω`,
`ρ (R − S) = ω R X R + u R X S X R` (`ω, ρ ≻ 0`, `u ≥ 0`). -/
theorem mul_resolventAt_sub_eq {ρ ω : Mat} (hρ : ρ.PosDef) (hω : ω.PosDef) {u : ℝ} (hu : 0 ≤ u) :
    ρ * (resolventAt ω u - resolventAt ρ u)
      = ω * (resolventAt ω u * (ρ - ω) * resolventAt ω u)
        + u • (resolventAt ω u * (ρ - ω) * resolventAt ρ u * (ρ - ω) * resolventAt ω u) :=
  mul_inv_sub_inv_eq_aux u (Matrix.nonsing_inv_mul _ (isUnit_det_add_smul_one hω hu))
    (Matrix.mul_nonsing_inv _ (isUnit_det_add_smul_one hω hu))
    (Matrix.nonsing_inv_mul _ (isUnit_det_add_smul_one hρ hu))
    (Matrix.mul_nonsing_inv _ (isUnit_det_add_smul_one hρ hu))

/-- `(c A)⁻¹ = c⁻¹ A⁻¹` for a real `c ≠ 0` and invertible `A` -/
theorem inv_real_smul {A : Mat} (hA : IsUnit A.det) {c : ℝ} (hc : c ≠ 0) : (c • A)⁻¹ = c⁻¹ • A⁻¹ :=
  Matrix.inv_eq_left_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, Matrix.nonsing_inv_mul _ hA])

/-- If `ρ ≤ C ω` with `C ≥ 1`, then `(ρ+u)⁻¹ ≥ C⁻¹ (ω+u)⁻¹`, hence for Hermitian `X`,
`re tr(R X S X R) ≥ C⁻¹ re tr(R X R X R)` with `R = (ω+u)⁻¹`, `S = (ρ+u)⁻¹`. -/
theorem re_trace_res_mixed_ge {ρ ω : Mat} (hρ : ρ.PosDef) (hω : ω.PosDef) {C : ℝ} (hC : 1 ≤ C)
    (hle : (C • ω - ρ).PosSemidef) {X : Mat} (hX : X.IsHermitian) {u : ℝ} (hu : 0 ≤ u) :
    C⁻¹ * (resolventAt ω u * X * resolventAt ω u * X * resolventAt ω u).trace.re
      ≤ (resolventAt ω u * X * resolventAt ρ u * X * resolventAt ω u).trace.re := by
  have hC0 : 0 < C := by linarith
  have hA := posDef_add_smul_one hω hu
  have hB := posDef_add_smul_one hρ hu
  have hle' : (C • (ω + u • (1 : Mat)) - (ρ + u • (1 : Mat))).PosSemidef := by
    have e : C • (ω + u • (1 : Mat)) - (ρ + u • (1 : Mat)) = (C • ω - ρ) + ((C - 1) * u) • (1 : Mat) := by
      module
    rw [e]
    exact hle.add (PosSemidef.one.smul (mul_nonneg (by linarith) hu))
  have hd := posSemidef_inv_sub_inv hB hle'
  rw [inv_real_smul ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit) hC0.ne'] at hd
  have hR : (resolventAt ω u)ᴴ = resolventAt ω u := (posDef_resolventAt hω hu).isHermitian.eq
  have h0 := hd.conjTranspose_mul_mul_same (X * resolventAt ω u)
  have e : (X * resolventAt ω u)ᴴ * ((ρ + u • (1 : Mat))⁻¹ - C⁻¹ • (ω + u • (1 : Mat))⁻¹) *
      (X * resolventAt ω u)
      = resolventAt ω u * X * resolventAt ρ u * X * resolventAt ω u
        - C⁻¹ • (resolventAt ω u * X * resolventAt ω u * X * resolventAt ω u) := by
    rw [conjTranspose_mul, hR, hX.eq]
    unfold resolventAt
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [e] at h0
  have h1 := re_trace_mul_nonneg h0 PosSemidef.one
  rw [Matrix.mul_one, trace_sub, trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul] at h1
  linarith

/-- **χ² ≤ 2C·D (R5).** For `ρ, ω ≻ 0` with `re tr ρ = re tr ω` and `ρ ≤ C ω` (`C ≥ 1`; for states `C ≥ 1` is
automatic), `‖ρ − ω‖²_ω ≤ 2C · D(ρ‖ω)`. This is the case `σ = ω` of Gao–Rouzé Lemma 2.4. -/
theorem bkm_sub_le_Drel {ρ ω : Mat} (hρ : ρ.PosDef) (hω : ω.PosDef) (htr : ρ.trace.re = ω.trace.re)
    {C : ℝ} (hC : 1 ≤ C) (hle : (C • ω - ρ).PosSemidef) : bkm ω (ρ - ω) ≤ 2 * C * Drel ρ ω := by
  have hC0 : 0 < C := by linarith
  have hX : (ρ - ω).IsHermitian := hρ.isHermitian.sub hω.isHermitian
  have hD : Drel ρ ω = ∫ u in Ioi (0:ℝ), (ρ * (resolventAt ω u - resolventAt ρ u)).trace.re :=
    re_trace_mul_mlog_sub_eq_integral ρ hω hρ
  have hI1 : ∫ u in Ioi (0:ℝ), (ω * (resolventAt ω u * (ρ - ω) * resolventAt ω u)).trace.re = 0 := by
    have h := bkmInner_self_left hω (ρ - ω)
    unfold bkmInner at h
    rw [hω.isHermitian.eq] at h
    rw [h, trace_sub, Complex.sub_re, htr, sub_self]
  have hI2 := two_mul_integral_res3 hω hX
  have J1 := integrableOn_re_trace_res_sandwich ω (ρ - ω) hω
  have J2 := (integrableOn_mul_re_trace_res3 hω (ρ - ω)).const_mul C⁻¹
  have hlow : ∫ u in Ioi (0:ℝ), ((ω * (resolventAt ω u * (ρ - ω) * resolventAt ω u)).trace.re
        + C⁻¹ * (u * (resolventAt ω u * (ρ - ω) * resolventAt ω u * (ρ - ω) * resolventAt ω u).trace.re))
      ≤ Drel ρ ω := by
    rw [hD]
    refine setIntegral_mono_on (J1.add J2) (integrableOn_re_trace_res_sub ρ hω hρ) measurableSet_Ioi
      fun u hu => ?_
    have hu : (0:ℝ) ≤ u := le_of_lt hu
    rw [mul_resolventAt_sub_eq hρ hω hu, trace_add, Complex.add_re, trace_smul, Complex.smul_re, smul_eq_mul]
    have h := re_trace_res_mixed_ge hρ hω hC hle hX hu
    have h' := mul_le_mul_of_nonneg_left h hu
    nlinarith [h']
  rw [integral_add J1 J2, hI1, integral_const_mul, zero_add] at hlow
  have h3 := (inv_mul_le_iff₀ hC0).mp hlow
  linarith

/-- **Upper bound** `D(ρ‖ω) ≤ ‖ρ − ω‖²_ω` for `ρ, ω ≻ 0` with `re tr ρ = re tr ω` (Gao–Rouzé Remark 2.3), from the
tangent inequality. -/
theorem Drel_le_bkm {ρ ω : Mat} (hρ : ρ.PosDef) (hω : ω.PosDef) (htr : ρ.trace.re = ω.trace.re) :
    Drel ρ ω ≤ bkm ω (ρ - ω) := by
  have h := re_trace_mul_mlog_sub_le_bkmInner hρ.posSemidef hω hρ
  have e : bkmInner ω ρ (ρ - ω) = bkm ω (ρ - ω) := by
    have h1 := bkmInner_add_left hω (ρ - ω) ω (ρ - ω)
    rw [sub_add_cancel, bkmInner_self_left hω, trace_sub, Complex.sub_re, htr, sub_self, add_zero] at h1
    exact h1
  rw [e] at h
  exact h

/-- **Two-sided comparison** `‖ρ − ω‖²_ω / (2C) ≤ D(ρ‖ω) ≤ ‖ρ − ω‖²_ω` under the hypotheses of
`bkm_sub_le_Drel`. -/
theorem bkm_div_le_Drel_le_bkm {ρ ω : Mat} (hρ : ρ.PosDef) (hω : ω.PosDef) (htr : ρ.trace.re = ω.trace.re)
    {C : ℝ} (hC : 1 ≤ C) (hle : (C • ω - ρ).PosSemidef) :
    bkm ω (ρ - ω) / (2 * C) ≤ Drel ρ ω ∧ Drel ρ ω ≤ bkm ω (ρ - ω) := by
  refine ⟨?_, Drel_le_bkm hρ hω htr⟩
  rw [div_le_iff₀ (by linarith)]
  linarith [bkm_sub_le_Drel hρ hω htr hC hle]

/-! ### R3: contraction in the BKM norm -/

/-- the square root `Q = cfc (x ↦ √((x+u)⁻¹)) ω` of the resolvent: `Q Q = (ω+u)⁻¹` and `Qᴴ = Q` -/
theorem cfc_sqrt_resolvent {ω : Mat} (hω : ω.PosDef) {u : ℝ} (hu : 0 ≤ u) :
    cfc (fun x : ℝ => √((x + u)⁻¹)) ω * cfc (fun x : ℝ => √((x + u)⁻¹)) ω = resolventAt ω u ∧
      (cfc (fun x : ℝ => √((x + u)⁻¹)) ω)ᴴ = cfc (fun x : ℝ => √((x + u)⁻¹)) ω := by
  have hpos : ∀ k, 0 < hω.isHermitian.eigenvalues k + u := fun k => by linarith [hω.eigenvalues_pos k]
  have hQ : cfc (fun x : ℝ => √((x + u)⁻¹)) ω
      = (hω.isHermitian.eigenvectorUnitary : Mat) *
        diagonal (fun k => ((√((hω.isHermitian.eigenvalues k + u)⁻¹) : ℝ) : ℂ)) *
        (hω.isHermitian.eigenvectorUnitary : Mat)ᴴ := by
    rw [hω.isHermitian.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    simp only [Function.comp_def]
    rfl
  rw [hQ, res_eig hω.isHermitian u (fun k => (hpos k).ne')]
  constructor
  · have e : (hω.isHermitian.eigenvectorUnitary : Mat) *
        diagonal (fun k => ((√((hω.isHermitian.eigenvalues k + u)⁻¹) : ℝ) : ℂ)) *
        (hω.isHermitian.eigenvectorUnitary : Mat)ᴴ *
        ((hω.isHermitian.eigenvectorUnitary : Mat) *
        diagonal (fun k => ((√((hω.isHermitian.eigenvalues k + u)⁻¹) : ℝ) : ℂ)) *
        (hω.isHermitian.eigenvectorUnitary : Mat)ᴴ)
        = (hω.isHermitian.eigenvectorUnitary : Mat) *
          (diagonal (fun k => ((√((hω.isHermitian.eigenvalues k + u)⁻¹) : ℝ) : ℂ)) *
          ((hω.isHermitian.eigenvectorUnitary : Mat)ᴴ * (hω.isHermitian.eigenvectorUnitary : Mat)) *
          diagonal (fun k => ((√((hω.isHermitian.eigenvalues k + u)⁻¹) : ℝ) : ℂ))) *
          (hω.isHermitian.eigenvectorUnitary : Mat)ᴴ := by
      simp only [Matrix.mul_assoc]
    have hd : (fun k => ((√((hω.isHermitian.eigenvalues k + u)⁻¹) : ℝ) : ℂ) *
        ((√((hω.isHermitian.eigenvalues k + u)⁻¹) : ℝ) : ℂ))
        = fun k => (((hω.isHermitian.eigenvalues k + u)⁻¹ : ℝ) : ℂ) := funext fun k => by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.2 (hpos k).le)]
    rw [e, eig_unitary hω.isHermitian, Matrix.mul_one, diagonal_mul_diagonal, hd]
  · have hd : star (fun k => ((√((hω.isHermitian.eigenvalues k + u)⁻¹) : ℝ) : ℂ))
        = fun k => ((√((hω.isHermitian.eigenvalues k + u)⁻¹) : ℝ) : ℂ) := funext fun k => by
      simp [Pi.star_apply]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, hd]
    simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- `tr(Mᴴ (Q Q) N (Q Q)) = tr((Q M Q)ᴴ (Q N Q))` for Hermitian `Q` -/
theorem trace_sandwich_sq {Q : Mat} (hQ : Qᴴ = Q) (M N : Mat) :
    (Mᴴ * (Q * Q * N * (Q * Q))).trace = ((Q * M * Q)ᴴ * (Q * N * Q)).trace := by
  rw [conjTranspose_mul, conjTranspose_mul, hQ]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Q]
  simp only [Matrix.mul_assoc]

/-- **Contraction in the BKM norm (R3).** Let `T` commute with `X ↦ f(ω) X f(ω)` for every real `f` (where
`f(ω) = cfc f ω`), and contract the Hilbert–Schmidt norm by `c`: `re tr((TX)ᴴ TX) ≤ c re tr(Xᴴ X)`. Then
`‖T X‖²_ω ≤ c ‖X‖²_ω` for `ω ≻ 0`. -/
theorem bkm_map_le {ω : Mat} (hω : ω.PosDef) (T : Mat → Mat) {c : ℝ}
    (hbim : ∀ (f : ℝ → ℝ) (X : Mat), T (cfc f ω * X * cfc f ω) = cfc f ω * T X * cfc f ω)
    (hcon : ∀ X : Mat, ((T X)ᴴ * T X).trace.re ≤ c * (Xᴴ * X).trace.re) (X : Mat) :
    bkm ω (T X) ≤ c * bkm ω X := by
  unfold bkm bkmInner
  rw [← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_re_trace_res_sandwich _ _ hω)
    ((integrableOn_re_trace_res_sandwich _ _ hω).const_mul c) measurableSet_Ioi fun u hu => ?_
  obtain ⟨hQQ, hQ⟩ := cfc_sqrt_resolvent hω (le_of_lt hu)
  rw [← hQQ, trace_sandwich_sq hQ, trace_sandwich_sq hQ, ← hbim]
  exact hcon _

/-- **R3, commutant form.** If `ω ≻ 0` commutes with every element of `G`, `T` is bimodular over the commutant of
`G` (`T(a X b) = a T(X) b` whenever `a`, `b` commute with `G`), and `T` contracts the Hilbert–Schmidt norm by `c`,
then `‖T X‖²_ω ≤ c ‖X‖²_ω`. -/
theorem bkm_map_le_of_commute {ω : Mat} (hω : ω.PosDef) {G : Set Mat} (hωG : ∀ g ∈ G, Commute ω g)
    (T : Mat → Mat) {c : ℝ}
    (hbim : ∀ a b X : Mat, (∀ g ∈ G, Commute a g) → (∀ g ∈ G, Commute b g) → T (a * X * b) = a * T X * b)
    (hcon : ∀ X : Mat, ((T X)ᴴ * T X).trace.re ≤ c * (Xᴴ * X).trace.re) (X : Mat) :
    bkm ω (T X) ≤ c * bkm ω X :=
  bkm_map_le hω T (fun f Y => hbim _ _ Y (fun g hg => (hωG g hg).cfc_real f)
    (fun g hg => (hωG g hg).cfc_real f)) hcon X

/-- A map `T` as in `bkm_map_le` that is Hilbert–Schmidt self-adjoint (`re tr((TX)ᴴ Y) = re tr(Xᴴ T Y)`) is
self-adjoint for `⟨·,·⟩_ω`: `⟨T X, Y⟩_ω = ⟨X, T Y⟩_ω`. -/
theorem bkmInner_map_comm {ω : Mat} (hω : ω.PosDef) (T : Mat → Mat)
    (hbim : ∀ (f : ℝ → ℝ) (X : Mat), T (cfc f ω * X * cfc f ω) = cfc f ω * T X * cfc f ω)
    (hsa : ∀ X Y : Mat, ((T X)ᴴ * Y).trace.re = (Xᴴ * T Y).trace.re) (X Y : Mat) :
    bkmInner ω (T X) Y = bkmInner ω X (T Y) := by
  unfold bkmInner
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  obtain ⟨hQQ, hQ⟩ := cfc_sqrt_resolvent hω (le_of_lt hu)
  rw [← hQQ, trace_sandwich_sq hQ, trace_sandwich_sq hQ, ← hbim, ← hbim]
  exact hsa _ _

/-! ### The BKM norm of a finite sum -/

/-- `‖0‖²_ω = 0` -/
theorem bkm_zero_right (ω : Mat) : bkm ω (0 : Mat) = 0 := by
  simp [bkm, bkmInner]

/-- `‖−X‖²_ω = ‖X‖²_ω` -/
theorem bkm_neg {ω : Mat} (hω : ω.PosDef) (X : Mat) : bkm ω (-X) = bkm ω X := by
  have h := bkm_smul hω X (-1)
  rw [neg_one_smul] at h
  rw [h]
  norm_num

/-- Triangle inequality for finite sums: `‖Σ Z_k‖_ω ≤ Σ ‖Z_k‖_ω`. -/
theorem sqrt_bkm_sum_le {ω : Mat} (hω : ω.PosDef) {κ : Type*} (s : Finset κ) (Z : κ → Mat) :
    √(bkm ω (∑ k ∈ s, Z k)) ≤ ∑ k ∈ s, √(bkm ω (Z k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bkm_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (sqrt_bkm_add_le hω _ _).trans (add_le_add le_rfl ih)

/-- `‖Σ_{k∈s} Z_k‖²_ω ≤ |s| Σ_{k∈s} ‖Z_k‖²_ω` -/
theorem bkm_sum_le {ω : Mat} (hω : ω.PosDef) {κ : Type*} (s : Finset κ) (Z : κ → Mat) :
    bkm ω (∑ k ∈ s, Z k) ≤ s.card * ∑ k ∈ s, bkm ω (Z k) := by
  have h1 := sqrt_bkm_sum_le hω s Z
  have h2 : (∑ k ∈ s, √(bkm ω (Z k))) ^ 2 ≤ s.card * ∑ k ∈ s, √(bkm ω (Z k)) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h0 : 0 ≤ √(bkm ω (∑ k ∈ s, Z k)) := Real.sqrt_nonneg _
  calc bkm ω (∑ k ∈ s, Z k) = √(bkm ω (∑ k ∈ s, Z k)) ^ 2 := (Real.sq_sqrt (bkm_nonneg hω _)).symm
    _ ≤ (∑ k ∈ s, √(bkm ω (Z k))) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ ≤ s.card * ∑ k ∈ s, √(bkm ω (Z k)) ^ 2 := h2
    _ = s.card * ∑ k ∈ s, bkm ω (Z k) := by
        rw [Finset.sum_congr rfl fun k _ => Real.sq_sqrt (bkm_nonneg hω (Z k))]

end Matrix

end Rqc

end
