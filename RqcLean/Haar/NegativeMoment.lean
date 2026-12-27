import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import RqcLean.Haar.Index
import RqcLean.Haar.RowDirichlet

/-!
# A negative moment of the one-qubit part of a randomly rotated two-qubit operator

Let `ω` be a Hermitian `4 × 4` matrix with `tr ω = 0` and `tr ω² = 1`, let `g` be Haar distributed on the unitary
group of two qubits, and let `e_a = (σ_a ⊗ 1)/2` for the three Pauli matrices `σ_a` (`halfPauli`). Put
`ξ(g) = ∑_a (tr (ω g e_a g†))²` (`gateXi`).

* `lintegral_gateXi_rpow_neg_le`: for `0 < t < 1/2`, `E ξ^(-t) ≤ 6 / ((1 - t) (2 - t) (3 - 2t))`. The powers are taken
  in `ℝ≥0∞`, where `0 ^ (-t) = ∞`, so the bound contains the statement that `ξ > 0` almost surely (`gateXi_pos_ae`).
* `lintegral_convex_gateXi_rpow_neg_le`: the same bound for a convex combination `∑_i p_i ξ_{ω_i}(g)`.
* `lintegral_convex_gateXi_rpow_neg_512`: for `t = 1/512` the bound is at most `λ^(-t)` with `λ = 10/89 = 1/8.9`.
* `lintegral_convex_gateXi_rpow_neg_quarter`: for `t = 1/4` the bound is `64/35`.
* `lintegral_add_mul_rpow_neg_le`: if `E ξ^(-t) ≤ λ^(-t)`, then `E (A + B ξ)^(-t) ≤ (A + λ B)^(-t)` for `A, B ≥ 0` with
  `A + λ B > 0`; `lintegral_add_mul_gateXi_rpow_neg_512` is the case of a convex combination and `t = 1/512`.

This is Lemma 28 of Li (arXiv 2612.28380), with a proof that does not use `SO(6)`. Put `X(g) = tr (ω g (σ_z ⊗ 1) g†)/2`
(`gateZ`) and compute `E |X|^(-2t)` in two ways, each time by averaging over an additional random unitary.

1. Replace `g` by `g (V ⊗ 1)` with `V` Haar on `U(2)`: `X = ±√ξ (2p - 1)` with `p` uniform on `[0, 1]`
   (`lintegral_gateZ_eq_xi`).
2. Replace `σ_z ⊗ 1` by `2 P_u - 1`, where `P_u` projects onto the span of a Haar random unit vector `u` and of its
   image under the antiunitary `u ↦ J ū`: `X = √ρ (p₁ + p₂ - p₃ - p₄)` with `p` uniform on the simplex
   (`lintegral_gateZ_eq_rho`). Here `ρ(g)` is defined by `(B - J Bᵀ J)² = ρ • 1` for `B = g† ω g`.
3. For diagonal `ω` with entries `a_j`, `ρ = ∑_{k ≠ 0} (a_0 + a_k)² |S_{0k}|²` with `S = g J gᵀ`, and each `|S_{0k}|²`
   has the law of the squared modulus of an entry of a Haar unitary of size 3 (`lintegral_rho_le`).
-/

open MeasureTheory Matrix Set Rqc.HC
open scoped ENNReal Kronecker

noncomputable section

namespace Rqc

/-! ## Negative powers of real numbers with values in `ℝ≥0∞` -/

/-- `x ^ (-t)` as an extended nonnegative number; it is `∞` at `x ≤ 0` when `t > 0`. -/
abbrev negPow (t x : ℝ) : ℝ≥0∞ := ENNReal.ofReal x ^ (-t)

theorem measurable_negPow (t : ℝ) : Measurable (negPow t) :=
  ENNReal.measurable_ofReal.pow_const _

theorem negPow_mul {x : ℝ} (hx : 0 ≤ x) (t y : ℝ) : negPow t (x * y) = negPow t x * negPow t y := by
  unfold negPow
  rw [ENNReal.ofReal_mul hx, ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]

theorem negPow_of_pos {x : ℝ} (hx : 0 < x) (t : ℝ) : negPow t x = ENNReal.ofReal (x ^ (-t)) :=
  ENNReal.ofReal_rpow_of_pos hx

theorem negPow_zero {t : ℝ} (ht : 0 < t) : negPow t 0 = ⊤ := by
  unfold negPow
  rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith)]

theorem negPow_sq {y : ℝ} (hy : 0 < y) (t : ℝ) : negPow t (y ^ 2) = ENNReal.ofReal (y ^ (-(2 * t))) := by
  rw [negPow_of_pos (by positivity), ← Real.rpow_natCast y 2, ← Real.rpow_mul hy.le]
  congr 2
  push_cast
  ring

/-- the tangent of the convex function `y ↦ y ^ (-t)` at `y = 1` -/
theorem ofReal_tangent_le_negPow {t : ℝ} (ht : 0 < t) {y : ℝ} (hy : 0 ≤ y) :
    ENNReal.ofReal (1 - t * (y - 1)) ≤ negPow t y := by
  rcases hy.eq_or_lt with rfl | hy
  · rw [negPow_zero ht]; exact le_top
  · rw [negPow_of_pos hy]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_def_of_pos hy]
    have h1 := Real.add_one_le_exp (Real.log y * -t)
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hy) ht.le
    linarith

/-- `x ↦ x ^ (-t)` is convex on `[0, ∞)`, with value `∞` at `0`. -/
theorem negPow_sum_le {κ : Type*} [Fintype κ] {p x : κ → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 0 < t) :
    negPow t (∑ i, p i * x i) ≤ ∑ i, ENNReal.ofReal (p i) * negPow t (x i) := by
  have hc0 : 0 ≤ ∑ i, p i * x i := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hx i)
  rcases hc0.eq_or_lt with hc | hc
  · obtain ⟨i, hi⟩ : ∃ i, 0 < p i := by
      by_contra h
      push Not at h
      have : ∑ i, p i ≤ 0 := Finset.sum_nonpos fun i _ => h i
      linarith
    have h0 : p i * x i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hp i) (hx i)).1
      hc.symm i (Finset.mem_univ i)
    have hxi : x i = 0 := (mul_eq_zero.1 h0).resolve_left hi.ne'
    have htop : ENNReal.ofReal (p i) * negPow t (x i) = ⊤ := by
      rw [hxi, negPow_zero ht, ENNReal.mul_top (ENNReal.ofReal_pos.2 hi).ne']
    calc negPow t (∑ i, p i * x i) ≤ ⊤ := le_top
      _ = ENNReal.ofReal (p i) * negPow t (x i) := htop.symm
      _ ≤ _ := Finset.single_le_sum (f := fun i => ENNReal.ofReal (p i) * negPow t (x i))
          (fun _ _ => zero_le) (Finset.mem_univ i)
  · set c := ∑ i, p i * x i with hcdef
    have hterm : ∀ i, negPow t c * ENNReal.ofReal (p i * (1 - t * (x i / c - 1))) ≤
        ENNReal.ofReal (p i) * negPow t (x i) := by
      intro i
      have h1 : negPow t (x i) = negPow t c * negPow t (x i / c) := by
        rw [← negPow_mul hc.le, mul_div_cancel₀ _ hc.ne']
      rw [ENNReal.ofReal_mul (hp i), h1, mul_left_comm]
      gcongr
      exact ofReal_tangent_le_negPow ht (div_nonneg (hx i) hc.le)
    have hsum : ∑ i, p i * (1 - t * (x i / c - 1)) = 1 := by
      have h : ∀ i, p i * (1 - t * (x i / c - 1)) = (1 + t) * p i - t / c * (p i * x i) := by
        intro i; field_simp; ring
      simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1, ← hcdef]
      field_simp
      ring
    calc negPow t c = negPow t c * ENNReal.ofReal (∑ i, p i * (1 - t * (x i / c - 1))) := by
          rw [hsum, ENNReal.ofReal_one, mul_one]
      _ ≤ negPow t c * ∑ i, ENNReal.ofReal (p i * (1 - t * (x i / c - 1))) := by
          gcongr
          exact Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le (fun _ _ => ENNReal.ofReal_add_le) _ _
      _ = ∑ i, negPow t c * ENNReal.ofReal (p i * (1 - t * (x i / c - 1))) := Finset.mul_sum ..
      _ ≤ _ := Finset.sum_le_sum fun i _ => hterm i

/-! ## Three integrals over simplices -/

/-- the indicator function of `[0, ∞)` with values in `ℝ≥0∞` -/
def nonnegInd (x : ℝ) : ℝ≥0∞ := if 0 ≤ x then 1 else 0

theorem measurable_nonnegInd : Measurable nonnegInd :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem lintegral_nonnegInd_mul (m : ℝ) : ∫⁻ c, nonnegInd c * nonnegInd (m - c) = ENNReal.ofReal m := by
  have h : ∀ c, nonnegInd c * nonnegInd (m - c) = (Icc 0 m).indicator 1 c := by
    intro c
    by_cases h1 : 0 ≤ c <;> by_cases h2 : c ≤ m <;> simp [nonnegInd, indicator, h1, h2]
  simp_rw [h]
  rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc, sub_zero]

theorem lintegral_nonnegInd_unit (H : ℝ → ℝ≥0∞) :
    ∫⁻ x, nonnegInd x * nonnegInd (1 - x) * H x = ∫⁻ x in Ioc 0 1, H x := by
  have h : ∀ c, nonnegInd c * nonnegInd (1 - c) * H c = (Icc 0 1).indicator H c := by
    intro c
    by_cases h1 : 0 ≤ c <;> by_cases h2 : c ≤ 1 <;> simp [nonnegInd, indicator, h1, h2]
  simp_rw [h]
  rw [lintegral_indicator measurableSet_Icc]
  exact setLIntegral_congr Ioc_ae_eq_Icc.symm

theorem lintegral_fin_two {G : ℝ → ℝ → ℝ≥0∞} (hG : Measurable fun p : ℝ × ℝ => G p.1 p.2) :
    ∫⁻ x : Fin 2 → ℝ, G (x 0) (x 1) = ∫⁻ a, ∫⁻ b, G a b :=
  ((volume_preserving_finTwoArrow ℝ).lintegral_comp hG).trans (lintegral_prod _ hG.aemeasurable)

theorem lintegral_fin_three {G : ℝ → ℝ → ℝ → ℝ≥0∞} (hG : Measurable fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2) :
    ∫⁻ x : Fin 3 → ℝ, G (x 0) (x 1) (x 2) = ∫⁻ a, ∫⁻ b, ∫⁻ c, G a b c := by
  have hG' : Measurable fun p : ℝ × (Fin 2 → ℝ) => G p.1 (p.2 0) (p.2 1) :=
    hG.comp (g := fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2)
      (f := fun p : ℝ × (Fin 2 → ℝ) => (p.1, p.2 0, p.2 1)) (by fun_prop)
  have h := ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).lintegral_comp hG').trans
    (lintegral_prod _ hG'.aemeasurable)
  refine Eq.trans ?_ (h.trans (lintegral_congr fun a => ?_))
  · rfl
  · exact lintegral_fin_two (G := fun b c => G a b c)
      (hG.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (a, p.1, p.2)))

theorem lintegral_simplexSet_one (H : ℝ → ℝ≥0∞) :
    ∫⁻ x in simplexSet 1, H (x 0) = ∫⁻ a in Ioc 0 1, H a := by
  rw [← lintegral_indicator (measurableSet_simplexSet 1), ← lintegral_nonnegInd_unit]
  have h := (volume_preserving_funUnique (Fin 1) ℝ).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) (fun a => nonnegInd a * nonnegInd (1 - a) * H a)
  refine Eq.trans (lintegral_congr fun x => ?_) h
  have hmem : x ∈ simplexSet 1 ↔ 0 ≤ x 0 ∧ 0 ≤ 1 - x 0 := by
    constructor
    · rintro ⟨h1, h2⟩
      rw [Fin.sum_univ_one] at h2
      exact ⟨h1 0, by linarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => by fin_cases i; exact h1, ?_⟩
      rw [Fin.sum_univ_one]; linarith
  change _ = nonnegInd (x 0) * nonnegInd (1 - x 0) * H (x 0)
  classical
  rw [indicator_apply]
  by_cases h0 : 0 ≤ x 0 <;> by_cases h1 : 0 ≤ 1 - x 0 <;>
    simp only [hmem, nonnegInd, h0, h1, and_true, and_false, and_self, ite_true, ite_false, one_mul,
      zero_mul, mul_zero]

theorem lintegral_simplexSet_two {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x in simplexSet 2, H (x 0) = ∫⁻ a in Ioc 0 1, H a * ENNReal.ofReal (1 - a) := by
  have hu := measurable_nonnegInd
  have hpt : ∀ x : Fin 2 → ℝ, (simplexSet 2).indicator (fun x => H (x 0)) x =
      nonnegInd (x 0) * H (x 0) * (nonnegInd (x 1) * nonnegInd (1 - x 0 - x 1)) := by
    intro x
    have hmem : x ∈ simplexSet 2 ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ 1 - x 0 - x 1 := by
      constructor
      · rintro ⟨h1, h2⟩
        rw [Fin.sum_univ_two] at h2
        exact ⟨h1 0, h1 1, by linarith⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨fun i => by fin_cases i <;> assumption, ?_⟩
        rw [Fin.sum_univ_two]; linarith
    classical
    rw [indicator_apply]
    by_cases h0 : 0 ≤ x 0 <;> by_cases h1 : 0 ≤ x 1 <;> by_cases h2 : 0 ≤ 1 - x 0 - x 1 <;>
      simp only [hmem, nonnegInd, h0, h1, h2, and_true, and_false, and_self, ite_true, ite_false,
        one_mul, mul_one, zero_mul, mul_zero]
  rw [← lintegral_indicator (measurableSet_simplexSet 2), lintegral_congr hpt,
    lintegral_fin_two (G := fun a b => nonnegInd a * H a * (nonnegInd b * nonnegInd (1 - a - b))) (by fun_prop),
    ← lintegral_nonnegInd_unit]
  refine lintegral_congr fun a => ?_
  rw [lintegral_const_mul _ (by fun_prop), lintegral_nonnegInd_mul]
  by_cases h : 0 ≤ 1 - a
  · simp only [nonnegInd, h, ite_true, mul_one, mul_assoc]
  · rw [ENNReal.ofReal_of_nonpos (not_le.1 h).le, mul_zero, mul_zero, mul_zero]

theorem lintegral_simplexSet_three {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x in simplexSet 3, H (x 0 + x 1) = ∫⁻ s in Ioc 0 1, H s * ENNReal.ofReal (s * (1 - s)) := by
  have hu := measurable_nonnegInd
  have hpt : ∀ x : Fin 3 → ℝ, (simplexSet 3).indicator (fun x => H (x 0 + x 1)) x =
      nonnegInd (x 0) * nonnegInd (x 1) * H (x 0 + x 1) *
        (nonnegInd (x 2) * nonnegInd (1 - (x 0 + x 1) - x 2)) := by
    intro x
    have hmem : x ∈ simplexSet 3 ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ 1 - (x 0 + x 1) - x 2 := by
      constructor
      · rintro ⟨h1, h2⟩
        rw [Fin.sum_univ_three] at h2
        exact ⟨h1 0, h1 1, h1 2, by linarith⟩
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨fun i => by fin_cases i <;> assumption, ?_⟩
        rw [Fin.sum_univ_three]; linarith
    classical
    rw [indicator_apply]
    by_cases h0 : 0 ≤ x 0 <;> by_cases h1 : 0 ≤ x 1 <;> by_cases h2 : 0 ≤ x 2 <;>
      by_cases h3 : 0 ≤ 1 - (x 0 + x 1) - x 2 <;>
      simp only [hmem, nonnegInd, h0, h1, h2, h3, and_true, and_false, and_self, ite_true,
        ite_false, one_mul, mul_one, zero_mul, mul_zero]
  rw [← lintegral_indicator (measurableSet_simplexSet 3), lintegral_congr hpt,
    lintegral_fin_three (G := fun a b c => nonnegInd a * nonnegInd b * H (a + b) *
      (nonnegInd c * nonnegInd (1 - (a + b) - c))) (by fun_prop), ← lintegral_nonnegInd_unit]
  have h1 : ∀ a b, ∫⁻ c, nonnegInd a * nonnegInd b * H (a + b) * (nonnegInd c * nonnegInd (1 - (a + b) - c)) =
      nonnegInd a * nonnegInd b * H (a + b) * ENNReal.ofReal (1 - (a + b)) := by
    intro a b
    rw [lintegral_const_mul _ (by fun_prop), lintegral_nonnegInd_mul]
  simp_rw [h1]
  have h2 : ∀ a, ∫⁻ b, nonnegInd a * nonnegInd b * H (a + b) * ENNReal.ofReal (1 - (a + b)) =
      ∫⁻ s, H s * ENNReal.ofReal (1 - s) * (nonnegInd a * nonnegInd (s - a)) := by
    intro a
    rw [← lintegral_sub_right_eq_self _ a]
    refine lintegral_congr fun s => ?_
    rw [add_sub_cancel]
    ring
  simp_rw [h2]
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun s => ?_
  rw [lintegral_const_mul _ (by fun_prop), lintegral_nonnegInd_mul]
  by_cases hs : 0 ≤ s
  · by_cases hs' : 0 ≤ 1 - s
    · simp only [nonnegInd, hs, hs', ite_true, one_mul]
      rw [ENNReal.ofReal_mul hs]
      ring
    · rw [ENNReal.ofReal_of_nonpos (not_le.1 hs').le,
        ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hs (not_le.1 hs').le)]
      simp
  · rw [ENNReal.ofReal_of_nonpos (not_le.1 hs).le]
    simp [nonnegInd, hs]

/-- If `x` is uniform on `[0, 1]`, then `|2x - 1|` is uniform on `[0, 1]`. -/
theorem lintegral_two_mul_sub_one {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x in Ioc 0 1, H ((2 * x - 1) ^ 2) = ∫⁻ y in Ioc 0 1, H (y ^ 2) := by
  have hu := measurable_nonnegInd
  set E : ℝ → ℝ≥0∞ := fun y => nonnegInd (y + 1) * nonnegInd (1 - y) * H (y ^ 2)
  have hE : Measurable E := by fun_prop
  set I := ∫⁻ y in Ioc 0 1, H (y ^ 2)
  -- the integral of the even function `E` is twice the integral over `[0, 1]`
  have hhalf : ∫⁻ y, nonnegInd y * E y = I := by
    change _ = ∫⁻ y in Ioc 0 1, H (y ^ 2)
    rw [← lintegral_nonnegInd_unit]
    refine lintegral_congr fun y => ?_
    by_cases h : 0 ≤ y
    · simp [E, nonnegInd, h, (by linarith : 0 ≤ y + 1)]
    · simp [nonnegInd, h]
  have hhalf' : ∫⁻ y, nonnegInd (-y) * E y = I := by
    rw [← hhalf, ← lintegral_neg_eq_self (fun y => nonnegInd y * E y)]
    refine lintegral_congr fun y => ?_
    simp only [E, neg_sq, sub_neg_eq_add, neg_add_eq_sub, add_comm (1 : ℝ) y]
    ring
  have hE2 : ∫⁻ y, E y = 2 * I := by
    rw [two_mul]
    nth_rewrite 1 [← hhalf]
    rw [← hhalf', ← lintegral_add_left (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with y hy
    rcases lt_or_gt_of_ne hy with h | h
    · simp [nonnegInd, not_le.2 h, h.le]
    · simp [nonnegInd, not_le.2 h, h.le]
  have hscale : ∫⁻ x, E (2 * x) = ENNReal.ofReal 2⁻¹ * ∫⁻ y, E y := by
    rw [← lintegral_map hE (measurable_const_mul 2), Real.map_volume_mul_left (two_ne_zero),
      lintegral_smul_measure, smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  rw [← lintegral_nonnegInd_unit]
  calc ∫⁻ x, nonnegInd x * nonnegInd (1 - x) * H ((2 * x - 1) ^ 2) = ∫⁻ x, E (2 * (x - 1 / 2)) := by
        refine lintegral_congr fun x => ?_
        have h1 : (0 ≤ 2 * (x - 1 / 2) + 1) ↔ 0 ≤ x := by constructor <;> intro h <;> linarith
        have h2 : (0 ≤ 1 - 2 * (x - 1 / 2)) ↔ 0 ≤ 1 - x := by constructor <;> intro h <;> linarith
        have h3 : 2 * (x - 1 / 2) = 2 * x - 1 := by ring
        simp only [E, nonnegInd, h1, h2]
        rw [h3]
    _ = ∫⁻ x, E (2 * x) := lintegral_sub_right_eq_self (fun x => E (2 * x)) (1 / 2)
    _ = I := by
        rw [hscale, hE2, ← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num

theorem lintegral_ofReal_rpow {a : ℝ} (ha : -1 < a) :
    ∫⁻ y in Ioc (0 : ℝ) 1, ENNReal.ofReal (y ^ a) = ENNReal.ofReal (1 / (a + 1)) := by
  have hia := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) ha
  rw [← ofReal_integral_eq_lintegral_ofReal hia.1, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl ha), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]
  exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun y hy =>
    Real.rpow_nonneg hy.1.le _)

theorem lintegral_ofReal_rpow_sub {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) :
    ∫⁻ y in Ioc (0 : ℝ) 1, ENNReal.ofReal (y ^ a - y ^ b) = ENNReal.ofReal (1 / (a + 1) - 1 / (b + 1)) := by
  have hb : -1 < b := by linarith
  have hia := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) ha
  have hib := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hb
  rw [← ofReal_integral_eq_lintegral_ofReal (hia.sub hib).1, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub hia hib, integral_rpow (Or.inl ha), integral_rpow (Or.inl hb), Real.one_rpow,
    Real.one_rpow, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), sub_zero]
  exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun y hy =>
    sub_nonneg.2 (Real.rpow_le_rpow_of_exponent_ge hy.1 hy.2 hab))

/-- one squared entry `p` of a Haar unitary of size 2: `E |2p - 1|^(-2t) = 1/(1 - 2t)` -/
theorem lintegral_rowNormSq_two {t : ℝ} (ht : t < 1 / 2) :
    ∫⁻ V : UG 2, negPow t ((2 * rowNormSq (k := 1) V 0 - 1) ^ 2) ∂haarU = ENNReal.ofReal (1 / (1 - 2 * t)) := by
  have hm := measurable_negPow t
  rw [lintegral_rowNormSq_haar 1 (fun w => negPow t ((2 * w 0 - 1) ^ 2)) (by fun_prop)]
  have h0 : ∀ x : Fin 1 → ℝ, snocS x 0 = x 0 := fun x => rfl
  simp_rw [h0]
  rw [lintegral_simplexSet_one (fun a => negPow t ((2 * a - 1) ^ 2)), lintegral_two_mul_sub_one hm,
    setLIntegral_congr_fun measurableSet_Ioc (fun y hy => negPow_sq hy.1 t), lintegral_ofReal_rpow (by linarith)]
  rw [Nat.factorial_one, Nat.cast_one, one_mul]
  congr 2
  ring

/-- the sum `s` of two squared entries in one row of a Haar unitary of size 4:
`E |2s - 1|^(-2t) = 3/((1 - 2t)(3 - 2t))` -/
theorem lintegral_rowNormSq_four {t : ℝ} (ht : t < 1 / 2) :
    ∫⁻ V : UG 4, negPow t ((2 * (rowNormSq (k := 3) V 0 + rowNormSq (k := 3) V 1) - 1) ^ 2) ∂haarU =
      ENNReal.ofReal (3 / ((1 - 2 * t) * (3 - 2 * t))) := by
  have hm := measurable_negPow t
  rw [lintegral_rowNormSq_haar 3 (fun w => negPow t ((2 * (w 0 + w 1) - 1) ^ 2)) (by fun_prop)]
  have h0 : ∀ x : Fin 3 → ℝ, snocS x 0 = x 0 := fun x => rfl
  have h1 : ∀ x : Fin 3 → ℝ, snocS x 1 = x 1 := fun x => rfl
  simp_rw [h0, h1]
  rw [lintegral_simplexSet_three (H := fun a => negPow t ((2 * a - 1) ^ 2)) (by fun_prop)]
  have h2 : ∀ s : ℝ, negPow t ((2 * s - 1) ^ 2) * ENNReal.ofReal (s * (1 - s)) =
      (fun u => negPow t u * ENNReal.ofReal ((1 - u) / 4)) ((2 * s - 1) ^ 2) := by
    intro s
    change _ = negPow t ((2 * s - 1) ^ 2) * ENNReal.ofReal ((1 - (2 * s - 1) ^ 2) / 4)
    congr 2
    ring
  simp_rw [h2]
  rw [lintegral_two_mul_sub_one (H := fun u => negPow t u * ENNReal.ofReal ((1 - u) / 4)) (by fun_prop)]
  have h3 : ∀ y ∈ Ioc (0 : ℝ) 1, negPow t (y ^ 2) * ENNReal.ofReal ((1 - y ^ 2) / 4) =
      ENNReal.ofReal (1 / 4) * ENNReal.ofReal (y ^ (-(2 * t)) - y ^ (2 - 2 * t)) := by
    intro y hy
    have h4 : y ^ (2 - 2 * t) = y ^ (-(2 * t)) * y ^ 2 := by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_add hy.1]
      congr 1
      push_cast
      ring
    rw [negPow_sq hy.1, h4, ← ENNReal.ofReal_mul (Real.rpow_nonneg hy.1.le _), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioc h3, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_ofReal_rpow_sub (by linarith) (by linarith)]
  have h6 : ((Nat.factorial 3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 6 := by
    norm_num [Nat.factorial]
  rw [h6, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  have a1 : 1 - 2 * t ≠ 0 := by linarith
  have a2 : 3 - 2 * t ≠ 0 := by linarith
  have e1 : -(2 * t) + 1 = 1 - 2 * t := by ring
  have e2 : 2 - 2 * t + 1 = 3 - 2 * t := by ring
  rw [e1, e2]
  field_simp
  ring

/-- one squared entry `p` of a Haar unitary of size 3: `E p^(-t) = 2/((1 - t)(2 - t))` -/
theorem lintegral_rowNormSq_three {t : ℝ} (ht : t < 1) :
    ∫⁻ V : UG 3, negPow t (rowNormSq (k := 2) V 0) ∂haarU = ENNReal.ofReal (2 / ((1 - t) * (2 - t))) := by
  have hm := measurable_negPow t
  rw [lintegral_rowNormSq_haar 2 (fun w => negPow t (w 0)) (by fun_prop)]
  have h0 : ∀ x : Fin 2 → ℝ, snocS x 0 = x 0 := fun x => rfl
  simp_rw [h0]
  rw [lintegral_simplexSet_two hm]
  have h3 : ∀ y ∈ Ioc (0 : ℝ) 1, negPow t y * ENNReal.ofReal (1 - y) =
      ENNReal.ofReal (y ^ (-t) - y ^ (1 - t)) := by
    intro y hy
    have h4 : y ^ (1 - t) = y ^ (-t) * y := by
      rw [show 1 - t = -t + 1 by ring, Real.rpow_add_one hy.1.ne']
    rw [negPow_of_pos hy.1, h4, ← ENNReal.ofReal_mul (Real.rpow_nonneg hy.1.le _)]
    congr 1
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioc h3, lintegral_ofReal_rpow_sub (by linarith) (by linarith)]
  have h6 : ((Nat.factorial 2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 := by
    norm_num [Nat.factorial]
  rw [h6, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  have a1 : 1 - t ≠ 0 := by linarith
  have a2 : 2 - t ≠ 0 := by linarith
  have e1 : -t + 1 = 1 - t := by ring
  have e2 : 1 - t + 1 = 2 - t := by ring
  rw [e1, e2]
  field_simp
  ring

/-! ## Averaging over an additional parameter -/

/-- If `∫ F(g, k) dg = c` for every `k`, then the average over `k` can be taken inside. -/
theorem eq_lintegral_lintegral_of_forall {G K : Type*} [MeasurableSpace G] [MeasurableSpace K] (μ : Measure G)
    [SFinite μ] (κ : Measure K) [IsProbabilityMeasure κ] {F : G → K → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) {c : ℝ≥0∞} (h : ∀ k, ∫⁻ g, F g k ∂μ = c) :
    c = ∫⁻ g, ∫⁻ k, F g k ∂κ ∂μ := by
  rw [lintegral_lintegral_swap hF.aemeasurable]
  simp [h]

/-! ## Unitary diagonalization -/

section Diagonalize

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_unitary_diagonal {C : Matrix ι ι ℂ} (hC : C.IsHermitian) :
    ∃ (U : UGι ι) (a : ι → ℝ), C = (U : Matrix ι ι ℂ) * diagonal (fun i => (a i : ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
  refine ⟨hC.eigenvectorUnitary, hC.eigenvalues, ?_⟩
  conv_lhs => rw [hC.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rfl

theorem trace_unitary_mul_conj (U : UGι ι) (X : Matrix ι ι ℂ) :
    ((U : Matrix ι ι ℂ) * X * (U : Matrix ι ι ℂ)ᴴ).trace = X.trace := trace_cjι U X

theorem unitary_conj_mul (U : UGι ι) (X Y : Matrix ι ι ℂ) :
    ((U : Matrix ι ι ℂ) * X * (U : Matrix ι ι ℂ)ᴴ) * ((U : Matrix ι ι ℂ) * Y * (U : Matrix ι ι ℂ)ᴴ) =
      (U : Matrix ι ι ℂ) * (X * Y) * (U : Matrix ι ι ℂ)ᴴ := by
  have h := conjTranspose_mul_self_of_mem_unitaryGroup U.2
  calc _ = (U : Matrix ι ι ℂ) * X * ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) * Y * (U : Matrix ι ι ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- the number of indices with `a i = r` is half of all, if every `a i` is `r` or `-r ≠ r` and the sum is `0` -/
theorem two_mul_card_eq_of_sum_eq_zero {a : ι → ℝ} {r : ℝ} (hr : r ≠ 0) (ha : ∀ i, a i = r ∨ a i = -r)
    (h0 : ∑ i, a i = 0) : 2 * Fintype.card {i // a i = r} = Fintype.card ι := by
  have h1 : ∀ i, a i = r * (2 * (if a i = r then 1 else 0) - 1) := by
    intro i
    rcases ha i with h | h
    · rw [ite_eq_left h, h]; ring
    · have : a i ≠ r := by
        intro h'
        apply hr
        linarith
      rw [ite_eq_right this, h]; ring
  have h2 : ∑ i, a i = r * (2 * (Fintype.card {i // a i = r} : ℝ) - Fintype.card ι) := by
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_boole, Fintype.card_subtype]
    simp
  rw [h0] at h2
  have h3 := (mul_eq_zero.1 h2.symm).resolve_left hr
  have h4 : (2 * (Fintype.card {i // a i = r} : ℝ)) = Fintype.card ι := by linarith
  exact_mod_cast h4

/-- A traceless Hermitian matrix with square `r²` is unitarily equivalent to `r z` for every diagonal matrix `z`
with entries `±1` and trace `0`. -/
theorem exists_unitary_of_sq {z : ι → ℝ} (hz : ∀ i, z i = 1 ∨ z i = -1) (hz0 : ∑ i, z i = 0)
    {C : Matrix ι ι ℂ} (hC : C.IsHermitian) {r : ℝ} (hsq : C * C = ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))
    (htr : C.trace = 0) :
    ∃ U : UGι ι, C = (U : Matrix ι ι ℂ) * diagonal (fun i => ((r * z i : ℝ) : ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
  obtain ⟨U, a, hU⟩ := exists_unitary_diagonal hC
  have hU1 := conjTranspose_mul_self_of_mem_unitaryGroup U.2
  have hU2 := mul_conjTranspose_self_of_mem_unitaryGroup U.2
  -- the eigenvalues are `±r`
  have ha2 : ∀ i, a i ^ 2 = r ^ 2 := by
    have h1 : (U : Matrix ι ι ℂ) * (diagonal (fun i => (a i : ℂ)) * diagonal (fun i => (a i : ℂ))) *
        (U : Matrix ι ι ℂ)ᴴ = ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
      rw [← unitary_conj_mul, ← hU, hsq]
    have h2 : diagonal (fun i => (a i : ℂ)) * diagonal (fun i => (a i : ℂ)) =
        ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
      calc diagonal (fun i => (a i : ℂ)) * diagonal (fun i => (a i : ℂ))
          = (U : Matrix ι ι ℂ)ᴴ * ((U : Matrix ι ι ℂ) * (diagonal (fun i => (a i : ℂ)) *
              diagonal (fun i => (a i : ℂ))) * (U : Matrix ι ι ℂ)ᴴ) * (U : Matrix ι ι ℂ) := by
            simp only [← Matrix.mul_assoc, hU1, Matrix.one_mul]
            rw [Matrix.mul_assoc _ _ (U : Matrix ι ι ℂ), hU1, Matrix.mul_one]
        _ = _ := by rw [h1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU1]
    intro i
    have h3 := congrFun (congrFun h2 i) i
    rw [diagonal_mul_diagonal, diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h3
    have h4 : a i * a i = r ^ 2 := by exact_mod_cast h3
    rw [sq, h4]
  have ha : ∀ i, a i = r ∨ a i = -r := fun i => sq_eq_sq_iff_eq_or_eq_neg.1 (ha2 i)
  have ha0 : ∑ i, a i = 0 := by
    have h1 : (diagonal (fun i => (a i : ℂ))).trace = 0 := by rw [← trace_unitary_mul_conj U, ← hU, htr]
    rw [trace_diagonal] at h1
    exact_mod_cast h1
  -- a permutation matches the signs
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm ι, ∀ i, a i = r * z (σ i) := by
    rcases eq_or_ne r 0 with rfl | hr
    · exact ⟨Equiv.refl ι, fun i => by rcases ha i with h | h <;> simp [h]⟩
    have hc : Fintype.card {i // a i = r} = Fintype.card {i // z i = 1} := by
      have h1 := two_mul_card_eq_of_sum_eq_zero hr ha ha0
      have h2 := two_mul_card_eq_of_sum_eq_zero one_ne_zero hz hz0
      omega
    refine ⟨(Fintype.equivOfCardEq hc).extendSubtype, fun i => ?_⟩
    by_cases hi : a i = r
    · rw [(Fintype.equivOfCardEq hc).extendSubtype_mem i hi, hi, mul_one]
    · rw [(hz _).resolve_left ((Fintype.equivOfCardEq hc).extendSubtype_not_mem i hi), (ha i).resolve_left hi]
      ring
  have hUσ : (U : Matrix ι ι ℂ).submatrix id σ.symm ∈ unitaryGroup ι ℂ := by
    rw [mem_unitaryGroup_iff_mul_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv, hU2, submatrix_id_id]
  refine ⟨⟨_, hUσ⟩, ?_⟩
  rw [hU]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv σ _ _ fun k => ?_
  simp only [mul_diagonal, conjTranspose_apply, submatrix_apply, id_eq, Equiv.symm_apply_apply, hσ k]

/-- diagonal entries of `W diag(e) W†` -/
theorem mul_diagonal_mul_conjTranspose_apply_self (e : ι → ℝ) (W : Matrix ι ι ℂ) (i : ι) :
    (W * diagonal (fun j => (e j : ℂ)) * Wᴴ) i i = ((∑ j, e j * Complex.normSq (W i j) : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, conjTranspose_apply, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
  ring

theorem trace_diagonal_mul_conj_diagonal (d e : ι → ℝ) (W : Matrix ι ι ℂ) :
    (diagonal (fun j => (d j : ℂ)) * (W * diagonal (fun j => (e j : ℂ)) * Wᴴ)).trace =
      ((∑ i, ∑ j, d i * (e j * Complex.normSq (W i j)) : ℝ) : ℂ) := by
  rw [Matrix.trace]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, diagonal_mul, mul_diagonal_mul_conjTranspose_apply_self]
  push_cast
  rw [Finset.mul_sum]

theorem sum_normSq_row_eq_one {W : Matrix ι ι ℂ} (hW : W * Wᴴ = 1) (i : ι) :
    ∑ j, Complex.normSq (W i j) = 1 := by
  have h := mul_diagonal_mul_conjTranspose_apply_self (fun _ => 1) W i
  simp only [Complex.ofReal_one, diagonal_one, Matrix.mul_one, hW, one_apply_eq, one_mul] at h
  exact_mod_cast h.symm

end Diagonalize

/-! ## The two functions of the gate -/

/-- the index type of two qubits -/
local notation "ι₄" => Fin 2 × Fin 2

/-- the three Pauli matrices `σ_x, σ_y, σ_z` -/
def pauliMat : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- `e_a = (σ_a ⊗ 1)/2` -/
def halfPauli (a : Fin 3) : Matrix ι₄ ι₄ ℂ :=
  (1 / 2 : ℂ) • (pauliMat a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- `ξ(g) = ∑_a (tr (ω g e_a g†))²` -/
def gateXi (ω : Matrix ι₄ ι₄ ℂ) (g : UGι ι₄) : ℝ :=
  ∑ a, ((ω * (g : Matrix ι₄ ι₄ ℂ) * halfPauli a * (g : Matrix ι₄ ι₄ ℂ)ᴴ).trace.re) ^ 2

theorem gateXi_nonneg (ω : Matrix ι₄ ι₄ ℂ) (g : UGι ι₄) : 0 ≤ gateXi ω g :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_re_trace_gate (ω A : Matrix ι₄ ι₄ ℂ) :
    Continuous fun g : UGι ι₄ => (ω * (g : Matrix ι₄ ι₄ ℂ) * A * (g : Matrix ι₄ ι₄ ℂ)ᴴ).trace.re :=
  Complex.continuous_re.comp ((((continuous_const.matrix_mul continuous_subtype_val).matrix_mul
    continuous_const).matrix_mul continuous_subtype_val.matrix_conjTranspose).matrix_trace)

theorem continuous_gateXi (ω : Matrix ι₄ ι₄ ℂ) : Continuous (gateXi ω) :=
  continuous_finsetSum _ fun a _ => (continuous_re_trace_gate ω (halfPauli a)).pow 2

/-- the diagonal of `σ_z ⊗ 1` -/
def signZ (i : ι₄) : ℝ := if i.1 = 0 then 1 else -1

/-- `X(g) = tr (ω g (σ_z ⊗ 1) g†)/2` -/
def gateZ (ω : Matrix ι₄ ι₄ ℂ) (g : UGι ι₄) : ℝ :=
  (ω * (g : Matrix ι₄ ι₄ ℂ) * diagonal (fun i => (signZ i : ℂ)) * (g : Matrix ι₄ ι₄ ℂ)ᴴ).trace.re / 2

theorem continuous_gateZ (ω : Matrix ι₄ ι₄ ℂ) : Continuous (gateZ ω) :=
  (continuous_re_trace_gate ω _).div_const 2

theorem signZ_eq (i : ι₄) : signZ i = 1 ∨ signZ i = -1 := by
  unfold signZ; split_ifs <;> simp

theorem sum_signZ : ∑ i, signZ i = 0 := by
  simp [signZ, Fintype.sum_prod_type]

/-- the rotated operator `g† ω g` -/
def pulled (ω : Matrix ι₄ ι₄ ℂ) (g : UGι ι₄) : Matrix ι₄ ι₄ ℂ :=
  (g : Matrix ι₄ ι₄ ℂ)ᴴ * ω * (g : Matrix ι₄ ι₄ ℂ)

theorem pulled_isHermitian {ω : Matrix ι₄ ι₄ ℂ} (hω : ω.IsHermitian) (g : UGι ι₄) : (pulled ω g).IsHermitian :=
  isHermitian_conjTranspose_mul_mul _ hω

theorem trace_pulled (ω : Matrix ι₄ ι₄ ℂ) (g : UGι ι₄) : (pulled ω g).trace = ω.trace := by
  rw [pulled, Matrix.trace_mul_cycle, mul_conjTranspose_self_of_mem_unitaryGroup g.2, Matrix.one_mul]

theorem trace_gate_eq (ω A : Matrix ι₄ ι₄ ℂ) (g : UGι ι₄) :
    (ω * (g : Matrix ι₄ ι₄ ℂ) * A * (g : Matrix ι₄ ι₄ ℂ)ᴴ).trace = (pulled ω g * A).trace := by
  rw [Matrix.trace_mul_comm, pulled]
  simp only [Matrix.mul_assoc]

theorem trace_gate_mul_eq (ω A : Matrix ι₄ ι₄ ℂ) (g k : UGι ι₄) :
    (ω * ((g * k : UGι ι₄) : Matrix ι₄ ι₄ ℂ) * A * ((g * k : UGι ι₄) : Matrix ι₄ ι₄ ℂ)ᴴ).trace =
      (pulled ω g * ((k : Matrix ι₄ ι₄ ℂ) * A * (k : Matrix ι₄ ι₄ ℂ)ᴴ)).trace := by
  rw [← trace_gate_eq, UnitaryGroup.mul_val, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-! ## Step 1: averaging over a rotation of the first qubit -/

/-- the partial trace over the second qubit -/
def qubitBlock (B : Matrix ι₄ ι₄ ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b => ∑ c, B (a, c) (b, c)

theorem trace_mul_kronecker_one (B : Matrix ι₄ ι₄ ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (B * (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace = (qubitBlock B * A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, qubitBlock, Matrix.of_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, kroneckerMap_apply, Matrix.one_apply, Fin.isValue]
  simp
  ring

theorem qubitBlock_isHermitian {B : Matrix ι₄ ι₄ ℂ} (hB : B.IsHermitian) : (qubitBlock B).IsHermitian := by
  ext a b
  simp only [qubitBlock, conjTranspose_apply, Matrix.of_apply, star_sum]
  exact Finset.sum_congr rfl fun c _ => hB.apply _ _

theorem trace_qubitBlock (B : Matrix ι₄ ι₄ ℂ) : (qubitBlock B).trace = B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, qubitBlock, Matrix.of_apply, Fintype.sum_prod_type]

/-- the square of a traceless Hermitian `2 × 2` matrix in terms of its Pauli coefficients -/
theorem sq_eq_pauli_sum {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) (htr : M.trace = 0) :
    M * M = ((∑ a, ((M * ((1 / 2 : ℂ) • pauliMat a)).trace.re) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h10 : M 1 0 = star (M 0 1) := (hM.apply 1 0).symm
  have h00 : star (M 0 0) = M 0 0 := hM.apply 0 0
  have h11 : M 1 1 = -M 0 0 := by
    rw [trace_fin_two] at htr
    linear_combination htr
  obtain ⟨m, hm⟩ : ∃ m : ℝ, M 0 0 = m := ⟨(M 0 0).re, (Complex.conj_eq_iff_re.1 h00).symm⟩
  obtain ⟨x, y, hxy⟩ : ∃ x y : ℝ, M 0 1 = x + y * Complex.I := ⟨_, _, (Complex.re_add_im _).symm⟩
  have hM' : M = !![(m : ℂ), x + y * Complex.I; x - y * Complex.I, -m] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using hm
    · simpa using hxy
    · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, h10, hxy]
      simp [sub_eq_add_neg]
    · simpa [hm] using h11
  have hs : ∑ a, ((M * ((1 / 2 : ℂ) • pauliMat a)).trace.re) ^ 2 = m ^ 2 + x ^ 2 + y ^ 2 := by
    rw [hM', Fin.sum_univ_three]
    simp [pauliMat, trace_fin_two]
    ring
  rw [hs, hM']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp

/-- the diagonal of `σ_z` -/
def signTwo : Fin 2 → ℝ := ![1, -1]

theorem pauliMat_two : pauliMat 2 = diagonal (fun i => (signTwo i : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliMat, signTwo]

theorem diagonal_signZ :
    diagonal (fun i => (signZ i : ℂ)) = pauliMat 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [pauliMat, signZ]

/-- `V ⊗ 1` for a one-qubit unitary `V` -/
def firstQubit (V : UG 2) : UGι ι₄ :=
  ⟨(V : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ), kronecker_mem_unitary V.2 (one_mem _)⟩

theorem continuous_firstQubit : Continuous firstQubit := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  simp only [kroneckerMap_apply]
  exact (continuous_subtype_val.matrix_elem _ _).mul continuous_const

/-- for a unitary `W` of size 2, `tr (r σ_z W σ_z W†) = 2 r (2 |W₀₀|² - 1)` -/
theorem sum_signTwo_normSq (r : ℝ) (W : UG 2) :
    ∑ i, ∑ j, (r * signTwo i) * (signTwo j * Complex.normSq ((W : Matrix (Fin 2) (Fin 2) ℂ) i j)) =
      2 * (r * (2 * rowNormSq (k := 1) W 0 - 1)) := by
  have h1 := sum_normSq_row_eq_one (mul_conjTranspose_self_of_mem_unitaryGroup W.2) 0
  have h2 := sum_normSq_row_eq_one (mul_conjTranspose_self_of_mem_unitaryGroup W.2) 1
  have h3 := sum_normSq_row_eq_one (W := (W : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)
    (by rw [conjTranspose_conjTranspose]; exact conjTranspose_mul_self_of_mem_unitaryGroup W.2) 0
  simp only [conjTranspose_apply, Complex.star_def, Complex.normSq_conj] at h3
  rw [Fin.sum_univ_two] at h1 h2 h3
  change _ = 2 * (r * (2 * Complex.normSq ((W : Matrix (Fin 2) (Fin 2) ℂ) 0 0) - 1))
  simp only [Fin.sum_univ_two, signTwo, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (-r) * h1 + r * h2 - 2 * r * h3

theorem gateZ_mul_firstQubit {ω : Matrix ι₄ ι₄ ℂ} (hω : ω.IsHermitian) (htr : ω.trace = 0) (g : UGι ι₄) :
    ∃ U : UG 2, ∀ V : UG 2,
      gateZ ω (g * firstQubit V) ^ 2 = gateXi ω g * (2 * rowNormSq (k := 1) (U * V) 0 - 1) ^ 2 := by
  set M := qubitBlock (pulled ω g)
  have hM : M.IsHermitian := qubitBlock_isHermitian (pulled_isHermitian hω g)
  have hMtr : M.trace = 0 := by rw [trace_qubitBlock, trace_pulled, htr]
  have hξ : gateXi ω g = ∑ a, ((M * ((1 / 2 : ℂ) • pauliMat a)).trace.re) ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [trace_gate_eq, halfPauli, Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul, trace_mul_kronecker_one]
  have hsq : M * M = ((Real.sqrt (gateXi ω g) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Real.sq_sqrt (gateXi_nonneg ω g), hξ]
    exact sq_eq_pauli_sum hM hMtr
  obtain ⟨U, hU⟩ := exists_unitary_of_sq (z := signTwo) (fun i => by fin_cases i <;> simp [signTwo])
    (by simp [signTwo]) hM hsq hMtr
  refine ⟨U⁻¹, fun V => ?_⟩
  have h1 : (pulled ω g * ((firstQubit V : Matrix ι₄ ι₄ ℂ) * diagonal (fun i => (signZ i : ℂ)) *
      (firstQubit V : Matrix ι₄ ι₄ ℂ)ᴴ)).trace =
      ((2 * (Real.sqrt (gateXi ω g) * (2 * rowNormSq (k := 1) (U⁻¹ * V) 0 - 1)) : ℝ) : ℂ) := by
    have h2 : (firstQubit V : Matrix ι₄ ι₄ ℂ) * diagonal (fun i => (signZ i : ℂ)) * (firstQubit V : Matrix ι₄ ι₄ ℂ)ᴴ =
        ((V : Matrix (Fin 2) (Fin 2) ℂ) * pauliMat 2 * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      change ((V : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * _ *
        ((V : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ = _
      rw [diagonal_signZ, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, conjTranspose_one,
        Matrix.mul_one, Matrix.mul_one]
    rw [h2, trace_mul_kronecker_one, ← sum_signTwo_normSq, ← trace_diagonal_mul_conj_diagonal, ← pauliMat_two]
    change (M * _).trace = _
    have h3 : ((U⁻¹ * V : UG 2) : Matrix (Fin 2) (Fin 2) ℂ) =
        (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (V : Matrix (Fin 2) (Fin 2) ℂ) := rfl
    rw [h3, conjTranspose_mul, conjTranspose_conjTranspose]
    conv_lhs => rw [hU]
    rw [Matrix.mul_assoc (U : Matrix (Fin 2) (Fin 2) ℂ), Matrix.mul_assoc (U : Matrix (Fin 2) (Fin 2) ℂ),
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [gateZ, trace_gate_mul_eq, h1, Complex.ofReal_re]
  rw [show (2 * (Real.sqrt (gateXi ω g) * (2 * rowNormSq (k := 1) (U⁻¹ * V) 0 - 1)) / 2) ^ 2 =
    Real.sqrt (gateXi ω g) ^ 2 * (2 * rowNormSq (k := 1) (U⁻¹ * V) 0 - 1) ^ 2 by ring,
    Real.sq_sqrt (gateXi_nonneg ω g)]

/-- **Step 1.** `E |X|^(-2t) = E ξ^(-t) / (1 - 2t)` -/
theorem lintegral_gateZ_eq_xi {ω : Matrix ι₄ ι₄ ℂ} (hω : ω.IsHermitian) (htr : ω.trace = 0) {t : ℝ}
    (ht : t < 1 / 2) :
    ∫⁻ g, negPow t (gateZ ω g ^ 2) ∂haarι ι₄ =
      (∫⁻ g, negPow t (gateXi ω g) ∂haarι ι₄) * ENNReal.ofReal (1 / (1 - 2 * t)) := by
  have hmeas : Measurable (Function.uncurry fun (g : UGι ι₄) (V : UG 2) =>
      negPow t (gateZ ω (g * firstQubit V) ^ 2)) :=
    (measurable_negPow t).comp (((continuous_gateZ ω).comp
      (continuous_fst.mul (continuous_firstQubit.comp continuous_snd))).pow 2).measurable
  rw [eq_lintegral_lintegral_of_forall (haarι ι₄) (haarU (d := 2)) hmeas
    (fun V => lintegral_mul_right_eq_self (fun g => negPow t (gateZ ω g ^ 2)) (firstQubit V)),
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun g => ?_
  obtain ⟨U, hU⟩ := gateZ_mul_firstQubit hω htr g
  simp_rw [hU, negPow_mul (gateXi_nonneg ω g)]
  have hm : Measurable fun V : UG 2 => negPow t ((2 * rowNormSq (k := 1) V 0 - 1) ^ 2) :=
    (measurable_negPow t).comp ((((((measurable_pi_apply (0 : Fin 2)).comp
      (measurable_rowNormSq (k := 1))).const_mul 2).sub_const 1).pow_const 2))
  have hmU : Measurable fun V : UG 2 => negPow t ((2 * rowNormSq (k := 1) (U * V) 0 - 1) ^ 2) :=
    hm.comp (measurable_const_mul U)
  rw [lintegral_const_mul _ hmU,
    lintegral_mul_left_eq_self (fun V : UG 2 => negPow t ((2 * rowNormSq (k := 1) V 0 - 1) ^ 2)) U,
    lintegral_rowNormSq_two ht]

/-! ## The map `B ↦ B - J Bᵀ J` -/

/-- `J = 1 ⊗ [[0, 1], [-1, 0]]` -/
def symJ : Matrix ι₄ ι₄ ℂ := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ !![0, 1; -1, 0]

theorem symJ_mul_self : symJ * symJ = -1 := by
  have h : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; -1, 0] = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  rw [symJ, ← mul_kronecker_mul, h, Matrix.mul_one, ← neg_one_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ), kronecker_smul,
    one_kronecker_one, neg_one_smul]

theorem symJ_transpose : symJᵀ = -symJ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [symJ]

theorem symJ_conjTranspose : symJᴴ = -symJ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [symJ]

/-- `B - J Bᵀ J`; for Hermitian `B` this is `B + J⁻¹ B̄ J` -/
def symPart (B : Matrix ι₄ ι₄ ℂ) : Matrix ι₄ ι₄ ℂ := B - symJ * Bᵀ * symJ

theorem symPart_isHermitian {B : Matrix ι₄ ι₄ ℂ} (hB : B.IsHermitian) : (symPart B).IsHermitian := by
  have h1 : Bᵀᴴ = Bᵀ := hB.transpose.eq
  rw [Matrix.IsHermitian, symPart, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, h1, symJ_conjTranspose,
    hB.eq]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

theorem trace_symPart_mul (B Q : Matrix ι₄ ι₄ ℂ) : (symPart B * Q).trace = (B * symPart Q).trace := by
  have h1 : (symJ * Bᵀ * symJ * Q).trace = (B * (symJ * Qᵀ * symJ)).trace := by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, symJ_transpose]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [symPart, symPart, Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, h1]

theorem trace_symPart (B : Matrix ι₄ ι₄ ℂ) : (symPart B).trace = 2 * B.trace := by
  rw [symPart, trace_sub, Matrix.trace_mul_cycle, symJ_mul_self, Matrix.neg_mul, Matrix.one_mul, trace_neg,
    trace_transpose]
  ring

theorem symPart_symPart (B : Matrix ι₄ ι₄ ℂ) : symPart (symPart B) = (2 : ℂ) • symPart B := by
  have h1 : symJ * (symJ * Bᵀ * symJ)ᵀ * symJ = B := by
    rw [transpose_mul, transpose_mul, transpose_transpose, symJ_transpose]
    calc symJ * (-symJ * (B * -symJ)) * symJ = (symJ * symJ) * B * (symJ * symJ) := by
          simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = B := by rw [symJ_mul_self]; simp
  have h2 : symPart (symPart B) = symPart B - (symJ * Bᵀ * symJ - symJ * (symJ * Bᵀ * symJ)ᵀ * symJ) := by
    conv_lhs => rw [symPart]
    conv_lhs => enter [2]; rw [symPart, transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
  rw [h2, h1, two_smul]
  simp only [symPart]
  abel

theorem symPart_apply (B : Matrix ι₄ ι₄ ℂ) (a c b d : Fin 2) :
    symPart B (a, c) (b, d) = B (a, c) (b, d) -
      ∑ d', (∑ c', (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) c c' * B (b, d') (a, c')) *
        (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) d' d := by
  rw [symPart, Matrix.sub_apply]
  congr 1
  simp only [Matrix.mul_apply, symJ, kroneckerMap_apply, transpose_apply, Fintype.sum_prod_type, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- For a traceless Hermitian `B` the square of `B - J Bᵀ J` is a multiple of the identity. -/
theorem exists_symPart_sq {B : Matrix ι₄ ι₄ ℂ} (hB : B.IsHermitian) (htr : B.trace = 0) :
    ∃ c : ℝ, 0 ≤ c ∧ symPart B * symPart B = (c : ℂ) • (1 : Matrix ι₄ ι₄ ℂ) := by
  set α := symPart B (0, 0) (0, 0)
  set u := symPart B (0, 0) (1, 0)
  set v := symPart B (0, 0) (1, 1)
  have hT := symPart_isHermitian hB
  have hαr : ((α.re : ℝ) : ℂ) = α := Complex.conj_eq_iff_re.1 (hT.apply (0, 0) (0, 0))
  have hs : ∀ i j, star (B i j) = B j i := fun i j => hB.apply j i
  have htr' : B (0, 0) (0, 0) + B (0, 1) (0, 1) + (B (1, 0) (1, 0) + B (1, 1) (1, 1)) = 0 := by
    simpa [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two] using htr
  have a1 : symPart B (0, 0) (0, 1) = 0 := by simp [symPart_apply]
  have a2 : symPart B (0, 1) (0, 0) = 0 := by simp [symPart_apply]
  have a3 : symPart B (0, 1) (0, 1) = α := by simp [α, symPart_apply]; ring
  have a4 : symPart B (1, 0) (1, 0) = -α := by
    simp only [α, symPart_apply]
    simp
    linear_combination htr'
  have a5 : symPart B (1, 1) (1, 1) = -α := by
    simp only [α, symPart_apply]
    simp
    linear_combination htr'
  have a6 : symPart B (1, 0) (1, 1) = 0 := by simp [symPart_apply]
  have a7 : symPart B (1, 1) (1, 0) = 0 := by simp [symPart_apply]
  have b1 : symPart B (1, 0) (0, 0) = star u := (hT.apply _ _).symm
  have b2 : symPart B (1, 1) (0, 0) = star v := (hT.apply _ _).symm
  have b3 : symPart B (0, 1) (1, 0) = -star v := by
    rw [← b2]
    simp [symPart_apply]
  have b4 : symPart B (0, 1) (1, 1) = star u := by
    rw [← b1]
    simp [symPart_apply]
    ring
  have b5 : symPart B (1, 0) (0, 1) = -v := by
    rw [← hT.apply (1, 0) (0, 1), b3, star_neg, star_star]
  have b6 : symPart B (1, 1) (0, 1) = u := by
    rw [← hT.apply (1, 1) (0, 1), b4, star_star]
  refine ⟨α.re ^ 2 + Complex.normSq u + Complex.normSq v,
    add_nonneg (add_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _), ?_⟩
  have hc : ((α.re ^ 2 + Complex.normSq u + Complex.normSq v : ℝ) : ℂ) = α ^ 2 + u * star u + v * star v := by
    push_cast
    rw [hαr, ← Complex.mul_conj, ← Complex.mul_conj]
    rfl
  rw [hc]
  have a0 : symPart B (0, 0) (0, 0) = α := rfl
  have a0' : symPart B (0, 0) (1, 0) = u := rfl
  have a0'' : symPart B (0, 0) (1, 1) = v := rfl
  generalize symPart B = T at a0 a0' a0'' a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6
  generalize α = α' at *
  generalize u = u' at *
  generalize v = v' at *
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, a0, a0', a0'', a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4,
      b5, b6, Prod.mk.injEq, one_ne_zero, zero_ne_one, and_true, and_false, and_self, ite_true,
      ite_false] <;> ring

/-- the number `ρ` with `(B - J Bᵀ J)² = ρ • 1` -/
def symRho (B : Matrix ι₄ ι₄ ℂ) : ℝ := (symPart B * symPart B).trace.re / 4

theorem symPart_sq {B : Matrix ι₄ ι₄ ℂ} (hB : B.IsHermitian) (htr : B.trace = 0) :
    0 ≤ symRho B ∧ symPart B * symPart B = (symRho B : ℂ) • (1 : Matrix ι₄ ι₄ ℂ) := by
  obtain ⟨c, hc, h⟩ := exists_symPart_sq hB htr
  have : symRho B = c := by
    rw [symRho, h, trace_smul, trace_one]
    simp
  rw [this]
  exact ⟨hc, h⟩

theorem symRho_eq (B : Matrix ι₄ ι₄ ℂ) :
    symRho B = ((B * B).trace.re - (B * symJ * Bᵀ * symJ).trace.re) / 2 := by
  rw [symRho, trace_symPart_mul, symPart_symPart, Matrix.mul_smul, trace_smul, symPart, Matrix.mul_sub, trace_sub,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp
  ring

/-! ## Step 2: averaging over a random unit vector -/

/-- the projection onto the first basis vector -/
def basisProj : Matrix ι₄ ι₄ ℂ := diagonal fun i => if i = (0, 0) then 1 else 0

/-- `v J vᵀ` is antisymmetric, so its diagonal vanishes -/
theorem mul_symJ_mul_transpose_apply_self (v : Matrix ι₄ ι₄ ℂ) (i : ι₄) : (v * symJ * vᵀ) i i = 0 := by
  have h : (v * symJ * vᵀ)ᵀ = -(v * symJ * vᵀ) := by
    rw [transpose_mul, transpose_mul, transpose_transpose, symJ_transpose]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have h1 := congrFun (congrFun h i) i
  rw [transpose_apply, Matrix.neg_apply] at h1
  exact self_eq_neg.1 h1

/-- the projection onto the conjugate of the first row of `v` -/
def gateRowProj (v : UGι ι₄) : Matrix ι₄ ι₄ ℂ := (v : Matrix ι₄ ι₄ ℂ)ᴴ * basisProj * (v : Matrix ι₄ ι₄ ℂ)

/-- `2 P_u - 1`, where `P_u` is the projection onto the span of `u` and `J ū`, for `u` the conjugate of the first row
of `v` -/
def rowReflection (v : UGι ι₄) : Matrix ι₄ ι₄ ℂ := symPart ((2 : ℂ) • gateRowProj v - (1 / 2 : ℂ) • 1)

theorem continuous_rowReflection : Continuous rowReflection := by
  have h1 : Continuous fun v => gateRowProj v :=
    (continuous_subtype_val.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_subtype_val
  have h3 : Continuous fun v => (2 : ℂ) • gateRowProj v :=
    (continuous_const_smul (2 : ℂ)).comp h1
  have h4 : Continuous fun _ : UGι ι₄ => (1 / 2 : ℂ) • (1 : Matrix ι₄ ι₄ ℂ) := continuous_const
  have h2 : Continuous fun v => (2 : ℂ) • gateRowProj v - (1 / 2 : ℂ) • 1 := h3.sub h4
  exact h2.sub ((continuous_const.matrix_mul h2.matrix_transpose).matrix_mul continuous_const)

theorem trace_gateRowProj (v : UGι ι₄) : (gateRowProj v).trace = 1 := by
  change (pulled basisProj v).trace = 1
  rw [trace_pulled, basisProj, trace_diagonal]
  simp

theorem gateRowProj_isHermitian (v : UGι ι₄) : (gateRowProj v).IsHermitian := by
  refine pulled_isHermitian (ω := basisProj) ?_ v
  rw [basisProj, Matrix.IsHermitian, diagonal_conjTranspose]
  congr 1
  ext i
  simp [apply_ite]

theorem gateRowProj_mul_self (v : UGι ι₄) : gateRowProj v * gateRowProj v = gateRowProj v := by
  have h := mul_conjTranspose_self_of_mem_unitaryGroup v.2
  have hE : basisProj * basisProj = basisProj := by
    rw [basisProj, diagonal_mul_diagonal]
    congr 1
    ext i
    split_ifs <;> simp
  calc gateRowProj v * gateRowProj v = (v : Matrix ι₄ ι₄ ℂ)ᴴ * basisProj *
        ((v : Matrix ι₄ ι₄ ℂ) * (v : Matrix ι₄ ι₄ ℂ)ᴴ) * basisProj * (v : Matrix ι₄ ι₄ ℂ) := by
        simp only [gateRowProj, Matrix.mul_assoc]
    _ = (v : Matrix ι₄ ι₄ ℂ)ᴴ * (basisProj * basisProj) * (v : Matrix ι₄ ι₄ ℂ) := by
        rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hE, gateRowProj]

theorem gateRowProj_symJ (v : UGι ι₄) : gateRowProj v * symJ * (gateRowProj v)ᵀ = 0 := by
  have hE : basisProj * ((v : Matrix ι₄ ι₄ ℂ) * symJ * (v : Matrix ι₄ ι₄ ℂ)ᵀ) * basisProj = 0 := by
    ext i j
    rw [basisProj, mul_diagonal, diagonal_mul]
    by_cases hi : i = (0, 0)
    · by_cases hj : j = (0, 0)
      · rw [hi, hj, mul_symJ_mul_transpose_apply_self]; simp
      · simp [hj]
    · simp [hi]
  have hEt : basisProjᵀ = basisProj := diagonal_transpose _
  calc gateRowProj v * symJ * (gateRowProj v)ᵀ = (v : Matrix ι₄ ι₄ ℂ)ᴴ *
        (basisProj * ((v : Matrix ι₄ ι₄ ℂ) * symJ * (v : Matrix ι₄ ι₄ ℂ)ᵀ) * basisProj) *
          (v : Matrix ι₄ ι₄ ℂ)ᴴᵀ := by
        simp only [gateRowProj, transpose_mul, hEt, Matrix.mul_assoc]
    _ = 0 := by rw [hE]; simp

theorem symRho_row (v : UGι ι₄) : symRho ((2 : ℂ) • gateRowProj v - (1 / 2 : ℂ) • 1) = 1 := by
  have ht := trace_gateRowProj v
  have hone : (1 : Matrix ι₄ ι₄ ℂ).trace = 4 := by rw [trace_one]; norm_num
  have h1 : (((2 : ℂ) • gateRowProj v - (1 / 2 : ℂ) • 1) * ((2 : ℂ) • gateRowProj v - (1 / 2 : ℂ) • 1)).trace = 3 := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, gateRowProj_mul_self, Matrix.mul_one,
      Matrix.one_mul, trace_sub, trace_smul, ht, hone, smul_eq_mul]
    norm_num
  have h2 : (((2 : ℂ) • gateRowProj v - (1 / 2 : ℂ) • 1) * symJ * ((2 : ℂ) • gateRowProj v - (1 / 2 : ℂ) • 1)ᵀ *
      symJ).trace = 1 := by
    have e1 : (gateRowProj v * symJ * symJ).trace = -1 := by
      rw [Matrix.mul_assoc, symJ_mul_self, Matrix.mul_neg, Matrix.mul_one, trace_neg, ht]
    have e2 : (symJ * (gateRowProj v)ᵀ * symJ).trace = -1 := by
      rw [Matrix.trace_mul_cycle, symJ_mul_self, Matrix.neg_mul, Matrix.one_mul, trace_neg, trace_transpose, ht]
    have e3 : (symJ * symJ).trace = -4 := by rw [symJ_mul_self, trace_neg, hone]
    simp only [transpose_sub, transpose_smul, transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, gateRowProj_symJ, Matrix.mul_one, Matrix.one_mul, trace_sub, trace_smul, e1, e2, e3, smul_eq_mul,
      Matrix.zero_mul, trace_zero]
    norm_num
  rw [symRho_eq, h1, h2]
  norm_num

/-- the reflection is unitarily equivalent to `σ_z ⊗ 1` -/
theorem exists_unitary_rowReflection (v : UGι ι₄) :
    ∃ U : UGι ι₄, rowReflection v =
      (U : Matrix ι₄ ι₄ ℂ) * diagonal (fun i => (signZ i : ℂ)) * (U : Matrix ι₄ ι₄ ℂ)ᴴ := by
  have hB : ((2 : ℂ) • gateRowProj v - (1 / 2 : ℂ) • (1 : Matrix ι₄ ι₄ ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, (gateRowProj_isHermitian v).eq,
      conjTranspose_one]
    simp
  have htr : ((2 : ℂ) • gateRowProj v - (1 / 2 : ℂ) • (1 : Matrix ι₄ ι₄ ℂ)).trace = 0 := by
    rw [trace_sub, trace_smul, trace_smul, trace_gateRowProj, trace_one]
    norm_num
  have h1 := (symPart_sq hB htr).2
  rw [symRho_row] at h1
  obtain ⟨U, hU⟩ := exists_unitary_of_sq (r := 1) signZ_eq sum_signZ (symPart_isHermitian hB)
    (by rw [h1, one_pow]) (by rw [trace_symPart, htr, mul_zero])
  refine ⟨U, ?_⟩
  simpa only [one_mul, rowReflection] using hU

theorem trace_pulled_mul_rowReflection {ω : Matrix ι₄ ι₄ ℂ} (hω : ω.IsHermitian) (htr : ω.trace = 0) (g : UGι ι₄) :
    ∃ U : UGι ι₄, ∀ v : UGι ι₄, ((pulled ω g * rowReflection v).trace.re / 2) ^ 2 = symRho (pulled ω g) *
      (∑ j, signZ j * Complex.normSq (((v * U : UGι ι₄) : Matrix ι₄ ι₄ ℂ) (0, 0) j)) ^ 2 := by
  have hB := pulled_isHermitian hω g
  have hBt : (pulled ω g).trace = 0 := by rw [trace_pulled, htr]
  obtain ⟨hρ, hsq⟩ := symPart_sq hB hBt
  rw [← Real.sq_sqrt hρ] at hsq
  obtain ⟨U, hU⟩ := exists_unitary_of_sq signZ_eq sum_signZ (symPart_isHermitian hB) hsq
    (by rw [trace_symPart, hBt, mul_zero])
  refine ⟨U, fun v => ?_⟩
  have h1 : (pulled ω g * rowReflection v).trace = 2 * (symPart (pulled ω g) * gateRowProj v).trace := by
    rw [rowReflection, ← trace_symPart_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, trace_sub,
      trace_smul, trace_smul, trace_symPart, hBt]
    simp
  have h2 : (symPart (pulled ω g) * gateRowProj v).trace =
      ((v : Matrix ι₄ ι₄ ℂ) * symPart (pulled ω g) * (v : Matrix ι₄ ι₄ ℂ)ᴴ) (0, 0) (0, 0) := by
    rw [gateRowProj, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, basisProj,
      Matrix.trace]
    simp [Matrix.diag_apply, mul_diagonal]
  have h3 : (v : Matrix ι₄ ι₄ ℂ) * symPart (pulled ω g) * (v : Matrix ι₄ ι₄ ℂ)ᴴ =
      ((v * U : UGι ι₄) : Matrix ι₄ ι₄ ℂ) *
        diagonal (fun i => ((Real.sqrt (symRho (pulled ω g)) * signZ i : ℝ) : ℂ)) *
          ((v * U : UGι ι₄) : Matrix ι₄ ι₄ ℂ)ᴴ := by
    conv_lhs => rw [hU]
    rw [UnitaryGroup.mul_val, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [h1, h2, h3, mul_diagonal_mul_conjTranspose_apply_self]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re, mul_div_cancel_left₀ _ two_ne_zero, mul_pow,
    Real.sq_sqrt hρ]

/-- the numbering `(0,0), (0,1), (1,0), (1,1)` of the basis of two qubits -/
def fourEquiv : Fin 4 ≃ ι₄ := (finProdFinEquiv (m := 2) (n := 2)).symm

theorem continuous_signZ_row :
    Continuous fun v : UGι ι₄ => (∑ j, signZ j * Complex.normSq ((v : Matrix ι₄ ι₄ ℂ) (0, 0) j)) ^ 2 :=
  (continuous_finsetSum _ fun _ _ => continuous_const.mul
    (Complex.continuous_normSq.comp (continuous_subtype_val.matrix_elem _ _))).pow 2

theorem lintegral_signZ_row {t : ℝ} (ht : t < 1 / 2) :
    ∫⁻ v : UGι ι₄, negPow t ((∑ j, signZ j * Complex.normSq ((v : Matrix ι₄ ι₄ ℂ) (0, 0) j)) ^ 2) ∂haarι ι₄ =
      ENNReal.ofReal (3 / ((1 - 2 * t) * (3 - 2 * t))) := by
  have hm : Measurable fun v : UGι ι₄ =>
      negPow t ((∑ j, signZ j * Complex.normSq ((v : Matrix ι₄ ι₄ ℂ) (0, 0) j)) ^ 2) :=
    (measurable_negPow t).comp continuous_signZ_row.measurable
  rw [← (reindexUG_measurePreserving fourEquiv).lintegral_comp hm,
    ← lintegral_rowNormSq_four ht]
  refine lintegral_congr fun V => ?_
  have hrow := sum_rowNormSq (k := 3) V
  rw [Fin.sum_univ_four] at hrow
  have h1 : ∑ j, signZ j * Complex.normSq ((reindexUG fourEquiv V : Matrix ι₄ ι₄ ℂ) (0, 0) j) =
      2 * (rowNormSq (k := 3) V 0 + rowNormSq (k := 3) V 1) - 1 := by
    rw [← fourEquiv.sum_comp, Fin.sum_univ_four]
    have e : ∀ j : Fin 4, Complex.normSq ((reindexUG fourEquiv V : Matrix ι₄ ι₄ ℂ) (0, 0) (fourEquiv j)) =
        rowNormSq (k := 3) V j := by
      intro j
      rw [coe_reindexUG, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
      rfl
    have s0 : signZ (fourEquiv 0) = 1 := ite_eq_left (by decide)
    have s1 : signZ (fourEquiv 1) = 1 := ite_eq_left (by decide)
    have s2 : signZ (fourEquiv 2) = -1 := ite_eq_right (by decide)
    have s3 : signZ (fourEquiv 3) = -1 := ite_eq_right (by decide)
    rw [e, e, e, e, s0, s1, s2, s3]
    linear_combination (-1 : ℝ) * hrow
  simp only [h1]

theorem continuous_pulled (ω : Matrix ι₄ ι₄ ℂ) : Continuous (pulled ω) :=
  (continuous_subtype_val.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_subtype_val

/-- **Step 2.** `E |X|^(-2t) = E ρ^(-t) · 3/((1 - 2t)(3 - 2t))` -/
theorem lintegral_gateZ_eq_rho {ω : Matrix ι₄ ι₄ ℂ} (hω : ω.IsHermitian) (htr : ω.trace = 0) {t : ℝ}
    (ht : t < 1 / 2) :
    ∫⁻ g, negPow t (gateZ ω g ^ 2) ∂haarι ι₄ =
      (∫⁻ g, negPow t (symRho (pulled ω g)) ∂haarι ι₄) * ENNReal.ofReal (3 / ((1 - 2 * t) * (3 - 2 * t))) := by
  have hmeas : Measurable (Function.uncurry fun (g v : UGι ι₄) =>
      negPow t (((pulled ω g * rowReflection v).trace.re / 2) ^ 2)) :=
    (measurable_negPow t).comp (((Complex.continuous_re.comp
      ((((continuous_pulled ω).comp continuous_fst).matrix_mul
        (continuous_rowReflection.comp continuous_snd)).matrix_trace)).div_const 2).pow 2).measurable
  have hv : ∀ v : UGι ι₄, ∫⁻ g, negPow t (((pulled ω g * rowReflection v).trace.re / 2) ^ 2) ∂haarι ι₄ =
      ∫⁻ g, negPow t (gateZ ω g ^ 2) ∂haarι ι₄ := by
    intro v
    obtain ⟨U, hU⟩ := exists_unitary_rowReflection v
    rw [← lintegral_mul_right_eq_self (fun g => negPow t (gateZ ω g ^ 2)) U]
    refine lintegral_congr fun g => ?_
    rw [gateZ, trace_gate_mul_eq, ← hU]
  rw [eq_lintegral_lintegral_of_forall (haarι ι₄) (haarι ι₄) hmeas hv,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun g => ?_
  obtain ⟨U, hU⟩ := trace_pulled_mul_rowReflection hω htr g
  have hρ := (symPart_sq (pulled_isHermitian hω g) (by rw [trace_pulled, htr])).1
  simp_rw [hU, negPow_mul hρ]
  have hm : Measurable fun v : UGι ι₄ =>
      negPow t ((∑ j, signZ j * Complex.normSq ((v : Matrix ι₄ ι₄ ℂ) (0, 0) j)) ^ 2) :=
    (measurable_negPow t).comp continuous_signZ_row.measurable
  have hmU : Measurable fun v : UGι ι₄ =>
      negPow t ((∑ j, signZ j * Complex.normSq (((v * U : UGι ι₄) : Matrix ι₄ ι₄ ℂ) (0, 0) j)) ^ 2) :=
    hm.comp (measurable_mul_const U)
  rw [lintegral_const_mul _ hmU, lintegral_mul_right_eq_self (fun v : UGι ι₄ =>
    negPow t ((∑ j, signZ j * Complex.normSq ((v : Matrix ι₄ ι₄ ℂ) (0, 0) j)) ^ 2)) U, lintegral_signZ_row ht]

/-! ## Step 3: averaging over a rotation of three of the four basis vectors -/

/-- the antisymmetric unitary matrix `S = g J gᵀ` -/
def symS (g : UGι ι₄) : Matrix ι₄ ι₄ ℂ := (g : Matrix ι₄ ι₄ ℂ) * symJ * (g : Matrix ι₄ ι₄ ℂ)ᵀ

theorem continuous_symS : Continuous symS :=
  (continuous_subtype_val.matrix_mul continuous_const).matrix_mul continuous_subtype_val.matrix_transpose

theorem transpose_mul_conjTranspose_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] (g : UGι ι) :
    (g : Matrix ι ι ℂ)ᵀ * (g : Matrix ι ι ℂ)ᵀᴴ = 1 := by
  have h : (g : Matrix ι ι ℂ)ᵀᴴ = (g : Matrix ι ι ℂ)ᴴᵀ := rfl
  rw [h, ← transpose_mul, conjTranspose_mul_self_of_mem_unitaryGroup g.2, transpose_one]

theorem symS_mul_conjTranspose (g : UGι ι₄) : symS g * (symS g)ᴴ = 1 := by
  have h2 : symJ * symJᴴ = 1 := by rw [symJ_conjTranspose, Matrix.mul_neg, symJ_mul_self, neg_neg]
  calc symS g * (symS g)ᴴ = (g : Matrix ι₄ ι₄ ℂ) * (symJ * ((g : Matrix ι₄ ι₄ ℂ)ᵀ * (g : Matrix ι₄ ι₄ ℂ)ᵀᴴ) *
        symJᴴ) * (g : Matrix ι₄ ι₄ ℂ)ᴴ := by simp only [symS, conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by
        rw [transpose_mul_conjTranspose_transpose, Matrix.mul_one, h2, Matrix.mul_one,
          mul_conjTranspose_self_of_mem_unitaryGroup g.2]

theorem normSq_symS_comm (g : UGι ι₄) (i j : ι₄) : Complex.normSq (symS g i j) = Complex.normSq (symS g j i) := by
  have h : (symS g)ᵀ = -symS g := by
    rw [symS, transpose_mul, transpose_mul, transpose_transpose, symJ_transpose]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have h1 := congrFun (congrFun h i) j
  rw [transpose_apply, Matrix.neg_apply] at h1
  rw [h1, Complex.normSq_neg]

theorem normSq_symS_self (g : UGι ι₄) (i : ι₄) : Complex.normSq (symS g i i) = 0 := by
  rw [symS, mul_symJ_mul_transpose_apply_self, map_zero]

theorem symRho_pulled_diagonal (a : ι₄ → ℝ) (g : UGι ι₄) :
    symRho (pulled (diagonal fun i => (a i : ℂ)) g) =
      (∑ i, a i ^ 2 + ∑ i, ∑ j, a i * (a j * Complex.normSq (symS g i j))) / 2 := by
  have h1 : (pulled (diagonal fun i => (a i : ℂ)) g * pulled (diagonal fun i => (a i : ℂ)) g).trace =
      ((∑ i, a i ^ 2 : ℝ) : ℂ) := by
    have hp : pulled (diagonal fun i => (a i : ℂ)) g = ((g⁻¹ : UGι ι₄) : Matrix ι₄ ι₄ ℂ) *
        (diagonal fun i => (a i : ℂ)) * ((g⁻¹ : UGι ι₄) : Matrix ι₄ ι₄ ℂ)ᴴ := by
      rw [coe_inv_unitaryGroup, conjTranspose_conjTranspose, pulled]
    rw [hp, unitary_conj_mul, trace_unitary_mul_conj, diagonal_mul_diagonal, trace_diagonal]
    push_cast
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  have h2 : (pulled (diagonal fun i => (a i : ℂ)) g * symJ * (pulled (diagonal fun i => (a i : ℂ)) g)ᵀ * symJ).trace =
      -((∑ i, ∑ j, a i * (a j * Complex.normSq (symS g i j)) : ℝ) : ℂ) := by
    have h3 : (g : Matrix ι₄ ι₄ ℂ)ᴴᵀ * symJ * (g : Matrix ι₄ ι₄ ℂ)ᴴ = -(symS g)ᴴ := by
      have h : (g : Matrix ι₄ ι₄ ℂ)ᵀᴴ = (g : Matrix ι₄ ι₄ ℂ)ᴴᵀ := rfl
      rw [symS, conjTranspose_mul, conjTranspose_mul, symJ_conjTranspose, h]
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [← trace_diagonal_mul_conj_diagonal]
    calc _ = ((g : Matrix ι₄ ι₄ ℂ)ᴴ * (diagonal (fun i => (a i : ℂ)) * (symS g * diagonal (fun i => (a i : ℂ)) *
          ((g : Matrix ι₄ ι₄ ℂ)ᴴᵀ * symJ)))).trace := by
          simp only [pulled, symS, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
      _ = (diagonal (fun i => (a i : ℂ)) * (symS g * diagonal (fun i => (a i : ℂ)) *
          ((g : Matrix ι₄ ι₄ ℂ)ᴴᵀ * symJ * (g : Matrix ι₄ ι₄ ℂ)ᴴ))).trace := by
          rw [Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h3, Matrix.mul_neg, Matrix.mul_neg, trace_neg]
  rw [symRho_eq, h1, h2, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_re, sub_neg_eq_add]

/-- the splitting of the four basis vectors into the first one and the other three -/
def blockEquiv : Fin 1 ⊕ Fin 3 ≃ ι₄ := (finSumFinEquiv (m := 1) (n := 3)).trans fourEquiv

theorem symRho_pulled_diagonal_eq_sum {a : ι₄ → ℝ} (ha : ∑ i, a i = 0) (g : UGι ι₄) :
    symRho (pulled (diagonal fun i => (a i : ℂ)) g) =
      ∑ k : Fin 3, (a (0, 0) + a (blockEquiv (Sum.inr k))) ^ 2 *
        Complex.normSq (symS g (0, 0) (blockEquiv (Sum.inr k))) := by
  have e1 : blockEquiv (Sum.inr 0) = (0, 1) := by decide
  have e2 : blockEquiv (Sum.inr 1) = (1, 0) := by decide
  have e3 : blockEquiv (Sum.inr 2) = (1, 1) := by decide
  have r := fun i => sum_normSq_row_eq_one (symS_mul_conjTranspose g) i
  have r0 := r (0, 0)
  have r1 := r (0, 1)
  have r2 := r (1, 0)
  have r3 := r (1, 1)
  have c1 := normSq_symS_comm g (0, 1) (0, 0)
  have c2 := normSq_symS_comm g (1, 0) (0, 0)
  have c3 := normSq_symS_comm g (1, 1) (0, 0)
  have c4 := normSq_symS_comm g (1, 0) (0, 1)
  have c5 := normSq_symS_comm g (1, 1) (0, 1)
  have c6 := normSq_symS_comm g (1, 1) (1, 0)
  rw [symRho_pulled_diagonal, Fin.sum_univ_three, e1, e2, e3]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, normSq_symS_self, c1, c2, c3, c4, c5, c6] at r0 r1 r2 r3 ha ⊢
  generalize Complex.normSq (symS g (0, 0) (0, 1)) = x at *
  generalize Complex.normSq (symS g (0, 0) (1, 0)) = y at *
  generalize Complex.normSq (symS g (0, 0) (1, 1)) = z at *
  generalize Complex.normSq (symS g (0, 1) (1, 0)) = z' at *
  generalize Complex.normSq (symS g (0, 1) (1, 1)) = y' at *
  generalize Complex.normSq (symS g (1, 0) (1, 1)) = x' at *
  have hx : x' = x := by linarith
  have hy : y' = y := by linarith
  have hz' : z' = z := by linarith
  have hz : z = 1 - x - y := by linarith
  have h3 : a (1, 1) = -a (0, 0) - a (0, 1) - a (1, 0) := by linarith
  rw [hx, hy, hz', hz, h3]
  ring

/-- the unitary that acts as `h` on the last three basis vectors and fixes the first one -/
def blockEmb (h : UG 3) : UGι ι₄ :=
  reindexUG blockEquiv ⟨fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 (h : Matrix (Fin 3) (Fin 3) ℂ), by
    rw [mem_unitaryGroup_iff_mul_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp [mul_conjTranspose_self_of_mem_unitaryGroup h.2]⟩

theorem continuous_blockEmb : Continuous blockEmb :=
  (continuous_reindexUG blockEquiv).comp (Continuous.subtype_mk
    (Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const continuous_subtype_val) _)

theorem blockEmb_apply (h : UG 3) (x y : Fin 1 ⊕ Fin 3) :
    (blockEmb h : Matrix ι₄ ι₄ ℂ) (blockEquiv x) (blockEquiv y) =
      fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 (h : Matrix (Fin 3) (Fin 3) ℂ) x y := by
  rw [blockEmb, coe_reindexUG, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem symS_blockEmb_mul (h : UG 3) (g : UGι ι₄) (i : Fin 3) :
    symS (blockEmb h * g) (0, 0) (blockEquiv (Sum.inr i)) =
      ∑ j, (h : Matrix (Fin 3) (Fin 3) ℂ) i j * symS g (0, 0) (blockEquiv (Sum.inr j)) := by
  have h0 : ((0, 0) : ι₄) = blockEquiv (Sum.inl 0) := by decide
  have h1 : symS (blockEmb h * g) =
      (blockEmb h : Matrix ι₄ ι₄ ℂ) * symS g * (blockEmb h : Matrix ι₄ ι₄ ℂ)ᵀ := by
    simp only [symS, UnitaryGroup.mul_val, transpose_mul, Matrix.mul_assoc]
  have hrow : ∀ q, ((blockEmb h : Matrix ι₄ ι₄ ℂ) * symS g) (blockEquiv (Sum.inl 0)) q =
      symS g (blockEquiv (Sum.inl 0)) q := by
    intro q
    rw [Matrix.mul_apply, ← blockEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [blockEmb_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, Fin.sum_univ_one, Fin.isValue, Matrix.one_apply_eq, one_mul]
  rw [h1, h0, Matrix.mul_apply, ← blockEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [hrow, transpose_apply, blockEmb_apply, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
    mul_zero, Finset.sum_const_zero, zero_add]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- an entry of `h s`, for a unit vector `s`, is the first entry of a two-sided translate of `h` -/
theorem exists_unitary_normSq_sum_mul {k : ℕ} {s : Fin (k + 1) → ℂ} (hs : ∑ i, Complex.normSq (s i) = 1)
    (i : Fin (k + 1)) : ∃ A B : UG (k + 1), ∀ h : UG (k + 1),
      Complex.normSq (∑ j, (h : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) i j * s j) = rowNormSq (A * h * B) 0 := by
  obtain ⟨W, hW⟩ := exists_unitary_row0 s hs
  obtain ⟨A, hA⟩ := exists_unitary_row0 (Pi.single i 1 : Fin (k + 1) → ℂ) (by simp [Pi.single_apply, apply_ite])
  refine ⟨A, ⟨(W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)ᵀ,
    mem_unitaryGroup_iff_mul_conjTranspose.2 (transpose_mul_conjTranspose_transpose W)⟩, fun h => ?_⟩
  change _ = Complex.normSq (((A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) * (h : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) *
    (W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)ᵀ) 0 0)
  rw [Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [transpose_apply, hW, Matrix.mul_apply]
  congr 1
  simp only [hA]
  simp [Pi.single_apply]

/-- each entry `S_{0k}` with `k ≠ 0` has the law of an entry of a Haar unitary of size 3 -/
theorem lintegral_symS {t : ℝ} (ht : t < 1) (k : Fin 3) :
    ∫⁻ g, negPow t (Complex.normSq (symS g (0, 0) (blockEquiv (Sum.inr k)))) ∂haarι ι₄ =
      ENNReal.ofReal (2 / ((1 - t) * (2 - t))) := by
  have hc : Continuous fun g => Complex.normSq (symS g (0, 0) (blockEquiv (Sum.inr k))) :=
    Complex.continuous_normSq.comp (continuous_symS.matrix_elem _ _)
  have hmeas : Measurable (Function.uncurry fun (g : UGι ι₄) (h : UG 3) =>
      negPow t (Complex.normSq (symS (blockEmb h * g) (0, 0) (blockEquiv (Sum.inr k))))) :=
    (measurable_negPow t).comp
      (hc.comp ((continuous_blockEmb.comp continuous_snd).mul continuous_fst)).measurable
  rw [eq_lintegral_lintegral_of_forall (haarι ι₄) (haarU (d := 3)) hmeas (fun h => lintegral_mul_left_eq_self
    (fun g => negPow t (Complex.normSq (symS g (0, 0) (blockEquiv (Sum.inr k))))) (blockEmb h))]
  have hin : ∀ g : UGι ι₄, ∫⁻ h : UG 3, negPow t (Complex.normSq
      (symS (blockEmb h * g) (0, 0) (blockEquiv (Sum.inr k)))) ∂haarU = ENNReal.ofReal (2 / ((1 - t) * (2 - t))) := by
    intro g
    have hs : ∑ j, Complex.normSq (symS g (0, 0) (blockEquiv (Sum.inr j))) = 1 := by
      have h1 := sum_normSq_row_eq_one (symS_mul_conjTranspose g) (0, 0)
      rw [← blockEquiv.sum_comp, Fintype.sum_sum_type, Fin.sum_univ_one,
        show blockEquiv (Sum.inl 0) = (0, 0) by decide, normSq_symS_self, zero_add] at h1
      exact h1
    obtain ⟨A, B, hAB⟩ := exists_unitary_normSq_sum_mul (k := 2) hs k
    simp_rw [symS_blockEmb_mul, hAB]
    exact ((lintegral_mul_left_eq_self (fun h : UG 3 => negPow t (rowNormSq (k := 2) (h * B) 0)) A).trans
      (lintegral_mul_right_eq_self (fun h : UG 3 => negPow t (rowNormSq (k := 2) h 0)) B)).trans
        (lintegral_rowNormSq_three ht)
  simp_rw [hin]
  simp

/-- **Step 3.** `E ρ^(-t) ≤ 2/((1 - t)(2 - t))` -/
theorem lintegral_rho_le {ω : Matrix ι₄ ι₄ ℂ} (hω : ω.IsHermitian) (htr : ω.trace = 0) (hsq : (ω * ω).trace = 1)
    {t : ℝ} (ht0 : 0 < t) (ht : t < 1) :
    ∫⁻ g, negPow t (symRho (pulled ω g)) ∂haarι ι₄ ≤ ENNReal.ofReal (2 / ((1 - t) * (2 - t))) := by
  obtain ⟨U, a, hU⟩ := exists_unitary_diagonal hω
  have ha : ∑ i, a i = 0 := by
    rw [hU, trace_unitary_mul_conj, trace_diagonal] at htr
    exact_mod_cast htr
  have ha2 : ∑ i, a i ^ 2 = 1 := by
    rw [hU, unitary_conj_mul, trace_unitary_mul_conj, diagonal_mul_diagonal, trace_diagonal] at hsq
    have h1 : ∑ i, a i * a i = 1 := by exact_mod_cast hsq
    simpa only [sq] using h1
  have hpull : ∀ g, pulled ω g = pulled (diagonal fun i => (a i : ℂ)) (U⁻¹ * g) := by
    intro g
    rw [pulled, pulled, UnitaryGroup.mul_val, coe_inv_unitaryGroup, conjTranspose_mul, conjTranspose_conjTranspose]
    conv_lhs => rw [hU]
    simp only [Matrix.mul_assoc]
  simp_rw [hpull]
  rw [lintegral_mul_left_eq_self (fun g => negPow t (symRho (pulled (diagonal fun i => (a i : ℂ)) g))) U⁻¹]
  simp_rw [symRho_pulled_diagonal_eq_sum ha]
  have hp1 : ∑ k : Fin 3, (a (0, 0) + a (blockEquiv (Sum.inr k))) ^ 2 = 1 := by
    have e1 : blockEquiv (Sum.inr 0) = (0, 1) := by decide
    have e2 : blockEquiv (Sum.inr 1) = (1, 0) := by decide
    have e3 : blockEquiv (Sum.inr 2) = (1, 1) := by decide
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at ha ha2
    rw [Fin.sum_univ_three, e1, e2, e3]
    linear_combination ha2 + 2 * a (0, 0) * ha
  have hc : ∀ k : Fin 3, Continuous fun g => Complex.normSq (symS g (0, 0) (blockEquiv (Sum.inr k))) :=
    fun k => Complex.continuous_normSq.comp (continuous_symS.matrix_elem _ _)
  calc _ ≤ ∫⁻ g, ∑ k : Fin 3, ENNReal.ofReal ((a (0, 0) + a (blockEquiv (Sum.inr k))) ^ 2) *
        negPow t (Complex.normSq (symS g (0, 0) (blockEquiv (Sum.inr k)))) ∂haarι ι₄ :=
        lintegral_mono fun g => negPow_sum_le (fun k => sq_nonneg _) hp1 (fun k => Complex.normSq_nonneg _) ht0
    _ = ∑ k : Fin 3, ENNReal.ofReal ((a (0, 0) + a (blockEquiv (Sum.inr k))) ^ 2) *
        ENNReal.ofReal (2 / ((1 - t) * (2 - t))) := by
        have hm : ∀ k : Fin 3, Measurable fun g => ENNReal.ofReal ((a (0, 0) + a (blockEquiv (Sum.inr k))) ^ 2) *
            negPow t (Complex.normSq (symS g (0, 0) (blockEquiv (Sum.inr k)))) :=
          fun k => ((measurable_negPow t).comp (hc k).measurable).const_mul _
        rw [lintegral_finsetSum _ fun k _ => hm k]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_symS ht]
    _ = _ := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun k _ => sq_nonneg _, hp1, ENNReal.ofReal_one, one_mul]

/-! ## The bound and its consequences -/

/-- **Negative moment** (Li, arXiv 2612.28380, Lemma 28). For a Hermitian `ω` on two qubits with `tr ω = 0` and
`tr ω² = 1`, and `ξ(g) = ∑_a (tr (ω g e_a g†))²` with `e_a = (σ_a ⊗ 1)/2`,
`E ξ^(-t) ≤ 6 / ((1 - t)(2 - t)(3 - 2t))` for `0 < t < 1/2`. -/
theorem lintegral_gateXi_rpow_neg_le {ω : Matrix ι₄ ι₄ ℂ} (hω : ω.IsHermitian) (htr : ω.trace = 0)
    (hsq : (ω * ω).trace = 1) {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 2) :
    ∫⁻ g, ENNReal.ofReal (gateXi ω g) ^ (-t) ∂haarι ι₄ ≤
      ENNReal.ofReal (6 / ((1 - t) * (2 - t) * (3 - 2 * t))) := by
  have h1 := lintegral_gateZ_eq_xi hω htr ht
  rw [lintegral_gateZ_eq_rho hω htr ht] at h1
  have h2 := lintegral_rho_le hω htr hsq ht0 (by linarith : t < 1)
  have a1 : 0 < 1 - 2 * t := by linarith
  have a2 : 0 < 3 - 2 * t := by linarith
  have a3 : 0 < 1 - t := by linarith
  have a4 : 0 < 2 - t := by linarith
  calc ∫⁻ g, negPow t (gateXi ω g) ∂haarι ι₄
      = (∫⁻ g, negPow t (gateXi ω g) ∂haarι ι₄) * ENNReal.ofReal (1 / (1 - 2 * t)) * ENNReal.ofReal (1 - 2 * t) := by
        rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel a1.ne', ENNReal.ofReal_one, mul_one]
    _ ≤ ENNReal.ofReal (2 / ((1 - t) * (2 - t))) * ENNReal.ofReal (3 / ((1 - 2 * t) * (3 - 2 * t))) *
        ENNReal.ofReal (1 - 2 * t) := by
        rw [← h1]
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring

/-- `ξ > 0` for almost every gate -/
theorem gateXi_pos_ae {ω : Matrix ι₄ ι₄ ℂ} (hω : ω.IsHermitian) (htr : ω.trace = 0) (hsq : (ω * ω).trace = 1) :
    ∀ᵐ g ∂haarι ι₄, 0 < gateXi ω g := by
  have h := lintegral_gateXi_rpow_neg_le hω htr hsq (t := 1 / 4) (by norm_num) (by norm_num)
  filter_upwards [ae_lt_top ((measurable_negPow (1 / 4)).comp (continuous_gateXi ω).measurable)
    (h.trans_lt ENNReal.ofReal_lt_top).ne] with g hg
  refine lt_of_le_of_ne (gateXi_nonneg ω g) fun h0 => ?_
  rw [Function.comp_apply, ← h0, negPow_zero (by norm_num)] at hg
  exact lt_irrefl _ hg

section Convex

variable {κ : Type*} [Fintype κ] {p : κ → ℝ} {ω : κ → Matrix ι₄ ι₄ ℂ}

/-- The bound of `lintegral_gateXi_rpow_neg_le` for a convex combination `∑_i p_i ξ_{ω_i}(g)`. -/
theorem lintegral_convex_gateXi_rpow_neg_le (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hω : ∀ i, (ω i).IsHermitian) (htr : ∀ i, (ω i).trace = 0) (hsq : ∀ i, (ω i * ω i).trace = 1)
    {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 2) :
    ∫⁻ g, ENNReal.ofReal (∑ i, p i * gateXi (ω i) g) ^ (-t) ∂haarι ι₄ ≤
      ENNReal.ofReal (6 / ((1 - t) * (2 - t) * (3 - 2 * t))) := by
  calc _ ≤ ∫⁻ g, ∑ i, ENNReal.ofReal (p i) * negPow t (gateXi (ω i) g) ∂haarι ι₄ :=
        lintegral_mono fun g => negPow_sum_le hp hp1 (fun i => gateXi_nonneg _ _) ht0
    _ = ∑ i, ENNReal.ofReal (p i) * ∫⁻ g, negPow t (gateXi (ω i) g) ∂haarι ι₄ := by
        have hm : ∀ i, Measurable fun g => ENNReal.ofReal (p i) * negPow t (gateXi (ω i) g) :=
          fun i => ((measurable_negPow t).comp (continuous_gateXi (ω i)).measurable).const_mul _
        rw [lintegral_finsetSum _ fun i _ => hm i]
        exact Finset.sum_congr rfl fun i _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ∑ i, ENNReal.ofReal (p i) * ENNReal.ofReal (6 / ((1 - t) * (2 - t) * (3 - 2 * t))) := by
        gcongr with i
        exact lintegral_gateXi_rpow_neg_le (hω i) (htr i) (hsq i) ht0 ht
    _ = _ := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => hp i, hp1, ENNReal.ofReal_one, one_mul]

/-- `E ξ^(-1/4) ≤ 64/35` for a convex combination `ξ = ∑_i p_i ξ_{ω_i}` -/
theorem lintegral_convex_gateXi_rpow_neg_quarter (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hω : ∀ i, (ω i).IsHermitian) (htr : ∀ i, (ω i).trace = 0) (hsq : ∀ i, (ω i * ω i).trace = 1) :
    ∫⁻ g, ENNReal.ofReal (∑ i, p i * gateXi (ω i) g) ^ (-(1 / 4) : ℝ) ∂haarι ι₄ ≤ ENNReal.ofReal (64 / 35) := by
  refine (lintegral_convex_gateXi_rpow_neg_le hp hp1 hω htr hsq (by norm_num) (by norm_num)).trans_eq ?_
  norm_num

/-- `(6 / ((1 - t)(2 - t)(3 - 2t)))^512 ≤ 8.9` at `t = 1/512` -/
theorem negMoment_const_512 :
    (6 / ((1 - 1 / 512) * (2 - 1 / 512) * (3 - 2 * (1 / 512))) : ℝ) ≤ (10 / 89 : ℝ) ^ (-(1 / 512) : ℝ) := by
  set c : ℝ := 6 / ((1 - 1 / 512) * (2 - 1 / 512) * (3 - 2 * (1 / 512))) with hc
  have hc0 : 0 ≤ c := by rw [hc]; norm_num
  have h1 : c ^ 8 ≤ 1034461 / 1000000 := by rw [hc]; norm_num
  have h2 : (c ^ 8) ^ 8 ≤ 65567 / 50000 := (pow_le_pow_left₀ (by positivity) h1 8).trans (by norm_num)
  have h3 : ((c ^ 8) ^ 8) ^ 8 ≤ 89 / 10 := (pow_le_pow_left₀ (by positivity) h2 8).trans (by norm_num)
  have h4 : c ^ 512 ≤ 89 / 10 := by
    calc c ^ 512 = ((c ^ 8) ^ 8) ^ 8 := by rw [← pow_mul, ← pow_mul]
      _ ≤ _ := h3
  calc c = (c ^ 512) ^ ((512 : ℕ) : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast hc0 (by norm_num)).symm
    _ ≤ (89 / 10 : ℝ) ^ ((512 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by positivity)
    _ = _ := by
        rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
        norm_num

/-- `E ξ^(-1/512) ≤ λ^(-1/512)` with `λ = 10/89 = 1/8.9`, for a convex combination `ξ = ∑_i p_i ξ_{ω_i}` -/
theorem lintegral_convex_gateXi_rpow_neg_512 (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hω : ∀ i, (ω i).IsHermitian) (htr : ∀ i, (ω i).trace = 0) (hsq : ∀ i, (ω i * ω i).trace = 1) :
    ∫⁻ g, ENNReal.ofReal (∑ i, p i * gateXi (ω i) g) ^ (-(1 / 512) : ℝ) ∂haarι ι₄ ≤
      ENNReal.ofReal (10 / 89) ^ (-(1 / 512) : ℝ) := by
  refine (lintegral_convex_gateXi_rpow_neg_le hp hp1 hω htr hsq (by norm_num) (by norm_num)).trans ?_
  rw [ENNReal.ofReal_rpow_of_pos (by norm_num)]
  exact ENNReal.ofReal_le_ofReal negMoment_const_512

end Convex

/-- If `E ξ^(-t) ≤ λ^(-t)`, then `E (A + B ξ)^(-t) ≤ (A + λ B)^(-t)` for `A, B ≥ 0` with `A + λ B > 0`: write
`A + B ξ` as `A + λ B` times a convex combination of `1` and `ξ/λ` and use that `x ↦ x^(-t)` is convex. -/
theorem lintegral_add_mul_rpow_neg_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {ξ : α → ℝ} (hξ : ∀ x, 0 ≤ ξ x) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    (h : ∫⁻ x, ENNReal.ofReal (ξ x) ^ (-t) ∂μ ≤ ENNReal.ofReal lam ^ (-t)) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : 0 < A + lam * B) :
    ∫⁻ x, ENNReal.ofReal (A + B * ξ x) ^ (-t) ∂μ ≤ ENNReal.ofReal (A + lam * B) ^ (-t) := by
  set c := A + lam * B with hc
  have hw : A / c + lam * B / c = 1 := by rw [← add_div, ← hc, div_self hAB.ne']
  have hone : negPow t 1 = 1 := by simp [negPow]
  have hw1 : 0 ≤ A / c := by positivity
  have hw2 : 0 ≤ lam * B / c := by positivity
  have hpt : ∀ x, negPow t (A + B * ξ x) ≤ negPow t c *
      (ENNReal.ofReal (A / c) + ENNReal.ofReal (lam * B / c) * negPow t lam⁻¹ * negPow t (ξ x)) := by
    intro x
    have h1 := negPow_sum_le (κ := Fin 2) (p := ![A / c, lam * B / c]) (x := ![1, lam⁻¹ * ξ x])
      (fun i => by fin_cases i <;> simpa) (by simpa using hw)
      (fun i => by
        fin_cases i
        · simp
        · simpa using mul_nonneg (inv_nonneg.2 hlam.le) (hξ x)) ht
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h1
    rw [hone, mul_one, negPow_mul (inv_nonneg.2 hlam.le)] at h1
    have h2 : A + B * ξ x = c * (A / c + lam * B / c * (lam⁻¹ * ξ x)) := by
      field_simp
    rw [h2, negPow_mul hAB.le, mul_assoc (ENNReal.ofReal (lam * B / c))]
    gcongr
  have hfin : ∀ {y : ℝ}, 0 < y → negPow t y ≠ ⊤ := fun hy => by
    rw [negPow_of_pos hy]; exact ENNReal.ofReal_ne_top
  calc ∫⁻ x, negPow t (A + B * ξ x) ∂μ ≤ ∫⁻ x, negPow t c *
        (ENNReal.ofReal (A / c) + ENNReal.ofReal (lam * B / c) * negPow t lam⁻¹ * negPow t (ξ x)) ∂μ :=
        lintegral_mono hpt
    _ = negPow t c * (ENNReal.ofReal (A / c) + ENNReal.ofReal (lam * B / c) * negPow t lam⁻¹ *
        ∫⁻ x, negPow t (ξ x) ∂μ) := by
        rw [lintegral_const_mul' _ _ (hfin hAB), lintegral_add_left measurable_const, lintegral_const, measure_univ,
          mul_one, lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin (inv_pos.2 hlam)))]
    _ ≤ negPow t c * (ENNReal.ofReal (A / c) + ENNReal.ofReal (lam * B / c) * negPow t lam⁻¹ * negPow t lam) := by
        gcongr
    _ = negPow t c := by
        rw [mul_assoc (ENNReal.ofReal _), ← negPow_mul (inv_nonneg.2 hlam.le), inv_mul_cancel₀ hlam.ne', hone, mul_one,
          ← ENNReal.ofReal_add hw1 hw2, hw, ENNReal.ofReal_one, mul_one]

/-- `E (A + B ξ)^(-t) ≤ (A + λ B)^(-t)` for `t = 1/512`, `λ = 10/89 = 1/8.9` and a convex combination
`ξ = ∑_i p_i ξ_{ω_i}` -/
theorem lintegral_add_mul_gateXi_rpow_neg_512 {κ : Type*} [Fintype κ] {p : κ → ℝ} {ω : κ → Matrix ι₄ ι₄ ℂ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hω : ∀ i, (ω i).IsHermitian) (htr : ∀ i, (ω i).trace = 0)
    (hsq : ∀ i, (ω i * ω i).trace = 1) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + 10 / 89 * B) :
    ∫⁻ g, ENNReal.ofReal (A + B * ∑ i, p i * gateXi (ω i) g) ^ (-(1 / 512) : ℝ) ∂haarι ι₄ ≤
      ENNReal.ofReal (A + 10 / 89 * B) ^ (-(1 / 512) : ℝ) :=
  lintegral_add_mul_rpow_neg_le (fun g => Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (gateXi_nonneg _ _))
    (by norm_num) (by norm_num) (lintegral_convex_gateXi_rpow_neg_512 hp hp1 hω htr hsq) hA hB hAB

end Rqc
