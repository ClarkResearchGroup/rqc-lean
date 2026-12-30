import RqcLean.Haar.NegativeMoment
import RqcLean.Matrix.NearJointEigenvector
import RqcLean.Matrix.Projections.DeleteGates
import RqcLean.Probability.Integrable

/-!
# The average of a small negative power of a randomly rotated quadratic form

Let `S` be a finite-dimensional complex Hilbert space and let `Y s t` be a symmetric array of self-adjoint operators on
`S` whose commutators are at most `C₁ v^(-1/2)`. A gate `g` on two sites gives real coefficients `P g s t` and the
operator `Q g = ∑_{s,t} P g s t • Y s t`, with `0 ≤ Q g ≤ 1`. The structure `IsGateForm` lists what is assumed. In the
application `S` is a joint eigenspace of the Casimir operators of the first `i - 1` and the first `i + 1` sites of a
chain, with eigenvalues `v'` and `v`, and `v'/A + B v Q g` is the Casimir operator of the first `i` sites after
conjugation by the gate `g` on the sites `i, i + 1`, where `A` and `B` are the squared dimensions of these two sites.

* `GateRoot.integral_le_scale`: with `scale = L + v'/A + λ (B v - v'/A) = y^512`, the average of
  `(L + v'/A + B v Q g)^(-1/512)` over a Haar random gate is at most `y⁻¹ (1 + D / y) • 1`. Here `λ ≤ 1` is such that
  the scalar functions `ξ` of the gate that belong to the form have `E ξ^(-1/512) ≤ λ^(-1/512)`, and `D` depends only on
  the constants in `IsGateForm` and on the number of indices `s`.
* `gate_root_const_site`: for every `κ < λ B ≤ 1` and all `L ≥ gateRootConst G κ n C₁` (an explicit number) the average
  is at most `κ^(-1/512) (L + v)^(-1/512) • 1`.
* `exists_gate_root_const`: for two qubits (`A = B = 4`, `λ = 10/89`) there is an absolute constant `κ` with
  `2^(-7/9) < κ < 1` such that, for all large `L`,
  `E (L + v'/4 + 4 v Q g)^(-1/512) ≤ κ^(-1/512) (L + v')^(-1/(9 * 512)) (L + v)^(-8/(9 * 512)) • 1`.
  This is Lemma 26 of Li (arXiv 2612.28380) on one eigenspace.

**Proof.** Write `L + v'/A + B v Q = scale (a + b Q)` and add `h = y^(-8)` to `a`. If `v ≤ y^256`, then `b` is small and
`(a + h + b Q)^(-r)` hardly depends on `Q`. If `v ≥ y^256`, then the commutators are small, and there is a unit vector
`φ` which nearly maximises the quadratic form of the average and is nearly an eigenvector of every `Y s t`
(`exists_near_joint_eigenvector_split`). At this vector the average becomes the scalar average of
`(a + h + b s₀ ξ(g))^(-r)`; it is bounded by the negative moments of `ξ`. Exponent `r = 1/512` gives the main term, and
`r = 1/4` bounds the change caused by `h`.
-/

open MeasureTheory Matrix
open scoped InnerProductSpace

noncomputable section

namespace Rqc

local notation "ι₄" => Fin 2 × Fin 2

/-- The constants of a gate form: the squared dimensions `A` and `B` of the two sites, a bound `K` for the coefficients,
the constant `lam` of the negative moment of order `1/512`, and the bound `M₄` of the negative moment of order `1/4`. -/
structure GateConst where
  (A B K lam M₄ : ℝ)
  one_le_A : 1 ≤ A
  one_le_B : 1 ≤ B
  one_le_K : 1 ≤ K
  lam_pos : 0 < lam
  lam_le_one : lam ≤ 1
  one_le_M₄ : 1 ≤ M₄

/-- The assumptions on the operators `Y s t`, the coefficients `P g s t` and the operators `Q g` in
`gate_root_const_site`.

* `Y` is symmetric in its two indices, consists of self-adjoint operators of norm at most `1`, is positive semidefinite
  as a quadratic form, has trace `∑ s, Y s s = 1 - v'/(A B v)`, and its commutators are at most `C₁ v^(-1/2)`.
* `Q g = ∑ s t, P g s t • Y s t` lies between `0` and `1`; the coefficients are continuous in the gate and bounded.
* For every real density matrix `D` the function `ξ(g) = ∑ s t, P g s t * D s t` is nonnegative and has the negative
  moments `E ξ^(-1/512) ≤ lam^(-1/512)` and `E ξ^(-1/4) ≤ M₄`. -/
structure IsGateForm {ι S υ : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [CompleteSpace S] [Fintype υ] (G : GateConst) (C₁ v v' : ℝ) (Y : υ → υ → S →L[ℂ] S) (P : UGι ι → υ → υ → ℝ)
    (Q : UGι ι → S →L[ℂ] S) : Prop where
  v_pos : 0 < v
  v'_nonneg : 0 ≤ v'
  trace_nonneg : 0 ≤ 1 - v' / (G.A * G.B * v)
  symm : ∀ s t, Y s t = Y t s
  selfAdjoint : ∀ s t, IsSelfAdjoint (Y s t)
  norm_le_one : ∀ s t, ‖Y s t‖ ≤ 1
  sum_nonneg : ∀ x : υ → ℝ, 0 ≤ ∑ s, ∑ t, (x s * x t) • Y s t
  sum_diag : ∑ s, Y s s = (1 - v' / (G.A * G.B * v)) • (1 : S →L[ℂ] S)
  norm_commutator_le : ∀ s t s' t', ‖Y s t * Y s' t' - Y s' t' * Y s t‖ ≤ C₁ * v ^ (-(1 / 2) : ℝ)
  continuous_coeff : ∀ s t, Continuous fun g => P g s t
  abs_coeff_le : ∀ g s t, |P g s t| ≤ G.K
  eq_sum : ∀ g, Q g = ∑ s, ∑ t, P g s t • Y s t
  nonneg : ∀ g, 0 ≤ Q g
  le_one : ∀ g, Q g ≤ 1
  moments : ∀ D : Matrix υ υ ℝ, D.PosSemidef → D.trace = 1 →
    (∀ g, 0 ≤ ∑ s, ∑ t, P g s t * D s t) ∧
    ∫⁻ g, ENNReal.ofReal (∑ s, ∑ t, P g s t * D s t) ^ (-(1 / 512) : ℝ) ∂haarι ι ≤
      ENNReal.ofReal G.lam ^ (-(1 / 512) : ℝ) ∧
    ∫⁻ g, ENNReal.ofReal (∑ s, ∑ t, P g s t * D s t) ^ (-(1 / 4) : ℝ) ∂haarι ι ≤ ENNReal.ofReal G.M₄

/-- The constants for two qubits. -/
def qubitGateConst : GateConst where
  A := 4
  B := 4
  K := 3
  lam := 10 / 89
  M₄ := 2
  one_le_A := by norm_num
  one_le_B := by norm_num
  one_le_K := by norm_num
  lam_pos := by norm_num
  lam_le_one := by norm_num
  one_le_M₄ := by norm_num

namespace GateRoot

/-! ### Real inequalities -/

/-- `u ↦ (c + b u)^(-r)` has Lipschitz constant `r c^(-1-r) b` on `[0, ∞)`. -/
theorem abs_affine_rpow_neg_sub_le {c b r x y : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (hr : 0 < r) (hx : 0 ≤ x)
    (hy : 0 ≤ y) : |(c + b * x) ^ (-r) - (c + b * y) ^ (-r)| ≤ r * c ^ (-1 - r) * b * |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun z : ℝ => z ^ (-r))
    (f' := fun z : ℝ => -r * z ^ (-r - 1)) (C := r * c ^ (-1 - r)) (s := Set.Ici c)
    (x := c + b * y) (y := c + b * x)
    (fun z hz => (Real.hasDerivAt_rpow_const (Or.inl (hc.trans_le hz).ne')).hasDerivWithinAt)
    (fun z hz => by
      rw [norm_mul, norm_neg, Real.norm_of_nonneg hr.le,
        Real.norm_of_nonneg (Real.rpow_nonneg (hc.le.trans hz) _), show -r - 1 = -1 - r by ring]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hc hz (by linarith)) hr.le)
    (convex_Ici c) (by simpa using mul_nonneg hb hy) (by simpa using mul_nonneg hb hx)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show c + b * x - (c + b * y) = b * (x - y) by ring, abs_mul,
    abs_of_nonneg hb] at h
  linarith only [h]

/-- Adding `h = y^(-8)` to `x ≥ y^(-512)` changes `x^(-1/512)` by at most `y⁻¹ (x + h)^(-1/4)`. -/
theorem rpow_neg_le_add {x y : ℝ} (hy : 1 ≤ y) (hx : 1 ≤ y ^ 512 * x) :
    x ^ (-(1 / 512) : ℝ) ≤ (x + (y ^ 8)⁻¹) ^ (-(1 / 512) : ℝ) + y⁻¹ * (x + (y ^ 8)⁻¹) ^ (-(1 / 4) : ℝ) := by
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := pos_of_mul_pos_right (by linarith : 0 < y ^ 512 * x) (by positivity)
  set h : ℝ := (y ^ 8)⁻¹ with hh
  have hh0 : 0 < h := by positivity
  have hz : 0 < x + h := by linarith
  -- `x^(-1/512) ≤ y`
  have h1 : x ^ (-(1 / 512) : ℝ) ≤ y := by
    have e1 : ((y ^ 512)⁻¹ : ℝ) ^ (-(1 / 512) : ℝ) = y := by
      rw [Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv, ← Real.rpow_natCast,
        ← Real.rpow_mul hy0.le]
      norm_num
    calc x ^ (-(1 / 512) : ℝ) ≤ ((y ^ 512)⁻¹ : ℝ) ^ (-(1 / 512) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (inv_le_of_inv_le₀ hx0 (by
            rw [inv_le_iff_one_le_mul₀ hx0]; exact hx)) (by norm_num)
      _ = y := e1
  -- the two ratios
  have h2 : x / (x + h) ≤ (x / (x + h)) ^ (1 / 512 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge (div_pos hx0 hz) ((div_le_one hz).2 (by linarith))
      (by norm_num : (1 / 512 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have h3 : h / (x + h) ≤ (h / (x + h)) ^ (1 / 4 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge (div_pos hh0 hz) ((div_le_one hz).2 (by linarith))
      (by norm_num : (1 / 4 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have h4 : (x + h) ^ (-(1 / 512) : ℝ) = x ^ (-(1 / 512) : ℝ) * (x / (x + h)) ^ (1 / 512 : ℝ) := by
    rw [Real.div_rpow hx0.le hz.le, Real.rpow_neg hz.le, Real.rpow_neg hx0.le]
    have := (Real.rpow_pos_of_pos hx0 (1 / 512)).ne'
    field_simp
  have h5 : (h / (x + h)) ^ (1 / 4 : ℝ) = (y ^ 2)⁻¹ * (x + h) ^ (-(1 / 4) : ℝ) := by
    have e1 : h ^ (1 / 4 : ℝ) = (y ^ 2)⁻¹ := by
      rw [hh, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hy0.le, ← Real.rpow_natCast]
      norm_num
    rw [Real.div_rpow hh0.le hz.le, Real.rpow_neg hz.le, e1, div_eq_mul_inv]
  have h6 : x / (x + h) + h / (x + h) = 1 := by rw [← add_div, div_self hz.ne']
  have h7 : 0 ≤ x ^ (-(1 / 512) : ℝ) := Real.rpow_nonneg hx0.le _
  have h8 : 0 ≤ (y ^ 2)⁻¹ * (x + h) ^ (-(1 / 4) : ℝ) := mul_nonneg (by positivity) (Real.rpow_nonneg hz.le _)
  calc x ^ (-(1 / 512) : ℝ)
      = x ^ (-(1 / 512) : ℝ) * (x / (x + h)) + x ^ (-(1 / 512) : ℝ) * (h / (x + h)) := by
        rw [← mul_add, h6, mul_one]
    _ ≤ (x + h) ^ (-(1 / 512) : ℝ) + y * ((y ^ 2)⁻¹ * (x + h) ^ (-(1 / 4) : ℝ)) := by
        rw [h4]
        refine add_le_add (mul_le_mul_of_nonneg_left h2 h7) ?_
        exact mul_le_mul h1 (h3.trans_eq h5) (by positivity) hy0.le
    _ = _ := by
        congr 1
        field_simp

/-- If `y^(-8) ≤ c` and `0 < r ≤ 1/4`, the Lipschitz constant `r c^(-1-r) b` is at most `y^10 b`. -/
theorem lipschitz_const_le {c b r y : ℝ} (hy : 1 ≤ y) (hc : (y ^ 8)⁻¹ ≤ c) (hb : 0 ≤ b) (hr : 0 < r)
    (hr4 : r ≤ 1 / 4) : r * c ^ (-1 - r) * b ≤ y ^ 10 * b := by
  have hy0 : 0 < y := by linarith
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have h1 : c ^ (-1 - r) ≤ y ^ 10 := by
    calc c ^ (-1 - r) ≤ ((y ^ 8)⁻¹ : ℝ) ^ (-1 - r) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hc (by linarith)
      _ = (y ^ 8) ^ (1 + r) := by
          rw [show -1 - r = -(1 + r) by ring, Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv]
      _ ≤ (y ^ 8) ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hy) (by linarith)
      _ = y ^ 10 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le, ← Real.rpow_natCast]
          norm_num
  refine mul_le_mul_of_nonneg_right ?_ hb
  calc r * c ^ (-1 - r) ≤ 1 * y ^ 10 :=
        mul_le_mul (by linarith) h1 (Real.rpow_nonneg hc0.le _) zero_le_one
    _ = y ^ 10 := one_mul _

/-- The error of the nearly joint eigenvector for `y^64 ≤ J ≤ 2 y^64`. -/
theorem error_le {M C y J β K : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hβ : 0 ≤ β) (hK : 0 ≤ K) (hy : 1 ≤ y)
    (hJ1 : y ^ 64 ≤ J) (hJ2 : J ≤ 2 * y ^ 64) :
    M * (16 / J + J * (β * y ^ 10 * (K * M * (C / y ^ 128)) + 4 * M * (C / y ^ 128)))
      ≤ M * (16 + 2 * (β * K + 4) * M * C) / y ^ 54 := by
  have hy0 : 0 < y := by linarith
  have h1 : 16 / J ≤ 16 / y ^ 54 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) ((pow_le_pow_right₀ hy (by norm_num)).trans hJ1)
  have h10 : 1 ≤ y ^ 10 := one_le_pow₀ hy
  have hMC : 0 ≤ M * (C / y ^ 128) := by positivity
  have h2 : β * y ^ 10 * (K * M * (C / y ^ 128)) + 4 * M * (C / y ^ 128) ≤
      (β * K + 4) * y ^ 10 * (M * (C / y ^ 128)) := by
    linarith only [mul_le_mul_of_nonneg_right h10 hMC]
  have h3 : J * (β * y ^ 10 * (K * M * (C / y ^ 128)) + 4 * M * (C / y ^ 128)) ≤
      2 * (β * K + 4) * M * C / y ^ 54 := by
    calc _ ≤ 2 * y ^ 64 * ((β * K + 4) * y ^ 10 * (M * (C / y ^ 128))) :=
          mul_le_mul hJ2 h2 (by positivity) (by positivity)
      _ = 2 * (β * K + 4) * M * C / y ^ 54 := by
          field_simp
  calc _ ≤ M * (16 / y ^ 54 + 2 * (β * K + 4) * M * C / y ^ 54) := mul_le_mul_of_nonneg_left (add_le_add h1 h3) hM
    _ = _ := by ring

/-- `scale ≥ K (L + v')^(1/9) (L + v)^(8/9)`, by the weighted inequality of arithmetic and geometric means. -/
theorem scale_ge {L v v' : ℝ} (hL : 0 < L) (hv : 0 ≤ v) (hv' : 0 ≤ v') :
    (711 / 356 * (45 / 89) ^ 8 : ℝ) ^ (1 / 9 : ℝ) * ((L + v') ^ (1 / 9 : ℝ) * (L + v) ^ (8 / 9 : ℝ))
      ≤ L + v' / 4 + 10 / 89 * (4 * v - v' / 4) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / 9) (w₂ := 8 / 9) (p₁ := 711 / 356 * (L + v'))
    (p₂ := 45 / 89 * (L + v)) (by norm_num) (by norm_num) (by positivity) (by positivity) (by norm_num)
  rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by norm_num) (by positivity)] at h
  have e : (711 / 356 * (45 / 89) ^ 8 : ℝ) ^ (1 / 9 : ℝ) =
      (711 / 356 : ℝ) ^ (1 / 9 : ℝ) * (45 / 89 : ℝ) ^ (8 / 9 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (45 / 89 : ℝ) 8,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [e]
  calc _ = _ := by ring
    _ ≤ _ := h
    _ ≤ _ := by linarith only [hL]

/-! ### Quadratic forms of operators -/

section Form

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- The real part of `⟪ψ, T ψ⟫`, as a real-linear function of the operator `T`. -/
def quadForm (ψ : S) : (S →L[ℂ] S) →L[ℝ] ℝ :=
  Complex.reCLM ∘L (((innerSL ℂ ψ) ∘L (ContinuousLinearMap.apply ℂ S ψ)).restrictScalars ℝ)

theorem quadForm_apply (ψ : S) (T : S →L[ℂ] S) : quadForm ψ T = (⟪ψ, T ψ⟫_ℂ).re := rfl

theorem quadForm_one {ψ : S} (hψ : ‖ψ‖ = 1) : quadForm ψ (1 : S →L[ℂ] S) = 1 := by
  change (⟪ψ, ψ⟫_ℂ).re = 1
  rw [show (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) ψ, hψ, one_pow]

theorem quadForm_mono {A B : S →L[ℂ] S} (h : A ≤ B) (ψ : S) : quadForm ψ A ≤ quadForm ψ B :=
  re_inner_le_of_le h ψ

theorem smul_one_le_smul_one [CompleteSpace S] {x y : ℝ} (h : x ≤ y) :
    x • (1 : S →L[ℂ] S) ≤ y • (1 : S →L[ℂ] S) := by
  refine le_smul_one_of_re_inner_le ((IsSelfAdjoint.all x).smul (IsSelfAdjoint.one (S →L[ℂ] S))) fun ψ hψ => ?_
  rw [← quadForm_apply, map_smul, quadForm_one hψ, smul_eq_mul, mul_one]
  exact h

/-- For a unit vector `φ`, the number `y = re ⟪φ, T φ⟫` minimises `‖T φ - y φ‖`. -/
theorem norm_sub_quadForm_le (T : S →L[ℂ] S) {φ : S} (hφ : ‖φ‖ = 1) (y : ℝ) :
    ‖T φ - ((quadForm φ T : ℝ) : ℂ) • φ‖ ≤ ‖T φ - (y : ℂ) • φ‖ := by
  have hs : (⟪T φ, φ⟫_ℂ).re = quadForm φ T := inner_re_symm (𝕜 := ℂ) _ _
  have h : ∀ z : ℝ, ‖T φ - (z : ℂ) • φ‖ ^ 2 = ‖T φ‖ ^ 2 - 2 * (z * quadForm φ T) + z ^ 2 := by
    intro z
    rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, RCLike.re_eq_complex_re, Complex.re_ofReal_mul, hs, norm_smul,
      Complex.norm_real, hφ, mul_one, Real.norm_eq_abs, sq_abs]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), h, h]
  nlinarith only [sq_nonneg (y - quadForm φ T)]

end Form

/-! ### Scalar averages -/

/-- A bound of a negative moment in `ℝ≥0∞` gives a bound of the ordinary integral after a positive shift. -/
theorem integral_rpow_neg_le {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (UGι ι)} {x : UGι ι → ℝ}
    (hx : Continuous x) (hx0 : ∀ g, 0 ≤ x g) {h r R : ℝ} (hh : 0 < h)
    (hr : 0 ≤ r) (hR : 0 ≤ R) (hb : ∫⁻ g, ENNReal.ofReal (x g) ^ (-r) ∂μ ≤ ENNReal.ofReal R) :
    ∫ g, (x g + h) ^ (-r) ∂μ ≤ R := by
  have hpos : ∀ g, 0 < x g + h := fun g => add_pos_of_nonneg_of_pos (hx0 g) hh
  have hc : Continuous fun g => (x g + h) ^ (-r) :=
    (hx.add continuous_const).rpow_const fun g => Or.inl (hpos g).ne'
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun g => Real.rpow_nonneg (hpos g).le _)
    hc.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal hR ((lintegral_mono fun g => ?_).trans hb)
  rw [← ENNReal.ofReal_rpow_of_pos (hpos g), ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith only [hh])) hr

section Main

variable {ι S υ : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]
  [Fintype υ] {G : GateConst} {C₁ v v' : ℝ} {Y : υ → υ → S →L[ℂ] S} {P : UGι ι → υ → υ → ℝ} {Q : UGι ι → S →L[ℂ] S}

theorem quadForm_Q (hD : IsGateForm G C₁ v v' Y P Q) (ψ : S) (g : UGι ι) :
    quadForm ψ (Q g) = ∑ s, ∑ t, P g s t * quadForm ψ (Y s t) := by
  rw [hD.eq_sum]
  simp only [map_sum, map_smul, smul_eq_mul]

theorem continuous_Q (hD : IsGateForm G C₁ v v' Y P Q) : Continuous Q := by
  have h : Q = fun g => ∑ s, ∑ t, P g s t • Y s t := funext hD.eq_sum
  rw [h]
  exact continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ =>
    (hD.continuous_coeff s t).smul continuous_const

/-- The matrix `re ⟪ψ, Y s t ψ⟫` is positive semidefinite. -/
theorem posSemidef_quadForm (hD : IsGateForm G C₁ v v' Y P Q) (ψ : S) :
    (Matrix.of fun s t => quadForm ψ (Y s t)).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext s t
    change star (quadForm ψ (Y t s)) = quadForm ψ (Y s t)
    rw [star_trivial, hD.symm t s]
  · have h := quadForm_mono (hD.sum_nonneg x) ψ
    simp only [map_zero, map_sum, map_smul, smul_eq_mul] at h
    refine h.trans_eq ?_
    simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Finset.mul_sum, Matrix.of_apply]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring

/-- The matrix `re ⟪ψ, Y s t ψ⟫` has trace `1 - v'/(A B v)` for a unit vector `ψ`. -/
theorem trace_quadForm (hD : IsGateForm G C₁ v v' Y P Q) {ψ : S} (hψ : ‖ψ‖ = 1) :
    (Matrix.of fun s t => quadForm ψ (Y s t)).trace = 1 - v' / (G.A * G.B * v) := by
  change ∑ s, quadForm ψ (Y s s) = _
  rw [← map_sum, hD.sum_diag, map_smul, quadForm_one hψ, smul_eq_mul, mul_one]

/-- **The scalar averages.** For a unit vector `ψ` and `a + lam b s₀ = 1` with `s₀ = 1 - v'/(A B v)`, the average
of `(a + h + b ⟪ψ, Q g ψ⟫)^(-r)` is at most `1` for `r = 1/512` and at most `M₄` for `r = 1/4`. -/
theorem scalar_average_le (hD : IsGateForm G C₁ v v' Y P Q) {ψ : S} (hψ : ‖ψ‖ = 1) {a b h : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hh : 0 < h) (hab : a + G.lam * (b * (1 - v' / (G.A * G.B * v))) = 1) :
    ∫ g, (a + h + b * quadForm ψ (Q g)) ^ (-(1 / 512) : ℝ) ∂haarι ι ≤ 1 ∧
      ∫ g, (a + h + b * quadForm ψ (Q g)) ^ (-(1 / 4) : ℝ) ∂haarι ι ≤ G.M₄ := by
  have hps := posSemidef_quadForm hD ψ
  have htr := trace_quadForm hD hψ
  have hs0 := hD.trace_nonneg
  have hlam := G.lam_pos
  have hM4 := G.one_le_M₄
  set s₀ : ℝ := 1 - v' / (G.A * G.B * v) with hs
  rcases hs0.eq_or_lt with h0 | h0
  · -- the degenerate case: `Q` has vanishing quadratic form at `ψ`
    rw [← h0] at htr
    have hz := (Matrix.PosSemidef.trace_eq_zero_iff hps).1 htr
    have hq : ∀ g, quadForm ψ (Q g) = 0 := fun g => by
      rw [quadForm_Q hD]
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
      have : quadForm ψ (Y s t) = 0 := congrFun (congrFun hz s) t
      rw [this, mul_zero]
    have ha1 : 1 ≤ a + h := by
      rw [← h0] at hab
      linarith only [hab, hh]
    have hle : ∀ r : ℝ, r ≤ 0 → (a + h) ^ r ≤ 1 := fun r hr => Real.rpow_le_one_of_one_le_of_nonpos ha1 hr
    simp only [hq, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
    exact ⟨hle _ (by norm_num), (hle _ (by norm_num)).trans hM4⟩
  -- the matrix of `ψ`, divided by its trace, is a density matrix
  obtain ⟨hξ0, hm1, hm2⟩ := hD.moments
    (s₀⁻¹ • Matrix.of fun s t => quadForm ψ (Y s t)) (hps.smul (inv_nonneg.2 h0.le))
    (by rw [trace_smul, htr, smul_eq_mul, inv_mul_cancel₀ h0.ne'])
  set ξ : UGι ι → ℝ := fun g =>
    ∑ s, ∑ t, P g s t * (s₀⁻¹ • Matrix.of fun s t => quadForm ψ (Y s t)) s t with hξ
  have hq : ∀ g, quadForm ψ (Q g) = s₀ * ξ g := fun g => by
    rw [hξ, quadForm_Q hD, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    field_simp
  have hB : 0 ≤ b * s₀ := mul_nonneg hb h0.le
  have hξc : Continuous ξ :=
    continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ => (hD.continuous_coeff s t).mul continuous_const
  have hxc : Continuous fun g => a + b * s₀ * ξ g := continuous_const.add (continuous_const.mul hξc)
  have hx0 : ∀ g, 0 ≤ a + b * s₀ * ξ g := fun g => add_nonneg ha (mul_nonneg hB (hξ0 g))
  have hform : ∀ g, a + h + b * quadForm ψ (Q g) = (a + b * s₀ * ξ g) + h := fun g => by
    rw [hq g]
    ring
  simp only [hform]
  constructor
  · refine integral_rpow_neg_le hxc hx0 hh (by norm_num) zero_le_one ?_
    refine (lintegral_add_mul_rpow_neg_le hξ0 (by norm_num) hlam hm1 ha hB (by rw [hab]; exact one_pos)).trans_eq ?_
    rw [hab, ENNReal.ofReal_one, ENNReal.one_rpow]
  · have hM0 : 0 < G.M₄ := by linarith only [hM4]
    refine integral_rpow_neg_le hxc hx0 hh (by norm_num) hM0.le ?_
    have hlam4 : ENNReal.ofReal ((G.M₄ ^ 4)⁻¹) ^ (-(1 / 4) : ℝ) = ENNReal.ofReal G.M₄ := by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.rpow_neg (by positivity), Real.inv_rpow (by positivity),
        inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
      norm_num
    have hinv1 : (G.M₄ ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hM4)
    have hge : (G.M₄ ^ 4)⁻¹ ≤ a + (G.M₄ ^ 4)⁻¹ * (b * s₀) := by
      have h1 : 1 ≤ a + b * s₀ := by
        rw [← hab]
        have := mul_le_mul_of_nonneg_right G.lam_le_one hB
        linarith only [this]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (pow_nonneg hM0.le 4))
      have h3 := mul_le_mul_of_nonneg_right hinv1 ha
      linarith only [h2, h3]
    refine (lintegral_add_mul_rpow_neg_le (t := 1 / 4) (lam := (G.M₄ ^ 4)⁻¹) hξ0 (by norm_num) (by positivity)
      (by rw [hlam4]; exact hm2) ha hB (lt_of_lt_of_le (by positivity) hge)).trans ?_
    calc _ ≤ ENNReal.ofReal ((G.M₄ ^ 4)⁻¹) ^ (-(1 / 4) : ℝ) := by
          rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hge) (by norm_num)
      _ = _ := hlam4

/-! ### From operators to scalars -/

variable [FiniteDimensional ℂ S]

/-- At a unit vector `φ`, the quadratic form of `(c + b Q)^(-r)` is at most `(c + b q)^(-r)` with `q = ⟪φ, Q φ⟫`, up to
`K ‖Q φ - q φ‖`. -/
theorem quadForm_cfc_le (hD : IsGateForm G C₁ v v' Y P Q) {c b r K : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (hr : 0 < r)
    (hK : r * c ^ (-1 - r) * b ≤ K) {φ : S} (hφ : ‖φ‖ = 1) (g : UGι ι) :
    quadForm φ (cfc (fun u : ℝ => (c + b * u) ^ (-r)) (Q g)) ≤
      (c + b * quadForm φ (Q g)) ^ (-r) + K * ‖Q g φ - ((quadForm φ (Q g) : ℝ) : ℂ) • φ‖ := by
  have hq0 : 0 ≤ quadForm φ (Q g) := by
    have := quadForm_mono (hD.nonneg g) φ
    rwa [map_zero] at this
  set q : ℝ := quadForm φ (Q g) with hq
  have hK0 : 0 ≤ K := le_trans (mul_nonneg (mul_nonneg hr.le (Real.rpow_nonneg hc.le _)) hb) hK
  have h1 := norm_cfc_apply_sub_smul_le (.of_nonneg (hD.nonneg g)) (f := fun u : ℝ => (c + b * u) ^ (-r)) (y := q)
    hK0 (fun x hx => (abs_affine_rpow_neg_sub_le hc hb hr (spectrum_nonneg_of_nonneg (hD.nonneg g) hx) hq0).trans
      (mul_le_mul_of_nonneg_right hK (abs_nonneg _))) φ
  set T := cfc (fun u : ℝ => (c + b * u) ^ (-r)) (Q g) with hT
  have h2 : (⟪φ, T φ - (((c + b * q) ^ (-r) : ℝ) : ℂ) • φ⟫_ℂ).re = quadForm φ T - (c + b * q) ^ (-r) := by
    have h3 : (⟪φ, φ⟫_ℂ).re = 1 := quadForm_one hφ
    rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul, h3, mul_one]
    rfl
  have h4 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) φ (T φ - (((c + b * q) ^ (-r) : ℝ) : ℂ) • φ))
  rw [h2, hφ, one_mul] at h4
  linarith only [h1, h4]

omit [FiniteDimensional ℂ S] in
theorem continuous_cfc_Q (hD : IsGateForm G C₁ v v' Y P Q) {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (r : ℝ) :
    Continuous fun g => cfc (fun u : ℝ => (c + b * u) ^ r) (Q g) :=
  continuous_cfc_affine_rpow (continuous_Q hD) hD.nonneg hc hb r

omit [FiniteDimensional ℂ S] in
theorem integrable_quadForm_cfc (hD : IsGateForm G C₁ v v' Y P Q) {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (r : ℝ)
    (ψ : S) {μ : Measure (UGι ι)} [IsProbabilityMeasure μ] :
    Integrable (fun g => quadForm ψ (cfc (fun u : ℝ => (c + b * u) ^ r) (Q g))) μ :=
  integrable_of_continuous _ ((quadForm ψ).continuous.comp (continuous_cfc_Q hD hc hb r))

omit [FiniteDimensional ℂ S] in
theorem integrable_scalar (hD : IsGateForm G C₁ v v' Y P Q) {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (r : ℝ) (ψ : S)
    {μ : Measure (UGι ι)} [IsProbabilityMeasure μ] :
    Integrable (fun g => (c + b * quadForm ψ (Q g)) ^ r) μ := by
  refine integrable_of_continuous _ ((continuous_const.add (continuous_const.mul
    ((quadForm ψ).continuous.comp (continuous_Q hD)))).rpow_const fun g => Or.inl ?_)
  have := quadForm_mono (hD.nonneg g) ψ
  rw [map_zero] at this
  exact (add_pos_of_pos_of_nonneg hc (mul_nonneg hb this)).ne'

/-- **Small `b`.** The average of the quadratic form of `(c + b Q)^(-r)` is at most `R + K`, where `K` bounds the
Lipschitz constant and `R` the scalar averages. -/
theorem integral_quadForm_le_of_lipschitz {μ : Measure (UGι ι)} [IsProbabilityMeasure μ]
    (hD : IsGateForm G C₁ v v' Y P Q) {c b r K R : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (hr : 0 < r) (hK : r * c ^ (-1 - r) * b ≤ K) {ψ : S} (hψ : ‖ψ‖ = 1)
    (hR : ∫ g, (c + b * quadForm ψ (Q g)) ^ (-r) ∂μ ≤ R) :
    ∫ g, quadForm ψ (cfc (fun u : ℝ => (c + b * u) ^ (-r)) (Q g)) ∂μ ≤ R + K := by
  have hK0 : 0 ≤ K := le_trans (mul_nonneg (mul_nonneg hr.le (Real.rpow_nonneg hc.le _)) hb) hK
  have hpt : ∀ g, quadForm ψ (cfc (fun u : ℝ => (c + b * u) ^ (-r)) (Q g)) ≤
      (c + b * quadForm ψ (Q g)) ^ (-r) + K := fun g => by
    have h1 := norm_sub_quadForm_le (Q g) hψ 0
    rw [Complex.ofReal_zero, zero_smul, sub_zero] at h1
    have h2 : ‖Q g‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg (Q g) (hD.nonneg g)).2 (hD.le_one g)
    have h3 := (Q g).le_of_opNorm_le h2 ψ
    rw [hψ, mul_one] at h3
    have h4 := mul_le_mul_of_nonneg_left (h1.trans h3) hK0
    linarith only [quadForm_cfc_le hD hc hb hr hK hψ g, h4]
  calc _ ≤ ∫ g, ((c + b * quadForm ψ (Q g)) ^ (-r) + K) ∂μ :=
        integral_mono (integrable_quadForm_cfc hD hc hb _ ψ)
          ((integrable_scalar hD hc hb _ ψ).add (integrable_const K)) hpt
    _ = (∫ g, (c + b * quadForm ψ (Q g)) ^ (-r) ∂μ) + K := by
        rw [integral_add (integrable_scalar hD hc hb _ ψ) (integrable_const K), integral_const, probReal_univ,
          one_smul]
    _ ≤ R + K := by linarith only [hR]

/-- **Small commutators.** Let `r = (1/2)^m`, let `K` bound the Lipschitz constant of `u ↦ (c + b u)^(-r)`, let `ε`
bound the commutators of the operators `Y s t` and let `M` be the number of pairs `(s, t)`. If `E` is at least the
error of the nearly joint eigenvector and `R` bounds the scalar averages, then the average of the quadratic form of
`(c + b Q)^(-r)` is at most `R + E + K₀ K √(M E)`, where `K₀` bounds the coefficients. -/
theorem integral_quadForm_le_of_commutator [Nontrivial S] {μ : Measure (UGι ι)} [IsProbabilityMeasure μ]
    (hD : IsGateForm G C₁ v v' Y P Q) (m : ℕ) {c b r K R ε E : ℝ}
    (hr : r = (1 / 2) ^ m) (hc : 0 < c) (hb : 0 ≤ b) (hK : r * c ^ (-1 - r) * b ≤ K)
    (hε : C₁ * v ^ (-(1 / 2) : ℝ) ≤ ε) {J : ℕ} (hJ : 1 ≤ J) {M : ℝ} (hM : M = Fintype.card (υ × υ))
    (hE : M * (16 / J + J * (K * (G.K * M * ε) + 4 * M * ε)) ≤ E)
    (hR : ∀ φ : S, ‖φ‖ = 1 → ∫ g, (c + b * quadForm φ (Q g)) ^ (-r) ∂μ ≤ R) {ψ : S} (hψ : ‖ψ‖ = 1) :
    ∫ g, quadForm ψ (cfc (fun u : ℝ => (c + b * u) ^ (-r)) (Q g)) ∂μ ≤ R + E + K * (G.K * √(M * E)) := by
  have hr0 : 0 < r := by rw [hr]; positivity
  have hK₀ : 0 ≤ G.K := zero_le_one.trans G.one_le_K
  have hK0 : 0 ≤ K := le_trans (mul_nonneg (mul_nonneg hr0.le (Real.rpow_nonneg hc.le _)) hb) hK
  have hQsum : ∀ g, Q g = ∑ a : υ × υ, P g a.1 a.2 • Y a.1 a.2 := fun g => by
    rw [hD.eq_sum, Fintype.sum_prod_type]
  have hYY : ∀ a a' : υ × υ, ‖Y a.1 a.2 * Y a'.1 a'.2 - Y a'.1 a'.2 * Y a.1 a.2‖ ≤ ε := fun a a' =>
    (hD.norm_commutator_le _ _ _ _).trans hε
  -- commutators with `Q g`
  have hYQ : ∀ (a : υ × υ) g, ‖Y a.1 a.2 * Q g - Q g * Y a.1 a.2‖ ≤ G.K * M * ε := fun a g => by
    have h1 : Y a.1 a.2 * Q g - Q g * Y a.1 a.2
        = ∑ a' : υ × υ, P g a'.1 a'.2 • (Y a.1 a.2 * Y a'.1 a'.2 - Y a'.1 a'.2 * Y a.1 a.2) := by
      rw [hQsum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
    rw [h1]
    refine (norm_sum_le_of_le (f := fun a' : υ × υ => P g a'.1 a'.2 •
      (Y a.1 a.2 * Y a'.1 a'.2 - Y a'.1 a'.2 * Y a.1 a.2)) (n := fun _ => G.K * ε) _ fun a' _ => ?_).trans_eq ?_
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hD.abs_coeff_le _ _ _) (hYY a a') (norm_nonneg _) hK₀
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hM]
      ring
  set T : UGι ι → S →L[ℂ] S := fun g => cfc (fun u : ℝ => (c + b * u) ^ (-r)) (Q g) with hT
  have hTi : Integrable T μ := integrable_of_continuous _ (continuous_cfc_Q hD hc hb _)
  have hYB : ∀ a : υ × υ, ‖Y a.1 a.2 * (∫ g, T g ∂μ) - (∫ g, T g ∂μ) * Y a.1 a.2‖
      ≤ K * (G.K * M * ε) := fun a => by
    refine norm_commutator_integral_le hTi _ fun g => ?_
    refine (norm_commutator_cfc_affine_rpow_neg_le (Y a.1 a.2) (hD.nonneg g) hc hb m hr).trans ?_
    exact mul_le_mul hK (hYQ a g) (norm_nonneg _) hK0
  obtain ⟨φ, y, hφ, -, hdist, hmax⟩ := exists_near_joint_eigenvector_split (Y := fun a : υ × υ => Y a.1 a.2)
    (fun a => hD.selfAdjoint _ _) (fun a => hD.norm_le_one _ _) hYY hYB hJ
  rw [← hM] at hdist hmax
  have hform : ∀ χ : S, (⟪χ, (∫ g, T g ∂μ) χ⟫_ℂ).re = ∫ g, quadForm χ (T g) ∂μ := fun χ =>
    re_inner_integral_apply hTi χ
  have hstep := hmax ψ hψ
  rw [hform, hform] at hstep
  -- `φ` is nearly an eigenvector of every `Q g`
  have hsum : ∑ a : υ × υ, ‖Y a.1 a.2 φ - (y a : ℂ) • φ‖ ≤ √(M * E) := by
    refine Real.le_sqrt_of_sq_le ((sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_)
    rw [Finset.card_univ, ← hM]
    exact mul_le_mul_of_nonneg_left (hdist.trans hE) (by rw [hM]; positivity)
  have hQφ : ∀ g, ‖Q g φ - ((quadForm φ (Q g) : ℝ) : ℂ) • φ‖ ≤ G.K * √(M * E) := fun g => by
    refine (norm_sub_quadForm_le (Q g) hφ (∑ a : υ × υ, P g a.1 a.2 * y a)).trans ?_
    have h1 : Q g φ - ((∑ a : υ × υ, P g a.1 a.2 * y a : ℝ) : ℂ) • φ
        = ∑ a : υ × υ, (P g a.1 a.2 : ℂ) • (Y a.1 a.2 φ - (y a : ℂ) • φ) := by
      rw [hQsum, _root_.sum_apply, Complex.ofReal_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_sub, smul_smul, Complex.ofReal_mul]
      congr 1
    rw [h1]
    calc _ ≤ ∑ a : υ × υ, G.K * ‖Y a.1 a.2 φ - (y a : ℂ) • φ‖ := by
          refine norm_sum_le_of_le _ fun a _ => ?_
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hD.abs_coeff_le _ _ _) (norm_nonneg _)
      _ ≤ G.K * √(M * E) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hsum hK₀
  have hφle : ∫ g, quadForm φ (T g) ∂μ ≤ R + K * (G.K * √(M * E)) := by
    calc _ ≤ ∫ g, ((c + b * quadForm φ (Q g)) ^ (-r) + K * (G.K * √(M * E))) ∂μ :=
          integral_mono (integrable_quadForm_cfc hD hc hb _ φ)
            ((integrable_scalar hD hc hb _ φ).add (integrable_const _)) fun g =>
            (quadForm_cfc_le hD hc hb hr0 hK hφ g).trans
              (add_le_add_right (mul_le_mul_of_nonneg_left (hQφ g) hK0) _)
      _ = (∫ g, (c + b * quadForm φ (Q g)) ^ (-r) ∂μ) + K * (G.K * √(M * E)) := by
          rw [integral_add (integrable_scalar hD hc hb _ φ) (integrable_const _), integral_const, probReal_univ,
            one_smul]
      _ ≤ _ := by linarith only [hR φ hφ]
  linarith only [hstep, hφle, hE]

/-! ### The two cases -/

/-- The constant in front of `1 / y` in `integral_quadForm_le`. -/
def errConst (G : GateConst) (M C : ℝ) : ℝ :=
  G.B + M * (16 + 2 * (G.lam⁻¹ * G.K + 4) * M * C) +
    G.lam⁻¹ * G.K * √(M * (M * (16 + 2 * (G.lam⁻¹ * G.K + 4) * M * C)))

theorem errConst_nonneg (G : GateConst) {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) : 0 ≤ errConst G M C := by
  have h1 := G.one_le_B
  have h2 := G.one_le_K
  have h3 := G.lam_pos
  unfold errConst
  positivity

/-- For `r = (1/2)^m ≤ 1/4`, `b = B v / y^512 ≤ 1 / lam` and `c ≥ y^(-8)`, the average of the quadratic form of
`(c + b Q)^(-r)` is at most `R + D / y`, where `R` bounds the scalar averages and `D` depends only on `G`, `C₁` and on
the number of indices. -/
theorem integral_quadForm_le [Nontrivial S] (hD : IsGateForm G C₁ v v' Y P Q) (m : ℕ) {c r R y : ℝ}
    (hr : r = (1 / 2) ^ m) (hr4 : r ≤ 1 / 4) (hy : 1 ≤ y) (hc : (y ^ 8)⁻¹ ≤ c) (hvy : G.B * v ≤ G.lam⁻¹ * y ^ 512)
    (hR : ∀ φ : S, ‖φ‖ = 1 → ∫ g, (c + G.B * v / y ^ 512 * quadForm φ (Q g)) ^ (-r) ∂haarι ι ≤ R) {ψ : S}
    (hψ : ‖ψ‖ = 1) :
    ∫ g, quadForm ψ (cfc (fun u : ℝ => (c + G.B * v / y ^ 512 * u) ^ (-r)) (Q g)) ∂haarι ι
      ≤ R + errConst G (Fintype.card (υ × υ)) |C₁| / y := by
  have hy0 : 0 < y := by linarith only [hy]
  have hr0 : 0 < r := by rw [hr]; positivity
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hv := hD.v_pos
  have hB1 := G.one_le_B
  have hB0 : 0 < G.B := by linarith only [hB1]
  have hK1 := G.one_le_K
  have hK₀ : 0 ≤ G.K := by linarith only [hK1]
  have hβ : 0 ≤ G.lam⁻¹ := inv_nonneg.2 G.lam_pos.le
  set β : ℝ := G.lam⁻¹
  set b : ℝ := G.B * v / y ^ 512 with hb
  have hb0 : 0 ≤ b := by positivity
  have hLip := lipschitz_const_le hy hc hb0 hr0 hr4
  set M : ℝ := (Fintype.card (υ × υ) : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hC0 : 0 ≤ |C₁| := abs_nonneg C₁
  set D₁ : ℝ := M * (16 + 2 * (β * G.K + 4) * M * |C₁|) with hD₁
  have hD₁0 : 0 ≤ D₁ := by positivity
  have hsq0 : 0 ≤ √(M * D₁) := Real.sqrt_nonneg _
  have herr : errConst G M |C₁| = G.B + D₁ + β * G.K * √(M * D₁) := rfl
  have hβK : 0 ≤ β * G.K * √(M * D₁) := by positivity
  rcases le_total v (y ^ 256) with hcase | hcase
  · -- `b` is small
    have h1 : y ^ 10 * b ≤ G.B / y := by
      have h2 : y ^ 10 * b ≤ y ^ 10 * (G.B * y ^ 256 / y ^ 512) := by
        rw [hb]
        gcongr
      have h3 : y ^ 10 * (G.B * y ^ 256 / y ^ 512) = G.B / y ^ 246 := by
        field_simp
      have h4 : G.B / y ^ 246 ≤ G.B / y :=
        div_le_div_of_nonneg_left hB0.le hy0 (le_self_pow₀ hy (by norm_num))
      linarith only [h2, h3, h4]
    refine (integral_quadForm_le_of_lipschitz hD hc0 hb0 hr0 (hLip.trans h1) hψ (hR ψ hψ)).trans ?_
    rw [herr]
    gcongr
    linarith only [hD₁0, hβK]
  · -- the commutators are small
    have hb9 : b ≤ β := (div_le_iff₀ (by positivity)).2 hvy
    have hK : r * c ^ (-1 - r) * b ≤ β * y ^ 10 := by
      have := mul_le_mul_of_nonneg_left hb9 (by positivity : 0 ≤ y ^ 10)
      linarith only [hLip, this]
    have hε : C₁ * v ^ (-(1 / 2) : ℝ) ≤ |C₁| / y ^ 128 := by
      have h1 : v ^ (-(1 / 2) : ℝ) ≤ (y ^ 128)⁻¹ := by
        calc v ^ (-(1 / 2) : ℝ) ≤ (y ^ 256) ^ (-(1 / 2) : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hcase (by norm_num)
          _ = (y ^ 128)⁻¹ := by
              rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hy0.le, ← Real.rpow_natCast]
              norm_num
      calc C₁ * v ^ (-(1 / 2) : ℝ) ≤ |C₁| * v ^ (-(1 / 2) : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hv.le _)
        _ ≤ |C₁| * (y ^ 128)⁻¹ := mul_le_mul_of_nonneg_left h1 hC0
        _ = _ := (div_eq_mul_inv _ _).symm
    have h64 : 1 ≤ y ^ 64 := one_le_pow₀ hy
    have hJ1 : y ^ 64 ≤ (⌈y ^ 64⌉₊ : ℝ) := Nat.le_ceil _
    have hJ2 : (⌈y ^ 64⌉₊ : ℝ) ≤ 2 * y ^ 64 := by
      have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ y ^ 64)).le
      linarith only [this, h64]
    have hJ : 1 ≤ ⌈y ^ 64⌉₊ := by
      have : (1 : ℝ) ≤ (⌈y ^ 64⌉₊ : ℝ) := h64.trans hJ1
      exact_mod_cast this
    have hE := error_le hM0 hC0 hβ hK₀ hy hJ1 hJ2
    rw [← hD₁] at hE
    refine (integral_quadForm_le_of_commutator hD m hr hc0 hb0 hK hε hJ hM hE hR hψ).trans ?_
    have e1 : √(M * (D₁ / y ^ 54)) = √(M * D₁) / y ^ 27 := by
      rw [← mul_div_assoc, Real.sqrt_div (by positivity), show y ^ 54 = (y ^ 27) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have e2 : β * y ^ 10 * (G.K * (√(M * D₁) / y ^ 27)) = β * G.K * √(M * D₁) / y ^ 17 := by
      field_simp
    have h1 : β * G.K * √(M * D₁) / y ^ 17 ≤ β * G.K * √(M * D₁) / y :=
      div_le_div_of_nonneg_left hβK hy0 (le_self_pow₀ hy (by norm_num))
    have h2 : D₁ / y ^ 54 ≤ D₁ / y := div_le_div_of_nonneg_left hD₁0 hy0 (le_self_pow₀ hy (by norm_num))
    have h3 : 0 ≤ G.B / y := by positivity
    rw [e1, e2, herr, add_div, add_div]
    linarith only [h1, h2, h3]

end Main

/-! ### The average in units of the scale -/

/-- The constant in front of `1 / y` in `integral_le_scale`, for `n` indices and the constant `C₁` in the commutator
bound. -/
def scaleConst (G : GateConst) (n : ℕ) (C₁ : ℝ) : ℝ := 2 * errConst G ((n * n : ℕ) : ℝ) |C₁| + G.M₄

theorem scaleConst_nonneg (G : GateConst) (n : ℕ) (C₁ : ℝ) : 0 ≤ scaleConst G n C₁ := by
  have h1 : 0 ≤ errConst G ((n * n : ℕ) : ℝ) |C₁| := errConst_nonneg G (Nat.cast_nonneg _) (abs_nonneg _)
  have h2 := G.one_le_M₄
  unfold scaleConst
  linarith only [h1, h2]

/-- **The average of `(L + v'/A + B v Q g)^(-1/512)` in units of the scale.** Let `L ≥ 1`, `y ≥ 1` and
`y^512 = L + v'/A + lam (B v - v'/A)`. The average is at most `y⁻¹ (1 + D / y) • 1`, where `D` depends only on the
constants `G` and `C₁` and on the number `n` of indices (`scaleConst`). -/
theorem integral_le_scale (G : GateConst) (n : ℕ) (C₁ : ℝ) {ι S υ : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S] [FiniteDimensional ℂ S] [Fintype υ] {v v' : ℝ}
    {Y : υ → υ → S →L[ℂ] S} {P : UGι ι → υ → υ → ℝ} {Q : UGι ι → S →L[ℂ] S} (hn : Fintype.card υ = n)
    (hD : IsGateForm G C₁ v v' Y P Q) {L y : ℝ} (hL : 1 ≤ L) (hy : 1 ≤ y)
    (hscale : y ^ 512 = L + v' / G.A + G.lam * (G.B * v - v' / G.A)) :
    ∫ g, cfc (fun u : ℝ => (L + v' / G.A + G.B * v * u) ^ (-(1 / 512) : ℝ)) (Q g) ∂haarι ι
      ≤ (y⁻¹ * (1 + scaleConst G n C₁ / y)) • (1 : S →L[ℂ] S) := by
  have hE0 : 0 ≤ errConst G ((n * n : ℕ) : ℝ) |C₁| := errConst_nonneg G (Nat.cast_nonneg _) (abs_nonneg _)
  have hM4 := G.one_le_M₄
  have hM0 : 0 ≤ G.M₄ := by linarith only [hM4]
  unfold scaleConst
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact (Subsingleton.elim _ _).le
  have hcard : (Fintype.card (υ × υ) : ℝ) = ((n * n : ℕ) : ℝ) := by rw [Fintype.card_prod, hn]
  set D₀ : ℝ := errConst G ((n * n : ℕ) : ℝ) |C₁| with hD₀
  have hy0 : 0 < y := by linarith only [hy]
  have hv := hD.v_pos
  have hv' := hD.v'_nonneg
  have hpow : 0 < y ^ 512 := by positivity
  have hA0 : 0 < G.A := by linarith only [G.one_le_A]
  have hB0 : 0 < G.B := by linarith only [G.one_le_B]
  have hlam := G.lam_pos
  set a : ℝ := (L + v' / G.A) / y ^ 512 with ha
  set b : ℝ := G.B * v / y ^ 512 with hb
  set h : ℝ := (y ^ 8)⁻¹ with hh
  have ha0 : 0 < a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hh0 : 0 < h := by positivity
  have hv16 : v' ≤ G.A * G.B * v := by
    have := hD.trace_nonneg
    rw [sub_nonneg, div_le_one (by positivity)] at this
    exact this
  have hab : a + G.lam * (b * (1 - v' / (G.A * G.B * v))) = 1 := by
    have e : b * (1 - v' / (G.A * G.B * v)) = (G.B * v - v' / G.A) / y ^ 512 := by
      rw [hb]
      field_simp
    rw [e, ha, ← mul_div_assoc, ← add_div, ← hscale, div_self hpow.ne']
  have hvA : 0 ≤ v' / G.A := by positivity
  have hvy : G.B * v ≤ G.lam⁻¹ * y ^ 512 := by
    rw [inv_mul_eq_div, le_div_iff₀ hlam, hscale]
    have := mul_le_mul_of_nonneg_right G.lam_le_one hvA
    linarith only [this, hL]
  have hc : h ≤ a + h := by linarith only [ha0]
  have hscal := fun (φ : S) (hφ : ‖φ‖ = 1) => scalar_average_le hD hφ ha0.le hb0 hh0 hab
  refine integral_le_smul_one ?_ (fun g => cfc_predicate _ _) fun ψ hψ => ?_
  · exact integrable_of_continuous _ (continuous_cfc_Q hD (by positivity) (by positivity) _)
  have h1 := integral_quadForm_le hD 9 (c := a + h) (r := 1 / 512) (R := 1) (by norm_num) (by norm_num) hy hc hvy
    (fun φ hφ => (hscal φ hφ).1) hψ
  have h2 := integral_quadForm_le hD 2 (c := a + h) (r := 1 / 4) (R := G.M₄) (by norm_num) (by norm_num) hy hc hvy
    (fun φ hφ => (hscal φ hφ).2) hψ
  rw [hcard, ← hD₀, ← hb] at h1 h2
  have hac : 0 < a + h := by positivity
  -- the pointwise comparison
  have hyr : (y ^ 512) ^ (-(1 / 512) : ℝ) = y⁻¹ := by
    rw [Real.rpow_neg hpow.le, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]
    norm_num
  have hreal : ∀ u : ℝ, 0 ≤ u → (L + v' / G.A + G.B * v * u) ^ (-(1 / 512) : ℝ) ≤
      y⁻¹ * ((a + h + b * u) ^ (-(1 / 512) : ℝ) + y⁻¹ * (a + h + b * u) ^ (-(1 / 4) : ℝ)) := by
    intro u hu
    have e1 : L + v' / G.A + G.B * v * u = y ^ 512 * (a + b * u) := by
      rw [ha, hb]
      field_simp
    have e2 : 0 ≤ a + b * u := by positivity
    have e3 : 1 ≤ y ^ 512 * (a + b * u) := by
      rw [← e1]
      have : 0 ≤ G.B * v * u := by positivity
      linarith only [hL, hvA, this]
    have e4 := rpow_neg_le_add hy e3
    rw [e1, Real.mul_rpow hpow.le e2, hyr, show a + h + b * u = a + b * u + h by ring]
    exact mul_le_mul_of_nonneg_left e4 (inv_nonneg.2 hy0.le)
  have hop : ∀ g, quadForm ψ (cfc (fun u : ℝ => (L + v' / G.A + G.B * v * u) ^ (-(1 / 512) : ℝ)) (Q g)) ≤
      y⁻¹ * (quadForm ψ (cfc (fun u : ℝ => (a + h + b * u) ^ (-(1 / 512) : ℝ)) (Q g)) +
        y⁻¹ * quadForm ψ (cfc (fun u : ℝ => (a + h + b * u) ^ (-(1 / 4) : ℝ)) (Q g))) := by
    intro g
    have hct := continuousOn_real_spectrum (Q g)
    have e1 : cfc (fun u : ℝ => y⁻¹ * ((a + h + b * u) ^ (-(1 / 512) : ℝ) +
          y⁻¹ * (a + h + b * u) ^ (-(1 / 4) : ℝ))) (Q g)
        = y⁻¹ • (cfc (fun u : ℝ => (a + h + b * u) ^ (-(1 / 512) : ℝ)) (Q g) +
          y⁻¹ • cfc (fun u : ℝ => (a + h + b * u) ^ (-(1 / 4) : ℝ)) (Q g)) := by
      rw [cfc_const_mul _ _ _ (hct _), cfc_add _ _ _ (hct _) (hct _), cfc_const_mul _ _ _ (hct _)]
    have e2 := quadForm_mono (cfc_mono (a := Q g) (fun u hu => hreal u (spectrum_nonneg_of_nonneg (hD.nonneg g) hu))
      (hct _) (hct _)) ψ
    rw [e1] at e2
    simpa only [map_smul, map_add, smul_eq_mul] using e2
  have hi1 := integrable_quadForm_cfc hD hac hb0 (-(1 / 512)) ψ (μ := haarι ι)
  have hi2 := integrable_quadForm_cfc hD hac hb0 (-(1 / 4)) ψ (μ := haarι ι)
  have hi0 := integrable_quadForm_cfc hD (c := L + v' / G.A) (b := G.B * v) (by positivity) (by positivity)
    (-(1 / 512)) ψ (μ := haarι ι)
  have hle : ∫ g, quadForm ψ (cfc (fun u : ℝ => (L + v' / G.A + G.B * v * u) ^ (-(1 / 512) : ℝ)) (Q g)) ∂haarι ι ≤
      y⁻¹ * ((1 + D₀ / y) + y⁻¹ * (G.M₄ + D₀ / y)) := by
    refine (integral_mono hi0 ((hi1.add (hi2.const_mul y⁻¹)).const_mul y⁻¹) hop).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hy0.le)
    calc _ = (∫ g, quadForm ψ (cfc (fun u : ℝ => (a + h + b * u) ^ (-(1 / 512) : ℝ)) (Q g)) ∂haarι ι) +
          y⁻¹ * ∫ g, quadForm ψ (cfc (fun u : ℝ => (a + h + b * u) ^ (-(1 / 4) : ℝ)) (Q g)) ∂haarι ι := by
          rw [← integral_const_mul]
          exact integral_add hi1 (hi2.const_mul _)
      _ ≤ _ := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hy0.le))
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hy0.le))
  have hdy : D₀ / y ≤ D₀ := div_le_self hE0 hy
  have h5 : y⁻¹ * (G.M₄ + D₀ / y) ≤ y⁻¹ * (G.M₄ + D₀) :=
    mul_le_mul_of_nonneg_left (by linarith only [hdy]) (inv_nonneg.2 hy0.le)
  have h6 : (2 * D₀ + G.M₄) / y = D₀ / y + y⁻¹ * (G.M₄ + D₀) := by
    field_simp
    ring
  rw [h6]
  linarith only [h5]

end GateRoot

open GateRoot in
/-- The threshold for `L` in `gate_root_const_site`, for `n` indices and the constant `C₁` in the commutator bound. -/
def gateRootConst (G : GateConst) (κ : ℝ) (n : ℕ) (C₁ : ℝ) : ℝ :=
  max 1 ((scaleConst G n C₁ / ((G.lam * G.B / κ) ^ (1 / 512 : ℝ) - 1)) ^ 512)

theorem one_le_gateRootConst (G : GateConst) (κ : ℝ) (n : ℕ) (C₁ : ℝ) : 1 ≤ gateRootConst G κ n C₁ := le_max_left _ _

open GateRoot in
/-- **Average of a small negative power over a random gate, sites of any dimension.** Let `κ < lam B ≤ 1`, let `n` be
the number of indices and `C₁` the constant in the commutator bound. For all `L ≥ gateRootConst G κ n C₁` and all data
as in `IsGateForm` the average of `(L + v'/A + B v Q g)^(-1/512)` is at most `κ^(-1/512) (L + v)^(-1/512) • 1`. -/
theorem gate_root_const_site (G : GateConst) {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < G.lam * G.B) (hG : G.lam * G.B ≤ 1)
    (n : ℕ) (C₁ : ℝ) {L : ℝ} (hL : gateRootConst G κ n C₁ ≤ L) {ι S υ : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S] [FiniteDimensional ℂ S] [Fintype υ] {v v' : ℝ}
    {Y : υ → υ → S →L[ℂ] S} {P : UGι ι → υ → υ → ℝ} {Q : UGι ι → S →L[ℂ] S} (hn : Fintype.card υ = n)
    (hform : IsGateForm G C₁ v v' Y P Q) :
    ∫ g, cfc (fun u : ℝ => (L + v' / G.A + G.B * v * u) ^ (-(1 / 512) : ℝ)) (Q g) ∂haarι ι
      ≤ (κ ^ (-(1 / 512) : ℝ) * (L + v) ^ (-(1 / 512) : ℝ)) • (1 : S →L[ℂ] S) := by
  have hD0 := scaleConst_nonneg G n C₁
  rw [gateRootConst] at hL
  set D : ℝ := scaleConst G n C₁ with hD
  set ρ : ℝ := G.lam * G.B / κ with hρ
  have hρ1 : 1 < ρ := (one_lt_div hκ0).2 hκ
  have hρ0 : 0 < ρ := by linarith only [hρ1]
  have hκρ : κ * ρ = G.lam * G.B := mul_div_cancel₀ _ hκ0.ne'
  set η : ℝ := ρ ^ (1 / 512 : ℝ) - 1 with hη
  have hη0 : 0 < η := sub_pos.2 (Real.one_lt_rpow hρ1 (by norm_num))
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL2 : (D / η) ^ 512 ≤ L := (le_max_right _ _).trans hL
  have hv := hform.v_pos
  have hv' := hform.v'_nonneg
  have hA0 : 0 < G.A := by linarith only [G.one_le_A]
  have hB0 : 0 < G.B := by linarith only [G.one_le_B]
  have hlam := G.lam_pos
  have hvA : 0 ≤ v' / G.A := by positivity
  have hvA' : v' / G.A ≤ G.B * v := by
    have := hform.trace_nonneg
    rw [sub_nonneg, div_le_one (by positivity)] at this
    rw [div_le_iff₀ hA0]
    linarith only [this]
  have hvA1 := mul_le_mul_of_nonneg_right G.lam_le_one hvA
  have hvB := mul_le_mul_of_nonneg_left hvA' hlam.le
  set σ : ℝ := L + v' / G.A + G.lam * (G.B * v - v' / G.A) with hσ
  have hσL : L ≤ σ := by linarith only [hσ, hvA, hvB]
  have hσ0 : 0 < σ := by linarith only [hσL, hL1]
  set y : ℝ := σ ^ (1 / 512 : ℝ) with hy
  have hyσ : y ^ 512 = σ := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hσ0.le]
    norm_num
  have hy1 : 1 ≤ y := Real.one_le_rpow (hL1.trans hσL) (by norm_num)
  have hy0 : 0 < y := by linarith only [hy1]
  have hDy : D / y ≤ η := by
    have h1 : D / η ≤ y := by
      refine le_of_pow_le_pow_left₀ (n := 512) (by norm_num) hy0.le ?_
      rw [hyσ]
      exact hL2.trans hσL
    rw [div_le_iff₀ hη0] at h1
    rw [div_le_iff₀ hy0]
    linarith only [h1]
  have hbound : y⁻¹ * (1 + D / y) ≤ κ ^ (-(1 / 512) : ℝ) * (L + v) ^ (-(1 / 512) : ℝ) := by
    have hLv : 0 < L + v := by linarith only [hL1, hv]
    have h1 : κ * ρ * (L + v) ≤ σ := by
      have := mul_le_mul_of_nonneg_right hG (zero_le_one.trans hL1)
      rw [hκρ]
      linarith only [this, hσ, hvA1]
    have h2 : y⁻¹ = σ ^ (-(1 / 512) : ℝ) := by rw [hy, Real.rpow_neg hσ0.le]
    have h3 : σ ^ (-(1 / 512) : ℝ) ≤ (κ * ρ * (L + v)) ^ (-(1 / 512) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
    have h5 : ρ ^ (-(1 / 512) : ℝ) * ρ ^ (1 / 512 : ℝ) = 1 := by
      rw [← Real.rpow_add hρ0]
      norm_num
    have h6 : 1 + D / y ≤ ρ ^ (1 / 512 : ℝ) := by linarith only [hDy, hη]
    calc y⁻¹ * (1 + D / y) ≤ (κ * ρ * (L + v)) ^ (-(1 / 512) : ℝ) * ρ ^ (1 / 512 : ℝ) :=
          mul_le_mul (h2.trans_le h3) h6 (by positivity) (by positivity)
      _ = κ ^ (-(1 / 512) : ℝ) * (L + v) ^ (-(1 / 512) : ℝ) * (ρ ^ (-(1 / 512) : ℝ) * ρ ^ (1 / 512 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) hLv.le, Real.mul_rpow hκ0.le hρ0.le]
          ring
      _ = _ := by rw [h5, mul_one]
  exact (integral_le_scale G n C₁ hn hform hL1 hy1 hyσ).trans (smul_one_le_smul_one hbound)

open GateRoot in
/-- **Average of a small negative power over a random gate** (Li, arXiv 2612.28380, Lemma 26, on one eigenspace). There
is an absolute constant `κ` with `2^(-7/9) < κ < 1`, and for every number `n` of indices and every constant `C₁` in the
commutator bound there is `L₀ ≥ 1`, such that for all `L ≥ L₀` and all data as in `IsGateForm`
`E_g (L + v'/4 + 4 v Q g)^(-t) ≤ κ^(-t) (L + v')^(-p t) (L + v)^(-p' t) • 1` with `t = 1/512`, `p = 1/9` and
`p' = 8/9`. The space `S`, the operators and the numbers `v`, `v'` are arbitrary; `κ` and `L₀` do not depend on them. -/
theorem exists_gate_root_const : ∃ κ : ℝ, (2 : ℝ) ^ (-(7 / 9) : ℝ) < κ ∧ κ < 1 ∧ ∀ (n : ℕ) (C₁ : ℝ),
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ {S υ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S] [FiniteDimensional ℂ S]
      [Fintype υ] {v v' : ℝ} {Y : υ → υ → S →L[ℂ] S} {P : UGι ι₄ → υ → υ → ℝ} {Q : UGι ι₄ → S →L[ℂ] S},
      Fintype.card υ = n → IsGateForm qubitGateConst C₁ v v' Y P Q →
      ∫ g, cfc (fun u : ℝ => (L + v' / 4 + 4 * v * u) ^ (-(1 / 512) : ℝ)) (Q g) ∂haarι ι₄
        ≤ (κ ^ (-(1 / 512) : ℝ) * (L + v') ^ (-(1 / 9 * (1 / 512)) : ℝ) * (L + v) ^ (-(8 / 9 * (1 / 512)) : ℝ)) •
          (1 : S →L[ℂ] S) := by
  set κ : ℝ := (21 / 2560 : ℝ) ^ (1 / 9 : ℝ) with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨κ, ?_, Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num), fun n C₁ => ?_⟩
  · have e : (2 : ℝ) ^ (-(7 / 9) : ℝ) = (1 / 128 : ℝ) ^ (1 / 9 : ℝ) := by
      rw [show (1 / 128 : ℝ) = (2 : ℝ) ^ (-7 : ℝ) by
        rw [Real.rpow_neg (by norm_num)]; norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [e]
    exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have hD0 := scaleConst_nonneg qubitGateConst n C₁
  set D : ℝ := scaleConst qubitGateConst n C₁ with hD
  -- the room between `κ` and the constant of `scale_ge`
  set ρ : ℝ := (103 / 100 : ℝ) ^ (1 / 9 : ℝ) with hρ
  have hρ1 : 1 < ρ := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hρ0 : 0 < ρ := by linarith only [hρ1]
  have hκρ : κ * ρ ≤ (711 / 356 * (45 / 89) ^ 8 : ℝ) ^ (1 / 9 : ℝ) := by
    rw [hκ, hρ, ← Real.mul_rpow (by norm_num) (by norm_num)]
    exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  set η : ℝ := ρ ^ (1 / 512 : ℝ) - 1 with hη
  have hη0 : 0 < η := sub_pos.2 (Real.one_lt_rpow hρ1 (by norm_num))
  refine ⟨max 1 ((D / η) ^ 512), le_max_left _ _, fun L hL => ?_⟩
  intro S υ _ _ _ _ _ v v' Y P Q hn hform
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL2 : (D / η) ^ 512 ≤ L := (le_max_right _ _).trans hL
  have hv := hform.v_pos
  have hv' := hform.v'_nonneg
  have hv16 : v' ≤ 16 * v := by
    have := hform.trace_nonneg
    change 0 ≤ 1 - v' / (4 * 4 * v) at this
    rw [sub_nonneg, div_le_one (by positivity)] at this
    linarith only [this]
  set σ : ℝ := L + v' / 4 + 10 / 89 * (4 * v - v' / 4) with hσ
  have hσL : L ≤ σ := by linarith only [hσ, hv', hv16]
  have hσ0 : 0 < σ := by linarith only [hσL, hL1]
  set y : ℝ := σ ^ (1 / 512 : ℝ) with hy
  have hyσ : y ^ 512 = σ := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hσ0.le]
    norm_num
  have hy1 : 1 ≤ y := Real.one_le_rpow (hL1.trans hσL) (by norm_num)
  have hy0 : 0 < y := by linarith only [hy1]
  have hDy : D / y ≤ η := by
    have h1 : D / η ≤ y := by
      refine le_of_pow_le_pow_left₀ (n := 512) (by norm_num) hy0.le ?_
      rw [hyσ]
      exact hL2.trans hσL
    rw [div_le_iff₀ hη0] at h1
    rw [div_le_iff₀ hy0]
    linarith only [h1]
  have hbound : y⁻¹ * (1 + D / y) ≤
      κ ^ (-(1 / 512) : ℝ) * (L + v') ^ (-(1 / 9 * (1 / 512)) : ℝ) * (L + v) ^ (-(8 / 9 * (1 / 512)) : ℝ) := by
    have hLv' : 0 < L + v' := by linarith only [hL1, hv']
    have hLv : 0 < L + v := by linarith only [hL1, hv]
    set W : ℝ := (L + v') ^ (1 / 9 : ℝ) * (L + v) ^ (8 / 9 : ℝ) with hW
    have hW0 : 0 < W := by positivity
    have h1 : κ * ρ * W ≤ σ :=
      (mul_le_mul_of_nonneg_right hκρ hW0.le).trans (scale_ge (by linarith only [hL1]) hv.le hv')
    have h2 : y⁻¹ = σ ^ (-(1 / 512) : ℝ) := by rw [hy, Real.rpow_neg hσ0.le]
    have h3 : σ ^ (-(1 / 512) : ℝ) ≤ (κ * ρ * W) ^ (-(1 / 512) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
    have h4 : W ^ (-(1 / 512) : ℝ) = (L + v') ^ (-(1 / 9 * (1 / 512)) : ℝ) * (L + v) ^ (-(8 / 9 * (1 / 512)) : ℝ) := by
      rw [hW, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hLv'.le, ← Real.rpow_mul hLv.le]
      norm_num
    have h5 : ρ ^ (-(1 / 512) : ℝ) * ρ ^ (1 / 512 : ℝ) = 1 := by
      rw [← Real.rpow_add hρ0]
      norm_num
    have h6 : 1 + D / y ≤ ρ ^ (1 / 512 : ℝ) := by linarith only [hDy, hη]
    calc y⁻¹ * (1 + D / y) ≤ (κ * ρ * W) ^ (-(1 / 512) : ℝ) * ρ ^ (1 / 512 : ℝ) :=
          mul_le_mul (h2.trans_le h3) h6 (by positivity) (by positivity)
      _ = κ ^ (-(1 / 512) : ℝ) * W ^ (-(1 / 512) : ℝ) * (ρ ^ (-(1 / 512) : ℝ) * ρ ^ (1 / 512 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) hW0.le, Real.mul_rpow hκ0.le hρ0.le]
          ring
      _ = _ := by rw [h5, h4, mul_one, mul_assoc]
  exact (integral_le_scale qubitGateConst n C₁ hn hform hL1 hy1 hyσ).trans (smul_one_le_smul_one hbound)

end Rqc
