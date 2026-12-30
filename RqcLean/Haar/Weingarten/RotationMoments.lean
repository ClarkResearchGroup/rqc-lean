import RqcLean.Haar.FourSymmetries
import RqcLean.Haar.RandomAngle
import RqcLean.Haar.Weingarten.SiteMomentBound

/-!
# Random rotations by a small angle

For a unitary `g` on `δ₁ × δ₂` and a traceless Hermitian `ω` with `tr ω² = 1`, `siteXi (siteEmb δ₂ ∘ e) ω g` is the
squared norm of the part of `g† ω g` that acts on the first factor only. `SiteMomentBound.lean` bounds a negative
moment of this function for a Haar random `g`. Here `g` is close to the identity.

## Main definitions and results

* `IsSmallRotation θ h`: `h` is a product of four unitaries `exp (i φ p)` with projections `p` and `0 ≤ φ ≤ θ`.
* `RotationMoments δ₁ δ₂ ν m`: the moment of order `-1/8` is at most `m` for `h` and for `h†`, uniformly in `ω`.
* **`exists_smallRotation_moments`**: there is a law on small rotations with moment at most `C θ⁻² |δ₂|^(1/4)`.

**Proof idea.** Every unitary is a product of a phase and four reflections `1 - 2 p`
(`exists_measurable_four_symmetries`). Take a Haar random unitary and replace the angle `π` of each reflection by a
uniform random angle in `[0, θ]`. As a function of one angle, `siteXi` is a sum of squares of functions
`α + re (ζ e^(iφ))`, so its negative moment over the angle is at most `C θ^(-1/2)` times its value at the angle `π`
(`lintegral_negPow_sum_angle_le`). At the four angles `π` the moment is the one of a Haar random unitary.
-/

open Matrix MeasureTheory
open scoped ENNReal

noncomputable section

namespace Rqc.Weingarten

/-- `h` is a product of four unitaries `1 + (e^(i φ) - 1) p = exp (i φ p)` with projections `p` and angles
`φ ∈ [0, θ]`. -/
def IsSmallRotation {δ : Type*} [Fintype δ] [DecidableEq δ] (θ : ℝ) (h : UGι δ) : Prop :=
  ∃ (p : Fin 4 → Matrix δ δ ℂ) (φ : Fin 4 → ℝ),
    (∀ j, (p j)ᴴ = p j ∧ p j * p j = p j ∧ 0 ≤ φ j ∧ φ j ≤ θ) ∧
    (h : Matrix δ δ ℂ) = (List.ofFn fun j => 1 + (Complex.exp (φ j * Complex.I) - 1) • p j).prod

/-- The moment of order `-1/8` of the part on the first factor is at most `m`, for `h` and for its inverse. -/
def RotationMoments (δ₁ δ₂ : Type) [Fintype δ₁] [DecidableEq δ₁] [Fintype δ₂] [DecidableEq δ₂]
    (ν : Measure (UGι (δ₁ × δ₂))) (m : ℝ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (e : W → Matrix δ₁ δ₁ ℂ), IsTracelessBasis e →
    ∀ ω : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ, ω.IsHermitian → ω.trace = 0 → (ω * ω).trace = 1 →
      ∫⁻ h, ENNReal.ofReal (siteXi (fun a => siteEmb δ₂ (e a)) ω h) ^ (-(1 / 8) : ℝ) ∂ν ≤ ENNReal.ofReal m ∧
      ∫⁻ h, ENNReal.ofReal (siteXi (fun a => siteEmb δ₂ (e a)) ω h⁻¹) ^ (-(1 / 8) : ℝ) ∂ν ≤ ENNReal.ofReal m

section Rotation

variable {δ : Type*} [Fintype δ] [DecidableEq δ]

/-! ### Rotations with a given symmetry as generator -/

/-- `exp (i φ p)` for the projection `p = (1 - r) / 2` of the symmetry `r` -/
def rotMat (r : Matrix δ δ ℂ) (φ : ℝ) : Matrix δ δ ℂ :=
  1 + (Complex.exp (φ * Complex.I) - 1) • ((2⁻¹ : ℂ) • (1 - r))

omit [Fintype δ] in
theorem rotMat_pi (r : Matrix δ δ ℂ) : rotMat r Real.pi = r := by
  rw [rotMat, Complex.exp_pi_mul_I, smul_smul, show ((-1 : ℂ) - 1) * 2⁻¹ = -1 by norm_num, neg_smul, one_smul]
  abel

omit [Fintype δ] in
theorem rotMat_eq (r : Matrix δ δ ℂ) (φ : ℝ) :
    rotMat r φ = (2⁻¹ : ℂ) • (1 + r) + Complex.exp (φ * Complex.I) • ((2⁻¹ : ℂ) • (1 - r)) := by
  ext i j
  simp only [rotMat, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- the projection of a symmetry -/
theorem symmetry_projection {r : UGι δ} (hr : r * r = 1) :
    ((2⁻¹ : ℂ) • (1 - (r : Matrix δ δ ℂ)))ᴴ = (2⁻¹ : ℂ) • (1 - (r : Matrix δ δ ℂ)) ∧
      (2⁻¹ : ℂ) • (1 - (r : Matrix δ δ ℂ)) * ((2⁻¹ : ℂ) • (1 - (r : Matrix δ δ ℂ))) =
        (2⁻¹ : ℂ) • (1 - (r : Matrix δ δ ℂ)) := by
  have h1 : (r : Matrix δ δ ℂ) * (r : Matrix δ δ ℂ) = 1 := congrArg Subtype.val hr
  have h2 : (r : Matrix δ δ ℂ)ᴴ = (r : Matrix δ δ ℂ) := by
    have h3 := conjTranspose_mul_self_of_mem_unitaryGroup r.2
    calc (r : Matrix δ δ ℂ)ᴴ = (r : Matrix δ δ ℂ)ᴴ * ((r : Matrix δ δ ℂ) * (r : Matrix δ δ ℂ)) := by
          rw [h1, Matrix.mul_one]
      _ = (r : Matrix δ δ ℂ) := by rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
  constructor
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, h2]
    congr 1
    rw [star_inv₀]
    norm_num
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h1,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring

/-- `1 + (z - 1) p` is unitary for `|z| = 1` and a projection `p`. -/
theorem rotMat_mem {r : UGι δ} (hr : r * r = 1) (φ : ℝ) :
    rotMat (r : Matrix δ δ ℂ) φ ∈ unitaryGroup δ ℂ := by
  obtain ⟨h1, h2⟩ := symmetry_projection hr
  rw [mem_unitaryGroup_iff_mul_conjTranspose, rotMat]
  set p := (2⁻¹ : ℂ) • (1 - (r : Matrix δ δ ℂ)) with hp
  set z := Complex.exp (φ * Complex.I) with hz
  have hz1 : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, Complex.norm_exp_ofReal_mul_I, one_pow,
      Complex.ofReal_one]
  have h4 : (z - 1) • p * star (z - 1) • p = ((z - 1) * star (z - 1)) • p := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2]
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, h1, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_add, h4, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, add_assoc, ← add_smul,
    ← add_smul]
  have h3 : star (z - 1) + (z - 1 + (z - 1) * star (z - 1)) = 0 := by
    rw [star_sub, star_one]
    linear_combination hz1
  rw [h3, zero_smul, add_zero]

/-- the product of the four rotations by the angles `φ j` -/
def rotProd (r : Fin 4 → Matrix δ δ ℂ) (φ : Fin 4 → ℝ) : Matrix δ δ ℂ :=
  rotMat (r 0) (φ 0) * rotMat (r 1) (φ 1) * rotMat (r 2) (φ 2) * rotMat (r 3) (φ 3)

theorem rotProd_mem {r : Fin 4 → UGι δ} (hr : ∀ j, r j * r j = 1) (φ : Fin 4 → ℝ) :
    rotProd (fun j => (r j : Matrix δ δ ℂ)) φ ∈ unitaryGroup δ ℂ :=
  mul_mem (mul_mem (mul_mem (rotMat_mem (hr 0) _) (rotMat_mem (hr 1) _)) (rotMat_mem (hr 2) _)) (rotMat_mem (hr 3) _)

/-- The product of a list of four elements. -/
theorem prod_ofFn_four {A : Type*} [Monoid A] (f : Fin 4 → A) : (List.ofFn f).prod = f 0 * f 1 * f 2 * f 3 := by
  have h1 : List.ofFn f = [f 0, f 1, f 2, f 3] := rfl
  rw [h1]
  simp only [List.prod_cons, List.prod_nil, mul_one, mul_assoc]

theorem isSmallRotation_rotProd {r : Fin 4 → UGι δ} (hr : ∀ j, r j * r j = 1) {φ : Fin 4 → ℝ} {θ : ℝ}
    (hφ : ∀ j, 0 ≤ φ j ∧ φ j ≤ θ) {h : UGι δ}
    (hh : (h : Matrix δ δ ℂ) = rotProd (fun j => (r j : Matrix δ δ ℂ)) φ) : IsSmallRotation θ h := by
  refine ⟨fun j => (2⁻¹ : ℂ) • (1 - (r j : Matrix δ δ ℂ)), φ,
    fun j => ⟨(symmetry_projection (hr j)).1, (symmetry_projection (hr j)).2, hφ j⟩, ?_⟩
  rw [hh, prod_ofFn_four]
  rfl

/-- A small rotation of a tensor factor is a small rotation. -/
theorem IsSmallRotation.embFstU {κ σ : Type*} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] (e : δ ≃ κ × σ)
    {θ : ℝ} {h : UGι κ} (hh : IsSmallRotation θ h) : IsSmallRotation θ (embFstU e h) := by
  obtain ⟨p, φ, hp, hprod⟩ := hh
  refine ⟨fun j => embFst e (p j), φ, fun j => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hp j
    exact ⟨by rw [← embFst_conjTranspose, h1], by rw [← embFst_mul, h2], h3, h4⟩
  · rw [coe_embFstU, hprod, prod_ofFn_four, prod_ofFn_four]
    simp only [embFst_mul, map_add, map_smul, embFst_one]

/-! ### The squared norm as a function of one angle -/

omit [DecidableEq δ] in
/-- For `|z| = 1` the number `re tr (X (G₀ + z G₁) Y (G₀ + z G₁)†)` has the form `α + re (ζ z)`. -/
theorem trace_re_add_smul (X Y G₀ G₁ : Matrix δ δ ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    (X * (G₀ + z • G₁) * Y * (G₀ + z • G₁)ᴴ).trace.re =
      ((X * G₀ * Y * G₀ᴴ).trace + (X * G₁ * Y * G₁ᴴ).trace).re +
        (((X * G₁ * Y * G₀ᴴ).trace + star (X * G₀ * Y * G₁ᴴ).trace) * z).re := by
  have h1 : (X * (G₀ + z • G₁) * Y * (G₀ + z • G₁)ᴴ).trace = (X * G₀ * Y * G₀ᴴ).trace +
      star z * (X * G₀ * Y * G₁ᴴ).trace + z * (X * G₁ * Y * G₀ᴴ).trace + z * star z * (X * G₁ * Y * G₁ᴴ).trace := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    ring
  have h2 : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  rw [h1, h2]
  generalize (X * G₀ * Y * G₀ᴴ).trace = a
  generalize (X * G₀ * Y * G₁ᴴ).trace = b
  generalize (X * G₁ * Y * G₀ᴴ).trace = c
  generalize (X * G₁ * Y * G₁ᴴ).trace = d
  simp only [Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.one_re, Complex.one_im]
  ring

variable {W : Type*} [Fintype W]

/-- the sum of the squares of `re tr (X_a g Y_a g†)` -/
def conjSq (X Y : W → Matrix δ δ ℂ) (g : Matrix δ δ ℂ) : ℝ := ∑ a, ((X a * g * Y a * gᴴ).trace.re) ^ 2

omit [DecidableEq δ] in
theorem continuous_conjSq (X Y : W → Matrix δ δ ℂ) : Continuous (conjSq X Y) := by
  refine continuous_finsetSum _ fun a _ => (Complex.continuous_re.comp ?_).pow 2
  exact (((continuous_const.mul continuous_id).mul continuous_const).mul
    continuous_id.matrix_conjTranspose).matrix_trace

omit [DecidableEq δ] in
theorem conjSq_smul (X Y : W → Matrix δ δ ℂ) (g : Matrix δ δ ℂ) {c : ℂ} (hc : ‖c‖ = 1) :
    conjSq X Y (c • g) = conjSq X Y g := by
  have h2 : star c * c = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc, one_pow, Complex.ofReal_one]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, h2,
    one_smul]

/-- One rotation angle, with fixed matrices on both sides. -/
theorem lintegral_negPow_conjSq_angle_le {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (X Y : W → Matrix δ δ ℂ)
    (A r B : Matrix δ δ ℂ) :
    ∫⁻ s in Set.Ioc (0 : ℝ) 1, negPow (1 / 8) (conjSq X Y (A * rotMat r (θ * s) * B)) ≤
      ENNReal.ofReal (30 * θ ^ (-(1 / 2) : ℝ)) * negPow (1 / 8) (conjSq X Y (A * rotMat r Real.pi * B)) := by
  set G₀ := A * ((2⁻¹ : ℂ) • (1 + r)) * B with hG₀
  set G₁ := A * ((2⁻¹ : ℂ) • (1 - r)) * B with hG₁
  have h1 : ∀ φ : ℝ, conjSq X Y (A * rotMat r φ * B) =
      ∑ a, (((X a * G₀ * Y a * G₀ᴴ).trace + (X a * G₁ * Y a * G₁ᴴ).trace).re +
        (((X a * G₁ * Y a * G₀ᴴ).trace + star (X a * G₀ * Y a * G₁ᴴ).trace) *
          Complex.exp ((φ : ℝ) * Complex.I)).re) ^ 2 := fun φ => by
    have h2 : A * rotMat r φ * B = G₀ + Complex.exp (φ * Complex.I) • G₁ := by
      rw [rotMat_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul A (Complex.exp _), Matrix.smul_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h2, trace_re_add_smul _ _ _ _ (Complex.norm_exp_ofReal_mul_I φ)]
  simp only [h1]
  exact lintegral_negPow_sum_angle_le hθ hθ1 _ _ Real.pi

/-- Four angles one after the other. -/
theorem lintegral_four_le {I : Measure ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤) {θ ψ : ℝ} {Φ : ℝ → ℝ → ℝ → ℝ → ℝ≥0∞}
    (h0 : ∀ b c d, ∫⁻ s, Φ (θ * s) b c d ∂I ≤ C * Φ ψ b c d) (h1 : ∀ a c d, ∫⁻ s, Φ a (θ * s) c d ∂I ≤ C * Φ a ψ c d)
    (h2 : ∀ a b d, ∫⁻ s, Φ a b (θ * s) d ∂I ≤ C * Φ a b ψ d) (h3 : ∀ a b c, ∫⁻ s, Φ a b c (θ * s) ∂I ≤ C * Φ a b c ψ) :
    ∫⁻ a, ∫⁻ b, ∫⁻ c, ∫⁻ d, Φ (θ * a) (θ * b) (θ * c) (θ * d) ∂I ∂I ∂I ∂I ≤ C ^ 4 * Φ ψ ψ ψ ψ := by
  calc _ ≤ ∫⁻ a, ∫⁻ b, ∫⁻ c, C * Φ (θ * a) (θ * b) (θ * c) ψ ∂I ∂I ∂I :=
        lintegral_mono fun a => lintegral_mono fun b => lintegral_mono fun c => h3 _ _ _
    _ ≤ ∫⁻ a, ∫⁻ b, C * (C * Φ (θ * a) (θ * b) ψ ψ) ∂I ∂I := by
        refine lintegral_mono fun a => lintegral_mono fun b => ?_
        rw [lintegral_const_mul' _ _ hC]
        exact mul_le_mul' le_rfl (h2 _ _ _)
    _ ≤ ∫⁻ a, C * (C * (C * Φ (θ * a) ψ ψ ψ)) ∂I := by
        refine lintegral_mono fun a => ?_
        rw [lintegral_const_mul' _ _ hC, lintegral_const_mul' _ _ hC]
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (h1 _ _ _))
    _ ≤ C * (C * (C * (C * Φ ψ ψ ψ ψ))) := by
        rw [lintegral_const_mul' _ _ hC, lintegral_const_mul' _ _ hC, lintegral_const_mul' _ _ hC]
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (h0 _ _ _)))
    _ = C ^ 4 * Φ ψ ψ ψ ψ := by ring

/-- The four rotation angles. -/
theorem lintegral_negPow_rotProd_le {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (X Y : W → Matrix δ δ ℂ)
    (r : Fin 4 → Matrix δ δ ℂ) :
    ∫⁻ a in Set.Ioc (0 : ℝ) 1, ∫⁻ b in Set.Ioc (0 : ℝ) 1, ∫⁻ c in Set.Ioc (0 : ℝ) 1, ∫⁻ d in Set.Ioc (0 : ℝ) 1,
        negPow (1 / 8) (conjSq X Y (rotProd r ![θ * a, θ * b, θ * c, θ * d])) ≤
      ENNReal.ofReal (30 * θ ^ (-(1 / 2) : ℝ)) ^ 4 * negPow (1 / 8) (conjSq X Y (r 0 * r 1 * r 2 * r 3)) := by
  have h := lintegral_four_le (I := volume.restrict (Set.Ioc (0 : ℝ) 1))
    (C := ENNReal.ofReal (30 * θ ^ (-(1 / 2) : ℝ))) ENNReal.ofReal_ne_top (θ := θ) (ψ := Real.pi)
    (Φ := fun a b c d => negPow (1 / 8) (conjSq X Y (rotMat (r 0) a * rotMat (r 1) b * rotMat (r 2) c *
      rotMat (r 3) d)))
    (fun b c d => by
      have h1 := lintegral_negPow_conjSq_angle_le hθ hθ1 X Y 1 (r 0) (rotMat (r 1) b * rotMat (r 2) c * rotMat (r 3) d)
      simpa only [Matrix.one_mul, Matrix.mul_assoc] using h1)
    (fun a c d => by
      have h1 := lintegral_negPow_conjSq_angle_le hθ hθ1 X Y (rotMat (r 0) a) (r 1) (rotMat (r 2) c * rotMat (r 3) d)
      simpa only [Matrix.mul_assoc] using h1)
    (fun a b d => lintegral_negPow_conjSq_angle_le hθ hθ1 X Y (rotMat (r 0) a * rotMat (r 1) b) (r 2) (rotMat (r 3) d))
    (fun a b c => by
      have h1 := lintegral_negPow_conjSq_angle_le hθ hθ1 X Y (rotMat (r 0) a * rotMat (r 1) b * rotMat (r 2) c) (r 3) 1
      simpa only [Matrix.mul_one] using h1)
  simp only [rotMat_pi] at h
  exact h

end Rotation

/-! ### The law of a small rotation -/

theorem lintegral_prod_four {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] (I : Measure ℝ) [SFinite I]
    {F : Ω × ℝ × ℝ × ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂(μ.prod (I.prod (I.prod (I.prod I)))) =
      ∫⁻ U, ∫⁻ a, ∫⁻ b, ∫⁻ c, ∫⁻ d, F (U, a, b, c, d) ∂I ∂I ∂I ∂I ∂μ := by
  rw [lintegral_prod _ hF.aemeasurable]
  refine lintegral_congr fun U => ?_
  have h1 : Measurable fun x : ℝ × ℝ × ℝ × ℝ => F (U, x) := hF.comp measurable_prodMk_left
  refine (lintegral_prod _ h1.aemeasurable).trans (lintegral_congr fun a => ?_)
  have h2 : Measurable fun x : ℝ × ℝ × ℝ => F (U, a, x) := h1.comp measurable_prodMk_left
  refine (lintegral_prod _ h2.aemeasurable).trans (lintegral_congr fun b => ?_)
  have h3 : Measurable fun x : ℝ × ℝ => F (U, a, b, x) := h2.comp measurable_prodMk_left
  exact lintegral_prod _ h3.aemeasurable

/-- the four angles as a function on `Fin 4` -/
def angleVec (θ : ℝ) (x : ℝ × ℝ × ℝ × ℝ) : Fin 4 → ℝ := ![θ * x.1, θ * x.2.1, θ * x.2.2.1, θ * x.2.2.2]

theorem continuous_rotMat (δ : Type*) [Fintype δ] [DecidableEq δ] :
    Continuous fun y : Matrix δ δ ℂ × ℝ => rotMat y.1 y.2 := by
  change Continuous fun y : Matrix δ δ ℂ × ℝ => 1 + (Complex.exp (y.2 * Complex.I) - 1) • ((2⁻¹ : ℂ) • (1 - y.1))
  fun_prop

/-- The product of the four rotations is a continuous function of the symmetries and the angles. -/
theorem continuous_rotProd (δ : Type*) [Fintype δ] [DecidableEq δ] :
    Continuous fun x : (Fin 4 → UGι δ) × (Fin 4 → ℝ) => rotProd (fun j => (x.1 j : Matrix δ δ ℂ)) x.2 := by
  have h1 : ∀ j : Fin 4, Continuous fun x : (Fin 4 → UGι δ) × (Fin 4 → ℝ) =>
      rotMat (x.1 j : Matrix δ δ ℂ) (x.2 j) := fun j =>
    (continuous_rotMat δ).comp ((continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)).prodMk
      ((continuous_apply j).comp continuous_snd))
  exact (((h1 0).mul (h1 1)).mul (h1 2)).mul (h1 3)

/-- The products of four rotations of symmetries by angles in `[0, θ]` form a closed set. -/
theorem isClosed_rotations (δ : Type*) [Fintype δ] [DecidableEq δ] (θ : ℝ) :
    IsClosed {h : UGι δ | ∃ x : (Fin 4 → UGι δ) × (Fin 4 → ℝ), ((∀ j, x.1 j * x.1 j = 1) ∧
      ∀ j, x.2 j ∈ Set.Icc 0 θ) ∧ rotProd (fun j => (x.1 j : Matrix δ δ ℂ)) x.2 = (h : Matrix δ δ ℂ)} := by
  have h1 : IsClosed {r : Fin 4 → UGι δ | ∀ j, r j * r j = 1} := by
    have h2 : {r : Fin 4 → UGι δ | ∀ j, r j * r j = 1} = ⋂ j, {r | r j * r j = 1} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [h2]
    exact isClosed_iInter fun j => isClosed_eq ((continuous_apply j).mul (continuous_apply j)) continuous_const
  have h3 : IsCompact {φ : Fin 4 → ℝ | ∀ j, φ j ∈ Set.Icc 0 θ} := by
    have h4 : {φ : Fin 4 → ℝ | ∀ j, φ j ∈ Set.Icc 0 θ} = Set.pi Set.univ fun _ => Set.Icc 0 θ := by
      ext φ
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    rw [h4]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  exact ((h1.isCompact.prod h3).image (continuous_rotProd δ)).isClosed.preimage continuous_subtype_val

theorem continuous_angleVec (θ : ℝ) : Continuous (angleVec θ) := by
  refine continuous_pi fun j => ?_
  fin_cases j
  · exact continuous_const.mul continuous_fst
  · exact continuous_const.mul (continuous_fst.comp continuous_snd)
  · exact continuous_const.mul (continuous_fst.comp (continuous_snd.comp continuous_snd))
  · exact continuous_const.mul (continuous_snd.comp (continuous_snd.comp continuous_snd))

/-- **The law of a random small rotation.** For every `θ ∈ (0, 1]` there is a probability measure on the rotations by
at most `θ` such that the mean of `(conjSq X Y)^(-1/8)` is at most a multiple of `θ^(-2)` times its Haar mean. -/
theorem exists_smallRotation_law (δ : Type*) [Fintype δ] [DecidableEq δ] {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ ν : Measure (UGι δ), IsProbabilityMeasure ν ∧ (∀ᵐ h ∂ν, IsSmallRotation θ h) ∧
      ∀ {W : Type} [Fintype W] (X Y : W → Matrix δ δ ℂ),
        ∫⁻ h, negPow (1 / 8) (conjSq X Y (h : Matrix δ δ ℂ)) ∂ν ≤ ENNReal.ofReal (30 * θ ^ (-(1 / 2) : ℝ)) ^ 4 *
          ∫⁻ U, negPow (1 / 8) (conjSq X Y (U : Matrix δ δ ℂ)) ∂haarι δ := by
  obtain ⟨r, hrm, hr, hrU⟩ := exists_measurable_four_symmetries δ
  let I : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hI : IsProbabilityMeasure I := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
  let μ : Measure (UGι δ × ℝ × ℝ × ℝ × ℝ) := (haarι δ).prod (I.prod (I.prod (I.prod I)))
  have hμ : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure ((haarι δ).prod (I.prod (I.prod (I.prod I)))))
  let T : UGι δ × ℝ × ℝ × ℝ × ℝ → UGι δ := fun x =>
    ⟨rotProd (fun j => (r x.1 j : Matrix δ δ ℂ)) (angleVec θ x.2), rotProd_mem (hr x.1) _⟩
  have hT : Measurable T := by
    have h1 : Measurable fun x : UGι δ × ℝ × ℝ × ℝ × ℝ => (r x.1, angleVec θ x.2) :=
      ((measurable_pi_iff.2 hrm).comp measurable_fst).prodMk ((continuous_angleVec θ).measurable.comp measurable_snd)
    exact ((continuous_rotProd δ).measurable.comp h1).subtype_mk
  refine ⟨μ.map T, (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 hμ, ?_, fun {W} _ X Y => ?_⟩
  · suffices hsub : ∀ᵐ h ∂μ.map T, h ∈ {h : UGι δ | ∃ x : (Fin 4 → UGι δ) × (Fin 4 → ℝ), ((∀ j, x.1 j * x.1 j = 1) ∧
        ∀ j, x.2 j ∈ Set.Icc 0 θ) ∧ rotProd (fun j => (x.1 j : Matrix δ δ ℂ)) x.2 = (h : Matrix δ δ ℂ)} by
      filter_upwards [hsub] with h hh
      obtain ⟨x, ⟨h1, h2⟩, h3⟩ := hh
      exact isSmallRotation_rotProd h1 h2 h3.symm
    refine (ae_map_iff hT.aemeasurable (isClosed_rotations δ θ).measurableSet).2 ?_
    have hI1 : ∀ᵐ s ∂I, s ∈ Set.Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    have q1 : Measure.QuasiMeasurePreserving (fun x : UGι δ × ℝ × ℝ × ℝ × ℝ => x.2) μ (I.prod (I.prod (I.prod I))) :=
      Measure.quasiMeasurePreserving_snd
    have q2 : Measure.QuasiMeasurePreserving (fun x : UGι δ × ℝ × ℝ × ℝ × ℝ => x.2.2) μ (I.prod (I.prod I)) :=
      Measure.quasiMeasurePreserving_snd.comp q1
    have q3 : Measure.QuasiMeasurePreserving (fun x : UGι δ × ℝ × ℝ × ℝ × ℝ => x.2.2.2) μ (I.prod I) :=
      Measure.quasiMeasurePreserving_snd.comp q2
    have g1 := (Measure.quasiMeasurePreserving_fst.comp q1).ae hI1
    have g2 := (Measure.quasiMeasurePreserving_fst.comp q2).ae hI1
    have g3 := (Measure.quasiMeasurePreserving_fst.comp q3).ae hI1
    have g4 := (Measure.quasiMeasurePreserving_snd.comp q3).ae hI1
    filter_upwards [g1, g2, g3, g4] with x h1 h2 h3 h4
    refine ⟨(r x.1, angleVec θ x.2), ⟨hr x.1, fun j => ?_⟩, rfl⟩
    have key : ∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ θ * s ∧ θ * s ≤ θ := fun s hs =>
      ⟨mul_nonneg hθ.le hs.1.le, mul_le_of_le_one_right hθ.le hs.2⟩
    fin_cases j
    exacts [key _ h1, key _ h2, key _ h3, key _ h4]
  · have hm : Measurable fun h : UGι δ => negPow (1 / 8) (conjSq X Y (h : Matrix δ δ ℂ)) :=
      (measurable_negPow _).comp ((continuous_conjSq X Y).comp continuous_subtype_val).measurable
    refine (lintegral_map hm hT).trans_le ((lintegral_prod_four (haarι δ) I (hm.comp hT)).trans_le ?_)
    rw [← lintegral_const_mul _ hm]
    refine lintegral_mono fun U => ?_
    refine (lintegral_negPow_rotProd_le hθ hθ1 X Y fun j => (r U j : Matrix δ δ ℂ)).trans_eq ?_
    obtain ⟨c, hc, hU⟩ := hrU U
    rw [hU, conjSq_smul X Y _ hc]
    rfl

/-- a moment of order `-1/8` from one of order `-1/4` -/
theorem lintegral_negPow_eighth_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (h : ∫⁻ x, negPow (1 / 4) (f x) ∂μ ≤ ENNReal.ofReal M) : ∫⁻ x, negPow (1 / 8) (f x) ∂μ ≤ ENNReal.ofReal √M := by
  have hm : Measurable fun x => negPow (1 / 8) (f x) := (measurable_negPow _).comp hf
  have h5 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2)
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩) hm.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h5
  refine h5.trans ?_
  have h6 : ∀ x, negPow (1 / 8) (f x) ^ (2 : ℝ) = negPow (1 / 4) (f x) := fun x => by
    rw [← negPow_eighth_sq, ← ENNReal.rpow_natCast]
    norm_num
  simp only [h6]
  refine (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg hM (by norm_num), Real.sqrt_eq_rpow]

/-- **Small rotations.** There is a constant `C` such that for every `θ ∈ (0, 1]` and all dimensions at least two
there is a law on the rotations by at most `θ` with moments at most `C θ⁻² |δ₂|^(1/4)`. -/
theorem exists_smallRotation_moments : ∃ C : ℝ, 1 ≤ C ∧ ∀ {δ₁ δ₂ : Type} [Fintype δ₁] [DecidableEq δ₁] [Fintype δ₂]
    [DecidableEq δ₂], 2 ≤ Fintype.card δ₁ → 2 ≤ Fintype.card δ₂ → ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      ∃ ν : Measure (UGι (δ₁ × δ₂)), IsProbabilityMeasure ν ∧ (∀ᵐ h ∂ν, IsSmallRotation θ h) ∧
        RotationMoments δ₁ δ₂ ν (C * θ⁻¹ ^ 2 * (Fintype.card δ₂ : ℝ) ^ (1 / 4 : ℝ)) := by
  refine ⟨30 ^ 4 * 2, by norm_num, fun {δ₁ δ₂} _ _ _ _ h₁ h₂ θ hθ hθ1 => ?_⟩
  obtain ⟨ν, hν, hsmall, hmom⟩ := exists_smallRotation_law (δ₁ × δ₂) hθ hθ1
  refine ⟨ν, hν, hsmall, fun W _ _ e he ω hω hω0 hω1 => ?_⟩
  set E : W → Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ := fun a => siteEmb δ₂ (e a) with hE
  have hb : (0 : ℝ) ≤ Fintype.card δ₂ := Nat.cast_nonneg _
  have hH : ∫⁻ g, negPow (1 / 8) (siteXi E ω g) ∂haarι (δ₁ × δ₂) ≤ ENNReal.ofReal √√(3 * Fintype.card δ₂) :=
    lintegral_negPow_eighth_le (continuous_siteXi E ω).measurable (Real.sqrt_nonneg _)
      (lintegral_siteXi_rpow_neg_quarter_le h₁ h₂ he hω hω0 hω1)
  have hconst : ENNReal.ofReal (30 * θ ^ (-(1 / 2) : ℝ)) ^ 4 * ENNReal.ofReal √√(3 * Fintype.card δ₂) ≤
      ENNReal.ofReal (30 ^ 4 * 2 * θ⁻¹ ^ 2 * (Fintype.card δ₂ : ℝ) ^ (1 / 4 : ℝ)) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : (30 * θ ^ (-(1 / 2) : ℝ)) ^ 4 = 30 ^ 4 * θ⁻¹ ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (θ ^ (-(1 / 2) : ℝ)), ← Real.rpow_mul hθ.le, inv_pow, ← Real.rpow_natCast θ 2,
        ← Real.rpow_neg hθ.le]
      norm_num
    have e2 : √√(3 * Fintype.card δ₂) ≤ 2 * (Fintype.card δ₂ : ℝ) ^ (1 / 4 : ℝ) := by
      have e3 : √√(3 * Fintype.card δ₂) = (3 * (Fintype.card δ₂ : ℝ)) ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
        norm_num
      have e4 : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        calc (3 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 ^ (4 : ℝ) : ℝ) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
          _ = 2 := by
              rw [← Real.rpow_mul (by norm_num)]
              norm_num
      rw [e3, Real.mul_rpow (by norm_num) hb]
      exact mul_le_mul_of_nonneg_right e4 (Real.rpow_nonneg hb _)
    rw [e1]
    calc 30 ^ 4 * θ⁻¹ ^ 2 * √√(3 * Fintype.card δ₂) ≤
          30 ^ 4 * θ⁻¹ ^ 2 * (2 * (Fintype.card δ₂ : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = _ := by ring
  constructor
  · refine le_trans (hmom (fun _ => ω) E) (le_trans ?_ hconst)
    exact mul_le_mul' le_rfl hH
  · have hinv : ∀ h : UGι (δ₁ × δ₂), siteXi E ω h⁻¹ = conjSq E (fun _ => ω) (h : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ) :=
      fun h => by
        refine Finset.sum_congr rfl fun a _ => ?_
        have h1 : (ω * ((h⁻¹ : UGι (δ₁ × δ₂)) : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ) * E a *
            ((h⁻¹ : UGι (δ₁ × δ₂)) : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ)ᴴ).trace =
            (E a * (h : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ) * ω * (h : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ)ᴴ).trace := by
          rw [coe_inv_unitaryGroup, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc (ω * _), Matrix.trace_mul_comm,
            ← Matrix.mul_assoc]
        exact congrArg (fun z : ℂ => z.re ^ 2) h1
    simp only [hinv]
    refine le_trans (hmom E fun _ => ω) (le_trans ?_ hconst)
    refine mul_le_mul' le_rfl ?_
    simp only [← hinv]
    exact (lintegral_inv_eq_self (μ := haarι (δ₁ × δ₂)) fun g => negPow (1 / 8) (siteXi E ω g)).trans_le hH

end Rqc.Weingarten

end
