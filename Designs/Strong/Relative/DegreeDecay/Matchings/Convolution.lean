import RqcLean.Matrix.Projections.Eigenspaces

/-!
# The norm of a convolution on a finite group from the multiplicity of its eigenvalues

For a real function `φ` on a finite group `G` let `(conv φ f) σ = ∑ g, φ g * f (σ g)`.

* **`mul_sum_norm_conv_le`**: if every eigenvalue `μ > 0` of `(conv φ)† (conv φ)` has `m` nonzero pairwise orthogonal
  eigenvectors, then `m ‖conv φ f‖² ≤ (|G| ∑ g, φ g ^ 2) ‖f‖²`.

The proof bounds each eigenvalue: `m` orthonormal eigenvectors for `μ` contribute `m μ` to the squared Hilbert–Schmidt
norm of `conv φ`, which is `|G| ∑ g, φ g ^ 2`.
-/

noncomputable section

namespace StrongKDesign

namespace PermSpaces

variable {G : Type*} [Group G] [Fintype G]

/-- `(conv φ f) σ = ∑ g, φ g * f (σ g)`. -/
def conv (φ : G → ℝ) (f : G → ℂ) (σ : G) : ℂ := ∑ g, (φ g : ℂ) * f (σ * g)

/-- The adjoint of `conv φ`: `(convAdj φ f) σ = ∑ g, φ g * f (σ g⁻¹)`. -/
def convAdj (φ : G → ℝ) (f : G → ℂ) (σ : G) : ℂ := ∑ g, (φ g : ℂ) * f (σ * g⁻¹)

/-- `convAdj φ` is the adjoint of `conv φ`. -/
theorem sum_star_conv_mul (φ : G → ℝ) (f h : G → ℂ) :
    ∑ σ, star (conv φ f σ) * h σ = ∑ σ, star (f σ) * convAdj φ h σ := by
  simp only [conv, convAdj, star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun σ g => star (f σ) * ((φ g : ℂ) * h (σ * g⁻¹)))]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulRight g) fun σ => star (f σ) * ((φ g : ℂ) * h (σ * g⁻¹))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Equiv.coe_mulRight, mul_inv_cancel_right, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- `convAdj` commutes with left translations. -/
theorem convAdj_conv_translate (φ : G → ℝ) (f : G → ℂ) (g σ : G) :
    convAdj φ (conv φ fun x => f (g * x)) σ = convAdj φ (conv φ f) (g * σ) := by
  simp only [conv, convAdj, mul_assoc]

/-- If `φ (g h) = φ g` for all `g`, then `convAdj φ f` is invariant under the right multiplication by `h`. -/
theorem convAdj_mul_right {φ : G → ℝ} {h : G} (hφ : ∀ g, φ (g * h) = φ g) (f : G → ℂ) (σ : G) :
    convAdj φ f (σ * h) = convAdj φ f σ := by
  unfold convAdj
  rw [← Equiv.sum_comp (Equiv.mulRight h) fun g => (φ g : ℂ) * f (σ * h * g⁻¹)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Equiv.coe_mulRight, hφ, mul_inv_rev, mul_assoc σ h, mul_inv_cancel_left]

/-- If `∑ g, φ g = 0`, then `convAdj φ f` has sum `0`. -/
theorem sum_convAdj {φ : G → ℝ} (hφ : ∑ g, φ g = 0) (f : G → ℂ) : ∑ σ, convAdj φ f σ = 0 := by
  unfold convAdj
  rw [Finset.sum_comm]
  have h : ∀ g, ∑ σ, (φ g : ℂ) * f (σ * g⁻¹) = (φ g : ℂ) * ∑ σ, f σ := fun g => by
    rw [← Finset.mul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight g⁻¹) f
  rw [Finset.sum_congr rfl fun g _ => h g, ← Finset.sum_mul, ← Complex.ofReal_sum, hφ, Complex.ofReal_zero, zero_mul]

/-! ## The operators on `ℓ²(G)` -/

/-- `conv φ` on `ℓ²(G)`. -/
def convL (φ : G → ℝ) : EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G where
  toFun v := WithLp.toLp 2 (conv φ v.ofLp)
  map_add' v w := by
    ext σ
    simp [conv, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext σ
    simp only [conv, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by ring

/-- `convAdj φ` on `ℓ²(G)`. -/
def convAdjL (φ : G → ℝ) : EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G where
  toFun v := WithLp.toLp 2 (convAdj φ v.ofLp)
  map_add' v w := by
    ext σ
    simp [convAdj, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext σ
    simp only [convAdj, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by ring

omit [Group G] in
theorem inner_eq_sum_star (v w : EuclideanSpace ℂ G) :
    inner ℂ v w = ∑ σ, star (v.ofLp σ) * w.ofLp σ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [RCLike.inner_apply, mul_comm]
  rfl

theorem inner_convL (φ : G → ℝ) (v w : EuclideanSpace ℂ G) :
    inner ℂ (convL φ v) w = inner ℂ v (convAdjL φ w) := by
  rw [inner_eq_sum_star, inner_eq_sum_star]
  exact sum_star_conv_mul φ v.ofLp w.ofLp

theorem inner_convAdjL (φ : G → ℝ) (v w : EuclideanSpace ℂ G) :
    inner ℂ (convAdjL φ v) w = inner ℂ v (convL φ w) := by
  rw [← inner_conj_symm, ← inner_convL, inner_conj_symm]

theorem re_inner_convAdjL_convL (φ : G → ℝ) (v : EuclideanSpace ℂ G) :
    (inner ℂ v (convAdjL φ (convL φ v))).re = ‖convL φ v‖ ^ 2 := by
  rw [← inner_convL]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (convL φ v)

/-- **Bessel's inequality for the rows of `conv φ`**: orthonormal functions `u k` satisfy
`∑ k, ‖conv φ (u k)‖² ≤ |G| ∑ g, φ g ^ 2`. -/
theorem sum_norm_convL_le (φ : G → ℝ) {m : ℕ} {u : Fin m → EuclideanSpace ℂ G} (hu : Orthonormal ℂ u) :
    ∑ k, ‖convL φ (u k)‖ ^ 2 ≤ Fintype.card G * ∑ g, φ g ^ 2 := by
  let r : G → EuclideanSpace ℂ G := fun σ => WithLp.toLp 2 fun τ => (φ (σ⁻¹ * τ) : ℂ)
  have hr : ∀ σ, ‖r σ‖ ^ 2 = ∑ g, φ g ^ 2 := by
    intro σ
    rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (Equiv.mulLeft σ⁻¹) fun g => φ g ^ 2]
    refine Finset.sum_congr rfl fun τ _ => ?_
    show ‖((φ (σ⁻¹ * τ) : ℝ) : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Equiv.coe_mulLeft]
  have hentry : ∀ k σ, ‖(convL φ (u k)).ofLp σ‖ = ‖inner ℂ (u k) (r σ)‖ := by
    intro k σ
    rw [norm_inner_symm, inner_eq_sum_star]
    congr 1
    show ∑ g, (φ g : ℂ) * (u k).ofLp (σ * g) = _
    rw [← Equiv.sum_comp (Equiv.mulLeft σ⁻¹) fun g => (φ g : ℂ) * (u k).ofLp (σ * g)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    show _ = star ((φ (σ⁻¹ * τ) : ℝ) : ℂ) * _
    rw [Equiv.coe_mulLeft, mul_inv_cancel_left, Complex.star_def, Complex.conj_ofReal]
  calc ∑ k, ‖convL φ (u k)‖ ^ 2 = ∑ σ, ∑ k, ‖inner ℂ (u k) (r σ)‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun σ _ => by rw [hentry]
    _ ≤ ∑ σ : G, ‖r σ‖ ^ 2 := Finset.sum_le_sum fun σ _ => hu.sum_inner_products_le (r σ)
    _ = Fintype.card G * ∑ g, φ g ^ 2 := by
        rw [Finset.sum_congr rfl fun σ _ => hr σ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The norm of a convolution from multiplicities.** Suppose that for every `μ > 0` with an eigenvector of
`(conv φ)† (conv φ)` there are `m` nonzero pairwise orthogonal eigenvectors for `μ`. Then
`m ‖conv φ f‖² ≤ (|G| ∑ g, φ g ^ 2) ‖f‖²`. -/
theorem mul_sum_norm_conv_le (φ : G → ℝ) {m : ℕ} (hm : 0 < m)
    (hmult : ∀ μ : ℝ, 0 < μ → ∀ f : G → ℂ, f ≠ 0 → (∀ σ, convAdj φ (conv φ f) σ = μ * f σ) →
      ∃ w : Fin m → G → ℂ, (∀ k, (∀ σ, convAdj φ (conv φ (w k)) σ = μ * w k σ) ∧ w k ≠ 0) ∧
        ∀ k l, k ≠ l → ∑ x, star (w k x) * w l x = 0) (f : G → ℂ) :
    m * ∑ σ, ‖conv φ f σ‖ ^ 2 ≤ (Fintype.card G * ∑ g, φ g ^ 2) * ∑ σ, ‖f σ‖ ^ 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set D : ℝ := Fintype.card G * ∑ g, φ g ^ 2 with hD
  have hD0 : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun g _ => sq_nonneg _)
  let T : EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G := convAdjL φ ∘ₗ convL φ
  have hT : T.IsSymmetric := fun v w => by
    show inner ℂ (convAdjL φ (convL φ v)) w = inner ℂ v (convAdjL φ (convL φ w))
    rw [inner_convAdjL, inner_convL]
  have heig : ∀ (lam : ℝ) (u : EuclideanSpace ℂ G), u ≠ 0 → T u = (lam : ℂ) • u → lam ≤ D / m := by
    intro lam u hu hlam
    rcases le_or_gt lam 0 with h0 | h0
    · exact h0.trans (div_nonneg hD0 hm'.le)
    obtain ⟨w, hw, horth⟩ := hmult lam h0 u.ofLp (fun h => hu ((WithLp.ofLp_eq_zero 2).1 h))
      (fun σ => congrFun (congrArg WithLp.ofLp hlam) σ)
    let w' : Fin m → EuclideanSpace ℂ G := fun k => WithLp.toLp 2 (w k)
    have hw0 : ∀ k, w' k ≠ 0 := fun k h => (hw k).2 (congrArg WithLp.ofLp h)
    have hwT : ∀ k, T (w' k) = (lam : ℂ) • w' k := fun k => by
      ext σ
      exact (hw k).1 σ
    let v : Fin m → EuclideanSpace ℂ G := fun k => ((‖w' k‖⁻¹ : ℝ) : ℂ) • w' k
    have hv1 : ∀ k, ‖v k‖ = 1 := fun k => by
      show ‖((‖w' k‖⁻¹ : ℝ) : ℂ) • w' k‖ = 1
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw0 k))]
    have hv : Orthonormal ℂ v := by
      refine ⟨hv1, fun k l hkl => ?_⟩
      show inner ℂ (((‖w' k‖⁻¹ : ℝ) : ℂ) • w' k) (((‖w' l‖⁻¹ : ℝ) : ℂ) • w' l) = 0
      have h : inner ℂ (w' k) (w' l) = 0 := (inner_eq_sum_star _ _).trans (horth k l hkl)
      rw [inner_smul_left, inner_smul_right, h, mul_zero, mul_zero]
    have hvn : ∀ k, ‖convL φ (v k)‖ ^ 2 = lam := by
      intro k
      have h1 : T (v k) = (lam : ℂ) • v k := by
        show T (((‖w' k‖⁻¹ : ℝ) : ℂ) • w' k) = (lam : ℂ) • (((‖w' k‖⁻¹ : ℝ) : ℂ) • w' k)
        rw [map_smul, hwT, smul_comm]
      have h2 : convAdjL φ (convL φ (v k)) = (lam : ℂ) • v k := h1
      rw [← re_inner_convAdjL_convL, h2, inner_smul_right, inner_self_eq_norm_sq_to_K, hv1]
      simp
    have h := sum_norm_convL_le φ hv
    rw [Finset.sum_congr rfl fun k _ => hvn k, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    rw [le_div_iff₀ hm']
    linarith only [h, hD]
  have h := Rqc.re_inner_le_of_eigenvalue_le hT heig (WithLp.toLp 2 f)
  have h1 : (inner ℂ (WithLp.toLp 2 f : EuclideanSpace ℂ G) (T (WithLp.toLp 2 f))).re = ∑ σ, ‖conv φ f σ‖ ^ 2 :=
    (re_inner_convAdjL_convL φ _).trans (EuclideanSpace.norm_sq_eq _)
  have h2 : ‖(WithLp.toLp 2 f : EuclideanSpace ℂ G)‖ ^ 2 = ∑ σ, ‖f σ‖ ^ 2 := EuclideanSpace.norm_sq_eq _
  rw [h1, h2, div_mul_eq_mul_div, le_div_iff₀ hm'] at h
  linarith only [h]

end PermSpaces

end StrongKDesign
