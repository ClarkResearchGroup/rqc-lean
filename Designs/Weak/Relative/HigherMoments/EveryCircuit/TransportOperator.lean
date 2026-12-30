import Designs.Weak.Relative.HigherMoments.EveryCircuit.OperatorPowers

/-!
# Transport of a power through a projection: operators

The operator part of Lemma 3 of the proof for every fixed circuit. It is about projections and commuting nonnegative
operators on a finite-dimensional Hilbert space, and does not mention circuits.

In the application `P` is the average over a gate `{x, y}`, `X` the average over the blocks `M`, `D` and `R`, `E` that
over the merged block `M ∪ D` and `R`, `Q` that over `M \ x`, `D \ y`, the gate and `R`. The operators `V`, `W`, `U`
are the Casimir operators of `M ∪ R`, `M ∪ D ∪ R` and `T ∪ R`, where `T` is `M \ x` or the gate.

## Main result

* **`transport_of_bounds`**: from four comparisons with one fixed exponent `σ`, of any sign, the inequality
  `P X (L + V)^(θ σ) P ≤ (1 - r + K θ) (L + W)^(θ σ) E + (r + K θ) (L + U)^(θ σ) Q` for all `θ` in `[0, 1]`.
  For `θ → 0` the constants tend to those of `P X P ≤ (1 - r) E + r Q`.
* `transport_of_averages`: the same for products of commuting projections, in the form that the application needs.

**Proof.** Let `Y = L + V`, `Z = L + W`, `s = θ σ`, and `X P = E + G`. Then `E G = 0`, `G Q = G` and
`G* G ≤ r (1 - E)`. The left side is `(E + G)* Y^s (E + G)`.

1. *Merged part* (`merged_le`). By convexity of `θ ↦ x^θ`: `E Y^s E ≤ (1 + θ C) Z^s E`.
2. *Cross terms* (`cross_le`). `E Z^s G = 0`, so `E Y^s G = E (Y^s - Z^s) G`. The operator
   `(Y^s - Z^s) Y^(-s/2)` has a square of order `θ²`: at most `4 θ² Z^s (Z^(-σ) Y^σ + Z^σ Y^(-σ))`, so at most
   `8 C θ² Z^s` between two copies of `E`. The cross terms are at most `8 C θ Z^s E + θ G* Y^s G`.
3. *Split part* (`split_le`). `sum_conj_rpow_le` for `K₁ = r^(-1/2) G`, `K₂ = E`, `A₁ = Y^σ`, `A₂ = Z^σ`: the operator
   `r⁻¹ G* Y^σ G + Z^σ E` is at most `(5 C² / r) U^σ`. So `G* Y^s G ≤ r^(1-θ) (5 C²)^θ (L + U)^s Q - r Z^s E`. The last
   term lowers the weight of `E` from `1` to `1 - r`.
-/

noncomputable section

namespace Rqc

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {P X E Q G V W U A B T : H →L[ℂ] H} {L : ℝ}

namespace Transport

/-! ## Operators -/

omit [FiniteDimensional ℂ H] in
/-- Powers of `L + A` are nonnegative. -/
theorem shiftRpow_nonneg (hL : 0 < L) (hA : 0 ≤ A) (s : ℝ) : 0 ≤ shiftRpow L A s :=
  cfc_nonneg fun _ hv => Real.rpow_nonneg (add_nonneg hL.le (spectrum_nonneg_of_nonneg hA hv)) _

omit [FiniteDimensional ℂ H] in
/-- An inequality may be multiplied by a nonnegative operator that commutes with both sides. -/
theorem mul_le_mul_of_commute (hT : 0 ≤ T) (hA : Commute T A) (hB : Commute T B) (h : A ≤ B) : T * A ≤ T * B := by
  have h1 : 0 ≤ T * (B - A) := (hB.sub_right hA).mul_nonneg hT (sub_nonneg.2 h)
  rw [mul_sub] at h1
  exact sub_nonneg.1 h1

omit [FiniteDimensional ℂ H] in
/-- A power of `c (L + A)^σ`. -/
theorem smul_shiftRpow_rpow (hL : 0 < L) (hA : 0 ≤ A) {c : ℝ} (hc : 0 < c) (σ θ : ℝ) :
    (c • shiftRpow L A σ) ^ θ = c ^ θ • shiftRpow L A (θ * σ) := by
  have hpos : ∀ x ∈ spectrum ℝ A, 0 < L + x := fun x hx =>
    add_pos_of_pos_of_nonneg hL (spectrum_nonneg_of_nonneg hA hx)
  have hco : ∀ s : ℝ, ContinuousOn (fun x : ℝ => (L + x) ^ s) (spectrum ℝ A) := fun s => continuousOn_shift_rpow hL hA s
  have hAs : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA
  unfold shiftRpow
  rw [← cfc_const_mul c _ A (hco σ), ← cfc_const_mul (c ^ θ) _ A (hco (θ * σ)),
    CFC.cfc_rpow (fun x hx => mul_pos hc (Real.rpow_pos_of_pos (hpos x hx) _)) ((hco σ).const_mul c) hAs]
  refine cfc_congr fun x hx => ?_
  have h := hpos x hx
  change (c * (L + x) ^ σ) ^ θ = c ^ θ * (L + x) ^ (θ * σ)
  rw [Real.mul_rpow hc.le (Real.rpow_nonneg h.le _), ← Real.rpow_mul h.le, mul_comm σ θ]

/-- Two operators that commute with `V` and `W` are compared by their joint eigenvalues. -/
theorem le_of_joint_eigenvalues {S T : H →L[ℂ] H} (hV : 0 ≤ V) (hW : 0 ≤ W) (hVW : Commute V W) (hS : IsSelfAdjoint S)
    (hT : IsSelfAdjoint T) (hSV : Commute S V) (hSW : Commute S W) (hTV : Commute T V) (hTW : Commute T W)
    (h : ∀ (v w : ℝ) (ψ : H), 0 ≤ v → 0 ≤ w → V ψ = (v : ℂ) • ψ → W ψ = (w : ℂ) • ψ →
      ∃ a b : ℝ, S ψ = (a : ℂ) • ψ ∧ T ψ = (b : ℂ) • ψ ∧ a ≤ b) : S ≤ T := by
  refine le_of_joint_eigenvectors hS hT (IsSelfAdjoint.of_nonneg hV) (IsSelfAdjoint.of_nonneg hW) hVW hSV hSW hTV hTW
    fun v w ψ h0 h1 h2 => ?_
  obtain ⟨a, b, ha, hb, hab⟩ := h v w ψ (eigenvalue_nonneg_of_nonneg hV h0 h1) (eigenvalue_nonneg_of_nonneg hW h0 h2)
    h1 h2
  rw [re_inner_of_eigenvector ha, re_inner_of_eigenvector hb]
  exact mul_le_mul_of_nonneg_right hab (sq_nonneg _)

/-! ## The numbers -/

/-- For `y ≥ 1` and `θ` in `[0, 1]`, the distance of `y^θ` and `y^(-θ)` is at most `2 θ y`. -/
theorem sq_rpow_sub_le_of_one_le {y θ : ℝ} (hy : 1 ≤ y) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (y ^ θ - (y ^ θ)⁻¹) ^ 2 ≤ 4 * θ ^ 2 * y ^ 2 := by
  obtain ⟨z, hz⟩ : ∃ z, z = y ^ θ := ⟨_, rfl⟩
  have hz1 : 1 ≤ z := by
    rw [hz]
    exact Real.one_le_rpow hy h0
  have hz2 : z ≤ 1 + θ * (y - 1) := by
    have h := rpow_one_add_le_one_add_mul_self (s := y - 1) (by linarith only [hy]) h0 h1
    rwa [add_sub_cancel, ← hz] at h
  rw [← hz]
  have hz0 : 0 < z := one_pos.trans_le hz1
  have h2 : z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz1
  have h3 : 0 ≤ z - z⁻¹ := by linarith only [h2, hz1]
  have h4 : z - z⁻¹ ≤ 2 * θ * y := by
    have h5 : 1 - z⁻¹ ≤ z - 1 := by
      have h6 : (z - 1) - (1 - z⁻¹) = (z - 1) ^ 2 * z⁻¹ := by
        field_simp
      have h7 : 0 ≤ (z - 1) ^ 2 * z⁻¹ := mul_nonneg (sq_nonneg _) (inv_nonneg.2 hz0.le)
      linarith only [h6, h7]
    linarith only [h5, hz2, h0]
  calc (z - z⁻¹) ^ 2 ≤ (2 * θ * y) ^ 2 := pow_le_pow_left₀ h3 h4 2
    _ = _ := by ring

/-- `(x^θ - 1)² x^(-θ) ≤ 4 θ² (x + 1/x)` for `x > 0` and `θ` in `[0, 1]`. -/
theorem sq_rpow_sub_one_le {x θ : ℝ} (hx : 0 < x) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (x ^ θ - 1) ^ 2 * (x ^ θ)⁻¹ ≤ 4 * θ ^ 2 * (x + x⁻¹) := by
  -- the case `x ≥ 1`
  have key : ∀ x : ℝ, 1 ≤ x → (x ^ θ - 1) ^ 2 * (x ^ θ)⁻¹ ≤ 4 * θ ^ 2 * x := by
    intro x hx
    have hx0 : 0 < x := one_pos.trans_le hx
    have hs : 1 ≤ √x := Real.one_le_sqrt.2 hx
    have h := sq_rpow_sub_le_of_one_le hs h0 h1
    rw [Real.sq_sqrt hx0.le] at h
    have h2 : x ^ θ = (√x ^ θ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg x), mul_comm θ, Real.rpow_mul (Real.sqrt_nonneg x),
        Real.rpow_natCast, Real.sq_sqrt hx0.le]
    have h3 : 0 < √x ^ θ := Real.rpow_pos_of_pos (one_pos.trans_le hs) _
    rw [h2]
    refine (le_of_eq ?_).trans h
    field_simp
  rcases le_total 1 x with h | h
  · refine (key x h).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith only [inv_nonneg.2 hx.le]
  · have h2 := key x⁻¹ ((one_le_inv₀ hx).2 h)
    rw [Real.inv_rpow hx.le, inv_inv] at h2
    have h3 : 0 < x ^ θ := Real.rpow_pos_of_pos hx _
    have h4 : (x ^ θ - 1) ^ 2 * (x ^ θ)⁻¹ = ((x ^ θ)⁻¹ - 1) ^ 2 * x ^ θ := by
      field_simp
      ring
    rw [h4]
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith only [hx]

/-! ## The three parts of the left side -/

/-- The powers of two commuting operators: `Y^(θ σ) ≤ (1 - θ) Z^(θ σ) + θ Z^(θ σ - σ) Y^σ`. -/
theorem shiftRpow_le_convex (hL : 0 < L) (hV : 0 ≤ V) (hW : 0 ≤ W) (cVW : Commute V W) (σ : ℝ) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) :
    shiftRpow L V (θ * σ) ≤ (1 - θ) • shiftRpow L W (θ * σ) + θ • (shiftRpow L W (θ * σ - σ) * shiftRpow L V σ) := by
  have cV : ∀ s, Commute (shiftRpow L V s) V := fun s => (commute_shiftRpow (Commute.refl V) s).symm
  have cW : ∀ s, Commute (shiftRpow L W s) W := fun s => (commute_shiftRpow (Commute.refl W) s).symm
  have cV' : ∀ s, Commute (shiftRpow L V s) W := fun s => (commute_shiftRpow cVW.symm s).symm
  have cW' : ∀ s, Commute (shiftRpow L W s) V := fun s => (commute_shiftRpow cVW s).symm
  refine le_of_joint_eigenvalues hV hW cVW (isSelfAdjoint_shiftRpow V _)
    (((IsSelfAdjoint.all _).smul (isSelfAdjoint_shiftRpow W _)).add ((IsSelfAdjoint.all _).smul
      (((isSelfAdjoint_shiftRpow W _).commute_iff (isSelfAdjoint_shiftRpow V _)).1
        (commute_shiftRpow_shiftRpow cVW.symm _ _))))
    (cV _) (cV' _) (((cW' _).smul_left _).add_left (((cW' _).mul_left (cV _)).smul_left _))
    (((cW _).smul_left _).add_left (((cW _).mul_left (cV' _)).smul_left _)) fun v w ψ hv hw hvψ hwψ => ?_
  have hy : 0 < L + v := add_pos_of_pos_of_nonneg hL hv
  have hz : 0 < L + w := add_pos_of_pos_of_nonneg hL hw
  refine ⟨(L + v) ^ (θ * σ), (1 - θ) * (L + w) ^ (θ * σ) + θ * ((L + w) ^ (θ * σ - σ) * (L + v) ^ σ),
    shiftRpow_apply_of_eigenvector hL hV hvψ _, ?_, ?_⟩
  · rw [real_smul_clm_eq, real_smul_clm_eq, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, mul_apply_eq_comp,
      shiftRpow_apply_of_eigenvector hL hV hvψ, map_smul, shiftRpow_apply_of_eigenvector hL hW hwψ,
      shiftRpow_apply_of_eigenvector hL hW hwψ, smul_smul, smul_smul, smul_smul, ← add_smul]
    congr 1
    push_cast
    ring
  · have h := Real.geom_mean_le_arith_mean2_weighted h0 (sub_nonneg.2 h1)
      (div_pos (Real.rpow_pos_of_pos hy σ) (Real.rpow_pos_of_pos hz σ)).le zero_le_one (by ring : θ + (1 - θ) = 1)
    rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg hz.le _),
      ← Real.rpow_mul hy.le, ← Real.rpow_mul hz.le, mul_comm σ θ, div_le_iff₀ (Real.rpow_pos_of_pos hz _)] at h
    rw [Real.rpow_sub hz]
    refine h.trans_eq ?_
    ring

/-- The square of `(Y^(θ σ) - Z^(θ σ)) Y^(-θ σ / 2)` is of order `θ²`. -/
theorem sq_diff_le (hL : 0 < L) (hV : 0 ≤ V) (hW : 0 ≤ W) (cVW : Commute V W) (σ : ℝ) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) :
    (shiftRpow L V (θ * σ) - shiftRpow L W (θ * σ)) * shiftRpow L V (-(θ * σ / 2)) *
        ((shiftRpow L V (θ * σ) - shiftRpow L W (θ * σ)) * shiftRpow L V (-(θ * σ / 2))) ≤
      (4 * θ ^ 2) • (shiftRpow L W (θ * σ - σ) * shiftRpow L V σ + shiftRpow L W (θ * σ + σ) * shiftRpow L V (-σ)) := by
  have cV : ∀ s, Commute (shiftRpow L V s) V := fun s => (commute_shiftRpow (Commute.refl V) s).symm
  have cW : ∀ s, Commute (shiftRpow L W s) W := fun s => (commute_shiftRpow (Commute.refl W) s).symm
  have cV' : ∀ s, Commute (shiftRpow L V s) W := fun s => (commute_shiftRpow cVW.symm s).symm
  have cW' : ∀ s, Commute (shiftRpow L W s) V := fun s => (commute_shiftRpow cVW s).symm
  have sV : ∀ s, IsSelfAdjoint (shiftRpow L V s) := isSelfAdjoint_shiftRpow V
  have sW : ∀ s, IsSelfAdjoint (shiftRpow L W s) := isSelfAdjoint_shiftRpow W
  have cWV : ∀ s s', Commute (shiftRpow L W s) (shiftRpow L V s') := commute_shiftRpow_shiftRpow cVW.symm
  have hD : IsSelfAdjoint ((shiftRpow L V (θ * σ) - shiftRpow L W (θ * σ)) * shiftRpow L V (-(θ * σ / 2))) :=
    (((sV _).sub (sW _)).commute_iff (sV _)).1
      ((commute_shiftRpow_shiftRpow (Commute.refl V) _ _).sub_left (cWV _ _))
  have hDV := ((cV (θ * σ)).sub_left (cW' (θ * σ))).mul_left (cV (-(θ * σ / 2)))
  have hDW := ((cV' (θ * σ)).sub_left (cW (θ * σ))).mul_left (cV' (-(θ * σ / 2)))
  refine le_of_joint_eigenvalues hV hW cVW ((hD.commute_iff hD).1 (Commute.refl _))
    ((IsSelfAdjoint.all _).smul ((((sW _).commute_iff (sV _)).1 (cWV _ _)).add (((sW _).commute_iff (sV _)).1
      (cWV _ _)))) (hDV.mul_left hDV) (hDW.mul_left hDW)
    ((((cW' _).mul_left (cV _)).add_left ((cW' _).mul_left (cV _))).smul_left _)
    ((((cW _).mul_left (cV' _)).add_left ((cW _).mul_left (cV' _))).smul_left _) fun v w ψ hv hw hvψ hwψ => ?_
  have hy : 0 < L + v := add_pos_of_pos_of_nonneg hL hv
  have hz : 0 < L + w := add_pos_of_pos_of_nonneg hL hw
  have hDψ : ((shiftRpow L V (θ * σ) - shiftRpow L W (θ * σ)) * shiftRpow L V (-(θ * σ / 2))) ψ =
      ((((L + v) ^ (θ * σ) - (L + w) ^ (θ * σ)) * (L + v) ^ (-(θ * σ / 2)) : ℝ) : ℂ) • ψ := by
    rw [mul_apply_eq_comp, shiftRpow_apply_of_eigenvector hL hV hvψ, map_smul, _root_.sub_apply,
      shiftRpow_apply_of_eigenvector hL hV hvψ, shiftRpow_apply_of_eigenvector hL hW hwψ, ← sub_smul, smul_smul]
    congr 1
    push_cast
    ring
  refine ⟨(((L + v) ^ (θ * σ) - (L + w) ^ (θ * σ)) * (L + v) ^ (-(θ * σ / 2))) *
      (((L + v) ^ (θ * σ) - (L + w) ^ (θ * σ)) * (L + v) ^ (-(θ * σ / 2))),
    4 * θ ^ 2 * ((L + w) ^ (θ * σ - σ) * (L + v) ^ σ + (L + w) ^ (θ * σ + σ) * (L + v) ^ (-σ)), ?_, ?_, ?_⟩
  · rw [mul_apply_eq_comp, hDψ, map_smul, hDψ, smul_smul, ← Complex.ofReal_mul]
  · rw [real_smul_clm_eq, _root_.smul_apply, _root_.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      shiftRpow_apply_of_eigenvector hL hV hvψ, shiftRpow_apply_of_eigenvector hL hV hvψ, map_smul, map_smul,
      shiftRpow_apply_of_eigenvector hL hW hwψ, shiftRpow_apply_of_eigenvector hL hW hwψ, smul_smul, smul_smul,
      ← add_smul, smul_smul]
    congr 1
    push_cast
    ring
  · -- everything in terms of `a = Y^σ`, `b = Z^σ` and `x = a / b`
    have ha : 0 < (L + v) ^ σ := Real.rpow_pos_of_pos hy _
    have hb : 0 < (L + w) ^ σ := Real.rpow_pos_of_pos hz _
    have hzs : 0 < (L + w) ^ (θ * σ) := Real.rpow_pos_of_pos hz _
    have hys : 0 < (L + v) ^ (θ * σ) := Real.rpow_pos_of_pos hy _
    have h := sq_rpow_sub_one_le (div_pos ha hb) h0 h1
    rw [Real.div_rpow ha.le hb.le, ← Real.rpow_mul hy.le, ← Real.rpow_mul hz.le, mul_comm σ θ] at h
    have h2 := mul_le_mul_of_nonneg_left h hzs.le
    have h3 : (L + v) ^ (-(θ * σ / 2)) * (L + v) ^ (-(θ * σ / 2)) = ((L + v) ^ (θ * σ))⁻¹ := by
      rw [← Real.rpow_add hy, ← Real.rpow_neg hy.le]
      congr 1
      ring
    rw [Real.rpow_sub hz, Real.rpow_add hz, Real.rpow_neg hy.le σ, mul_mul_mul_comm, h3]
    refine (le_of_eq ?_).trans (h2.trans (le_of_eq ?_))
    · field_simp
    · field_simp

/-- **The merged part.** -/
theorem merged_le (hL : 0 < L) (hE : IsStarProjection E) (hV : 0 ≤ V) (hW : 0 ≤ W) (cWV : Commute W V)
    (cWE : Commute W E) {C σ : ℝ} (hpos : E * shiftRpow L V σ * E ≤ C • (shiftRpow L W σ * E)) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) :
    E * shiftRpow L V (θ * σ) * E ≤ (1 - θ + θ * C) • (shiftRpow L W (θ * σ) * E) := by
  have hEE : E * E = E := hE.isIdempotentElem.eq
  have cE : ∀ s, Commute (shiftRpow L W s) E := fun s => (commute_shiftRpow cWE.symm s).symm
  have cV : ∀ s s', Commute (shiftRpow L W s) (shiftRpow L V s') := commute_shiftRpow_shiftRpow cWV
  have h2 := hE.isSelfAdjoint.conjugate_le_conjugate (shiftRpow_le_convex hL hV hW cWV.symm σ h0 h1)
  have h3 := mul_le_mul_of_commute (shiftRpow_nonneg hL hW (θ * σ - σ))
    (((cE _).mul_right (cV _ σ)).mul_right (cE _))
    (((commute_shiftRpow_shiftRpow (Commute.refl W) _ σ).mul_right (cE _)).smul_right C) hpos
  rw [mul_smul_comm, ← mul_assoc (shiftRpow L W (θ * σ - σ)) (shiftRpow L W σ) E, ← shiftRpow_add hL hW,
    sub_add_cancel] at h3
  have e1 : E * ((1 - θ) • shiftRpow L W (θ * σ) + θ • (shiftRpow L W (θ * σ - σ) * shiftRpow L V σ)) * E =
      (1 - θ) • (shiftRpow L W (θ * σ) * E) + θ • (shiftRpow L W (θ * σ - σ) * (E * shiftRpow L V σ * E)) := by
    rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← (cE (θ * σ)).eq,
      mul_assoc _ E E, hEE, ← mul_assoc E, ← (cE (θ * σ - σ)).eq]
    simp only [mul_assoc]
  rw [e1] at h2
  refine h2.trans ((add_le_add_right (smul_le_smul_of_nonneg_left h3 h0) _).trans_eq ?_)
  module

/-- **The cross terms.** They are of order `θ`, because `E Z^s G = 0`. -/
theorem cross_le (hL : 0 < L) (hE : IsStarProjection E) (hV : 0 ≤ V) (hW : 0 ≤ W) (cWV : Commute W V)
    (cWE : Commute W E) (hEG : E * G = 0) {C σ : ℝ}
    (hpos : E * shiftRpow L V σ * E ≤ C • (shiftRpow L W σ * E))
    (hneg : E * shiftRpow L V (-σ) * E ≤ C • (shiftRpow L W (-σ) * E)) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    E * shiftRpow L V (θ * σ) * G + star G * shiftRpow L V (θ * σ) * E ≤
      (8 * C * θ) • (shiftRpow L W (θ * σ) * E) + θ • (star G * shiftRpow L V (θ * σ) * G) := by
  have hEs : star E = E := hE.isSelfAdjoint.star_eq
  have hGE : star G * E = 0 := by
    have h := congrArg star hEG
    rwa [star_mul, hEs, star_zero] at h
  rcases h0.eq_or_lt with rfl | hθ
  · rw [zero_mul, shiftRpow_zero hV, mul_one, mul_one, hEG, hGE, mul_zero, zero_smul, zero_smul]
  have cE : ∀ s, Commute (shiftRpow L W s) E := fun s => (commute_shiftRpow cWE.symm s).symm
  have cV : ∀ s s', Commute (shiftRpow L W s) (shiftRpow L V s') := commute_shiftRpow_shiftRpow cWV
  -- the square of the difference between two copies of `E`
  have h2 := hE.isSelfAdjoint.conjugate_le_conjugate (sq_diff_le hL hV hW cWV.symm σ h0 h1)
  have h3 : ∀ s, E * shiftRpow L V s * E ≤ C • (shiftRpow L W s * E) →
      shiftRpow L W (θ * σ - s) * (E * shiftRpow L V s * E) ≤ C • (shiftRpow L W (θ * σ) * E) := fun s hs => by
    have h := mul_le_mul_of_commute (shiftRpow_nonneg hL hW (θ * σ - s)) (((cE _).mul_right (cV _ s)).mul_right (cE _))
      (((commute_shiftRpow_shiftRpow (Commute.refl W) _ s).mul_right (cE _)).smul_right C) hs
    rwa [mul_smul_comm, ← mul_assoc (shiftRpow L W (θ * σ - s)) (shiftRpow L W s) E, ← shiftRpow_add hL hW,
      sub_add_cancel] at h
  have h4 := h3 σ hpos
  have h5 := h3 (-σ) hneg
  rw [sub_neg_eq_add] at h5
  have e1 : E * ((4 * θ ^ 2) • (shiftRpow L W (θ * σ - σ) * shiftRpow L V σ +
      shiftRpow L W (θ * σ + σ) * shiftRpow L V (-σ))) * E =
      (4 * θ ^ 2) • (shiftRpow L W (θ * σ - σ) * (E * shiftRpow L V σ * E) +
        shiftRpow L W (θ * σ + σ) * (E * shiftRpow L V (-σ) * E)) := by
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, ← mul_assoc E, ← mul_assoc E, ← (cE (θ * σ - σ)).eq,
      ← (cE (θ * σ + σ)).eq]
    simp only [mul_assoc]
  rw [e1] at h2
  have h6 := h2.trans (smul_le_smul_of_nonneg_left (add_le_add h4 h5) (by positivity : (0 : ℝ) ≤ 4 * θ ^ 2))
  -- names for the operators
  obtain ⟨y, hy⟩ : ∃ y, y = shiftRpow L V (θ * σ) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = shiftRpow L W (θ * σ) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = shiftRpow L V (θ * σ / 2) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = shiftRpow L V (-(θ * σ / 2)) := ⟨_, rfl⟩
  have hhh : h * h = y := by
    rw [hh, hy, ← shiftRpow_add hL hV, add_halves]
  have hgh : g * h = 1 := by
    rw [hg, hh, ← shiftRpow_add hL hV, neg_add_cancel, shiftRpow_zero hV]
  have hhg : h * g = 1 := by
    rw [hg, hh, ← shiftRpow_add hL hV, add_neg_cancel, shiftRpow_zero hV]
  have hhs : star h = h := by
    rw [hh]
    exact (isSelfAdjoint_shiftRpow V _).star_eq
  have hgs : star g = g := by
    rw [hg]
    exact (isSelfAdjoint_shiftRpow V _).star_eq
  have hys : star y = y := by
    rw [hy]
    exact (isSelfAdjoint_shiftRpow V _).star_eq
  have hzs : star z = z := by
    rw [hz]
    exact (isSelfAdjoint_shiftRpow W _).star_eq
  have hgc : g * (y - z) = (y - z) * g := by
    rw [hg, hy, hz]
    exact ((commute_shiftRpow_shiftRpow (Commute.refl V) _ _).sub_right (cV _ _).symm).eq
  have hEz : E * z = z * E := by
    rw [hz]
    exact (cE _).symm.eq
  rw [← hy, ← hz, ← hg] at h6
  rw [← hy, ← hz]
  -- the square of `D E - θ h G`, where `D = (y - z) g`
  have h7 : 0 ≤ star ((y - z) * g * E - θ • (h * G)) * ((y - z) * g * E - θ • (h * G)) := star_mul_self_nonneg _
  have e2 : star ((y - z) * g * E) = E * ((y - z) * g) := by
    rw [star_mul, star_mul, star_sub, hEs, hgs, hys, hzs, hgc]
  have e3 : star (h * G) = star G * h := by
    rw [star_mul, hhs]
  have e4 : E * ((y - z) * g) * (h * G) = E * y * G := by
    have : E * z * G = 0 := by rw [hEz, mul_assoc, hEG, mul_zero]
    calc E * ((y - z) * g) * (h * G) = E * (y - z) * (g * h) * G := by simp only [mul_assoc]
      _ = E * y * G - E * z * G := by rw [hgh, mul_one, mul_sub, sub_mul]
      _ = _ := by rw [this, sub_zero]
  have e5 : star G * h * ((y - z) * g * E) = star G * y * E := by
    have : star G * z * E = 0 := by rw [mul_assoc, ← hEz, ← mul_assoc, hGE, zero_mul]
    calc star G * h * ((y - z) * g * E) = star G * (h * g) * (y - z) * E := by
          rw [← hgc]
          simp only [mul_assoc]
      _ = star G * y * E - star G * z * E := by rw [hhg, mul_one, mul_sub, sub_mul]
      _ = _ := by rw [this, sub_zero]
  have e6 : star G * h * (h * G) = star G * y * G := by
    rw [← hhh]
    simp only [mul_assoc]
  have e7 : E * ((y - z) * g) * ((y - z) * g * E) = E * ((y - z) * g * ((y - z) * g)) * E := by
    simp only [mul_assoc]
  rw [star_sub, star_smul, star_trivial θ, e2, e3, sub_mul, mul_sub, mul_sub, mul_smul_comm, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, e4, e5, e6, e7] at h7
  have h8 := smul_nonneg (inv_nonneg.2 hθ.le) (add_nonneg h7 (sub_nonneg.2 h6))
  rw [← sub_nonneg]
  refine h8.trans_eq ?_
  match_scalars <;> field_simp <;> ring

omit [FiniteDimensional ℂ H] in
/-- The square of the part of `X P` off the merged range. -/
theorem star_mul_self_le {r : ℝ} (hE : IsStarProjection E) (hG : G * (1 - E) = G) (hn : ‖G‖ ^ 2 ≤ r) :
    star G * G ≤ r • (1 - E) := by
  have h1 : star G * G ≤ r • (1 : H →L[ℂ] H) := by
    refine (CStarAlgebra.star_mul_le_algebraMap_norm_sq G).trans ?_
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_le_smul_of_nonneg_right hn zero_le_one
  have h2 := hE.one_sub.isSelfAdjoint.conjugate_le_conjugate h1
  have h3 : (1 - E) * star G = star G := by
    have h := congrArg star hG
    rwa [star_mul, hE.one_sub.isSelfAdjoint.star_eq] at h
  rwa [← mul_assoc, h3, mul_assoc, hG, mul_smul_comm, smul_mul_assoc, mul_one, hE.one_sub.isIdempotentElem.eq] at h2

omit [FiniteDimensional ℂ H] in
/-- **The split part**, by Hansen's inequality. The term with `E` on the left side is what keeps the sum of the weights
at one. -/
theorem split_le (hL : 0 < L) (hE : IsStarProjection E) (hQ : IsStarProjection Q) (hEQ : E * Q = E) (hGQ : G * Q = G)
    (hG : G * (1 - E) = G) (hV : 0 ≤ V) (hW : 0 ≤ W) (hU : 0 ≤ U) (cQU : Commute Q U) (cWE : Commute W E)
    {r K σ : ℝ} (hr0 : 0 ≤ r) (hK : 0 < K) (hn : ‖G‖ ^ 2 ≤ r)
    (hle : star G * shiftRpow L V σ * G + r • (shiftRpow L W σ * E) ≤ K • (shiftRpow L U σ * Q)) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) :
    star G * shiftRpow L V (θ * σ) * G + r • (shiftRpow L W (θ * σ) * E) ≤
      (r + K * θ) • (shiftRpow L U (θ * σ) * Q) := by
  have cQ : ∀ s, Commute (shiftRpow L U s) Q := fun s => (commute_shiftRpow cQU s).symm
  have cE : ∀ s, Commute (shiftRpow L W s) E := fun s => (commute_shiftRpow cWE.symm s).symm
  have hEs : star E = E := hE.isSelfAdjoint.star_eq
  have hQs : star Q = Q := hQ.isSelfAdjoint.star_eq
  have hEE : E * E = E := hE.isIdempotentElem.eq
  have hQQ : Q * Q = Q := hQ.isIdempotentElem.eq
  have hQE : Q * E = E := by
    have h := congrArg star hEQ
    rwa [star_mul, hEs, hQs] at h
  have hQG : Q * star G = star G := by
    have h := congrArg star hGQ
    rwa [star_mul, hQs] at h
  have huQ : ∀ s, 0 ≤ shiftRpow L U s * Q := fun s => (cQ s).mul_nonneg (shiftRpow_nonneg hL hU s) hQ.nonneg
  rcases hr0.eq_or_lt with rfl | hr
  · have hG0 : G = 0 := by
      have h := le_antisymm hn (sq_nonneg _)
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
    rw [hG0, mul_zero, zero_smul, add_zero, zero_add]
    exact smul_nonneg (mul_nonneg hK.le h0) (huQ _)
  obtain ⟨c, hc⟩ : ∃ c, c = (√r)⁻¹ := ⟨_, rfl⟩
  have hcc : c * c = r⁻¹ := by
    rw [hc, ← mul_inv, Real.mul_self_sqrt hr0]
  have hstar : ∀ B : H →L[ℂ] H, star (c • G) * B * (c • G) = r⁻¹ • (star G * B * G) := fun B => by
    rw [star_smul, star_trivial c, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hcc]
  have hsum : star (c • G) * (c • G) + star E * E ≤ 1 := by
    have h := hstar 1
    rw [mul_one, mul_one] at h
    rw [h, hEs, hEE]
    have h2 := smul_le_smul_of_nonneg_left (star_mul_self_le hE hG hn) (inv_nonneg.2 hr0)
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at h2
    calc _ ≤ (1 - E) + E := add_le_add_left h2 E
      _ = 1 := sub_add_cancel 1 E
  have hEz : ∀ s, star E * shiftRpow L W s * E = shiftRpow L W s * E := fun s => by
    rw [hEs, ← (cE s).eq, mul_assoc, hEE]
  have hH := sum_conj_rpow_le (shiftRpow_nonneg hL hV σ) (shiftRpow_nonneg hL hW σ) hsum h0 h1
  rw [rpow_shiftRpow hL hV, rpow_shiftRpow hL hW, hstar, hstar, hEz, hEz, mul_comm σ θ] at hH
  -- the bound for the exponent `σ`
  have hb : r⁻¹ • (star G * shiftRpow L V σ * G) + shiftRpow L W σ * E ≤ (K / r) • shiftRpow L U σ := by
    have h2 := smul_le_smul_of_nonneg_left hle (inv_nonneg.2 hr0)
    rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, inv_mul_eq_div] at h2
    refine h2.trans (smul_le_smul_of_nonneg_left ?_ (div_pos hK hr).le)
    have h3 : 0 ≤ shiftRpow L U σ * (1 - Q) :=
      ((Commute.one_right _).sub_right (cQ σ)).mul_nonneg (shiftRpow_nonneg hL hU σ) hQ.one_sub.nonneg
    rw [mul_sub, mul_one] at h3
    exact sub_nonneg.1 h3
  have h4 := hH.trans (CFC.rpow_le_rpow (Set.mem_Icc.2 ⟨h0, h1⟩) hb)
  rw [smul_shiftRpow_rpow hL hU (div_pos hK hr)] at h4
  -- the range of `Q`
  have h5 := hQ.isSelfAdjoint.conjugate_le_conjugate h4
  have e1 : Q * (r⁻¹ • (star G * shiftRpow L V (θ * σ) * G) + shiftRpow L W (θ * σ) * E) * Q =
      r⁻¹ • (star G * shiftRpow L V (θ * σ) * G) + shiftRpow L W (θ * σ) * E := by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc Q, ← mul_assoc Q (star G), hQG,
      mul_assoc _ G Q, hGQ, (cE (θ * σ)).eq, ← mul_assoc Q, hQE, ← (cE (θ * σ)).eq, mul_assoc _ E Q, hEQ]
  have e2 : Q * ((K / r) ^ θ • shiftRpow L U (θ * σ)) * Q = (K / r) ^ θ • (shiftRpow L U (θ * σ) * Q) := by
    rw [mul_smul_comm, smul_mul_assoc, ← (cQ (θ * σ)).eq, mul_assoc, hQQ]
  rw [e1, e2] at h5
  have h6 := smul_le_smul_of_nonneg_left h5 hr0
  rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul] at h6
  refine h6.trans (smul_le_smul_of_nonneg_right ?_ (huQ _))
  have h7 := rpow_one_add_le_one_add_mul_self (s := K / r - 1) (by linarith only [div_pos hK hr]) h0 h1
  rw [add_sub_cancel] at h7
  calc r * (K / r) ^ θ ≤ r * (1 + θ * (K / r - 1)) := mul_le_mul_of_nonneg_left h7 hr0
    _ = r + K * θ - r * θ := by
      field_simp
      ring
    _ ≤ r + K * θ := sub_le_self _ (mul_nonneg hr0 h0)

/-! ## Projections that absorb each other -/

section Absorb

variable {p p' m d r e f m' d' b c v u x : H →L[ℂ] H}

omit [FiniteDimensional ℂ H] in
/-- If `p` absorbs `p'` on one side, then also on the other. -/
theorem mul_eq_of_mul_eq (hp : IsStarProjection p) (hp' : IsStarProjection p') (h : p * p' = p) : p' * p = p := by
  have h2 := congrArg star h
  rwa [star_mul, hp.isSelfAdjoint.star_eq, hp'.isSelfAdjoint.star_eq] at h2

omit [FiniteDimensional ℂ H] in
/-- A projection that absorbs another one is smaller. -/
theorem le_of_mul_eq (hp : IsStarProjection p) (hp' : IsStarProjection p') (h : p * p' = p) : p ≤ p' := by
  have h1 := mul_eq_of_mul_eq hp hp' h
  have h3 : 0 ≤ star (p' - p) * (p' - p) := star_mul_self_nonneg _
  rw [star_sub, hp.isSelfAdjoint.star_eq, hp'.isSelfAdjoint.star_eq, sub_mul, mul_sub, mul_sub, h, h1,
    hp.isIdempotentElem.eq, hp'.isIdempotentElem.eq, sub_self, sub_zero] at h3
  exact sub_nonneg.1 h3

omit [FiniteDimensional ℂ H] in
/-- The product of three commuting projections is a projection. -/
theorem isStarProjection_mul_three (ha : IsStarProjection p) (hb : IsStarProjection b) (hc : IsStarProjection c)
    (hab : Commute p b) (hac : Commute p c) (hbc : Commute b c) : IsStarProjection (p * b * c) :=
  (ha.mul hb hab).mul hc (hac.mul_left hbc)

omit [FiniteDimensional ℂ H] in
/-- A bound for `P` on the vectors that `m` and `d` fix and `f` maps to zero is a bound for the norm of
`X P (1 - E)`. -/
theorem norm_sq_mul_le_of_forall (hP : IsStarProjection P) (hX : IsStarProjection X) (hE : IsStarProjection E)
    (hEP : E * P = E) (hEX : E * X = E) (hmX : m * X = X) (hdX : d * X = X) (hmE : m * E = E) (hdE : d * E = E)
    (hfX : f * X = E) (hfE : f * E = E) {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ w : H, m w = w → d w = w → f w = 0 → ‖P w‖ ^ 2 ≤ k * ‖w‖ ^ 2) : ‖X * P * (1 - E)‖ ^ 2 ≤ k := by
  have hPE := mul_eq_of_mul_eq hE hP hEP
  have hXE := mul_eq_of_mul_eq hE hX hEX
  -- the adjoint is the gate after the projection `X - E`
  have hadj : star (X * P * (1 - E)) = P * (X - E) := by
    rw [star_mul, star_mul, hE.one_sub.isSelfAdjoint.star_eq, hP.isSelfAdjoint.star_eq, hX.isSelfAdjoint.star_eq,
      sub_mul, one_mul, ← mul_assoc E, hEP, hEX, mul_sub, hPE]
  have hXEp : IsStarProjection (X - E) := by
    refine ⟨?_, hX.isSelfAdjoint.sub hE.isSelfAdjoint⟩
    rw [IsIdempotentElem, sub_mul, mul_sub, mul_sub, hX.isIdempotentElem.eq, hE.isIdempotentElem.eq, hXE, hEX, sub_self,
      sub_zero]
  have hm : m * (X - E) = X - E := by rw [mul_sub, hmX, hmE]
  have hd : d * (X - E) = X - E := by rw [mul_sub, hdX, hdE]
  have hf : f * (X - E) = 0 := by rw [mul_sub, hfX, hfE, sub_self]
  have hop : ‖P * (X - E)‖ ≤ √k := ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y => by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg y))
    rw [mul_pow, Real.sq_sqrt hk]
    refine (h ((X - E) y) (DFunLike.congr_fun hm y) (DFunLike.congr_fun hd y) (DFunLike.congr_fun hf y)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_of_isStarProjection hXEp y) 2) hk
  rw [← norm_star, hadj]
  exact (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans_eq (Real.sq_sqrt hk)

omit [FiniteDimensional ℂ H] in
/-- `norm_sq_mul_le_of_forall` for averages: `m`, `d`, `r` over the blocks `M`, `D`, `R`, `e` over the gate and `f` over
`M ∪ D`. -/
theorem norm_sq_mul_le_of_blocks (hm : IsStarProjection m) (hd : IsStarProjection d) (hr : IsStarProjection r)
    (he : IsStarProjection e) (hf : IsStarProjection f) (cmd : Commute m d) (cmr : Commute m r) (cdr : Commute d r)
    (cfr : Commute f r) (cer : Commute e r) (hfm : f * m = f) (hfd : f * d = f) (hfe : f * e = f) {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ w : H, m w = w → d w = w → f w = 0 → ‖e w‖ ^ 2 ≤ k * ‖w‖ ^ 2) :
    ‖m * d * r * e * (1 - f * r)‖ ^ 2 ≤ k := by
  have hrr : r * r = r := hr.isIdempotentElem.eq
  have hfr : ∀ {z : H →L[ℂ] H}, Commute z r → f * z = f → f * r * z = f * r := fun {z} hz h => by
    rw [mul_assoc, ← hz.eq, ← mul_assoc, h]
  have hE := hf.mul hr cfr
  refine norm_sq_mul_le_of_forall he (isStarProjection_mul_three hm hd hr cmd cmr cdr) hE (hfr cer hfe)
    (by rw [← mul_assoc, ← mul_assoc, hfr cmr hfm, hfr cdr hfd, mul_assoc, hrr]) ?_ ?_
    (mul_eq_of_mul_eq hE hm (hfr cmr hfm)) (mul_eq_of_mul_eq hE hd (hfr cdr hfd)) ?_ ?_ hk h
  · rw [← mul_assoc, ← mul_assoc, hm.isIdempotentElem.eq]
  · rw [← mul_assoc, ← mul_assoc, ← cmd.eq, mul_assoc m, hd.isIdempotentElem.eq]
  · rw [← mul_assoc, ← mul_assoc, hfm, hfd]
  · rw [← mul_assoc, hf.isIdempotentElem.eq]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
/-- A product of three averages absorbs what one of the first two absorbs. -/
theorem three_mul_eq (cpb : Commute p b) (hx : Commute x r) (h : p * x = p ∨ b * x = b) :
    p * b * r * x = p * b * r := by
  rw [mul_assoc, ← hx.eq, ← mul_assoc]
  rcases h with h | h
  · rw [cpb.eq, mul_assoc b, h]
  · rw [mul_assoc p, h]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
/-- If `x` absorbs four operators, then it absorbs their product. -/
theorem mul_four_eq (h1 : x * m' = x) (h2 : x * e = x) (h3 : x * d' = x) (h4 : x * r = x) :
    x * (m' * e * d' * r) = x := by
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, h1, h2, h3, h4]

omit [FiniteDimensional ℂ H] in
/-- In a bound with a power `u` and a projection, the projection and the constant may be enlarged. -/
theorem smul_mul_le_trans (hu : 0 ≤ u) {k k' : ℝ} (hk : 0 ≤ k) (hkk : k ≤ k') (cp : Commute u p) (cp' : Commute u p')
    (hp' : 0 ≤ p') (hpp : p ≤ p') (h : x ≤ k • (u * p)) : x ≤ k' • (u * p') :=
  h.trans ((smul_le_smul_of_nonneg_left (mul_le_mul_of_commute hu cp cp' hpp) hk).trans
    (smul_le_smul_of_nonneg_right hkk (cp'.mul_nonneg hu hp')))

omit [FiniteDimensional ℂ H] in
/-- The comparison without a merge, before the gate. `p` and `b` are the averages over the parts `M \ S` and `S` of `M`,
and `u` is the comparison of `S` with `R`. -/
theorem split_before_gate_le (hd : IsStarProjection d) (hp : IsStarProjection p) (hb : IsStarProjection b)
    (hr : IsStarProjection r) (hm' : IsStarProjection m') (hd' : IsStarProjection d') (cdm : Commute d m)
    (cdr : Commute d r) (cdp : Commute d p) (cdb : Commute d b) (cpb : Commute p b) (cpr : Commute p r)
    (cbr : Commute b r) (cmd : Commute m' d') (cmr : Commute m' r) (cdr' : Commute d' r) (cvm : Commute v m)
    (cvr : Commute v r) (cvd : Commute v d) (cud : Commute u d) (cup : Commute u p) (cub : Commute u b)
    (cur : Commute u r) (cum : Commute u m') (cud' : Commute u d') (hu : 0 ≤ u) (habs : p * b * r * m' = p * b * r)
    (hdd : d * d' = d) {k : ℝ} (hk : 0 ≤ k) (h : v * (m * r) ≤ k • (u * (p * b * r))) :
    m * d * r * v ≤ k • (u * (m' * d' * r)) := by
  have hq := isStarProjection_mul_three hp hb hr cpb cpr cbr
  have cdq : Commute d (p * b * r) := (cdp.mul_right cdb).mul_right cdr
  have cuq : Commute u (p * b * r) := (cup.mul_right cub).mul_right cur
  have h1 := mul_le_mul_of_commute hd.nonneg (cvd.symm.mul_right (cdm.mul_right cdr))
    ((cud.symm.mul_right cdq).smul_right k) h
  have e1 : m * d * r * v = d * (v * (m * r)) := by
    rw [(cvm.mul_right cvr).eq, ← cdm.eq]
    simp only [mul_assoc]
  have hrr : p * b * r * r = p * b * r := by rw [mul_assoc, hr.isIdempotentElem.eq]
  rw [e1]
  refine h1.trans ?_
  rw [mul_smul_comm, ← mul_assoc, ← cud.eq, mul_assoc]
  refine smul_le_smul_of_nonneg_left ?_ hk
  have habs' : d * (p * b * r) * (m' * d' * r) = d * (p * b * r) := by
    obtain ⟨g, hg⟩ : ∃ g, g = p * b * r := ⟨_, rfl⟩
    rw [← hg] at habs hrr cdq ⊢
    calc d * g * (m' * d' * r) = d * (g * m') * d' * r := by simp only [mul_assoc]
      _ = g * (d * d') * r := by
        rw [habs, cdq.eq]
        simp only [mul_assoc]
      _ = d * (g * r) := by rw [hdd, ← cdq.eq, mul_assoc]
      _ = _ := by rw [hrr]
  exact mul_le_mul_of_commute hu (cud.mul_right cuq) ((cum.mul_right cud').mul_right cur)
    (le_of_mul_eq (hd.mul hq cdq) (isStarProjection_mul_three hm' hd' hr cmd cmr cdr') habs')

omit [FiniteDimensional ℂ H] in
/-- The gate after `split_before_gate_le`, if the power commutes with the gate. -/
theorem split_after_gate_le (he : IsStarProjection e) (cue : Commute u e) (cme : Commute m' e) (cde : Commute d' e)
    (cer : Commute e r) {k : ℝ} (h : x ≤ k • (u * (m' * d' * r))) : e * x * e ≤ k • (u * (m' * e * d' * r)) := by
  refine (he.isSelfAdjoint.conjugate_le_conjugate h).trans_eq ?_
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  calc e * (u * (m' * d' * r)) * e = e * u * m' * d' * (r * e) := by simp only [mul_assoc]
    _ = u * (e * m') * d' * (e * r) := by
      rw [← cue.eq, ← cer.eq]
      simp only [mul_assoc]
    _ = u * m' * e * (d' * e) * r := by
      rw [← cme.eq]
      simp only [mul_assoc]
    _ = u * m' * (e * e) * d' * r := by
      rw [cde.eq]
      simp only [mul_assoc]
    _ = _ := by
      rw [he.isIdempotentElem.eq]
      simp only [mul_assoc]

omit [FiniteDimensional ℂ H] in
/-- The gate after `split_before_gate_le`, if the power `v` belongs to one end of the gate. It is replaced by the power
`u` of the gate. -/
theorem split_after_gate_le_of_site (he : IsStarProjection e) (hm' : IsStarProjection m') (hd' : IsStarProjection d')
    (hr : IsStarProjection r) (cmd : Commute m' d') (cme : Commute m' e) (cde : Commute d' e) (cmr : Commute m' r)
    (cdr : Commute d' r) (cer : Commute e r) (cvm : Commute v m') (cvd : Commute v d') (cvr : Commute v r)
    (cum : Commute u m') (cud : Commute u d') {k k' : ℝ} (hk : 0 ≤ k) (h : x ≤ k • (v * (m' * d' * r)))
    (hs : e * r * v * (e * r) ≤ k' • (u * (e * r))) : e * x * e ≤ (k' * k) • (u * (m' * e * d' * r)) := by
  obtain ⟨g, hg⟩ : ∃ g, g = m' * d' := ⟨_, rfl⟩
  have hgp : IsStarProjection g := hg ▸ hm'.mul hd' cmd
  have cge : Commute g e := hg ▸ cme.mul_left cde
  have cgr : Commute g r := hg ▸ cmr.mul_left cdr
  have cgv : Commute g v := hg ▸ (cvm.mul_right cvd).symm
  have cgu : Commute g u := hg ▸ (cum.mul_right cud).symm
  have cgs := cge.mul_right cgr
  have h1 := smul_le_smul_of_nonneg_left (mul_le_mul_of_commute hgp.nonneg ((cgs.mul_right cgv).mul_right cgs)
    ((cgu.mul_right cgs).smul_right k') hs) hk
  have hrr : r * r = r := hr.isIdempotentElem.eq
  rw [← hg] at h
  refine (he.isSelfAdjoint.conjugate_le_conjugate h).trans ?_
  have e1 : e * (k • (v * (g * r))) * e = k • (g * (e * r * v * (e * r))) := by
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    calc e * (v * (g * r)) * e = e * (v * g) * (r * e) := by simp only [mul_assoc]
      _ = (e * g) * v * (r * r * e) := by
        rw [← cgv.eq, hrr]
        simp only [mul_assoc]
      _ = g * (e * (v * r) * (r * e)) := by
        rw [← cge.eq]
        simp only [mul_assoc]
      _ = _ := by
        rw [cvr.eq, ← cer.eq]
        simp only [mul_assoc]
  have e2 : k • (g * k' • (u * (e * r))) = (k' * k) • (u * (m' * e * d' * r)) := by
    rw [mul_smul_comm, smul_smul, mul_comm k, ← mul_assoc g, cgu.eq, mul_assoc u, hg, mul_assoc m' e, ← cde.eq]
    simp only [mul_assoc]
  rw [e1, ← e2]
  exact h1

end Absorb

end Transport

open Transport

/-- **Transport, operator form.** `C` is a common constant for the four comparisons with the exponent `σ`, the first of
which is needed for both signs. -/
theorem transport_of_bounds (hL : 0 < L) (hP : IsStarProjection P) (hX : IsStarProjection X) (hE : IsStarProjection E)
    (hQ : IsStarProjection Q) (hEX : E * X = E) (hEP : E * P = E) (hEQ : E * Q = E) (hXP : X * P = X * Q)
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hU : 0 ≤ U) (cXV : Commute X V) (cQU : Commute Q U) (cWV : Commute W V)
    (cWE : Commute W E) {r C σ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hC : 1 ≤ C)
    -- a gate that joins two blocks merges them with weight at least `1 - r`
    (hgap : ‖X * P * (1 - E)‖ ^ 2 ≤ r)
    -- inside the merged block, the old comparison is like that of the merged block, for both signs
    (hpos : E * shiftRpow L V σ * E ≤ C • (shiftRpow L W σ * E))
    (hneg : E * shiftRpow L V (-σ) * E ≤ C • (shiftRpow L W (-σ) * E))
    -- the merged comparison is bounded by the new one
    (htarget : shiftRpow L W σ * E ≤ C • (shiftRpow L U σ * Q))
    -- without a merge, the old comparison is bounded by the new one
    (hsplit : P * (X * shiftRpow L V σ) * P ≤ C • (shiftRpow L U σ * Q))
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    P * (X * shiftRpow L V (θ * σ)) * P ≤
      (1 - r + 40 * C ^ 4 * θ) • (shiftRpow L W (θ * σ) * E) +
        (r + 40 * C ^ 4 * θ) • (shiftRpow L U (θ * σ) * Q) := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hEs : star E = E := hE.isSelfAdjoint.star_eq
  have hXs : star X = X := hX.isSelfAdjoint.star_eq
  have hPs : star P = P := hP.isSelfAdjoint.star_eq
  have hXE : X * E = E := by
    have h := congrArg star hEX
    rwa [star_mul, hEs, hXs] at h
  have hPE : P * E = E := by
    have h := congrArg star hEP
    rwa [star_mul, hEs, hPs] at h
  have hEE : E * E = E := hE.isIdempotentElem.eq
  have hXX : X * X = X := hX.isIdempotentElem.eq
  -- the part of `X P` off the merged range
  obtain ⟨G, hGdef⟩ : ∃ G, G = X * P - E := ⟨_, rfl⟩
  have hG1 : X * P * (1 - E) = G := by
    rw [mul_sub, mul_one, mul_assoc, hPE, hXE, hGdef]
  have hG : G * (1 - E) = G := by
    rw [← hG1, mul_assoc, hE.one_sub.isIdempotentElem.eq]
  have hGQ : G * Q = G := by
    rw [hGdef, sub_mul, hEQ, hXP, mul_assoc, hQ.isIdempotentElem.eq]
  have hEG : E * G = 0 := by
    rw [hGdef, mul_sub, ← mul_assoc, hEX, hEP, hEE, sub_self]
  have hGs : star G = P * X - E := by
    rw [hGdef, star_sub, star_mul, hXs, hPs, hEs]
  rw [hG1] at hgap
  -- the left side, for every exponent
  have hXY : ∀ s, P * (X * shiftRpow L V s) * P = (E + star G) * shiftRpow L V s * (E + G) := fun s => by
    have c := (commute_shiftRpow (L := L) cXV s).eq
    rw [hGs, hGdef, add_sub_cancel, add_sub_cancel]
    calc P * (X * shiftRpow L V s) * P = P * (X * X * shiftRpow L V s) * P := by rw [hXX]
      _ = P * (X * (X * shiftRpow L V s)) * P := by rw [mul_assoc X X]
      _ = P * X * shiftRpow L V s * (X * P) := by
        rw [c]
        simp only [mul_assoc]
  have cE : ∀ s, Commute (shiftRpow L W s) E := fun s => (commute_shiftRpow cWE.symm s).symm
  have hzE : ∀ s, 0 ≤ shiftRpow L W s * E := fun s => (cE s).mul_nonneg (shiftRpow_nonneg hL hW s) hE.nonneg
  have huQ : ∀ s, 0 ≤ shiftRpow L U s * Q := fun s =>
    ((commute_shiftRpow cQU s).symm).mul_nonneg (shiftRpow_nonneg hL hU s) hQ.nonneg
  -- the split part at the exponent `σ`
  have hs : star G * shiftRpow L V σ * G + r • (shiftRpow L W σ * E) ≤ (5 * C ^ 2) • (shiftRpow L U σ * Q) := by
    have h1 : 0 ≤ star (E + (E + G)) * shiftRpow L V σ * (E + (E + G)) :=
      star_left_conjugate_nonneg (shiftRpow_nonneg hL hV σ) _
    rw [hXY] at hsplit
    have h20 : (0 : ℝ) ≤ 2 := by norm_num
    have h2 := add_nonneg (smul_nonneg h20 (sub_nonneg.2 hsplit)) (smul_nonneg h20 (sub_nonneg.2 hpos))
    have h3 := smul_nonneg (by linarith only [hC0, hr0, hr1, hC] : 0 ≤ 2 * C + r) (sub_nonneg.2 htarget)
    have h4 : 0 ≤ 5 * C ^ 2 - (2 * C + (2 * C + r) * C) := by nlinarith only [hC, hr1, hr0]
    have h5 := smul_nonneg h4 (huQ σ)
    rw [← sub_nonneg]
    refine (add_nonneg (add_nonneg h1 h2) (add_nonneg h3 h5)).trans_eq ?_
    rw [star_add, star_add, hEs]
    simp only [add_mul, mul_add]
    module
  have h1 := merged_le hL hE hV hW cWV cWE hpos hθ0 hθ1
  have h2 := cross_le hL hE hV hW cWV cWE hEG hpos hneg hθ0 hθ1
  have h3 := split_le hL hE hQ hEQ hGQ hG hV hW hU cQU cWE hr0 (by positivity : (0 : ℝ) < 5 * C ^ 2) hgap hs hθ0 hθ1
  have hC2 : C ≤ C ^ 4 := le_self_pow₀ hC (by norm_num)
  have hC3 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ hC (by norm_num)
  have hC4 : 1 ≤ C ^ 4 := one_le_pow₀ hC
  -- the coefficients
  have k1 : 0 ≤ (1 - r + 40 * C ^ 4 * θ) - ((1 - θ + θ * C) + 8 * C * θ - (1 + θ) * r) := by
    have h := mul_nonneg hθ0 (by linarith only [hC2, hC4, hr0] : 0 ≤ 40 * C ^ 4 + 1 - 9 * C + r)
    linarith only [h]
  have k2 : 0 ≤ (r + 40 * C ^ 4 * θ) - (1 + θ) * (r + 5 * C ^ 2 * θ) := by
    have h := mul_nonneg hθ0 (by
      have h' := mul_le_mul_of_nonneg_left hθ1 (by positivity : 0 ≤ 5 * C ^ 2)
      linarith only [hC3, hC4, hr1, h'] : 0 ≤ 40 * C ^ 4 - r - 5 * C ^ 2 - 5 * C ^ 2 * θ)
    linarith only [h]
  rw [hXY, ← sub_nonneg]
  refine (add_nonneg (add_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (add_nonneg
    (smul_nonneg (by linarith only [hθ0] : 0 ≤ 1 + θ) (sub_nonneg.2 h3))
    (add_nonneg (smul_nonneg k1 (hzE (θ * σ))) (smul_nonneg k2 (huQ (θ * σ)))))).trans_eq ?_
  simp only [add_mul, mul_add]
  module

variable {m d r e f m' d' : H →L[ℂ] H}

/-- **Transport for averages over blocks.** The projections are the averages: `m`, `d`, `r` over the blocks `M`, `D`,
`R`, `e` over the gate, `f` over `M ∪ D`, `m'` and `d'` over `M \ x` and `D \ y`. -/
theorem transport_of_averages (hL : 0 < L) (hm : IsStarProjection m) (hd : IsStarProjection d) (hr : IsStarProjection r)
    (he : IsStarProjection e) (hf : IsStarProjection f) (hm' : IsStarProjection m') (hd' : IsStarProjection d')
    (cmd : Commute m d) (cmr : Commute m r) (cdr : Commute d r) (cfr : Commute f r) (cer : Commute e r)
    (cme : Commute m' e) (cmd' : Commute m' d') (cmr' : Commute m' r) (cde : Commute d' e) (cdr' : Commute d' r)
    (cdm : Commute d m') (hfm : f * m = f) (hfd : f * d = f) (hfe : f * e = f) (hfm' : f * m' = f)
    (hfd' : f * d' = f) (hmm : m * m' = m) (hdd : d * d' = d) (hV : 0 ≤ V) (hW : 0 ≤ W) (hU : 0 ≤ U)
    (cVm : Commute V m) (cVd : Commute V d) (cVr : Commute V r) (cWV : Commute W V) (cWf : Commute W f)
    (cWr : Commute W r) (cUm : Commute U m') (cUe : Commute U e) (cUd : Commute U d') (cUr : Commute U r)
    {k C σ : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hC : 1 ≤ C) (hgap : ‖m * d * r * e * (1 - f * r)‖ ^ 2 ≤ 1 - k)
    (hpos : f * r * shiftRpow L V σ * (f * r) ≤ C • (shiftRpow L W σ * (f * r)))
    (hneg : f * r * shiftRpow L V (-σ) * (f * r) ≤ C • (shiftRpow L W (-σ) * (f * r)))
    (htarget : shiftRpow L W σ * (f * r) ≤ C • (shiftRpow L U σ * (m' * e * d' * r)))
    (hsplit : e * (m * d * r * shiftRpow L V σ) * e ≤ C • (shiftRpow L U σ * (m' * e * d' * r))) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) :
    e * (m * d * r * shiftRpow L V (θ * σ)) * e ≤
      (k + 40 * C ^ 4 * θ) • (shiftRpow L W (θ * σ) * (f * r)) +
        (1 - k + 40 * C ^ 4 * θ) • (shiftRpow L U (θ * σ) * (m' * e * d' * r)) := by
  have hrr : r * r = r := hr.isIdempotentElem.eq
  have hfr : ∀ {z : H →L[ℂ] H}, Commute z r → f * z = f → f * r * z = f * r := fun {z} hz h => by
    rw [mul_assoc, ← hz.eq, ← mul_assoc, h]
  have hfrr : f * r * r = f * r := by rw [mul_assoc, hrr]
  have hXe : m * d * r * e = m * d * r * (m' * e * d' * r) := by
    symm
    calc m * d * r * (m' * e * d' * r) = m * d * (r * m') * (e * d') * r := by simp only [mul_assoc]
      _ = m * (d * m') * r * (d' * e) * r := by
        rw [← cmr'.eq, ← cde.eq]
        simp only [mul_assoc]
      _ = m * m' * d * (r * d') * (e * r) := by
        rw [cdm.eq]
        simp only [mul_assoc]
      _ = m * (d * d') * (r * r) * e := by
        rw [hmm, ← cdr'.eq, cer.eq]
        simp only [mul_assoc]
      _ = _ := by rw [hdd, hrr]
  have hQ : IsStarProjection (m' * e * d' * r) :=
    (isStarProjection_mul_three hm' he hd' cme cmd' cde.symm).mul hr ((cmr'.mul_left cer).mul_left cdr')
  have h := transport_of_bounds (r := 1 - k) (C := C) (σ := σ) (θ := θ) hL he
    (isStarProjection_mul_three hm hd hr cmd cmr cdr) (hf.mul hr cfr) hQ
    (by rw [← mul_assoc, ← mul_assoc, hfr cmr hfm, hfr cdr hfd, hfrr]) (hfr cer hfe)
    (by rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hfr cmr' hfm', hfr cer hfe, hfr cdr' hfd', hfrr]) hXe hV hW hU
    ((cVm.mul_right cVd).mul_right cVr).symm (((cUm.mul_right cUe).mul_right cUd).mul_right cUr).symm cWV
    (cWf.mul_right cWr) (sub_nonneg.2 hk1) (sub_le_self _ hk0) hC hgap hpos hneg htarget hsplit h0 h1
  rwa [sub_sub_cancel] at h

end Rqc

end
