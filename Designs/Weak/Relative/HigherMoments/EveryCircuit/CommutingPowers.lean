import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import RqcLean.Matrix.Projections.DeleteGates
import RqcLean.Matrix.Projections.ShiftedPower

/-!
# Products of powers of two commuting operators

Tools for `SmallSets.lean` and `Meetings.lean`. `V` and `W` are commuting nonnegative operators on a finite-dimensional
Hilbert space, and the bounds have the form `c (L + V)^a (L' + W)^b`. Nothing here refers to circuits.

## Main results

* **`smul_shiftRpow_mul_le`**: such products are compared on the joint eigenvectors of `V` and `W`, that is, as numbers.
* `shiftRpow_neg_le_of_neg_le`: from `(L + A)^(-t) ≤ C (L + V)^(-t) (L' + W)^b` to the exponents `r ≤ t`, with `b`
  replaced by `b r / t`. Only `V` and `W` commute; `A` is arbitrary. This uses the operator monotonicity of the powers
  with exponent in `[0, 1]`.
* `shiftRpow_mul_le_of_neg_le`: the inverse of such a bound.
* **`le_sqrt_smul_shiftRpow_of_two_bounds`**: if `F` is bounded by `K N⁻¹` and by `G (L + Z)^(-p) N`, and if `F` and `N`
  commute with `Z`, then `F ≤ √(K G) (L + Z)^(-p/2)`. Here `F` and `N` need not commute.
* `end_middle_aux`, `middle_middle_aux`: the operator parts of the two rules in `Meetings.lean`.

**Proof of the last result.** Let `F ψ = f ψ` and `Z ψ = z ψ`. The first bound gives `f ⟨ψ, N ψ⟩ ≤ K ‖ψ‖²` by the
Cauchy–Schwarz inequality (`eigenvector_le_of_mul_le`), and the second gives `f ‖ψ‖² ≤ G (L + z)^(-p) ⟨ψ, N ψ⟩`. So
`f² ≤ K G (L + z)^(-p)`.
-/

noncomputable section

namespace Rqc

open scoped InnerProductSpace

section CStar

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- An inequality may be multiplied from the left by a nonnegative element that commutes with both sides. -/
theorem mul_le_mul_left_of_commute {a b c : A} (hab : a ≤ b) (hc : 0 ≤ c) (ha : Commute c a) (hb : Commute c b) :
    c * a ≤ c * b := by
  rw [ha.eq, hb.eq]
  exact mul_le_mul_right_of_commute hab hc ha.symm hb.symm

end CStar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A V W Z F N N' : H →L[ℂ] H}
  {L L' : ℝ}

/-- A nonnegative operator times a larger number is larger. -/
theorem smul_le_smul_of_le_of_nonneg {c d : ℝ} (h : c ≤ d) (hA : 0 ≤ A) : c • A ≤ d • A :=
  smul_le_smul_of_nonneg_right h hA

/-- An inequality may be multiplied by a nonnegative number. -/
theorem real_smul_le_smul {A B : H →L[ℂ] H} {c : ℝ} (hc : 0 ≤ c) (h : A ≤ B) : c • A ≤ c • B :=
  smul_le_smul_of_nonneg_left h hc

/-- The average over a gate absorbs the average, for a bound with a factor that commutes with it. -/
theorem conj_le_smul_of_le {P M B T : H →L[ℂ] H} {c : ℝ} (hc : 0 ≤ c) (hP : IsStarProjection P) (hT : 0 ≤ T)
    (cT : Commute T P) (h : M ≤ B) (h₁ : P * B * P ≤ c • (T * P)) : P * M * P ≤ c • T := by
  refine ((hP.isSelfAdjoint.conjugate_le_conjugate h).trans h₁).trans (smul_le_smul_of_nonneg_left ?_ hc)
  rw [cT.eq]
  exact mul_le_right_of_commute (isStarProjection_le_one hP) hT cT.symm

/-- Multiplication of a bound by a factor `k`, and a bound for `k` itself. All operators on the right side commute with
`k`. -/
theorem le_smul_mul_mul_of_le {A₀ A₁ k X Y Z : H →L[ℂ] H} {a c D : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D) (hk : 0 ≤ k)
    (hXY : 0 ≤ X * Y) (h₀ : A₀ ≤ a • (A₁ * k)) (h₁ : A₁ ≤ D • (X * Y)) (h₂ : k ≤ c • Z) (cA : Commute A₁ k)
    (cX : Commute X k) (cY : Commute Y k) (cX' : Commute X Z) (cY' : Commute Y Z) :
    A₀ ≤ (a * D * c) • (X * (Y * Z)) := by
  have cXY : Commute (D • (X * Y)) k := by
    rw [real_smul_clm_eq]
    exact (cX.mul_left cY).smul_left _
  have cZ : Commute (X * Y) (c • Z) := by
    rw [real_smul_clm_eq]
    exact (cX'.mul_left cY').smul_right _
  have h3 := mul_le_mul_left_of_commute h₂ hXY (cX.mul_left cY) cZ
  rw [mul_smul_comm, mul_assoc X Y Z] at h3
  have h4 := mul_le_mul_right_of_commute h₁ hk cA cXY
  rw [smul_mul_assoc] at h4
  refine (h₀.trans (smul_le_smul_of_nonneg_left (h4.trans (smul_le_smul_of_nonneg_left h3 hD)) ha)).trans_eq ?_
  rw [smul_smul, smul_smul]

/-- The operator part of the meeting of an end with a middle: replace `A` by `W`, average, replace `D` by `D'`. -/
theorem end_middle_aux {P A B W D D' R : H →L[ℂ] H} {k c C : ℝ} (hk : 0 ≤ k) (hc : 0 ≤ c) (hP : IsStarProjection P)
    (hB : 0 ≤ B) (hW : 0 ≤ W) (h₁ : A ≤ k • W) (h₂ : P * B * P ≤ c • (D * P)) (h₃ : D ≤ D') (h₄ : W * D' ≤ C • R)
    (cAB : Commute A B) (cWB : Commute W B) (cWD : Commute W D) (cWD' : Commute W D') (cWP : Commute W P)
    (cDP : Commute D P) (cRP : Commute R P) : P * (A * B) * P ≤ (k * c * C) • (R * P) := by
  have h5 : A * B ≤ k • (W * B) := by
    have h := mul_le_mul_right_of_commute h₁ hB cAB (by
      rw [real_smul_clm_eq]
      exact cWB.smul_left _)
    rwa [smul_mul_assoc] at h
  have h6 : P * (W * B) * P = W * (P * B * P) := by
    rw [← mul_assoc P W B, ← cWP.eq, mul_assoc W P B, mul_assoc W (P * B) P]
  have h7 : W * (P * B * P) ≤ c • (W * D * P) := by
    have h := mul_le_mul_left_of_commute h₂ hW ((cWP.mul_right cWB).mul_right cWP) (by
      rw [real_smul_clm_eq]
      exact (cWD.mul_right cWP).smul_right _)
    rwa [mul_smul_comm, ← mul_assoc] at h
  have h8 : W * D * P ≤ C • (R * P) := by
    have h := mul_le_mul_right_of_commute ((mul_le_mul_left_of_commute h₃ hW cWD cWD').trans h₄) hP.nonneg
      (cWP.mul_left cDP) (by
        rw [real_smul_clm_eq]
        exact cRP.smul_left _)
    rwa [smul_mul_assoc] at h
  have h9 := hP.isSelfAdjoint.conjugate_le_conjugate h5
  rw [mul_smul_comm, smul_mul_assoc, h6] at h9
  refine (h9.trans (smul_le_smul_of_nonneg_left (h7.trans (smul_le_smul_of_nonneg_left h8 hc)) hk)).trans_eq ?_
  rw [smul_smul, smul_smul]

/-- The powers of `L + A` are nonnegative. -/
theorem zero_le_shiftRpow (hL : 0 < L) (hA : 0 ≤ A) (s : ℝ) : 0 ≤ shiftRpow L A s :=
  cfc_nonneg fun _ hv => Real.rpow_nonneg (add_nonneg hL.le (spectrum_nonneg_of_nonneg hA hv)) _

/-- The powers of two commuting operators commute, also for different shifts. -/
theorem commute_shiftRpow_pair (h : Commute V W) (L L' a b : ℝ) : Commute (shiftRpow L V a) (shiftRpow L' W b) :=
  commute_shiftRpow (commute_shiftRpow h.symm a).symm b

omit [CompleteSpace H] in
/-- Real multiples keep commuting operators. -/
theorem commute_real_smul {S T : H →L[ℂ] H} (h : Commute S T) (c : ℝ) : Commute (c • S) T := by
  rw [real_smul_clm_eq]
  exact h.smul_left _

/-- A product of powers of two commuting operators is nonnegative. -/
theorem shiftRpow_mul_nonneg (hL : 0 < L) (hL' : 0 < L') (hV : 0 ≤ V) (hW : 0 ≤ W) (hVW : Commute V W) (a b : ℝ) :
    0 ≤ shiftRpow L V a * shiftRpow L' W b :=
  Commute.mul_nonneg (zero_le_shiftRpow hL hV a) (zero_le_shiftRpow hL' hW b) (commute_shiftRpow_pair hVW L L' a b)

variable [FiniteDimensional ℂ H]

omit [FiniteDimensional ℂ H] in
/-- A projection whose range lies in the kernel of `V`, and the powers of `L + V`. -/
theorem conj_shiftRpow_of_mul_eq_zero {P : H →L[ℂ] H} (hL : 0 < L) (hP : IsStarProjection P) (hV : 0 ≤ V)
    (h : V * P = 0) (r : ℝ) : P * shiftRpow L V r * P = (L ^ r) • P := by
  have h1 : shiftRpow L V r * P = (L ^ r) • P := ContinuousLinearMap.ext fun ψ => by
    have h2 : V (P ψ) = ((0 : ℝ) : ℂ) • P ψ := by
      rw [← mul_apply_eq_comp, h, Complex.ofReal_zero, zero_smul, _root_.zero_apply]
    rw [real_smul_clm_eq, _root_.smul_apply, mul_apply_eq_comp, shiftRpow_apply_of_eigenvector hL hV h2, add_zero]
  rw [mul_assoc, h1, mul_smul_comm, hP.isIdempotentElem.eq]

omit [FiniteDimensional ℂ H] in
/-- The value of `c (L + V)^a (L' + W)^b` at a joint eigenvector. -/
theorem smul_shiftRpow_mul_apply (hL : 0 < L) (hL' : 0 < L') (hV : 0 ≤ V) (hW : 0 ≤ W) {v w : ℝ} {ψ : H}
    (hv : V ψ = (v : ℂ) • ψ) (hw : W ψ = (w : ℂ) • ψ) (c a b : ℝ) :
    (c • (shiftRpow L V a * shiftRpow L' W b)) ψ = ((c * ((L + v) ^ a * (L' + w) ^ b) : ℝ) : ℂ) • ψ := by
  rw [real_smul_clm_eq, _root_.smul_apply, mul_apply_eq_comp, shiftRpow_apply_of_eigenvector hL' hW hw, map_smul,
    shiftRpow_apply_of_eigenvector hL hV hv, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 2
  ring

/-- **Comparison as numbers.** Two bounds of the form `c (L + V)^a (L' + W)^b` are compared for all pairs of eigenvalues
`v` and `w`. A relation `W ≤ k V` may be used for the eigenvalues. -/
theorem smul_shiftRpow_mul_le (hL : 0 < L) (hL' : 0 < L') (hV : 0 ≤ V) (hW : 0 ≤ W) (hVW : Commute V W)
    {c a b d a' b' : ℝ} (h : ∀ v w : ℝ, 0 ≤ v → 0 ≤ w → (∀ k : ℝ, W ≤ k • V → w ≤ k * v) →
      c * ((L + v) ^ a * (L' + w) ^ b) ≤ d * ((L + v) ^ a' * (L' + w) ^ b')) :
    c • (shiftRpow L V a * shiftRpow L' W b) ≤ d • (shiftRpow L V a' * shiftRpow L' W b') := by
  have hsa : ∀ c a b : ℝ, IsSelfAdjoint (c • (shiftRpow L V a * shiftRpow L' W b)) := fun c a b =>
    isSelfAdjoint_real_smul c (IsSelfAdjoint.of_nonneg (shiftRpow_mul_nonneg hL hL' hV hW hVW a b))
  have hcV : ∀ c a b : ℝ, Commute (c • (shiftRpow L V a * shiftRpow L' W b)) V := fun c a b =>
    commute_real_smul ((commute_shiftRpow (Commute.refl V) a).symm.mul_left (commute_shiftRpow hVW b).symm) c
  have hcW : ∀ c a b : ℝ, Commute (c • (shiftRpow L V a * shiftRpow L' W b)) W := fun c a b =>
    commute_real_smul ((commute_shiftRpow hVW.symm a).symm.mul_left (commute_shiftRpow (Commute.refl W) b).symm) c
  refine le_of_joint_eigenvectors (hsa _ _ _) (hsa _ _ _) (IsSelfAdjoint.of_nonneg hV) (IsSelfAdjoint.of_nonneg hW) hVW
    (hcV _ _ _) (hcW _ _ _) (hcV _ _ _) (hcW _ _ _) fun v w ψ hψ hv hw => ?_
  have hn : 0 < ‖ψ‖ ^ 2 := pow_pos (norm_pos_iff.2 hψ) 2
  rw [re_inner_of_eigenvector (smul_shiftRpow_mul_apply hL hL' hV hW hv hw _ _ _),
    re_inner_of_eigenvector (smul_shiftRpow_mul_apply hL hL' hV hW hv hw _ _ _)]
  refine mul_le_mul_of_nonneg_right (h v w (eigenvalue_nonneg_of_nonneg hV hψ hv) (eigenvalue_nonneg_of_nonneg hW hψ hw)
    fun k hk => ?_) hn.le
  have h1 := re_inner_le_of_le hk ψ
  have h2 : (k • V) ψ = ((k * v : ℝ) : ℂ) • ψ := by
    rw [real_smul_clm_eq, _root_.smul_apply, hv, smul_smul, Complex.ofReal_mul]
  rw [re_inner_of_eigenvector hw, re_inner_of_eigenvector h2] at h1
  exact le_of_mul_le_mul_right h1 hn

/-- One operator, two exponents and two shifts. -/
theorem shiftRpow_le_of_forall (hL : 0 < L) (hL' : 0 < L') (hV : 0 ≤ V) {a b d : ℝ}
    (h : ∀ v : ℝ, 0 ≤ v → (L + v) ^ a ≤ d * (L' + v) ^ b) : shiftRpow L V a ≤ d • shiftRpow L' V b := by
  have hs := IsSelfAdjoint.of_nonneg hV
  have hc : ∀ L a : ℝ, Commute (shiftRpow L V a) V := fun L a => (commute_shiftRpow (Commute.refl V) a).symm
  refine le_of_joint_eigenvectors (isSelfAdjoint_shiftRpow V a)
    (isSelfAdjoint_real_smul d (isSelfAdjoint_shiftRpow V b)) hs hs (Commute.refl V) (hc L a) (hc L a)
    (commute_real_smul (hc L' b) d) (commute_real_smul (hc L' b) d)
    fun v _ ψ hψ hv _ => ?_
  have h2 : (d • shiftRpow L' V b) ψ = ((d * (L' + v) ^ b : ℝ) : ℂ) • ψ := by
    rw [real_smul_clm_eq, _root_.smul_apply, shiftRpow_apply_of_eigenvector hL' hV hv, smul_smul, Complex.ofReal_mul]
  rw [re_inner_of_eigenvector (shiftRpow_apply_of_eigenvector hL hV hv a), re_inner_of_eigenvector h2]
  exact mul_le_mul_of_nonneg_right (h v (eigenvalue_nonneg_of_nonneg hV hψ hv)) (sq_nonneg _)

/-- A negative power of `L + V` with `L ≥ 1` is at most `1`. -/
theorem shiftRpow_neg_le_one (hL : 1 ≤ L) (hV : 0 ≤ V) {a : ℝ} (ha : 0 ≤ a) : shiftRpow L V (-a) ≤ 1 := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have h := shiftRpow_le_of_forall (a := -a) (b := 0) (d := 1) hL0 hL0 hV fun v hv => by
    rw [Real.rpow_zero, mul_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hL, hv]) (neg_nonpos.2 ha)
  rwa [shiftRpow_zero hV, one_smul] at h

/-- A smaller shift and a smaller negative exponent give a larger power. -/
theorem shiftRpow_neg_le_shiftRpow_neg (hL' : 1 ≤ L') (hLL : L' ≤ L) (hV : 0 ≤ V) {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    shiftRpow L V (-a) ≤ shiftRpow L' V (-b) := by
  have h := shiftRpow_le_of_forall (L := L) (L' := L') (a := -a) (b := -b) (d := 1) (by linarith only [hL', hLL])
    (zero_lt_one.trans_le hL') hV fun v hv => by
      have h1 : 1 ≤ L' + v := by linarith only [hL', hv]
      rw [one_mul]
      exact (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le h1) (by linarith only [hLL])
        (by linarith only [hb, hab])).trans (Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg hab))
  rwa [one_smul] at h

/-- `W ≤ k V` for commuting operators passes to positive powers. -/
theorem shiftRpow_le_of_le_smul (hL : 0 < L) (hV : 0 ≤ V) (hW : 0 ≤ W) (hVW : Commute V W) {k a : ℝ} (hk : 1 ≤ k)
    (h : W ≤ k • V) (ha : 0 ≤ a) : shiftRpow L W a ≤ k ^ a • shiftRpow L V a := by
  have h1 := smul_shiftRpow_mul_le (c := 1) (a := 0) (b := a) (d := k ^ a) (a' := a) (b' := 0) hL hL hV hW hVW
    fun v w hv hw hr => by
      rw [Real.rpow_zero, Real.rpow_zero, one_mul, one_mul, mul_one,
        ← Real.mul_rpow (zero_le_one.trans hk) (add_nonneg hL.le hv)]
      refine Real.rpow_le_rpow (add_nonneg hL.le hw) ?_ ha
      have h2 := hr k h
      have h3 := mul_le_mul_of_nonneg_right hk hL.le
      linarith only [h2, h3]
  rwa [shiftRpow_zero hV, shiftRpow_zero hW, one_smul, one_mul, mul_one] at h1

/-- `W ≤ k V` for commuting operators passes to negative powers, with the two sides exchanged. -/
theorem shiftRpow_neg_le_of_le_smul (hL : 0 < L) (hV : 0 ≤ V) (hW : 0 ≤ W) (hVW : Commute V W) {k a : ℝ} (hk : 1 ≤ k)
    (h : W ≤ k • V) (ha : 0 ≤ a) : shiftRpow L V (-a) ≤ k ^ a • shiftRpow L W (-a) := by
  have h1 := smul_shiftRpow_mul_le (c := 1) (a := -a) (b := 0) (d := k ^ a) (a' := 0) (b' := -a) hL hL hV hW hVW
    fun v w hv hw hr => by
      have hk0 : 0 < k := zero_lt_one.trans_le hk
      have hv1 : 0 < L + v := add_pos_of_pos_of_nonneg hL hv
      have hw1 : 0 < L + w := add_pos_of_pos_of_nonneg hL hw
      rw [Real.rpow_zero, Real.rpow_zero, one_mul, one_mul, mul_one]
      have h2 : L + w ≤ k * (L + v) := by
        have h3 := hr k h
        have h4 := mul_le_mul_of_nonneg_right hk hL.le
        linarith only [h3, h4]
      have h5 := Real.rpow_le_rpow hw1.le h2 ha
      rw [Real.mul_rpow hk0.le hv1.le] at h5
      rw [Real.rpow_neg hv1.le, Real.rpow_neg hw1.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hw1 a),
        inv_mul_le_iff₀ (Real.rpow_pos_of_pos hv1 a)]
      linarith only [h5]
  rwa [shiftRpow_zero hV, shiftRpow_zero hW, one_smul, one_mul, mul_one] at h1

/-! ## Smaller exponents and inverses -/

/-- The power of a nonnegative operator at an eigenvector. -/
theorem rpow_apply_of_eigenvector (hA : 0 ≤ A) {v : ℝ} {ψ : H} (h : A ψ = (v : ℂ) • ψ) (s : ℝ) :
    (A ^ s) ψ = ((v ^ s : ℝ) : ℂ) • ψ := by
  rw [CFC.rpow_eq_cfc_real hA]
  exact cfc_apply_of_eigenvector (IsSelfAdjoint.of_nonneg hA) h _

/-- **Smaller exponents.** The operator `A` need not commute with `V` and `W`. -/
theorem shiftRpow_neg_le_of_neg_le (hL : 0 < L) (hL' : 0 < L') (hA : 0 ≤ A) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hVW : Commute V W) {C b t : ℝ} (hC : 1 ≤ C) (ht : 0 < t)
    (h : shiftRpow L A (-t) ≤ C • (shiftRpow L V (-t) * shiftRpow L' W b)) {r : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    shiftRpow L A (-r) ≤ C • (shiftRpow L V (-r) * shiftRpow L' W (b * (r / t))) := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = r / t := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    exact div_nonneg hr ht.le
  have hθ1 : θ ≤ 1 := by
    rw [hθ]
    exact (div_le_one ht).2 hrt
  have hθt : -t * θ = -r := by
    rw [hθ]
    field_simp
  rw [← hθ]
  obtain ⟨T, hT⟩ : ∃ T, T = C • (shiftRpow L V (-t) * shiftRpow L' W b) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [hT]
    exact smul_nonneg hC0.le (shiftRpow_mul_nonneg hL hL' hV hW hVW _ _)
  rw [← hT] at h
  have h1 : shiftRpow L A (-t) ^ θ ≤ T ^ θ := CFC.rpow_le_rpow ⟨hθ0, hθ1⟩ h
  have h2 : shiftRpow L A (-t) ^ θ = shiftRpow L A (-r) :=
    clm_ext_of_eigenvectors (IsSelfAdjoint.of_nonneg hA) fun v ψ hv => by
      rcases eq_or_ne ψ 0 with rfl | hψ
      · rw [map_zero, map_zero]
      have hv0 := eigenvalue_nonneg_of_nonneg hA hψ hv
      rw [rpow_apply_of_eigenvector (zero_le_shiftRpow hL hA _) (shiftRpow_apply_of_eigenvector hL hA hv _),
        shiftRpow_apply_of_eigenvector hL hA hv, ← Real.rpow_mul (add_nonneg hL.le hv0), hθt]
  have cV : Commute T V := by
    rw [hT]
    exact commute_real_smul ((commute_shiftRpow (Commute.refl V) _).symm.mul_left (commute_shiftRpow hVW _).symm) C
  have cW : Commute T W := by
    rw [hT]
    exact commute_real_smul ((commute_shiftRpow hVW.symm _).symm.mul_left (commute_shiftRpow (Commute.refl W) _).symm) C
  have cT : ∀ {S : H →L[ℂ] H}, Commute T S → Commute (T ^ θ) S := fun {S} hS => by
    rw [CFC.rpow_eq_cfc_real hT0]
    exact hS.cfc_real _
  have h3 : T ^ θ ≤ C • (shiftRpow L V (-r) * shiftRpow L' W (b * θ)) := by
    refine le_of_joint_eigenvectors (IsSelfAdjoint.of_nonneg CFC.rpow_nonneg)
      (isSelfAdjoint_real_smul C (IsSelfAdjoint.of_nonneg (shiftRpow_mul_nonneg hL hL' hV hW hVW _ _)))
      (IsSelfAdjoint.of_nonneg hV) (IsSelfAdjoint.of_nonneg hW) hVW (cT cV) (cT cW)
      (commute_real_smul ((commute_shiftRpow (Commute.refl V) _).symm.mul_left (commute_shiftRpow hVW _).symm) C)
      (commute_real_smul ((commute_shiftRpow hVW.symm _).symm.mul_left (commute_shiftRpow (Commute.refl W) _).symm) C)
      fun v w ψ hψ hv hw => ?_
    have hv1 : 0 < L + v := add_pos_of_pos_of_nonneg hL (eigenvalue_nonneg_of_nonneg hV hψ hv)
    have hw1 : 0 < L' + w := add_pos_of_pos_of_nonneg hL' (eigenvalue_nonneg_of_nonneg hW hψ hw)
    have e1 : T ψ = ((C * ((L + v) ^ (-t) * (L' + w) ^ b) : ℝ) : ℂ) • ψ := by
      rw [hT]
      exact smul_shiftRpow_mul_apply hL hL' hV hW hv hw _ _ _
    rw [re_inner_of_eigenvector (rpow_apply_of_eigenvector hT0 e1 θ),
      re_inner_of_eigenvector (smul_shiftRpow_mul_apply hL hL' hV hW hv hw _ _ _)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have p1 : 0 ≤ (L + v) ^ (-t) := Real.rpow_nonneg hv1.le _
    have p2 : 0 ≤ (L' + w) ^ b := Real.rpow_nonneg hw1.le _
    rw [Real.mul_rpow hC0.le (mul_nonneg p1 p2), Real.mul_rpow p1 p2, ← Real.rpow_mul hv1.le,
      ← Real.rpow_mul hw1.le, hθt]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.rpow_nonneg hv1.le _) (Real.rpow_nonneg hw1.le _))
    calc C ^ θ ≤ C ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC hθ1
      _ = C := Real.rpow_one C
  rw [← h2]
  exact h1.trans h3

omit [FiniteDimensional ℂ H] in
/-- **Inverse of a bound.** The operator `A` need not commute with `V` and `W`. -/
theorem shiftRpow_mul_le_of_neg_le (hL : 0 < L) (hL' : 0 < L') (hA : 0 ≤ A) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hVW : Commute V W) {C b r : ℝ} (hC : 0 < C)
    (h : shiftRpow L A (-r) ≤ C • (shiftRpow L V (-r) * shiftRpow L' W b)) :
    shiftRpow L V r * shiftRpow L' W (-b) ≤ C • shiftRpow L A r := by
  have inv : ∀ {M : ℝ} {B : H →L[ℂ] H}, 0 < M → 0 ≤ B → ∀ s, shiftRpow M B s * shiftRpow M B (-s) = 1 :=
    fun {M B} hM hB s => by rw [← shiftRpow_add hM hB, add_neg_cancel, shiftRpow_zero hB]
  have inv' : ∀ {M : ℝ} {B : H →L[ℂ] H}, 0 < M → 0 ≤ B → ∀ s, shiftRpow M B (-s) * shiftRpow M B s = 1 :=
    fun {M B} hM hB s => by rw [← shiftRpow_add hM hB, neg_add_cancel, shiftRpow_zero hB]
  have e1 : (shiftRpow L V (-r) * shiftRpow L' W b) * (shiftRpow L V r * shiftRpow L' W (-b)) = 1 := by
    rw [mul_assoc, ← mul_assoc (shiftRpow L' W b), (commute_shiftRpow_pair hVW L L' r b).symm.eq, mul_assoc,
      inv hL' hW, mul_one, inv' hL hV]
  have e2 : (shiftRpow L V r * shiftRpow L' W (-b)) * (shiftRpow L V (-r) * shiftRpow L' W b) = 1 := by
    rw [mul_assoc, ← mul_assoc (shiftRpow L' W (-b)), (commute_shiftRpow_pair hVW L L' (-r) (-b)).symm.eq, mul_assoc,
      inv' hL' hW, mul_one, inv hL hV]
  let u : (H →L[ℂ] H)ˣ := ⟨shiftRpow L A (-r), shiftRpow L A r, inv' hL hA r, inv hL hA r⟩
  let w : (H →L[ℂ] H)ˣ := ⟨C • (shiftRpow L V (-r) * shiftRpow L' W b), C⁻¹ • (shiftRpow L V r * shiftRpow L' W (-b)),
    by rw [smul_mul_smul_comm, e1, mul_inv_cancel₀ hC.ne', one_smul],
    by rw [smul_mul_smul_comm, e2, inv_mul_cancel₀ hC.ne', one_smul]⟩
  have h1 : C⁻¹ • (shiftRpow L V r * shiftRpow L' W (-b)) ≤ shiftRpow L A r :=
    CStarAlgebra.inv_le_inv (a := u) (b := w) (zero_le_shiftRpow hL hA (-r)) h
  have h2 := smul_le_smul_of_nonneg_left h1 hC.le
  rwa [smul_smul, mul_inv_cancel₀ hC.ne', one_smul] at h2

/-! ## An operator with a decreasing and an increasing bound -/

/-- **An operator with two bounds.** If `F` is bounded by the inverse of `N` and by `N` times a small function of `Z`,
then `F` is small where `Z` is large. -/
theorem le_sqrt_smul_shiftRpow_of_two_bounds (hL : 0 < L) (hF : 0 ≤ F) (hN : 0 ≤ N) (hZ : 0 ≤ Z) (hNN : N * N' = 1)
    (hNN' : N' * N = 1) (hFZ : Commute F Z) (hNZ : Commute N Z) {K G p : ℝ} (hK : 0 ≤ K) (hG : 0 ≤ G) (h1 : F ≤ K • N')
    (h2 : F ≤ G • (shiftRpow L Z (-p) * N)) : F ≤ √(K * G) • shiftRpow L Z (-(p / 2)) := by
  have hs := isSelfAdjoint_shiftRpow (L := L) Z (-(p / 2))
  have hcZ : Commute (shiftRpow L Z (-(p / 2))) Z := (commute_shiftRpow (Commute.refl Z) _).symm
  refine le_of_joint_eigenvectors (IsSelfAdjoint.of_nonneg hF) (isSelfAdjoint_real_smul _ hs)
    (IsSelfAdjoint.of_nonneg hF) (IsSelfAdjoint.of_nonneg hZ) hFZ (Commute.refl F) hFZ
    (commute_real_smul (commute_shiftRpow hFZ _).symm _)
    (commute_real_smul hcZ _) fun f z ψ hψ hf hz => ?_
  have hf0 := eigenvalue_nonneg_of_nonneg hF hψ hf
  have hz1 : 0 < L + z := add_pos_of_pos_of_nonneg hL (eigenvalue_nonneg_of_nonneg hZ hψ hz)
  have hn : 0 < ‖ψ‖ ^ 2 := pow_pos (norm_pos_iff.2 hψ) 2
  -- the first bound
  have h3 : f * (⟪ψ, N ψ⟫_ℂ).re ≤ K * ‖ψ‖ ^ 2 := by
    refine eigenvector_le_of_mul_le hF h1 hN ?_ ?_ hf
    · exact (commute_real_smul (show Commute N' N from hNN'.trans hNN.symm) K).symm
    · rw [mul_smul_comm, hNN]
  -- the second bound
  have h4 : f * ‖ψ‖ ^ 2 ≤ G * ((L + z) ^ (-p) * (⟪ψ, N ψ⟫_ℂ).re) := by
    have h5 := re_inner_le_of_le h2 ψ
    rwa [re_inner_of_eigenvector hf, ← (commute_shiftRpow hNZ _).eq, real_smul_clm_eq, _root_.smul_apply,
      mul_apply_eq_comp, shiftRpow_apply_of_eigenvector hL hZ hz, map_smul, inner_smul_right, inner_smul_right,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h5
  have hzp : 0 ≤ (L + z) ^ (-p) := Real.rpow_nonneg hz1.le _
  have h5 : f ^ 2 ≤ K * G * (L + z) ^ (-p) := by
    refine le_of_mul_le_mul_right ?_ hn
    have h6 := mul_le_mul_of_nonneg_left h4 hf0
    have h7 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hG hzp)
    linarith only [h6, h7]
  have h6 : f ≤ √(K * G) * (L + z) ^ (-(p / 2)) := by
    refine le_of_sq_le_sq (h5.trans_eq ?_) (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hz1.le _))
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hK hG), ← Real.rpow_natCast, ← Real.rpow_mul hz1.le]
    congr 2
    push_cast
    ring
  have h7 : (√(K * G) • shiftRpow L Z (-(p / 2))) ψ = ((√(K * G) * (L + z) ^ (-(p / 2)) : ℝ) : ℂ) • ψ := by
    rw [real_smul_clm_eq, _root_.smul_apply, shiftRpow_apply_of_eigenvector hL hZ hz, smul_smul, Complex.ofReal_mul]
  rw [re_inner_of_eigenvector hf, re_inner_of_eigenvector h7]
  exact mul_le_mul_of_nonneg_right h6 hn.le

/-- The operator part of the meeting of two middles: `F = P M P` has two bounds as in
`le_sqrt_smul_shiftRpow_of_two_bounds`, and the power of `Z` is bounded by an operator `R` that commutes with `P`. -/
theorem middle_middle_aux {P M R : H →L[ℂ] H} (hL : 0 < L) (hP : IsStarProjection P) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hZ : 0 ≤ Z) (hNN : N * N' = 1) (hNN' : N' * N = 1) (hPZ : Commute P Z) (hMZ : Commute M Z) (hNZ : Commute N Z)
    {K G p k : ℝ} (hK : 0 ≤ K) (hG : 0 ≤ G) (h1 : P * M * P ≤ K • N') (h2 : P * M * P ≤ G • (shiftRpow L Z (-p) * N))
    (h3 : shiftRpow L Z (-(p / 2)) ≤ k • R) (hR : Commute R P) : P * M * P ≤ (√(K * G) * k) • (R * P) := by
  have hF : 0 ≤ P * M * P := by
    have h := hP.isSelfAdjoint.conjugate_le_conjugate hM
    rwa [mul_zero, zero_mul] at h
  have h4 := (le_sqrt_smul_shiftRpow_of_two_bounds hL hF hN hZ hNN hNN' ((hPZ.mul_left hMZ).mul_left hPZ) hNZ hK hG h1
    h2).trans (smul_le_smul_of_nonneg_left h3 (Real.sqrt_nonneg _))
  have h5 := hP.isSelfAdjoint.conjugate_le_conjugate h4
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have e1 : P * (P * M * P) * P = P * M * P := by
    rw [← mul_assoc P (P * M) P, ← mul_assoc P P M, hPP, mul_assoc (P * M) P P, hPP]
  have e2 : P * (√(K * G) • k • R) * P = (√(K * G) * k) • (R * P) := by
    rw [smul_smul, mul_smul_comm, smul_mul_assoc, ← hR.eq, mul_assoc, hPP]
  rwa [e1, e2] at h5

end Rqc

end
