import Designs.Operational.AdditiveFromRelative
import Misc.Designs.Sharpenings.MatchingStrongAdditive.Rounds

/-!
# Typical operators are mixed after `log n/(2 log (1/ρ))` layers

For a typical positive semidefinite `X` with a reference of any size, `log n/(2 log (1/ρ)) + C` layers and `s` further layers
bring the output within `e^(-c n) + D (9/10)^s` of its Haar average in trace norm. The operator is scaled by the inverse
fourth root of its reduced operator on the reference; then its trace norm is bounded by the Hilbert–Schmidt norm of the scaled
operator, and the squared norm of the scaled operator is bounded by `exists_hsN_roundsOut_le`.
-/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace StrongKDesign.MatchAdd

open StrongDesign MatchWeak

/-! ## Auxiliary facts -/

namespace RelaxAux

section Scaling

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

theorem posSemidef_traceOut {X : Matrix (ι × α) (ι × α) ℂ} (hX : X.PosSemidef) : (traceOut X).PosSemidef := by
  obtain ⟨K, hK⟩ := exists_traceOut_factor hX
  have h1 := traceOut_factor_one hK
  have h2 : ((Kᴴ)ᵀ)ᴴ = Kᵀ := by
    ext a b
    exact star_star _
  have h3 : traceOut X = ((Kᴴ)ᵀ)ᴴ * (Kᴴ)ᵀ := by rw [h2, ← transpose_mul, ← h1, transpose_transpose]
  rw [h3]
  exact posSemidef_conjTranspose_mul_self _

omit [DecidableEq ι] [DecidableEq α] in
theorem trace_traceOut (X : Matrix (ι × α) (ι × α) ℂ) : (traceOut X).trace = X.trace := by
  show ∑ a, ∑ x, X (x, a) (x, a) = ∑ p : ι × α, X p p
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [DecidableEq α] in
theorem ref_mul_apply (g : Matrix α α ℂ) (X : Matrix (ι × α) (ι × α) ℂ) (x : ι) (a : α) (p : ι × α) :
    (((1 : Matrix ι ι ℂ) ⊗ₖ g) * X) (x, a) p = ∑ c, g a c * X (x, c) p := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun c _ => ?_
    show (1 : Matrix ι ι ℂ) x x * g a c * X (x, c) p = g a c * X (x, c) p
    rw [Matrix.one_apply_eq, one_mul]
  · intro y _ hy
    refine Finset.sum_eq_zero fun c _ => ?_
    show (1 : Matrix ι ι ℂ) x y * g a c * X (y, c) p = 0
    rw [Matrix.one_apply_ne (Ne.symm hy), zero_mul, zero_mul]
  · exact fun h => absurd (Finset.mem_univ x) h

omit [DecidableEq α] in
theorem mul_ref_apply (g : Matrix α α ℂ) (X : Matrix (ι × α) (ι × α) ℂ) (x : ι) (b : α) (p : ι × α) :
    (X * ((1 : Matrix ι ι ℂ) ⊗ₖ g)) p (x, b) = ∑ c, X p (x, c) * g c b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun c _ => ?_
    show X p (x, c) * ((1 : Matrix ι ι ℂ) x x * g c b) = X p (x, c) * g c b
    rw [Matrix.one_apply_eq, one_mul]
  · intro y _ hy
    refine Finset.sum_eq_zero fun c _ => ?_
    show X p (y, c) * ((1 : Matrix ι ι ℂ) y x * g c b) = 0
    rw [Matrix.one_apply_ne hy, zero_mul, mul_zero]
  · exact fun h => absurd (Finset.mem_univ x) h

omit [DecidableEq α] in
theorem traceOut_ref_mul (g : Matrix α α ℂ) (Z : Matrix (ι × α) (ι × α) ℂ) :
    traceOut (((1 : Matrix ι ι ℂ) ⊗ₖ g) * Z) = g * traceOut Z := by
  ext a b
  have e : ∀ c, g a c * traceOut Z c b = ∑ x, g a c * Z (x, c) (x, b) := fun c => Finset.mul_sum _ _ _
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun c _ => e c, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => ref_mul_apply g Z x a (x, b)

omit [DecidableEq α] in
theorem traceOut_mul_ref (g : Matrix α α ℂ) (Z : Matrix (ι × α) (ι × α) ℂ) :
    traceOut (Z * ((1 : Matrix ι ι ℂ) ⊗ₖ g)) = traceOut Z * g := by
  ext a b
  have e : ∀ c, traceOut Z a c * g c b = ∑ x, Z (x, a) (x, c) * g c b := fun c => Finset.sum_mul _ _ _
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun c _ => e c, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => mul_ref_apply g Z x b (x, a)

omit [DecidableEq α] in
/-- Operators on the reference leave the partial trace. -/
theorem traceOut_ref_mul_ref (g g' : Matrix α α ℂ) (X : Matrix (ι × α) (ι × α) ℂ) :
    traceOut (((1 : Matrix ι ι ℂ) ⊗ₖ g) * X * ((1 : Matrix ι ι ℂ) ⊗ₖ g')) = g * traceOut X * g' := by
  rw [traceOut_mul_ref, traceOut_ref_mul]

/-- The reduced operator, scaled by the inverse fourth root of a larger one. -/
theorem hsN_scaled_le {A P Q : Matrix α α ℂ} (hA : A.PosSemidef) {e : ℝ} (he : 0 ≤ e) (hQ : Qᴴ = Q)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hP4 : P * P * (P * P) = A + (e : ℂ) • (1 : Matrix α α ℂ)) :
    hsN (Q * A * Q) ≤ A.trace.re := by
  have q1 : Q * Q * (P * P) = 1 := by
    calc Q * Q * (P * P) = Q * (Q * P) * P := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQP, Matrix.mul_one, hQP]
  have q2 : P * P * (Q * Q) = 1 := by
    calc P * P * (Q * Q) = P * (P * Q) * Q := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hPQ, Matrix.mul_one, hPQ]
  obtain ⟨M, hM⟩ : ∃ M : Matrix α α ℂ, M = Q * Q * A * (Q * Q) := ⟨_, rfl⟩
  have hMp : M.PosSemidef := by
    have h := hA.conjTranspose_mul_mul_same (Q * Q)
    rwa [conjTranspose_mul, hQ, ← hM] at h
  have e1 : hsN (Q * A * Q) = (M * A).trace.re := by
    have h1 : (Q * A * Q)ᴴ = Q * A * Q := by
      rw [conjTranspose_mul, conjTranspose_mul, hQ, hA.isHermitian.eq, Matrix.mul_assoc]
    have h2 : ((Q * A * Q)ᴴ * (Q * A * Q)).trace = (M * A).trace := by
      calc ((Q * A * Q)ᴴ * (Q * A * Q)).trace = (Q * (A * (Q * Q) * A * Q)).trace := by
            rw [h1]
            simp only [Matrix.mul_assoc]
        _ = (A * (Q * Q) * A * Q * Q).trace := trace_mul_comm _ _
        _ = (A * M).trace := by
            rw [hM]
            simp only [Matrix.mul_assoc]
        _ = (M * A).trace := trace_mul_comm _ _
    exact congrArg Complex.re h2
  have e2 : (M * (P * P * (P * P))).trace = A.trace := by
    calc (M * (P * P * (P * P))).trace = (Q * Q * A * (Q * Q * (P * P)) * (P * P)).trace := by
          rw [hM]
          simp only [Matrix.mul_assoc]
      _ = (Q * Q * A * (P * P)).trace := by rw [q1, Matrix.mul_one]
      _ = (P * P * (Q * Q * A)).trace := trace_mul_comm _ _
      _ = (P * P * (Q * Q) * A).trace := by simp only [Matrix.mul_assoc]
      _ = A.trace := by rw [q2, Matrix.one_mul]
  have e3 : 0 ≤ M.trace.re := (Complex.nonneg_iff.1 hMp.trace_nonneg).1
  have e4 : (M * (P * P * (P * P))).trace.re = (M * A).trace.re + e * M.trace.re := by
    rw [hP4, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul, smul_eq_mul, Complex.add_re,
      Complex.re_ofReal_mul]
  rw [e2] at e4
  rw [e1]
  linarith only [e4, mul_nonneg he e3]

omit [DecidableEq α] in
theorem ref_mul_ref (g g' : Matrix α α ℂ) :
    ((1 : Matrix ι ι ℂ) ⊗ₖ g) * ((1 : Matrix ι ι ℂ) ⊗ₖ g') = (1 : Matrix ι ι ℂ) ⊗ₖ (g * g') := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

omit [Fintype ι] [Fintype α] [DecidableEq α] in
theorem conjTranspose_ref {g : Matrix α α ℂ} (hg : gᴴ = g) :
    ((1 : Matrix ι ι ℂ) ⊗ₖ g)ᴴ = (1 : Matrix ι ι ℂ) ⊗ₖ g := by
  rw [conjTranspose_kronecker, conjTranspose_one, hg]

end Scaling

theorem natCast_card_PReg (n q p p' : ℕ) : (Fintype.card (PReg n q p p') : ℝ) = (q : ℝ) ^ ((p + p') * n) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  push_cast
  ring

/-- A constant factor is absorbed by half of the exponent. -/
theorem two_mul_exp_le {c x : ℝ} (h : 2 ≤ c * x) : 2 * Real.exp (-c * x) ≤ Real.exp (-(c / 2) * x) := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.exp (-(c / 2) * x) := ⟨_, rfl⟩
  have hu0 : 0 < u := by
    rw [hu]
    exact Real.exp_pos _
  have h1 : Real.exp (-c * x) = u * u := by
    rw [hu, ← Real.exp_add]
    congr 1
    ring
  have h2 : u * Real.exp (c / 2 * x) = 1 := by
    rw [hu, ← Real.exp_add, show -(c / 2) * x + c / 2 * x = 0 by ring, Real.exp_zero]
  have h3 : 2 ≤ Real.exp (c / 2 * x) := by
    have h4 := Real.add_one_le_exp (c / 2 * x)
    linarith only [h4, h]
  have h5 : u * 2 ≤ 1 := by
    rw [← h2]
    exact mul_le_mul_of_nonneg_left h3 hu0.le
  have h6 : u * (u * 2) ≤ u * 1 := mul_le_mul_of_nonneg_left h5 hu0.le
  rw [h1, ← hu]
  linarith only [h6]

end RelaxAux

open RelaxAux RoundsAux

/-- **The scaling of the reference.** A linear map that commutes with operators on the reference and has the squared norm `D
‖tr_1 Y‖²/d` on every scaled `Y` has trace norm at most `√(2 D)` on `X`. Here `d` is the dimension of the first factor. -/
theorem traceNorm_le_of_hsN_scaled {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    {X : Matrix (ι × α) (ι × α) ℂ} (hX : X.PosSemidef) (hX1 : X.trace.re ≤ 1)
    (Φ : Matrix (ι × α) (ι × α) ℂ → Matrix (ι × α) (ι × α) ℂ) (hH : (Φ X).IsHermitian)
    (hΦ : ∀ (g : Matrix α α ℂ) (Y : Matrix (ι × α) (ι × α) ℂ),
      Φ (((1 : Matrix ι ι ℂ) ⊗ₖ g) * Y * ((1 : Matrix ι ι ℂ) ⊗ₖ g)) = ((1 : Matrix ι ι ℂ) ⊗ₖ g) * Φ Y *
        ((1 : Matrix ι ι ℂ) ⊗ₖ g))
    {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ g : Matrix α α ℂ, gᴴ = g → Fintype.card ι * hsN (Φ (((1 : Matrix ι ι ℂ) ⊗ₖ g) * X * ((1 : Matrix ι ι ℂ) ⊗ₖ g))) ≤
      D * hsN (traceOut (((1 : Matrix ι ι ℂ) ⊗ₖ g) * X * ((1 : Matrix ι ι ℂ) ⊗ₖ g)))) :
    ApproxDesign.traceNorm (Φ X) ≤ √(2 * D) := by
  obtain ⟨A, hAd⟩ : ∃ A : Matrix α α ℂ, A = traceOut X := ⟨_, rfl⟩
  have hA : A.PosSemidef := by
    rw [hAd]
    exact posSemidef_traceOut hX
  have hAt : A.trace.re = X.trace.re := by rw [hAd, trace_traceOut]
  have hA0 : 0 ≤ A.trace.re := (Complex.nonneg_iff.1 hA.trace_nonneg).1
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (Fintype.card α : ℝ) := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by
    rw [hd]
    exact Nat.cast_nonneg _
  have hd1 : 0 < d + 1 := by linarith only [hd0]
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (d + 1)⁻¹ := ⟨_, rfl⟩
  have he0 : 0 < e := by
    rw [he]
    exact inv_pos.2 hd1
  have he1 : e * (d + 1) = 1 := by rw [he, inv_mul_cancel₀ hd1.ne']
  have hω : (A + (e : ℂ) • (1 : Matrix α α ℂ)).PosDef :=
    (PosDef.one.smul (Complex.zero_lt_real.mpr he0)).posSemidef_add hA
  obtain ⟨P, Q, hP, hQ, hPQ, hQP, hP4, -⟩ := Rqc.exists_fourth_root hω
  have hωt : (P * P * (P * P)).trace.re = A.trace.re + e * d := by
    rw [hP4, trace_add, trace_smul, trace_one, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.natCast_re, hd]
  have hω2 : (P * P * (P * P)).trace.re ≤ 2 := by
    rw [hωt, hAt]
    linarith only [hX1, he1, he0]
  -- the scaled operator
  obtain ⟨p, hp⟩ : ∃ p : Matrix (ι × α) (ι × α) ℂ, p = (1 : Matrix ι ι ℂ) ⊗ₖ P := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Matrix (ι × α) (ι × α) ℂ, u = (1 : Matrix ι ι ℂ) ⊗ₖ Q := ⟨_, rfl⟩
  have hpu : p * u = 1 := by rw [hp, hu, ref_mul_ref, hPQ, one_kronecker_one]
  have hup : u * p = 1 := by rw [hp, hu, ref_mul_ref, hQP, one_kronecker_one]
  have hph : pᴴ = p := by rw [hp, conjTranspose_ref hP]
  have huh : uᴴ = u := by rw [hu, conjTranspose_ref hQ]
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (ι × α) (ι × α) ℂ, Y = u * X * u := ⟨_, rfl⟩
  have hXY : p * Y * p = X := by
    calc p * Y * p = p * u * X * (u * p) := by
          rw [hY]
          simp only [Matrix.mul_assoc]
      _ = X := by rw [hpu, hup, Matrix.one_mul, Matrix.mul_one]
  have hΦX : Φ X = p * Φ Y * p := by
    have h1 := hΦ P Y
    rw [← hp, hXY] at h1
    exact h1
  have hΦY : Φ Y = u * Φ X * u := by
    have h1 := hΦ Q X
    rw [← hu, ← hY] at h1
    exact h1
  have hB : (Φ Y)ᴴ = Φ Y := by
    have h1 : (u * Φ X * u)ᴴ = u * Φ X * u := by
      rw [conjTranspose_mul, conjTranspose_mul, huh, hH.eq, Matrix.mul_assoc]
    rw [hΦY]
    exact h1
  have h1 := ApproxDesign.traceNorm_mul_mul_sq_le hph hB
  rw [← hΦX] at h1
  -- the two factors
  have h2 : (p * p * (p * p)).trace.re = Fintype.card ι * (P * P * (P * P)).trace.re := by
    have e1 : p * p * (p * p) = (1 : Matrix ι ι ℂ) ⊗ₖ (P * P * (P * P)) := by rw [hp, ref_mul_ref, ref_mul_ref]
    rw [e1, trace_kronecker, trace_one, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  have h3 : (Φ Y * Φ Y).trace.re = hsN (Φ Y) := by
    unfold hsN
    rw [hB]
  have h4 : Fintype.card ι * hsN (Φ Y) ≤ D * hsN (traceOut Y) := by
    have h5 := h Q hQ
    rw [← hu, ← hY] at h5
    exact h5
  have h5 : hsN (traceOut Y) ≤ 1 := by
    have e1 : traceOut Y = Q * A * Q := by rw [hY, hu, hAd, traceOut_ref_mul_ref]
    rw [e1]
    refine (hsN_scaled_le hA he0.le hQ hPQ hQP hP4).trans ?_
    rw [hAt]
    exact hX1
  have h6 : Fintype.card ι * hsN (Φ Y) ≤ D := h4.trans (mul_le_of_le_one_right hD h5)
  have hω0 : 0 ≤ (P * P * (P * P)).trace.re := by
    rw [hωt]
    exact add_nonneg hA0 (mul_nonneg he0.le hd0)
  refine Real.le_sqrt_of_sq_le ?_
  rw [h2, h3] at h1
  calc ApproxDesign.traceNorm (Φ X) ^ 2 ≤ Fintype.card ι * (P * P * (P * P)).trace.re * hsN (Φ Y) := h1
    _ = (P * P * (P * P)).trace.re * (Fintype.card ι * hsN (Φ Y)) := by ring
    _ ≤ (P * P * (P * P)).trace.re * D := mul_le_mul_of_nonneg_left h6 hω0
    _ ≤ 2 * D := mul_le_mul_of_nonneg_right hω2 hD

/-- **Relaxation of typical operators.** -/
theorem exists_typical_relaxation {q : ℕ} (hq : 2 ≤ q) (r r' : ℕ) {ρ : ℝ} (hρ : 2 / ((q : ℝ) ^ 2 + 1) < ρ) (hρ1 : ρ < 1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ (c C D : ℝ) (n₀ : ℕ), 0 < c ∧ 0 ≤ D ∧
      ∀ (n a s : ℕ) (α : Type) [Fintype α] [DecidableEq α] (X : SecOp n q (r + 1) (r' + 1) α), n₀ ≤ n → Even n →
        X.PosSemidef → X.trace.re ≤ 1 → Typ (δ * n) X → Real.log n / (2 * Real.log (1 / ρ)) + C ≤ a → a ≤ n →
          ApproxDesign.traceNorm (matchOut (r + 1) (r' + 1) α n (a + s) X - haarCE (r + 1) (r' + 1) α X) ≤
            Real.exp (-c * n) + D * (9 / 10 : ℝ) ^ s := by
  have hq1 : 1 ≤ q := by omega
  have hr0 : 0 < ρ := lt_of_le_of_lt (by positivity) hρ
  obtain ⟨δ₁, hδ₁, H1⟩ := exists_isTrunc hq r r'
  obtain ⟨δ₂, hδ₂, H2⟩ := exists_hsN_roundsOut_le hq r r' hρ hρ1
  obtain ⟨δ₃, hδ₃, H3⟩ := exists_traceNorm_roundsOut_le hq r r'
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun δ hδ hδ' => ?_⟩
  obtain ⟨n₁, H1⟩ := H1 δ hδ (hδ'.trans (min_le_left _ _))
  obtain ⟨C₁, D₁, J, m, n₂, hD₁, H2⟩ := H2 δ hδ (hδ'.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨c, hc, H3⟩ := H3 δ hδ (hδ'.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨n₃, H3⟩ := H3 J m
  obtain ⟨n₄, hn₄⟩ := exists_nat_ge (2 / c)
  refine ⟨c / 2, |C₁| + ((J * m : ℕ) : ℝ), √(2 * D₁), max (max n₁ n₂) (max n₃ (max n₄ 2)), half_pos hc,
    Real.sqrt_nonneg _, ?_⟩
  intro n a s α _ _ X hn heven hX hX1 hT ha han
  have hn₁ : n₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn₂ : n₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn₃ : n₃ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn₄' : n₄ ≤ n := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
  have hn2 : 2 ≤ n := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
  have hcn : 2 ≤ c * n := by
    have h1 := (div_le_iff₀ hc).1 (hn₄.trans (Nat.cast_le.2 hn₄'))
    linarith only [h1]
  -- the last `J m` of the first `a` layers are the rounds
  have hJa : J * m ≤ a := by
    have h1 := log_div_nonneg hr0 hρ1 n
    have h2 : ((J * m : ℕ) : ℝ) ≤ a := by linarith only [h1, ha, abs_nonneg C₁]
    exact_mod_cast h2
  obtain ⟨b, hb⟩ : ∃ b, a = b + J * m := ⟨a - J * m, (Nat.sub_add_cancel hJa).symm⟩
  have hb1 : Real.log n / (2 * Real.log (1 / ρ)) + C₁ ≤ b := by
    rw [hb, Nat.cast_add] at ha
    linarith only [ha, le_abs_self C₁]
  have hbn : b ≤ n := by
    rw [hb] at han
    exact (Nat.le_add_right _ _).trans han
  obtain ⟨P, hP⟩ := H1 n hn₁
  obtain ⟨R, hR⟩ : ∃ R : SecOp n q (r + 1) (r' + 1) α → SecOp n q (r + 1) (r' + 1) α, ∀ Z, R Z =
      roundsOut P m J (matchOut (r + 1) (r' + 1) α n b Z) := ⟨_, fun _ => rfl⟩
  have hRp : (R X).PosSemidef := by
    rw [hR]
    exact posSemidef_roundsOut hP m J (posSemidef_matchOut (r + 1) (r' + 1) α b hX)
  obtain ⟨M, hM⟩ : ∃ M : SecOp n q (r + 1) (r' + 1) α, M = matchOut (r + 1) (r' + 1) α n (b + J * m) X := ⟨_, rfl⟩
  have hMp : M.PosSemidef := by
    rw [hM]
    exact posSemidef_matchOut (r + 1) (r' + 1) α (b + J * m) hX
  have hE := isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) α
  obtain ⟨E, hEd⟩ : ∃ E : SecOp n q (r + 1) (r' + 1) α, E = M - R X := ⟨_, rfl⟩
  have hEh : E.IsHermitian := by
    rw [hEd]
    exact hMp.isHermitian.sub hRp.isHermitian
  -- the error of the truncations
  have t1 : ApproxDesign.traceNorm E ≤ Real.exp (-c * n) := by
    have h1 := H3 n b P α X hn₃ heven hP hX hT hbn
    rw [← hR, ← hM, ← hEd] at h1
    exact h1.trans (mul_le_of_le_one_right (Real.exp_pos _).le hX1)
  have t2 : ApproxDesign.traceNorm (matchOut (r + 1) (r' + 1) α n s E - haarCE (r + 1) (r' + 1) α E) ≤
      Real.exp (-(c / 2) * n) := by
    have h1 := traceNorm_matchOut_le s hEh
    have h2 : ApproxDesign.traceNorm (haarCE (r + 1) (r' + 1) α E) ≤ ApproxDesign.traceNorm E :=
      traceNorm_map_le (haarCE (r + 1) (r' + 1) α) (fun Z hZ => hE.posSemidef Z hZ)
        (fun Z => congrArg Complex.re (hE.trace Z)) hEh
    have h3 : (haarCE (r + 1) (r' + 1) α E).IsHermitian := by
      show (haarCE (r + 1) (r' + 1) α E)ᴴ = haarCE (r + 1) (r' + 1) α E
      rw [← hE.map_conjTranspose, hEh.eq]
    have h4 := StrongKDesign.traceNorm_sub_le (isHermitian_matchOut s hEh) h3
    have h5 := two_mul_exp_le hcn
    linarith only [t1, h1, h2, h4, h5]
  -- the truncated operator
  have hs0 : 0 ≤ (9 / 10 : ℝ) ^ s := by positivity
  have t3 : ApproxDesign.traceNorm (matchOut (r + 1) (r' + 1) α n s (R X) - haarCE (r + 1) (r' + 1) α (R X)) ≤
      √(2 * (D₁ * ((9 / 10 : ℝ) ^ s) ^ 2)) := by
    refine traceNorm_le_of_hsN_scaled hX hX1
      (fun Z => matchOut (r + 1) (r' + 1) α n s (R Z) - haarCE (r + 1) (r' + 1) α (R Z)) ?_ ?_
      (mul_nonneg hD₁ (sq_nonneg _)) ?_
    · exact (posSemidef_matchOut (r + 1) (r' + 1) α s hRp).isHermitian.sub (hE.posSemidef _ hRp).isHermitian
    · intro g Z
      have hRg : R (((1 : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) ⊗ₖ g) * Z *
          ((1 : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) ⊗ₖ g)) =
          ((1 : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) ⊗ₖ g) * R Z *
            ((1 : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) ⊗ₖ g) := by
        rw [hR, hR, matchOut_mul_mul_of_haarCE_fixed (r + 1) (r' + 1) α b (haarCE_ref g) (haarCE_ref g), roundsOut_ref_mul]
      show matchOut (r + 1) (r' + 1) α n s (R _) - haarCE (r + 1) (r' + 1) α (R _) =
        ((1 : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) ⊗ₖ g) *
          (matchOut (r + 1) (r' + 1) α n s (R Z) - haarCE (r + 1) (r' + 1) α (R Z)) *
            ((1 : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) ⊗ₖ g)
      rw [hRg, matchOut_mul_mul_of_haarCE_fixed (r + 1) (r' + 1) α s (haarCE_ref g) (haarCE_ref g),
        hE.map_mul_mul_of_fixed (haarCE_ref g) (haarCE_ref g), Matrix.mul_sub, Matrix.sub_mul]
    · intro g hg
      obtain ⟨Z, hZ⟩ : ∃ Z : SecOp n q (r + 1) (r' + 1) α, Z =
          ((1 : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) ⊗ₖ g) * X *
            ((1 : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) ⊗ₖ g) := ⟨_, rfl⟩
      have hZp : Z.PosSemidef := by
        have h1 := hX.mul_mul_conjTranspose_same
          ((1 : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) ⊗ₖ g)
        rw [conjTranspose_ref hg, ← hZ] at h1
        exact h1
      have hZT : Typ (δ * n) Z := by
        rw [hZ]
        exact (hT.ref_mul hq1 g).mul_right _
      show (Fintype.card (PReg n q (r + 1) (r' + 1)) : ℝ) * hsN (matchOut (r + 1) (r' + 1) α n s (R _) -
        haarCE (r + 1) (r' + 1) α (R _)) ≤ _
      rw [← hZ, natCast_card_PReg, hsN_traceOut_eq_refNorm hq1 Z]
      have h1 := hsN_matchOut_sub_haarCE_le (r + 1) (r' + 1) α hq hn2 s (R Z)
      have h2 : hsN (R Z) ≤ D₁ * refNorm (pT Z) ^ 2 := by
        rw [hR]
        exact H2 n b P α Z hn₂ heven hP hZp hZT hb1 hbn
      have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
      have hQ : (0 : ℝ) ≤ (q : ℝ) ^ ((r + 1 + (r' + 1)) * n) := pow_nonneg (Nat.cast_nonneg q) _
      refine (mul_le_mul_of_nonneg_left h3 hQ).trans (le_of_eq ?_)
      ring
  have t4 : √(2 * (D₁ * ((9 / 10 : ℝ) ^ s) ^ 2)) = √(2 * D₁) * (9 / 10 : ℝ) ^ s := by
    rw [← mul_assoc, Real.sqrt_mul (mul_nonneg zero_le_two hD₁), Real.sqrt_sq hs0]
  -- the two parts together
  have d1 : matchOut (r + 1) (r' + 1) α n s E = matchOut (r + 1) (r' + 1) α n s M -
      matchOut (r + 1) (r' + 1) α n s (R X) := by
    rw [hEd]
    exact map_sub _ _ _
  have d2 : haarCE (r + 1) (r' + 1) α E = haarCE (r + 1) (r' + 1) α M - haarCE (r + 1) (r' + 1) α (R X) := by
    rw [hEd]
    exact map_sub _ _ _
  have d3 : matchOut (r + 1) (r' + 1) α n (a + s) X = matchOut (r + 1) (r' + 1) α n s M := by
    rw [hb, hM]
    exact matchOut_add (r + 1) (r' + 1) α (b + J * m) s X
  have d4 : haarCE (r + 1) (r' + 1) α M = haarCE (r + 1) (r' + 1) α X := by rw [hM, haarCE_matchOut]
  have d5 : matchOut (r + 1) (r' + 1) α n (a + s) X - haarCE (r + 1) (r' + 1) α X =
      (matchOut (r + 1) (r' + 1) α n s E - haarCE (r + 1) (r' + 1) α E) +
        (matchOut (r + 1) (r' + 1) α n s (R X) - haarCE (r + 1) (r' + 1) α (R X)) := by
    rw [d1, d2, d3, d4]
    abel
  have h3 : (haarCE (r + 1) (r' + 1) α E).IsHermitian := by
    show (haarCE (r + 1) (r' + 1) α E)ᴴ = haarCE (r + 1) (r' + 1) α E
    rw [← hE.map_conjTranspose, hEh.eq]
  have h4 := traceNorm_add_le ((isHermitian_matchOut s hEh).sub h3)
    ((posSemidef_matchOut (r + 1) (r' + 1) α s hRp).isHermitian.sub (hE.posSemidef _ hRp).isHermitian)
  rw [d5]
  rw [t4] at t3
  linarith only [h4, t2, t3]

end StrongKDesign.MatchAdd

end
