import RqcLean.Channel.Index
import RqcLean.Entropy.Klein
import Mathlib.LinearAlgebra.Lagrange

/-!
# The polar isometry of an intertwiner

Eisert's Lemma 6.1 (`Notes/strong_designs_lattice_rewrite`, §6.1) in generic form. Let `A : K → H` be a linear map
(a matrix `Matrix m n ℂ`) that intertwines two unitary representations, `u A = A v`. Its polar part

  `J = A† (A A†)^{-1/2} : H → K`   (the inverse square root taken on the support of `A A†`)

is a partial isometry with initial projection the range projection `Π` of `A` (`J† J = Π`, `Π A = A`), and it
intertwines the representations the other way round, `J u = v J`. Consequently, for every operator `X` supported in
`ran Π`, conjugation by `J` carries `X` isometrically into `K`, commutes with every twirl (`J (E_u X) J† = E_v (J X J†)`)
and preserves the relative entropy. No bound on the inverse Gram matrix enters.

In Eisert's application `A = Σ_{ij} V_{ij} ⊗ ⟨ij|`, where `V_{ij}` inserts the normalized global EPR vector into the
forward copy `i` and the conjugate copy `j`; `ran A` is the paired sector `ran P`, and `J` identifies the `(p, p')`
twirl on `ran P` with the `(p − 1, p' − 1)` twirl with the multiplicity register `ℂ^{pp'}` added to the reference.

## Main results

* `gramInvSqrt A = (A A†)^{-1/2}`, `polarIso A = A† (A A†)^{-1/2}`, `rangeProj A`;
* `conjTranspose_polarIso_mul_polarIso`: `J† J = Π`; `rangeProj_mul_rangeProj`, `conjTranspose_rangeProj`:
  `Π` is an orthogonal projection; `rangeProj_mul_self`: `Π A = A`; `rangeProj_eq_mul`: `Π = A B` (so
  `ran Π = ran A`); `polarIso_mul_rangeProj`: `J Π = J`;
* `polarIso_mul_eq`: `u A = A v` with `u, v` unitary gives `J u = v J`; `rangeProj_mul_comm`: `Π u = u Π`;
* `polarIso_conj_conj`: `J (u X u†) J† = v (J X J†) v†`; `conjTranspose_polarIso_conj`: `J† (J X J†) J = Π X Π`;
* `polarIso_groupTwirl`: `J (E_π X) J† = E_{π'} (J X J†)` for group twirls of intertwined representations;
* `mint_conj_rect`: a rectangular constant conjugation commutes with an entrywise integral.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace Rqc

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

section Polar
open scoped Matrix.Norms.L2Operator MatrixOrder

/-- `(A A†)^{-1/2}`, inverted on the support of `A A†` and `0` on its kernel (`(√0)⁻¹ = 0`). -/
def gramInvSqrt (A : Matrix m n ℂ) : Matrix m m ℂ := cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (A * Aᴴ)

/-- The polar isometry `J = A† (A A†)^{-1/2}` of `A`. -/
def polarIso (A : Matrix m n ℂ) : Matrix n m ℂ := Aᴴ * gramInvSqrt A

/-- The range projection `Π = 1_{(0,∞)}(A A†)` of `A`, written `x ↦ x (√x)⁻²`. -/
def rangeProj (A : Matrix m n ℂ) : Matrix m m ℂ := cfc (fun x : ℝ => x * (Real.sqrt x)⁻¹ ^ 2) (A * Aᴴ)

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
theorem isSelfAdjoint_gram (A : Matrix m n ℂ) : IsSelfAdjoint (A * Aᴴ) :=
  (isHermitian_mul_conjTranspose_self A).isSelfAdjoint

omit [DecidableEq n] in
theorem spectrum_gram_nonneg (A : Matrix m n ℂ) : ∀ x ∈ spectrum ℝ (A * Aᴴ), 0 ≤ x :=
  spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 (posSemidef_self_mul_conjTranspose A))

omit [DecidableEq n] in
theorem continuousOn_spectrum_gram (A : Matrix m n ℂ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ (A * Aᴴ)) :=
  (Matrix.finite_real_spectrum).continuousOn f

/-- `x (√x)⁻² ∈ {0, 1}` for `x ≥ 0`. -/
theorem mul_inv_sqrt_sq_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x * (Real.sqrt x)⁻¹ ^ 2 = if x = 0 then 0 else 1 := by
  rcases hx.eq_or_lt with h | h
  · subst h; simp
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' h.ne'), inv_pow, Real.sq_sqrt hx, mul_inv_cancel₀ h.ne']

omit [DecidableEq n] in
theorem conjTranspose_gramInvSqrt (A : Matrix m n ℂ) : (gramInvSqrt A)ᴴ = gramInvSqrt A :=
  (cfc_predicate (p := IsSelfAdjoint) _ _).isHermitian.eq

omit [DecidableEq n] in
theorem conjTranspose_rangeProj (A : Matrix m n ℂ) : (rangeProj A)ᴴ = rangeProj A :=
  (cfc_predicate (p := IsSelfAdjoint) _ _).isHermitian.eq

omit [DecidableEq n] in
/-- `Π = (A A†)^{-1/2} (A A†) (A A†)^{-1/2}`. -/
theorem rangeProj_eq_conj (A : Matrix m n ℂ) :
    rangeProj A = gramInvSqrt A * (A * Aᴴ) * gramInvSqrt A := by
  have hc := continuousOn_spectrum_gram A
  have hsa := isSelfAdjoint_gram A
  unfold rangeProj gramInvSqrt
  conv_rhs => enter [1, 2]; rw [← cfc_id' ℝ (A * Aᴴ)]
  rw [← cfc_mul _ _ _ (hc _) (hc _), ← cfc_mul _ _ _ (hc _) (hc _)]
  exact cfc_congr fun x _ => by ring

omit [DecidableEq n] in
/-- **`J† J = Π`**: the polar part is a partial isometry with initial projection the range projection. -/
theorem conjTranspose_polarIso_mul_polarIso (A : Matrix m n ℂ) :
    (polarIso A)ᴴ * polarIso A = rangeProj A := by
  rw [polarIso, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_gramInvSqrt, rangeProj_eq_conj]
  simp only [Matrix.mul_assoc]

omit [DecidableEq n] in
/-- `Π` is idempotent. -/
theorem rangeProj_mul_rangeProj (A : Matrix m n ℂ) : rangeProj A * rangeProj A = rangeProj A := by
  have hc := continuousOn_spectrum_gram A
  unfold rangeProj
  rw [← cfc_mul _ _ _ (hc _) (hc _)]
  refine cfc_congr fun x hx => ?_
  rw [mul_inv_sqrt_sq_of_nonneg (spectrum_gram_nonneg A x hx)]
  split_ifs <;> simp

omit [DecidableEq n] in
/-- `Π = A B` with `B = A† (A A†)^{-1/2} (A A†)^{-1/2}`: the range of `Π` lies in the range of `A`. -/
theorem rangeProj_eq_mul (A : Matrix m n ℂ) :
    rangeProj A = A * (Aᴴ * gramInvSqrt A * gramInvSqrt A) := by
  have hc := continuousOn_spectrum_gram A
  have hsa := isSelfAdjoint_gram A
  have h1 : rangeProj A = (A * Aᴴ) * (gramInvSqrt A * gramInvSqrt A) := by
    unfold rangeProj gramInvSqrt
    conv_rhs => enter [1]; rw [← cfc_id' ℝ (A * Aᴴ)]
    rw [← cfc_mul _ _ _ (hc _) (hc _), ← cfc_mul _ _ _ (hc _) (hc _)]
    exact cfc_congr fun x _ => by ring
  rw [h1]; simp only [Matrix.mul_assoc]

omit [DecidableEq n] in
/-- **`Π A = A`**: the range projection fixes the range of `A`. -/
theorem rangeProj_mul_self (A : Matrix m n ℂ) : rangeProj A * A = A := by
  have hc := continuousOn_spectrum_gram A
  have hsa := isSelfAdjoint_gram A
  set B : Matrix m n ℂ := (1 - rangeProj A) * A with hB
  have hQ : (1 - rangeProj A)ᴴ = 1 - rangeProj A := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_rangeProj]
  have h1 : 1 - rangeProj A = cfc (fun x : ℝ => 1 - x * (Real.sqrt x)⁻¹ ^ 2) (A * Aᴴ) := by
    rw [cfc_sub _ _ _ (hc _) (hc _), cfc_const_one ℝ (A * Aᴴ)]; rfl
  have hBB : B * Bᴴ = 0 := by
    rw [hB, conjTranspose_mul, hQ, show (1 - rangeProj A) * A * (Aᴴ * (1 - rangeProj A))
      = (1 - rangeProj A) * (A * Aᴴ) * (1 - rangeProj A) by simp only [Matrix.mul_assoc], h1]
    conv_lhs => enter [1, 2]; rw [← cfc_id' ℝ (A * Aᴴ)]
    rw [← cfc_mul _ _ _ (hc _) (hc _), ← cfc_mul _ _ _ (hc _) (hc _)]
    rw [cfc_congr (g := fun _ => (0 : ℝ)) fun x hx => ?_, cfc_const_zero]
    rw [mul_inv_sqrt_sq_of_nonneg (spectrum_gram_nonneg A x hx)]
    split_ifs with h <;> simp [h]
  have hB0 : B = 0 := (trace_mul_conjTranspose_self_eq_zero_iff).1 (by rw [hBB, trace_zero])
  rw [hB, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hB0
  exact hB0.symm

omit [DecidableEq n] in
/-- **`J Π = J`**. -/
theorem polarIso_mul_rangeProj (A : Matrix m n ℂ) : polarIso A * rangeProj A = polarIso A := by
  have hc := continuousOn_spectrum_gram A
  rw [polarIso, Matrix.mul_assoc]
  congr 1
  unfold gramInvSqrt rangeProj
  rw [← cfc_mul _ _ _ (hc _) (hc _)]
  refine cfc_congr fun x hx => ?_
  rw [mul_inv_sqrt_sq_of_nonneg (spectrum_gram_nonneg A x hx)]
  split_ifs with h
  · simp [h]
  · simp

omit [DecidableEq n] in
/-- `J J†` is an orthogonal projection (the final projection of `J`). -/
theorem polarIso_mul_conjTranspose_idem (A : Matrix m n ℂ) :
    polarIso A * (polarIso A)ᴴ * (polarIso A * (polarIso A)ᴴ) = polarIso A * (polarIso A)ᴴ := by
  have h : polarIso A * (polarIso A)ᴴ * (polarIso A * (polarIso A)ᴴ)
      = polarIso A * ((polarIso A)ᴴ * polarIso A) * (polarIso A)ᴴ := by simp only [Matrix.mul_assoc]
  rw [h, conjTranspose_polarIso_mul_polarIso, polarIso_mul_rangeProj]

/-- From `u A = A v` with `u`, `v` unitary: `A† u = v A†`. -/
theorem conjTranspose_mul_eq_of_intertwine {A : Matrix m n ℂ} {u : Matrix m m ℂ} {v : Matrix n n ℂ}
    (hu : u ∈ unitaryGroup m ℂ) (hv : v ∈ unitaryGroup n ℂ) (h : u * A = A * v) : Aᴴ * u = v * Aᴴ := by
  have hu1 : uᴴ * u = 1 := mem_unitaryGroup_iff'.1 hu
  have hv1 : v * vᴴ = 1 := mem_unitaryGroup_iff.1 hv
  have e : A * vᴴ = uᴴ * A := by
    calc A * vᴴ = uᴴ * u * A * vᴴ := by rw [hu1, Matrix.one_mul]
      _ = uᴴ * (A * v) * vᴴ := by rw [← h]; simp only [Matrix.mul_assoc]
      _ = uᴴ * A := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hv1, Matrix.mul_one]
  have := congrArg conjTranspose e
  rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose,
    eq_comm] at this

/-- `u` commutes with the Gram matrix `A A†` when `u A = A v`, `u`, `v` unitary. -/
theorem commute_gram_of_intertwine {A : Matrix m n ℂ} {u : Matrix m m ℂ} {v : Matrix n n ℂ}
    (hu : u ∈ unitaryGroup m ℂ) (hv : v ∈ unitaryGroup n ℂ) (h : u * A = A * v) : Commute (A * Aᴴ) u := by
  show A * Aᴴ * u = u * (A * Aᴴ)
  rw [Matrix.mul_assoc, conjTranspose_mul_eq_of_intertwine hu hv h, ← Matrix.mul_assoc, ← h,
    Matrix.mul_assoc]

/-- **Intertwining** (Eisert (6.2)): `u A = A v` with `u`, `v` unitary gives `J u = v J`. -/
theorem polarIso_mul_eq {A : Matrix m n ℂ} {u : Matrix m m ℂ} {v : Matrix n n ℂ}
    (hu : u ∈ unitaryGroup m ℂ) (hv : v ∈ unitaryGroup n ℂ) (h : u * A = A * v) :
    polarIso A * u = v * polarIso A := by
  have hg : gramInvSqrt A * u = u * gramInvSqrt A :=
    (Commute.cfc_real (commute_gram_of_intertwine hu hv h) _).eq
  calc polarIso A * u = Aᴴ * (gramInvSqrt A * u) := by rw [polarIso, Matrix.mul_assoc]
    _ = (Aᴴ * u) * gramInvSqrt A := by rw [hg, Matrix.mul_assoc]
    _ = v * polarIso A := by rw [conjTranspose_mul_eq_of_intertwine hu hv h, polarIso, Matrix.mul_assoc]

/-- `Π u = u Π` when `u A = A v`, `u`, `v` unitary. -/
theorem rangeProj_mul_comm {A : Matrix m n ℂ} {u : Matrix m m ℂ} {v : Matrix n n ℂ}
    (hu : u ∈ unitaryGroup m ℂ) (hv : v ∈ unitaryGroup n ℂ) (h : u * A = A * v) :
    rangeProj A * u = u * rangeProj A :=
  (Commute.cfc_real (commute_gram_of_intertwine hu hv h) _).eq

/-- Conjugation by `J` intertwines the conjugations: `J (u X u†) J† = v (J X J†) v†`. -/
theorem polarIso_conj_conj {A : Matrix m n ℂ} {u : Matrix m m ℂ} {v : Matrix n n ℂ}
    (hu : u ∈ unitaryGroup m ℂ) (hv : v ∈ unitaryGroup n ℂ) (h : u * A = A * v) (X : Matrix m m ℂ) :
    polarIso A * (u * X * uᴴ) * (polarIso A)ᴴ = v * (polarIso A * X * (polarIso A)ᴴ) * vᴴ := by
  have e := polarIso_mul_eq hu hv h
  have e' : uᴴ * (polarIso A)ᴴ = (polarIso A)ᴴ * vᴴ := by
    rw [← conjTranspose_mul, ← conjTranspose_mul, e]
  calc polarIso A * (u * X * uᴴ) * (polarIso A)ᴴ = (polarIso A * u) * X * (uᴴ * (polarIso A)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [e, e']; simp only [Matrix.mul_assoc]

omit [DecidableEq n] in
/-- `J† (J X J†) J = Π X Π`: conjugation by `J` is injective on operators supported in `ran Π`. -/
theorem conjTranspose_polarIso_conj (A : Matrix m n ℂ) (X : Matrix m m ℂ) :
    (polarIso A)ᴴ * (polarIso A * X * (polarIso A)ᴴ) * polarIso A = rangeProj A * X * rangeProj A := by
  rw [← conjTranspose_polarIso_mul_polarIso]; simp only [Matrix.mul_assoc]

/-! ### Functional calculus and relative entropy under a partial isometry -/

/-- A real function agrees with a polynomial on any finite set (Lagrange interpolation). -/
theorem exists_polynomial_eqOn (s : Finset ℝ) (f : ℝ → ℝ) : ∃ p : Polynomial ℝ, ∀ x ∈ s, p.eval x = f x :=
  ⟨Lagrange.interpolate s id f, fun _ hx => Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hx⟩

/-- `(K X K†)^k = K X^k K†` for `k ≥ 1` when `K† K X = X`. -/
theorem conj_pow_succ {K : Matrix n m ℂ} {X : Matrix m m ℂ} (hKX : Kᴴ * K * X = X) (k : ℕ) :
    (K * X * Kᴴ) ^ (k + 1) = K * X ^ (k + 1) * Kᴴ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    calc K * X ^ (k + 1) * Kᴴ * (K * X * Kᴴ) = K * X ^ (k + 1) * (Kᴴ * K * X) * Kᴴ := by
          simp only [Matrix.mul_assoc]
      _ = K * X ^ (k + 1 + 1) * Kᴴ := by rw [hKX, pow_succ X (k + 1), Matrix.mul_assoc K]

/-- **Functional calculus commutes with a partial isometry on its support.** If `K† K X = X` for a Hermitian `X`
and `f 0 = 0`, then `f(K X K†) = K f(X) K†`. -/
theorem cfc_conj_of_supp {K : Matrix n m ℂ} {X : Matrix m m ℂ} (hX : X.IsHermitian) (hKX : Kᴴ * K * X = X)
    (f : ℝ → ℝ) (hf : f 0 = 0) : cfc f (K * X * Kᴴ) = K * cfc f X * Kᴴ := by
  have hXsa : IsSelfAdjoint X := hX.isSelfAdjoint
  have hYsa : IsSelfAdjoint (K * X * Kᴴ) := (isHermitian_mul_mul_conjTranspose K hX).isSelfAdjoint
  obtain ⟨p, hp⟩ := exists_polynomial_eqOn ((Matrix.finite_real_spectrum (A := X)).toFinset ∪
    (Matrix.finite_real_spectrum (A := K * X * Kᴴ)).toFinset ∪ {0}) f
  have hY : cfc f (K * X * Kᴴ) = cfc p.eval (K * X * Kᴴ) :=
    cfc_congr fun x hx => (hp x (by simp [hx])).symm
  have hXp : cfc f X = cfc p.eval X := cfc_congr fun x hx => (hp x (by simp [hx])).symm
  have hp0 : p.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hp 0 (by simp), hf]
  rw [hY, hXp, cfc_polynomial p _ hYsa, cfc_polynomial p _ hXsa, Polynomial.aeval_eq_sum_range,
    Polynomial.aeval_eq_sum_range, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases i with _ | i
  · simp [hp0]
  · rw [conj_pow_succ hKX, Matrix.mul_smul, Matrix.smul_mul]

/-- `log(K X K†) = K (log X) K†` when `K† K X = X`, `X` Hermitian. -/
theorem mlog_conj_of_supp {K : Matrix n m ℂ} {X : Matrix m m ℂ} (hX : X.IsHermitian) (hKX : Kᴴ * K * X = X) :
    mlog (K * X * Kᴴ) = K * mlog X * Kᴴ := by
  rw [mlog_eq_log, mlog_eq_log]
  exact cfc_conj_of_supp hX hKX Real.log Real.log_zero

/-- **Relative entropy is invariant under a partial isometry on its support.** If `X, Y` are Hermitian and
supported in the initial space of `K` (`Π X = X Π = X`, `Π Y = Y`, `Π = K† K`), then `D(K X K†‖K Y K†) = D(X‖Y)`. -/
theorem Drel_conj_of_supp {K : Matrix n m ℂ} {X Y : Matrix m m ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hKX : Kᴴ * K * X = X) (hXK : X * (Kᴴ * K) = X) (hKY : Kᴴ * K * Y = Y) :
    Drel (K * X * Kᴴ) (K * Y * Kᴴ) = Drel X Y := by
  unfold Drel
  rw [mlog_conj_of_supp hX hKX, mlog_conj_of_supp hY hKY, ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  calc (K * X * Kᴴ * (K * (mlog X - mlog Y) * Kᴴ)).trace
        = (K * (X * (Kᴴ * K) * (mlog X - mlog Y) * Kᴴ)).trace := by simp only [Matrix.mul_assoc]
    _ = (X * (Kᴴ * K) * (mlog X - mlog Y) * (Kᴴ * K)).trace := by
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = (Kᴴ * K * X * (mlog X - mlog Y)).trace := by
        rw [hXK, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hKX]

end Polar

/-! ## Twirls under the polar isometry -/

section Twirl

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [DecidableEq m] [DecidableEq n] [Fintype n] in
/-- A constant rectangular conjugation commutes with an entrywise integral:
`J (∫ F) J† = ∫ J F J†`. -/
theorem mint_conj_rect (J : Matrix n m ℂ) {F : Ω → Matrix m m ℂ} (hF : Continuous F) :
    J * mint μ F * Jᴴ = mint μ (fun x => J * F x * Jᴴ) := by
  ext i j
  simp only [mint, mul_apply, of_apply, Finset.sum_mul]
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun k _ =>
    ((integrable_of_cont (hF.matrix_elem k l)).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun k _ => ((integrable_of_cont (hF.matrix_elem k l)).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mul_const, integral_const_mul]

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] (ν : Measure G) [IsProbabilityMeasure ν]

/-- **Twirls commute with the polar isometry** (Eisert, proof of Lemma 6.1). If `π(g) A = A π'(g)` for all `g`, then
`J (E_π X) J† = E_{π'} (J X J†)` for every `X`, `J = polarIso A`. -/
theorem polarIso_groupTwirl (π : G →ₜ* unitaryGroup m ℂ) (π' : G →ₜ* unitaryGroup n ℂ) {A : Matrix m n ℂ}
    (hA : ∀ g, (π g : Matrix m m ℂ) * A = A * (π' g : Matrix n n ℂ)) (X : Matrix m m ℂ) :
    polarIso A * groupTwirl ν π X * (polarIso A)ᴴ = groupTwirl ν π' (polarIso A * X * (polarIso A)ᴴ) := by
  have h := continuous_rep π
  show polarIso A * mint ν (fun g => (π g : Matrix m m ℂ) * X * (π g : Matrix m m ℂ)ᴴ) * (polarIso A)ᴴ
    = mint ν (fun g => (π' g : Matrix n n ℂ) * (polarIso A * X * (polarIso A)ᴴ) * (π' g : Matrix n n ℂ)ᴴ)
  rw [mint_conj_rect _ ((h.matrix_mul continuous_const).matrix_mul h.matrix_conjTranspose)]
  congr 1
  funext g
  exact polarIso_conj_conj (π g).2 (π' g).2 (hA g) X

end Twirl

end Rqc
