import Designs.ApproxDesign.Parallel

/-!
# Relative-error designs are the completely positive order

* `likelihood_iff_momentOrder`: the outcome probabilities of all experiments that query only `U` are within factors
  `a` and `b` of their Haar values iff `a Φ_Haar ≼ Φ_ν ≼ b Φ_Haar` for the `t`-copy channels.
* `relativeIffMomentOrder`: the case `a = 1 - ε`, `b = 1 + ε`.

Proof. Write `T = U^{⊗t} ⊗ 1`. The order of the channels compares the averages of the numbers `⟨z, T X T† z⟩`
(`copyForm`, `momentOrder_iff`) for positive `X` and vectors `z`. Up to normalisation such a number is the probability
of the outcome `z z†` in a parallel experiment (`exists_parallel`), which gives one direction. Conversely, every outcome
probability of an adaptive experiment is a finite sum `∑_r |∑_{f,g} c_r(f, g) (U^{⊗t})_{f g}|²` (`foldl_eq_gram`), and
each term is `⟨z, T X T† z⟩` for `X` the unnormalised maximally entangled projector and `z = c̄_r`
(`copyForm_entangled`).
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign (UG haar)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}

/-! ## The order of the channels, in terms of quadratic forms -/

section Form

variable {R : Type} [Fintype R] [DecidableEq R]

/-- `⟨z, (U^{⊗t} ⊗ 1) X (U^{⊗t} ⊗ 1)† z⟩`. -/
def copyForm (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) (z : (Fin t → ι) × R → ℂ) (U : Matrix ι ι ℂ) : ℂ :=
  star z ⬝ᵥ ((tensorPow t U ⊗ₖ (1 : Matrix R R ℂ)) * X * (tensorPow t U ⊗ₖ (1 : Matrix R R ℂ))ᴴ) *ᵥ z

/-- The output of the `t` copies depends continuously on `U`. -/
theorem continuous_copies (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) :
    Continuous fun U : UG ι => (tensorPow t (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix R R ℂ)) * X *
      (tensorPow t (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix R R ℂ))ᴴ := by
  have hT : Continuous fun U : UG ι => tensorPow t (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix R R ℂ) := by
    refine continuous_matrix fun i j => ?_
    simp only [kroneckerMap_apply, tensorPow, Matrix.of_apply]
    exact (continuous_finsetProd _ fun k _ => continuous_subtype_val.matrix_elem _ _).mul continuous_const
  exact (hT.matrix_mul continuous_const).matrix_mul hT.matrix_conjTranspose

theorem integrable_of_continuous (ν : Measure (UG ι)) [IsFiniteMeasure ν] {f : UG ι → ℂ} (hf : Continuous f) :
    Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem integrable_copyForm (ν : Measure (UG ι)) [IsFiniteMeasure ν]
    (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) (z : (Fin t → ι) × R → ℂ) :
    Integrable (fun U : UG ι => copyForm X z (U : Matrix ι ι ℂ)) ν :=
  integrable_of_continuous ν
    (continuous_const.dotProduct ((continuous_copies X).matrix_mulVec continuous_const))

/-- The quadratic form of the average is the average of the quadratic forms. -/
theorem moment_form (ν : Measure (UG ι)) [IsFiniteMeasure ν] (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ)
    (z : (Fin t → ι) × R → ℂ) :
    (star z ⬝ᵥ moment ν t X *ᵥ z).re = ∫ U : UG ι, (copyForm X z (U : Matrix ι ι ℂ)).re ∂ν := by
  have hi : ∀ i j, Integrable (fun U : UG ι => ((tensorPow t (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix R R ℂ)) * X *
      (tensorPow t (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix R R ℂ))ᴴ) i j) ν := fun i j =>
    integrable_of_continuous ν ((continuous_copies X).matrix_elem i j)
  refine Eq.trans (congrArg Complex.re ?_) (integral_re (integrable_copyForm ν X z)).symm
  simp only [copyForm, dotProduct, mulVec, moment, Matrix.of_apply]
  rw [integral_finsetSum _ fun i _ => (integrable_finsetSum _ fun j _ => (hi i j).mul_const _).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun j _ => (hi i j).mul_const _]
  simp only [integral_mul_const]

theorem moment_isHermitian (ν : Measure (UG ι)) {X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ}
    (hX : X.IsHermitian) : (moment ν t X).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, moment, Matrix.of_apply, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun U => ?_)
  exact (isHermitian_mul_mul_conjTranspose (tensorPow t (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix R R ℂ)) hX).apply i j

/-- A real combination of Hermitian matrices is positive iff its quadratic form is nonnegative. -/
theorem posSemidef_sub_smul_iff {m : Type} [Fintype m] {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (a b : ℝ) : ((a : ℂ) • A - (b : ℂ) • B).PosSemidef ↔
      ∀ z, b * (star z ⬝ᵥ B *ᵥ z).re ≤ a * (star z ⬝ᵥ A *ᵥ z).re := by
  have hre : ∀ z, (star z ⬝ᵥ ((a : ℂ) • A - (b : ℂ) • B) *ᵥ z).re =
      a * (star z ⬝ᵥ A *ᵥ z).re - b * (star z ⬝ᵥ B *ᵥ z).re := fun z => by
    simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_re,
      Complex.re_ofReal_mul]
  have hH : ((a : ℂ) • A - (b : ℂ) • B).IsHermitian := by
    unfold Matrix.IsHermitian
    simp [conjTranspose_sub, conjTranspose_smul, hA.eq, hB.eq]
  refine ⟨fun h z => sub_nonneg.mp (hre z ▸ (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg z)).1), fun h => ?_⟩
  refine .of_dotProduct_mulVec_nonneg hH fun z =>
    Complex.nonneg_iff.mpr ⟨?_, (hH.im_star_dotProduct_mulVec_self z).symm⟩
  rw [hre]
  exact sub_nonneg.mpr (h z)

end Form

/-- The order of the channels compares the averages of `copyForm`. -/
theorem momentOrder_iff (ν : Measure (UG ι)) [IsFiniteMeasure ν] (t : ℕ) (a b : ℝ) :
    MomentOrder ν t a b ↔ ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ),
      X.PosSemidef → ∀ z,
        a * ∫ U : UG ι, (copyForm X z (U : Matrix ι ι ℂ)).re ∂haar ι ≤
            ∫ U : UG ι, (copyForm X z (U : Matrix ι ι ℂ)).re ∂ν ∧
          ∫ U : UG ι, (copyForm X z (U : Matrix ι ι ℂ)).re ∂ν ≤
            b * ∫ U : UG ι, (copyForm X z (U : Matrix ι ι ℂ)).re ∂haar ι := by
  refine forall_congr' fun R => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun X =>
    forall_congr' fun hX => ?_
  have hν := moment_isHermitian ν hX.1
  have hH := moment_isHermitian (haar ι) hX.1
  have h1 := posSemidef_sub_smul_iff hν hH 1 a
  have h2 := posSemidef_sub_smul_iff hH hν b 1
  simp only [Complex.ofReal_one, one_smul, one_mul, moment_form] at h1 h2
  rw [h1, h2, forall_and]

/-! ## From experiments to the order of the channels -/

/-- The normalised projector on a nonzero vector is a possible measurement outcome. -/
theorem exists_effect {m : Type} [Fintype m] [DecidableEq m] {z : m → ℂ} (hz : z ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ (1 - (d : ℂ) • vecMulVec z (star z)).PosSemidef := by
  obtain ⟨hpos, him⟩ := Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hz)
  have hs : star z ⬝ᵥ z = ((star z ⬝ᵥ z).re : ℂ) := Complex.ext rfl (by simpa using him.symm)
  set s := (star z ⬝ᵥ z).re
  refine ⟨s⁻¹, inv_pos.mpr hpos, ?_⟩
  set P := ((s⁻¹ : ℝ) : ℂ) • vecMulVec z (star z) with hP
  have hH : Pᴴ = P := by simp [hP, conjTranspose_smul, conjTranspose_vecMulVec]
  have hPP : P * P = P := by
    rw [hP, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, hs, vecMulVec_smul,
      smul_smul ((s⁻¹ : ℝ) : ℂ) (s : ℂ), ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]
  have : 1 - P = (1 - P)ᴴ * (1 - P) := by
    simp [conjTranspose_sub, hH, sub_mul, mul_sub, hPP]
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

/-- Up to a positive factor, `copyForm X z` is an outcome probability of an experiment that queries only `U`. -/
theorem exists_prob_eq_copyForm [Nonempty ι] {R : Type} [Fintype R] [DecidableEq R]
    {X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ} (hX : X.PosSemidef) (hX0 : X ≠ 0)
    {z : (Fin t → ι) × R → ℂ} (hz : z ≠ 0) :
    ∃ (x : Experiment ι t) (o : x.Outcome) (c : ℝ), x.QueriesOnlyU ∧ 0 < c ∧
      ∀ μ : Measure (UG ι), x.prob μ o = c * ∫ U : UG ι, (copyForm X z (U : Matrix ι ι ℂ)).re ∂μ := by
  obtain ⟨d, hd, hd1⟩ := exists_effect hz
  obtain ⟨htr, him⟩ := Complex.pos_iff.mp (hX.trace_nonneg.lt_of_ne' (mt hX.trace_eq_zero_iff.mp hX0))
  have hs : X.trace = (X.trace.re : ℂ) := Complex.ext rfl (by simpa using him.symm)
  set s := X.trace.re
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htr.ne'
  obtain ⟨x, e, hx, h⟩ := exists_parallel t (((s⁻¹ : ℝ) : ℂ) • X)
    (hX.smul (Complex.zero_le_real.mpr (inv_pos.mpr htr).le))
    (by rw [trace_smul, hs, smul_eq_mul, Complex.ofReal_inv, inv_mul_cancel₀ hs0])
    (fun o : Bool => if o then (d : ℂ) • vecMulVec z (star z) else 1 - (d : ℂ) • vecMulVec z (star z))
    (fun o => by
      cases o
      · simpa using hd1
      · simpa using (posSemidef_vecMulVec_self_star z).smul (Complex.zero_le_real.mpr hd.le))
    (by simp)
  refine ⟨x, e.symm true, d * s⁻¹, hx, mul_pos hd (inv_pos.mpr htr), fun μ => ?_⟩
  rw [Experiment.prob, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp only [h, Equiv.apply_symm_apply, ite_true]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul,
    vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec, smul_eq_mul, smul_eq_mul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, copyForm]
  ring

/-! ## From the order of the channels to experiments -/

/-- The unnormalised maximally entangled projector `∑_{f, g} |f f⟩⟨g g|`. -/
def entangled (T : Type) [DecidableEq T] : Matrix (T × T) (T × T) ℂ :=
  vecMulVec (fun p => if p.1 = p.2 then 1 else 0) (star fun p => if p.1 = p.2 then 1 else 0)

theorem entangled_posSemidef (T : Type) [Fintype T] [DecidableEq T] : (entangled T).PosSemidef :=
  posSemidef_vecMulVec_self_star _

/-- On the maximally entangled projector, `copyForm` is the squared modulus of a linear form in `U^{⊗t}`. -/
theorem copyForm_entangled (z : (Fin t → ι) × (Fin t → ι) → ℂ) (U : Matrix ι ι ℂ) :
    copyForm (entangled (Fin t → ι)) z U = (Complex.normSq (∑ f, ∑ g, tensorPow t U f g * star (z (f, g))) : ℂ) := by
  have hv : (tensorPow t U ⊗ₖ (1 : Matrix (Fin t → ι) (Fin t → ι) ℂ)) *ᵥ (fun p => if p.1 = p.2 then 1 else 0) =
      fun p => tensorPow t U p.1 p.2 := by
    ext p
    simp [mulVec, dotProduct, Fintype.sum_prod_type, one_apply]
  have hz : star z ⬝ᵥ (fun p : (Fin t → ι) × (Fin t → ι) => tensorPow t U p.1 p.2) =
      ∑ f, ∑ g, tensorPow t U f g * star (z (f, g)) := by
    simp [dotProduct, Fintype.sum_prod_type, mul_comm]
  rw [copyForm, entangled, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, hv, vecMulVec_mulVec, dotProduct_smul, hz,
    ← Complex.mul_conj, ← hz, ← Complex.star_def, star_dotProduct]
  simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]

omit [DecidableEq ι] in
/-- A sum over `t + 1` indices, split into the first `t` and the last. -/
theorem sum_snoc {M : Type*} [AddCommMonoid M] (F : (Fin (t + 1) → ι) → M) :
    ∑ f, F f = ∑ f : Fin t → ι, ∑ i, F (Fin.snoc (α := fun _ => ι) f i) := by
  rw [← (Fin.snocEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

open scoped MatrixOrder in
/-- A positive matrix is `L† L` for some `L`. -/
theorem exists_eq_conjTranspose_mul_self {m : Type} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ}
    (hA : A.PosSemidef) : ∃ L : Matrix m m ℂ, A = Lᴴ * L :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg

/-- Bob's final state is `B B†` with `B = ∑_{f, g} (U^{⊗t})_{f g} C_{f g}` and matrices `C_{f g}` that do not depend on
`U`. The columns of `B` belong to the strings of Kraus operators and the columns of a square root of `ρ`. -/
theorem foldl_eq_gram {m κ : Type} [Fintype m] [DecidableEq m] [Fintype κ] {ρ : Matrix (ι × m) (ι × m) ℂ}
    (hρ : ρ.PosSemidef) : ∀ (t : ℕ) (K : Fin t → κ → Matrix (ι × m) (ι × m) ℂ),
    ∃ (S : Type) (_ : Fintype S) (C : (Fin t → ι) → (Fin t → ι) → Matrix (ι × m) S ℂ), ∀ U : Matrix ι ι ℂ,
      Fin.foldl t (fun σ k => (U ⊗ₖ (1 : Matrix m m ℂ)) * (∑ j, K k j * σ * (K k j)ᴴ) *
        (U ⊗ₖ (1 : Matrix m m ℂ))ᴴ) ρ =
      (∑ f, ∑ g, tensorPow t U f g • C f g) * (∑ f, ∑ g, tensorPow t U f g • C f g)ᴴ
  | 0, _ => by
    obtain ⟨y, hy⟩ := exists_eq_conjTranspose_mul_self hρ
    exact ⟨ι × m, inferInstance, fun _ _ => yᴴ, fun U => by simpa [tensorPow] using hy⟩
  | t + 1, K => by
    obtain ⟨S, _, C, hC⟩ := foldl_eq_gram hρ t fun k => K k.castSucc
    let C' : (Fin (t + 1) → ι) → (Fin (t + 1) → ι) → Matrix (ι × m) (κ × S) ℂ := fun f g => Matrix.of fun a r =>
      if a.1 = f (Fin.last t) then (K (Fin.last t) r.1 * C (Fin.init f) (Fin.init g)) (g (Fin.last t), a.2) r.2 else 0
    refine ⟨κ × S, inferInstance, C', fun U => ?_⟩
    rw [Fin.foldl_succ_last, hC]
    set B := ∑ f, ∑ g, tensorPow t U f g • C f g with hB
    have key : ∀ a r, (∑ f, ∑ g, tensorPow (t + 1) U f g • C' f g) a r =
        ((U ⊗ₖ (1 : Matrix m m ℂ)) * (K (Fin.last t) r.1 * B)) a r.2 := by
      intro a r
      have hR : ((U ⊗ₖ (1 : Matrix m m ℂ)) * (K (Fin.last t) r.1 * B)) a r.2 =
          ∑ i, ∑ f, ∑ g, U a.1 i * (tensorPow t U f g * (K (Fin.last t) r.1 * C f g) (i, a.2) r.2) := by
        rw [mul_apply, Fintype.sum_prod_type]
        simp [one_apply, hB, Matrix.mul_sum, Matrix.sum_apply, Finset.mul_sum]
      rw [hR, Finset.sum_comm]
      simp only [C', sum_snoc, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, tensorPow,
        Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.init_snoc, smul_eq_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => by ring
    have hsum : (U ⊗ₖ (1 : Matrix m m ℂ)) * (∑ j, K (Fin.last t) j * (B * Bᴴ) * (K (Fin.last t) j)ᴴ) *
        (U ⊗ₖ (1 : Matrix m m ℂ))ᴴ = ∑ j, ((U ⊗ₖ (1 : Matrix m m ℂ)) * (K (Fin.last t) j * B)) *
          ((U ⊗ₖ (1 : Matrix m m ℂ)) * (K (Fin.last t) j * B))ᴴ := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul, Matrix.mul_assoc]
    rw [hsum]
    ext a b
    rw [mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_apply (N := (_ * _)ᴴ), conjTranspose_apply, key]

/-- Every outcome probability of an experiment that queries only `U` is a sum of averages of `copyForm`. -/
theorem prob_eq_sum_copyForm (x : Experiment ι t) (hx : x.QueriesOnlyU) (o : x.Outcome) :
    ∃ (S : Type) (_ : Fintype S) (z : S → (Fin t → ι) × (Fin t → ι) → ℂ), ∀ (μ : Measure (UG ι)) [IsFiniteMeasure μ],
      x.prob μ o = ∑ r, ∫ U : UG ι, (copyForm (entangled (Fin t → ι)) (z r) (U : Matrix ι ι ℂ)).re ∂μ := by
  obtain ⟨S, _, C, hC⟩ := foldl_eq_gram x.ρ_psd t x.K
  obtain ⟨L, hL⟩ := exists_eq_conjTranspose_mul_self (x.M_psd o)
  refine ⟨(ι × x.Memory) × S, inferInstance, fun r p => star ((L * C p.1 p.2) r.1 r.2), fun μ _ => ?_⟩
  refine Eq.trans ?_ (integral_finsetSum _ fun r _ => (integrable_copyForm μ _ _).re)
  refine integral_congr_ae (.of_forall fun U => ?_)
  have hrun : x.run (U : Matrix ι ι ℂ) = _ := Eq.trans (by simp [Experiment.run, hx _, StrongDesign.Query.apply]) (hC U)
  set B := ∑ f, ∑ g, tensorPow t (U : Matrix ι ι ℂ) f g • C f g with hB
  have hLB : ∀ r : (ι × x.Memory) × S,
      ∑ f, ∑ g, tensorPow t (U : Matrix ι ι ℂ) f g * (L * C f g) r.1 r.2 = (L * B) r.1 r.2 := fun r => by
    simp [hB, Matrix.mul_sum, Matrix.sum_apply]
  have htr : (x.M o * (B * Bᴴ)).trace = ((L * B) * (L * B)ᴴ).trace := by
    rw [hL, conjTranspose_mul, Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simp only [hrun, htr, copyForm_entangled, star_star, hLB, Complex.ofReal_re, Fintype.sum_prod_type (α₂ := S)]
  generalize L * B = D
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.re_sum,
    Complex.ofReal_re]

/-! ## The equivalence -/

/-- **Bounds on likelihood ratios are the completely positive order**: in every experiment that queries only `U`, every
outcome has probability between `a` and `b` times its Haar value, iff `a Φ_Haar ≼ Φ_ν ≼ b Φ_Haar`. -/
theorem likelihood_iff_momentOrder [Nonempty ι] (ν : Measure (UG ι)) [IsProbabilityMeasure ν] (t : ℕ) (a b : ℝ) :
    (∀ x : Experiment ι t, x.QueriesOnlyU → ∀ o,
      a * x.prob (haar ι) o ≤ x.prob ν o ∧ x.prob ν o ≤ b * x.prob (haar ι) o) ↔ MomentOrder ν t a b := by
  rw [momentOrder_iff]
  constructor
  · intro h R _ _ X hX z
    by_cases h0 : X = 0 ∨ z = 0
    · rcases h0 with rfl | rfl <;> simp [copyForm]
    obtain ⟨x, o, c, hx, hc, hp⟩ := exists_prob_eq_copyForm hX (mt .inl h0) (mt .inr h0)
    have := h x hx o
    rw [hp, hp, mul_left_comm, mul_left_comm b] at this
    exact ⟨le_of_mul_le_mul_left this.1 hc, le_of_mul_le_mul_left this.2 hc⟩
  · intro h x hx o
    obtain ⟨S, _, z, hz⟩ := prob_eq_sum_copyForm x hx o
    have h' := fun r => h _ _ (entangled_posSemidef (Fin t → ι)) (z r)
    rw [hz, hz, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun r _ => (h' r).1, Finset.sum_le_sum fun r _ => (h' r).2⟩

/-- **A relative-error design is a bound in the completely positive order.** -/
theorem relativeIffMomentOrder : RelativeIffMomentOrder := by
  intro ι _ _ _ ν hν t ε
  rw [← likelihood_iff_momentOrder, IsRelativeDesign, and_iff_right hν]
  refine forall_congr' fun x => forall_congr' fun _ => forall_congr' fun o => ?_
  rw [abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end ApproxDesign
