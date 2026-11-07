import Mathlib
import BrauerLevels.Config.MomentStatement
import BrauerLevels.Config.Operator
import BrauerLevels.Levels.Sharp

/-!
# Moment operators of the operator model (note §2.1): proofs

Proofs of the statements of `BrauerLevels/Config/MomentStatement.lean` (line numbers refer to
`BrauerLevels/note/main.tex`, §2.1, L116–132).

## Main results

* `operatorTower q` (L119–122): the tower with `H t = Hilb q t` (all operators on `(ℂ^D)^{⊗t}`,
  `D = ∏ₓ qₓ`) and the maps `L`, `R`, `iota` of `Defs.lean`; `operatorTower_A2` (L124): (A2) holds.
  `operatorTower_admissible` turns `OpAdmissible` into `(operatorTower q).Admissible`, and
  `opTop_eq` identifies `opTop` with `(operatorTower q).top`.
* `conjUAdmissible` (L124–130): conjugation `X ↦ U^{⊗t} X U^{†⊗t}` is admissible. The three bullets of
  the note: invariance of `conjMat` under ket and bra re-indexing (`conjMat_ket`, `conjMat_bra`; this
  is `[V(g), U^{⊗t}] = 0`), and the identity `conjU ∘ ι = ι ∘ conjU` (`conjMat_iotaCond`, from
  `U U† = 1` on the last replica); `Tr ∘ conjU = conjU ∘ Tr` follows by taking adjoints
  (`conjMat_conjTranspose : (conjMat U)ᴴ = conjMat U†`).
* `momentFinAdmissible` (L124–125, finitely supported measures): `∑ᵢ wᵢ conjU Uᵢ` is admissible for any
  complex weights.
* `momentAdmissible` (L124–125): the moment operator `Φ^μ` of a random unitary `U : Ω → U(D)` with
  measurable entries, for any finite measure `μ`, is admissible (entries are bounded by `1`, so
  integrable; the identities above integrate entrywise).
* `opAdmissibleOne`, `opAdmissibleAdd`, `opAdmissibleComp`, `opAdmissibleSmul` (L132): closure,
  from the abstract `admissibleAdd`, `admissibleComp`, `admissibleSmul` through
  `operatorTower_admissible` and its converse `OpAdmissible.of_tower`.
* `opNewEigenvalues`, `opRootMultiplicityTop` (L132): Theorem 1.5(c) (`newSpecSubset`,
  `rootMultiplicityTop`) on `operatorTower q`, for any `OpAdmissible` family; specialised to
  moment operators (`momentNewEigenvalues`, `momentRootMultiplicityTop`) and to finite averages
  (`momentFinNewEigenvalues`, `momentFinRootMultiplicityTop`).

The general machinery is `MatFamily`: a family of matrices on `Hilb q t` that is invariant under
ket and bra re-indexing and satisfies `IotaCond` together with its conjugate transpose gives an
admissible family (`MatFamily.opAdmissible`).
-/

open Equiv BrickworkGap MeasureTheory
open scoped Matrix

noncomputable section

namespace BrauerLevels

variable {N : ℕ} {q : Fin N → ℕ}

/-! ### The operator tower -/

/-- The operator model (L119–122) as a `Tower`. -/
def operatorTower (q : Fin N → ℕ) : Tower where
  H t := Hilb q t
  L _ := Lrep
  R _ := Rrep
  L_comm_R _ g h := L_comp_R g h
  L_unitary _ g := adjoint_L g
  R_unitary _ g := adjoint_R g
  ι _ := iota
  A1_L _ g := iota_comp_L g
  A1_R _ g := iota_comp_R g

theorem operatorTower_iotaPow (s k : ℕ) :
    (operatorTower q).iotaPow s k = (iotaPow k : Hilb q s →ₗ[ℂ] Hilb q (s + k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (iota : Hilb q (s + k) →ₗ[ℂ] _) ∘ₗ (operatorTower q).iotaPow s k = iota ∘ₗ iotaPow k
    rw [ih]
    rfl

/-- **(A2) for the operator model (L124).** -/
theorem operatorTower_A2 (q : Fin N → ℕ) : (operatorTower q).A2 := by
  intro s k π hπ
  rw [operatorTower_iotaPow]
  exact L_R_iotaPow' π hπ

/-- `OpAdmissible` is admissibility for `operatorTower q`. -/
theorem operatorTower_admissible {Φ : ∀ t, Module.End ℂ (Hilb q t)} (h : OpAdmissible q Φ) :
    (operatorTower q).Admissible Φ :=
  ⟨fun t g => h.comm_L t g, fun t g => h.comm_R t g, fun t => h.comm_iota t, fun t => h.comm_Tr t⟩

/-- `opTop` is the top level of `operatorTower q`. -/
theorem opTop_eq (q : Fin N → ℕ) (n : ℕ) : opTop q n = (operatorTower q).top n := by
  cases n with
  | zero =>
    show ⊤ = ((⊥ : Submodule ℂ (Hilb q 0)))ᗮ
    rw [Submodule.bot_orthogonal_eq_top]
  | succ n =>
    show _ = (Submodule.span ℂ _)ᗮ
    refine congrArg (fun S => (Submodule.span ℂ S)ᗮ) ?_
    ext v
    constructor
    · rintro ⟨g, h, w, rfl⟩
      exact ⟨g, h, w, by simp only [Tower.J]; exact Submodule.mem_top, rfl⟩
    · rintro ⟨g, h, w, -, rfl⟩
      exact ⟨g, h, w, rfl⟩

/-! ### Matrix families -/

/-- The map `v ↦ M v` of a matrix on `Hilb q t`. -/
abbrev matLin {t : ℕ} (M : Matrix (Cfg q t) (Cfg q t) ℂ) : Hilb q t →ₗ[ℂ] Hilb q t :=
  Matrix.toEuclideanLin M

theorem matLin_apply {t : ℕ} (M : Matrix (Cfg q t) (Cfg q t) ℂ) (v : Hilb q t) (y : Cfg q t) :
    matLin M v y = ∑ y', M y y' * v y' := rfl

/-- The entrywise form of `M ∘ ι = ι ∘ M'`. -/
def IotaCond {t : ℕ} (M : Matrix (Cfg q (t + 1)) (Cfg q (t + 1)) ℂ)
    (M' : Matrix (Cfg q t) (Cfg q t) ℂ) : Prop :=
  ∀ (v : Hilb q t) (x : Cfg q (t + 1)), ∑ y, M x y * iota v y =
    (∑ y', M' (restrict x) y' * v y') *
      ∏ s, if (x s).1 (Fin.last t) = (x s).2 (Fin.last t) then (1 : ℂ) else 0

theorem IotaCond.comp_iota {t : ℕ} {M : Matrix (Cfg q (t + 1)) (Cfg q (t + 1)) ℂ}
    {M' : Matrix (Cfg q t) (Cfg q t) ℂ} (h : IotaCond M M') :
    matLin M ∘ₗ iota = iota ∘ₗ matLin M' := by
  ext v x
  exact h v x

/-- A matrix family whose maps form an admissible family. -/
structure MatFamily (M : ∀ t, Matrix (Cfg q t) (Cfg q t) ℂ) : Prop where
  ket : ∀ t (g : Perm (Fin t)) y y', M t (ketEquiv g y) (ketEquiv g y') = M t y y'
  bra : ∀ t (g : Perm (Fin t)) y y', M t (braEquiv g y) (braEquiv g y') = M t y y'
  iota : ∀ t, IotaCond (M (t + 1)) (M t)
  iotaH : ∀ t, IotaCond (M (t + 1))ᴴ (M t)ᴴ

/-- Re-indexing invariance of a matrix gives commutation with the re-indexing map. -/
theorem matLin_reindex {t : ℕ} (M : Matrix (Cfg q t) (Cfg q t) ℂ) (e : Cfg q t ≃ Cfg q t)
    (he : ∀ y y', M (e y) (e y') = M y y') (v : Hilb q t) (y : Cfg q t) :
    matLin M (WithLp.toLp 2 fun x => v (e x)) y = matLin M v (e y) := by
  rw [matLin_apply, matLin_apply, ← e.sum_comp (fun y' => M (e y) y' * v y')]
  simp only [he]

theorem MatFamily.opAdmissible {M : ∀ t, Matrix (Cfg q t) (Cfg q t) ℂ} (h : MatFamily M) :
    OpAdmissible q fun t => matLin (M t) where
  comm_L t g := by
    ext v y
    exact matLin_reindex (M t) (ketEquiv g) (h.ket t g) v y
  comm_R t g := by
    ext v y
    exact matLin_reindex (M t) (braEquiv g) (h.bra t g) v y
  comm_iota t := (h.iota t).comp_iota
  comm_Tr t := by
    have hH := (h.iotaH t).comp_iota
    dsimp only [matLin] at hH ⊢
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at hH
    have := congrArg LinearMap.adjoint hH
    rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint,
      LinearMap.adjoint_adjoint] at this
    exact this

/-! ### Conjugation by a unitary -/

theorem conjU_eq (t : ℕ) (U : Matrix.unitaryGroup (Phys q) ℂ) :
    conjU q t U = matLin (conjMat (U : Matrix (Phys q) (Phys q) ℂ) t) := rfl

theorem conjMat_ket (U : Matrix (Phys q) (Phys q) ℂ) (t : ℕ) (g : Perm (Fin t)) (y y' : Cfg q t) :
    conjMat U t (ketEquiv g y) (ketEquiv g y') = conjMat U t y y' := by
  simp only [conjMat, Finset.prod_mul_distrib]
  congr 1
  exact Equiv.prod_comp g (fun r => U (ket y r) (ket y' r))

theorem conjMat_bra (U : Matrix (Phys q) (Phys q) ℂ) (t : ℕ) (g : Perm (Fin t)) (y y' : Cfg q t) :
    conjMat U t (braEquiv g y) (braEquiv g y') = conjMat U t y y' := by
  simp only [conjMat, Finset.prod_mul_distrib]
  congr 1
  exact Equiv.prod_comp g (fun r => star (U (bra y r) (bra y' r)))

theorem conjMat_conjTranspose (U : Matrix (Phys q) (Phys q) ℂ) (t : ℕ) :
    (conjMat U t)ᴴ = conjMat (star U) t := by
  ext y y'
  simp only [Matrix.conjTranspose_apply, conjMat, Matrix.star_apply, star_star]
  simp only [star_prod, star_mul', star_star]

/-- The last-replica product of `δ`'s is the indicator of `bra = ket` on the last replica. -/
theorem prod_ite_last {t : ℕ} (x : Cfg q (t + 1)) :
    (∏ s, if (x s).1 (Fin.last t) = (x s).2 (Fin.last t) then (1 : ℂ) else 0) =
      if bra x (Fin.last t) = ket x (Fin.last t) then 1 else 0 := by
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies, bra, ket, funext_iff]

/-- `conjMat` on `t + 1` replicas factors into `t` replicas and the last one. -/
theorem conjMat_succ (U : Matrix (Phys q) (Phys q) ℂ) (t : ℕ) (x y : Cfg q (t + 1)) :
    conjMat U (t + 1) x y = conjMat U t (restrict x) (restrict y) *
      (U (ket x (Fin.last t)) (ket y (Fin.last t)) *
        star (U (bra x (Fin.last t)) (bra y (Fin.last t)))) := by
  rw [conjMat, Fin.prod_univ_castSucc]
  rfl

theorem conjMat_iotaCond {U : Matrix (Phys q) (Phys q) ℂ} (hU : U ∈ Matrix.unitaryGroup (Phys q) ℂ)
    (t : ℕ) : IotaCond (conjMat U (t + 1)) (conjMat U t) := by
  intro v x
  have hU1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.1 hU
  simp only [iota_apply, prod_ite_last]
  rw [← Fintype.sum_equiv splitLast.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Fintype.sum_congr _ _ fun y => ?_
  rw [Fintype.sum_prod_type]
  have hr : ∀ a b, restrict (splitLast.symm (y, a, b) : Cfg q (t + 1)) = y := fun a b => by
    have := splitLast.apply_symm_apply (y, a, b)
    exact congrArg Prod.fst this
  have hk : ∀ a b, ket (splitLast.symm (y, a, b) : Cfg q (t + 1)) (Fin.last t) = b := fun a b => by
    have := splitLast.apply_symm_apply (y, a, b)
    exact congrArg (fun p => p.2.2) this
  have hb : ∀ a b, bra (splitLast.symm (y, a, b) : Cfg q (t + 1)) (Fin.last t) = a := fun a b => by
    have := splitLast.apply_symm_apply (y, a, b)
    exact congrArg (fun p => p.2.1) this
  simp only [conjMat_succ, hr, hk, hb]
  have hsum : ∀ a : Phys q, (∑ b : Phys q, conjMat U t (restrict x) y *
      (U (ket x (Fin.last t)) b * star (U (bra x (Fin.last t)) a)) *
        (v y * if a = b then 1 else 0)) =
      conjMat U t (restrict x) y * v y *
        (U (ket x (Fin.last t)) a * star (U (bra x (Fin.last t)) a)) := fun a => by
    rw [Finset.sum_eq_single a]
    · simp only [ite_true]; ring
    · intro b _ hab; simp [Ne.symm hab]
    · simp
  simp only [hsum, ← Finset.mul_sum]
  have hmul : ∑ a, U (ket x (Fin.last t)) a * star (U (bra x (Fin.last t)) a) =
      (U * star U) (ket x (Fin.last t)) (bra x (Fin.last t)) := by
    simp [Matrix.mul_apply, Matrix.star_apply]
  rw [hmul, hU1, Matrix.one_apply]
  by_cases h : bra x (Fin.last t) = ket x (Fin.last t)
  · simp [h]
  · simp [h, Ne.symm h]

theorem conjMat_matFamily (U : Matrix.unitaryGroup (Phys q) ℂ) :
    MatFamily (conjMat (U : Matrix (Phys q) (Phys q) ℂ)) where
  ket t g := conjMat_ket _ t g
  bra t g := conjMat_bra _ t g
  iota t := conjMat_iotaCond U.2 t
  iotaH t := by
    rw [conjMat_conjTranspose, conjMat_conjTranspose]
    exact conjMat_iotaCond (star U).2 t

/-- **L124–130.** -/
theorem conjUAdmissible : ConjUAdmissible := fun _ _ U =>
  (conjMat_matFamily U).opAdmissible

/-! ### Finite averages -/

theorem sum_smul_comm {ι : Type} [Fintype ι] {t t' : ℕ} (w : ι → ℂ)
    (A : ι → Hilb q t →ₗ[ℂ] Hilb q t) (A' : ι → Hilb q t' →ₗ[ℂ] Hilb q t')
    (B : Hilb q t' →ₗ[ℂ] Hilb q t) (C : Hilb q t' →ₗ[ℂ] Hilb q t)
    (h : ∀ i, A i ∘ₗ B = C ∘ₗ A' i) :
    (∑ i, w i • A i) ∘ₗ B = C ∘ₗ ∑ i, w i • A' i := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [← LinearMap.comp_apply, h i, LinearMap.comp_apply]

theorem opAdmissible_sum {ι : Type} [Fintype ι] (w : ι → ℂ) (Φ : ι → ∀ t, Module.End ℂ (Hilb q t))
    (h : ∀ i, OpAdmissible q (Φ i)) : OpAdmissible q fun t => ∑ i, w i • Φ i t where
  comm_L t g := sum_smul_comm w _ _ _ _ fun i => (h i).comm_L t g
  comm_R t g := sum_smul_comm w _ _ _ _ fun i => (h i).comm_R t g
  comm_iota t := sum_smul_comm w _ _ _ _ fun i => (h i).comm_iota t
  comm_Tr t := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← LinearMap.comp_apply, (h i).comm_Tr t, LinearMap.comp_apply]

/-- **L124–125** for finitely supported measures. -/
theorem momentFinAdmissible : MomentFinAdmissible := fun _ _ _ _ w U =>
  opAdmissible_sum w _ fun i => conjUAdmissible _ _ (U i)

/-! ### Moment operators of random unitaries -/

section Integral

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {U : Ω → Matrix.unitaryGroup (Phys q) ℂ}

/-- The matrix of the moment operator. -/
def momMat (μ : Measure Ω) (U : Ω → Matrix.unitaryGroup (Phys q) ℂ) (t : ℕ) :
    Matrix (Cfg q t) (Cfg q t) ℂ :=
  fun y y' => ∫ ω, conjMat ((U ω : Matrix (Phys q) (Phys q) ℂ)) t y y' ∂μ

omit [IsFiniteMeasure μ] in
theorem momentOp_eq (t : ℕ) : momentOp μ U t = matLin (momMat μ U t) := rfl

theorem norm_conjMat_le (V : Matrix.unitaryGroup (Phys q) ℂ) (t : ℕ) (y y' : Cfg q t) :
    ‖conjMat (V : Matrix (Phys q) (Phys q) ℂ) t y y'‖ ≤ 1 := by
  rw [conjMat, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun r _ => ?_
  rw [norm_mul, norm_star]
  exact (mul_le_mul (entry_norm_bound_of_unitary V.2 _ _) (entry_norm_bound_of_unitary V.2 _ _)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem integrable_conjMat (hU : ∀ i j, Measurable fun ω => (U ω : Matrix (Phys q) (Phys q) ℂ) i j)
    (t : ℕ) (y y' : Cfg q t) :
    Integrable (fun ω => conjMat ((U ω : Matrix (Phys q) (Phys q) ℂ)) t y y') μ := by
  refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω => norm_conjMat_le (U ω) t y y')
  refine Measurable.aestronglyMeasurable ?_
  simp only [conjMat]
  refine Finset.measurable_prod _ fun r _ => ?_
  exact (hU _ _).mul (continuous_star.measurable.comp (hU _ _))

theorem momMat_iotaCond (hU : ∀ i j, Measurable fun ω => (U ω : Matrix (Phys q) (Phys q) ℂ) i j)
    (t : ℕ) : IotaCond (momMat μ U (t + 1)) (momMat μ U t) := by
  intro v x
  have hpt : ∀ ω, ∑ y, conjMat ((U ω : Matrix (Phys q) (Phys q) ℂ)) (t + 1) x y * iota v y =
      (∑ y', conjMat ((U ω : Matrix (Phys q) (Phys q) ℂ)) t (restrict x) y' * v y') *
        ∏ s, if (x s).1 (Fin.last t) = (x s).2 (Fin.last t) then (1 : ℂ) else 0 :=
    fun ω => conjMat_iotaCond (U ω).2 t v x
  have hint := integral_congr_ae (μ := μ) (Filter.Eventually.of_forall hpt)
  rw [integral_finsetSum _ fun y _ => (integrable_conjMat hU _ x y).mul_const _,
    integral_mul_const, integral_finsetSum _ fun y _ => (integrable_conjMat hU _ _ y).mul_const _]
    at hint
  simp only [integral_mul_const] at hint
  exact hint

omit [IsFiniteMeasure μ] in
theorem momMat_conjTranspose (t : ℕ) :
    (momMat μ U t)ᴴ = momMat μ (fun ω => star (U ω)) t := by
  ext y y'
  simp only [Matrix.conjTranspose_apply, momMat]
  refine Eq.trans (integral_conj (f := fun ω =>
    conjMat ((U ω : Matrix (Phys q) (Phys q) ℂ)) t y' y)).symm ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  have := congrFun (congrFun (conjMat_conjTranspose ((U ω : Matrix (Phys q) (Phys q) ℂ)) t) y) y'
  simpa [Matrix.conjTranspose_apply] using this

theorem momMat_matFamily (hU : ∀ i j, Measurable fun ω => (U ω : Matrix (Phys q) (Phys q) ℂ) i j) :
    MatFamily (momMat μ U) where
  ket t g y y' := integral_congr_ae (Filter.Eventually.of_forall fun ω => conjMat_ket _ t g y y')
  bra t g y y' := integral_congr_ae (Filter.Eventually.of_forall fun ω => conjMat_bra _ t g y y')
  iota t := momMat_iotaCond hU t
  iotaH t := by
    rw [momMat_conjTranspose, momMat_conjTranspose]
    refine momMat_iotaCond (fun i j => ?_) t
    exact continuous_star.measurable.comp (hU j i)

end Integral

/-- **L124–125.** -/
theorem momentAdmissible : MomentAdmissible := fun _ _ _ _ _ _ _ hU =>
  (momMat_matFamily hU).opAdmissible

/-! ### Closure under the algebra operations (L132) -/

/-- Admissibility for `operatorTower q` is `OpAdmissible`. -/
theorem OpAdmissible.of_tower {Φ : ∀ t, Module.End ℂ (Hilb q t)}
    (h : (operatorTower q).Admissible Φ) : OpAdmissible q Φ :=
  ⟨fun t g => h.comm_L t g, fun t g => h.comm_R t g, fun t => h.comm_ι t, fun t => h.comm_Tr t⟩

/-- **L132**, identity. -/
theorem opAdmissibleOne : OpAdmissibleOne := fun _ _ =>
  ⟨fun _ _ => by rw [LinearMap.id_comp, LinearMap.comp_id],
    fun _ _ => by rw [LinearMap.id_comp, LinearMap.comp_id],
    fun _ => by rw [LinearMap.id_comp, LinearMap.comp_id],
    fun _ => by rw [LinearMap.id_comp, LinearMap.comp_id]⟩

/-- **L132**, sums. -/
theorem opAdmissibleAdd : OpAdmissibleAdd := fun _ q Φ Ψ hΦ hΨ =>
  OpAdmissible.of_tower (admissibleAdd (operatorTower q) Φ Ψ
    (operatorTower_admissible hΦ) (operatorTower_admissible hΨ))

/-- **L132**, composites. -/
theorem opAdmissibleComp : OpAdmissibleComp := fun _ q Φ Ψ hΦ hΨ =>
  OpAdmissible.of_tower (admissibleComp (operatorTower q) Φ Ψ
    (operatorTower_admissible hΦ) (operatorTower_admissible hΨ))

/-- **L132**, scalar multiples. -/
theorem opAdmissibleSmul : OpAdmissibleSmul := fun _ q c Φ hΦ =>
  OpAdmissible.of_tower (admissibleSmul (operatorTower q) c Φ (operatorTower_admissible hΦ))

/-! ### Theorem 1.5(c) applies (L132) -/

/-- **L132**, new eigenvalues, for any admissible family of the operator model. -/
theorem opNewEigenvalues : OpNewEigenvalues := by
  intro N q Φ hΦ n μ₀ h1 h2
  obtain ⟨hT, h⟩ := newSpecSubset (operatorTower q) Φ (operatorTower_admissible hΦ) n μ₀ h1 h2
  have hT' : ∀ v ∈ opTop q n, Φ n v ∈ opTop q n := by rw [opTop_eq]; exact hT
  exact ⟨hT', by rw [charpoly_restrict_congr _ (opTop_eq q n) hT' hT]; exact h⟩

/-- **L132**, multiplicities, for any admissible family of the operator model. -/
theorem opRootMultiplicityTop : OpRootMultiplicityTop := by
  intro N q Φ hΦ n μ₀ h1 hT
  have hT' : ∀ v ∈ (operatorTower q).top n, Φ n v ∈ (operatorTower q).top n := by
    rw [← opTop_eq]; exact hT
  rw [charpoly_restrict_congr _ (opTop_eq q n) hT hT']
  refine rootMultiplicityTop (operatorTower q) Φ (operatorTower_admissible hΦ) n μ₀ ?_ hT'
  intro s hs hT₁ hroot
  have hT₂ : ∀ v ∈ opTop q s, Φ s v ∈ opTop q s := by rw [opTop_eq]; exact hT₁
  apply h1 s hs hT₂
  rw [charpoly_restrict_congr _ (opTop_eq q s) hT₂ hT₁]
  exact hroot

/-- **L132**, new eigenvalues of moment operators. -/
theorem momentNewEigenvalues : MomentNewEigenvalues := fun N q Ω _ μ _ U hU =>
  opNewEigenvalues N q _ (momentAdmissible N q Ω μ U hU)

/-- **L132**, multiplicities for moment operators. -/
theorem momentRootMultiplicityTop : MomentRootMultiplicityTop := fun N q Ω _ μ _ U hU =>
  opRootMultiplicityTop N q _ (momentAdmissible N q Ω μ U hU)

/-- **L132**, new eigenvalues of finite averages. -/
theorem momentFinNewEigenvalues : MomentFinNewEigenvalues := fun N q ι _ w U =>
  opNewEigenvalues N q _ (momentFinAdmissible N q ι w U)

/-- **L132**, multiplicities for finite averages. -/
theorem momentFinRootMultiplicityTop : MomentFinRootMultiplicityTop := fun N q ι _ w U =>
  opRootMultiplicityTop N q _ (momentFinAdmissible N q ι w U)

end BrauerLevels
