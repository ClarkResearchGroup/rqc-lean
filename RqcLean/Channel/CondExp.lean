import RqcLean.Channel.Index
import RqcLean.Matrix.Adjoint
import RqcLean.Matrix.Klein
import RqcLean.Matrix.Log

/-!
# Conditional expectations and Haar twirls

A **conditional expectation** (CE) on `Matrix n n ℂ` is a linear map `E` that is idempotent, unital, positive,
Hermiticity preserving, a bimodule map over its range (`E(E A · X) = E A · E X`, `E(X · E B) = E X · E B`) and
self-adjoint for the Hilbert–Schmidt pairing (`tr(E X · Y) = tr(X · E Y)`): the predicate `IsCondExp E`. It is
then trace preserving (`IsCondExp.trace`) and maps positive definite matrices to positive definite matrices
(`IsCondExp.posDef`).

Every group twirl `groupTwirl μ π X = ∫ π(g) X π(g)† dμ` (`RqcLean/Channel/Index.lean`) of a continuous unitary
representation `π` of a compact group with a left-invariant probability measure `μ` is a CE onto the commutant
`{X : π(g) X = X π(g) ∀ g}` (`InRepCommutant π`): `isCondExp_groupTwirl`. Instances: the `k`-fold Haar twirl
`twirlK k` (`isCondExp_twirlK`), the mixed twirl of `U^{⊗p} ⊗ Ū^{⊗p'}` (`isCondExp_groupTwirl_mixedRep`), and the
degree-one twirl over `U(ι)` (`isCondExp_twirlι`).

## Entropy identities (Eisert notes Lemma 4.1, (4.6)–(4.7))

The matrix logarithm of an element of the commutant lies in the commutant (`InRepCommutant.mlog`, continuous
functional calculus), so `E (log (E σ)) = log (E σ)` for a twirl. For a CE with this property:

* `IsCondExp.Drel_chain` (4.7): `D(ρ‖E σ) = D(ρ‖E ρ) + D(E ρ‖E σ)`, for all matrices `ρ, σ` (an algebraic
  identity; no positivity needed);
* `IsCondExp.Drel_eq_vnEntropy_sub` (4.6): `D(ρ‖E ρ) = S(E ρ) − S(ρ)` for a density matrix `ρ`.

Twirl versions: `Drel_groupTwirl_chain`, `Drel_groupTwirl_eq_vnEntropy_sub`, `Drel_twirlK_chain`,
`Drel_twirlK_eq_vnEntropy_sub`. Both rest on `Drel_pythagoras`: if `tr(ρ' log ρ') = tr(ρ log ρ')` and
`tr(ρ' log σ') = tr(ρ log σ')`, then `D(ρ‖σ') = D(ρ‖ρ') + D(ρ'‖σ')`.

The inequality `D(E ρ‖E σ) ≤ D(ρ‖σ)` in (4.7) is data processing and is not proved here.

## Other results

* small CE facts: `isCondExp_linearMap_id` (the identity), `IsCondExp.map_mul_mul_of_fixed` (bimodularity over the
  range), `IsCondExp.re_trace_sub_map_sq_le` (`id − E` contracts the Hilbert–Schmidt norm),
  `IsCondExp.comp_of_comm` (two commuting CEs compose to a CE), `IsCondExp.comp_eq_of_comp_eq`
  (`E ∘ F = F` implies `F ∘ E = F`), `IsCondExp.comm_of_range` (two CEs commute if one preserves the range of the
  other), `IsCondExp.comm_of_mul_comm` (if `X` commutes with a product `A B`, where `A` and its inverse commute with
  the range of `E` and `E B = B`, then so does `E X`);
* `exists_pos_posSemidef_sub_smul_one_of_posDef`: `X ≻ 0 → ∃ r > 0, X − r ⪰ 0` (any finite index type);
* twirl API: `inRepCommutant_groupTwirl` (the image is in the commutant), `groupTwirl_of_inRepCommutant`
  (the commutant is fixed), `groupTwirl_groupTwirl`, `groupTwirl_one`, `trace_groupTwirl`,
  `groupTwirl_mul_left` / `groupTwirl_mul_right` (bimodule over the commutant), `trace_groupTwirl_mul`
  (Hilbert–Schmidt self-adjointness), `conjTranspose_groupTwirl`, `posSemidef_groupTwirl`, `posDef_groupTwirl`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace Rqc

/-! ## Strictly positive matrices dominate a positive multiple of the identity -/

section PosDef

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator MatrixOrder in
/-- A positive definite matrix dominates a positive multiple of the identity: `X ≻ 0 → ∃ r > 0, X − r ⪰ 0`. -/
theorem exists_pos_posSemidef_sub_smul_one_of_posDef {X : Matrix n n ℂ} (hX : X.PosDef) :
    ∃ r : ℝ, 0 < r ∧ (X - r • (1 : Matrix n n ℂ)).PosSemidef := by
  rcases isEmpty_or_nonempty n with hn | hn
  · refine ⟨1, one_pos, ?_⟩
    have h0 : X - (1 : ℝ) • (1 : Matrix n n ℂ) = 0 := by
      ext i
      exact isEmptyElim i
    rw [h0]
    exact PosSemidef.zero
  · obtain ⟨r, hr, hle⟩ := (CFC.exists_pos_algebraMap_le_iff X hX.isHermitian.isSelfAdjoint).2
      fun x hx => hX.isStrictlyPositive.spectrum_pos hx
    refine ⟨r, hr, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one] at hle
    exact Matrix.le_iff.1 hle

end PosDef

/-! ## Conditional expectations -/

section CondExp

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A **conditional expectation** on `Matrix n n ℂ`: an idempotent, unital, positive, Hermiticity preserving linear
map that is a bimodule map over its range and self-adjoint for the Hilbert–Schmidt pairing. -/
structure IsCondExp (E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop where
  idem : ∀ X, E (E X) = E X
  map_one : E 1 = 1
  map_conjTranspose : ∀ X, E Xᴴ = (E X)ᴴ
  posSemidef : ∀ X, X.PosSemidef → (E X).PosSemidef
  mul_left : ∀ A X, E (E A * X) = E A * E X
  mul_right : ∀ X B, E (X * E B) = E X * E B
  trace_mul : ∀ X Y, (E X * Y).trace = (X * E Y).trace

namespace IsCondExp

variable {E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}

/-- A CE is trace preserving. -/
theorem trace (hE : IsCondExp E) (X : Matrix n n ℂ) : (E X).trace = X.trace := by
  rw [← Matrix.mul_one (E X), hE.trace_mul, hE.map_one, Matrix.mul_one]

/-- `tr(E X · C) = tr(X · C)` for every `C` fixed by `E`. -/
theorem trace_mul_of_fixed (hE : IsCondExp E) {C : Matrix n n ℂ} (hC : E C = C) (X : Matrix n n ℂ) :
    (E X * C).trace = (X * C).trace := by
  rw [hE.trace_mul, hC]

/-- A CE preserves Hermiticity. -/
theorem isHermitian (hE : IsCondExp E) {X : Matrix n n ℂ} (hX : X.IsHermitian) : (E X).IsHermitian := by
  rw [IsHermitian, ← hE.map_conjTranspose, hX.eq]

/-- A CE maps positive definite matrices to positive definite matrices. -/
theorem posDef (hE : IsCondExp E) {X : Matrix n n ℂ} (hX : X.PosDef) : (E X).PosDef := by
  obtain ⟨r, hr, hXr⟩ := exists_pos_posSemidef_sub_smul_one_of_posDef hX
  have h1 := hE.posSemidef _ hXr
  rw [map_sub, LinearMap.map_smul_of_tower, hE.map_one] at h1
  have h2 : E X = (E X - r • (1 : Matrix n n ℂ)) + r • (1 : Matrix n n ℂ) := (sub_add_cancel _ _).symm
  rw [h2]
  exact Matrix.PosDef.posSemidef_add h1 (Matrix.PosDef.one.smul hr)

/-- **Eisert (4.7), identity part.** For a CE `E` with `E (log E ρ) = log E ρ` and `E (log E σ) = log E σ`:
`D(ρ‖E σ) = D(ρ‖E ρ) + D(E ρ‖E σ)`, for all matrices `ρ, σ`. -/
theorem Drel_chain (hE : IsCondExp E) (ρ σ : Matrix n n ℂ) (hρ : E (mlog (E ρ)) = mlog (E ρ))
    (hσ : E (mlog (E σ)) = mlog (E σ)) : Drel ρ (E σ) = Drel ρ (E ρ) + Drel (E ρ) (E σ) := by
  unfold Drel
  simp only [Matrix.mul_sub, trace_sub, Complex.sub_re, hE.trace_mul_of_fixed hρ ρ,
    hE.trace_mul_of_fixed hσ ρ]
  ring

/-- **Eisert (4.6).** For a CE `E` with `E (log E ρ) = log E ρ` and a density matrix `ρ`:
`D(ρ‖E ρ) = S(E ρ) − S(ρ)`. -/
theorem Drel_eq_vnEntropy_sub (hE : IsCondExp E) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace.re = 1) (hlog : E (mlog (E ρ)) = mlog (E ρ)) :
    Drel ρ (E ρ) = vnEntropy (E ρ) - vnEntropy ρ := by
  rw [vnEntropy_eq_neg_trace_mlog_psd (hE.posSemidef ρ hρ) (by rw [hE.trace]; exact htr),
    vnEntropy_eq_neg_trace_mlog_psd hρ htr]
  unfold Drel
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, hE.trace_mul_of_fixed hlog ρ]
  ring

/-- A CE is bimodular over its range: `E (A Y B) = A (E Y) B` when `E A = A` and `E B = B`. -/
theorem map_mul_mul_of_fixed (hE : IsCondExp E) {A B : Matrix n n ℂ} (hA : E A = A) (hB : E B = B)
    (Y : Matrix n n ℂ) : E (A * Y * B) = A * E Y * B := by
  have h1 := hE.mul_right (A * Y) B
  have h2 := hE.mul_left A Y
  rw [hB] at h1
  rw [hA] at h2
  rw [h1, h2]

/-- `id − E` contracts the Hilbert–Schmidt norm: `‖X − E X‖²_HS ≤ ‖X‖²_HS`. -/
theorem re_trace_sub_map_sq_le (hE : IsCondExp E) (X : Matrix n n ℂ) :
    ((X - E X)ᴴ * (X - E X)).trace.re ≤ 1 * (Xᴴ * X).trace.re := by
  have h1 : (E Xᴴ * X).trace.re = (Xᴴ * E X).trace.re := congrArg Complex.re (hE.trace_mul _ _)
  have h2 : (E Xᴴ * E X).trace.re = (Xᴴ * E X).trace.re := by
    rw [hE.trace_mul, hE.idem]
  have h3 : 0 ≤ (E Xᴴ * E X).trace.re := by
    rw [hE.map_conjTranspose]
    exact (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (E X)).trace_nonneg).1
  rw [conjTranspose_sub, ← hE.map_conjTranspose]
  simp only [Matrix.sub_mul, Matrix.mul_sub, trace_sub, Complex.sub_re]
  linarith

/-- If `E ∘ F = F` for conditional expectations, then `F ∘ E = F` (Hilbert–Schmidt duality). -/
theorem comp_eq_of_comp_eq {F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : IsCondExp E)
    (hF : IsCondExp F) (h : ∀ X, E (F X) = F X) (X : Matrix n n ℂ) : F (E X) = F X := by
  rw [Matrix.ext_iff_trace_mul_right]
  intro Y
  rw [hF.trace_mul, hE.trace_mul, h, ← hF.trace_mul]

/-- Two conditional expectations commute if one of them preserves the range of the other. -/
theorem comm_of_range {F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : IsCondExp E) (hF : IsCondExp F)
    (h : ∀ X, F (E (F X)) = E (F X)) (X : Matrix n n ℂ) : E (F X) = F (E X) := by
  rw [Matrix.ext_iff_trace_mul_right]
  intro Y
  rw [← h, hF.trace_mul, hE.trace_mul, hF.trace_mul, h, hF.trace_mul, hE.trace_mul]

/-- Let `A` be invertible with inverse `A'`, let `A` and `A'` commute with the range of `E`, and let `B` be fixed by
`E`. If `X` commutes with `A B`, then so does `E X`. -/
theorem comm_of_mul_comm (hE : IsCondExp E) {A A' B X : Matrix n n ℂ} (hA : ∀ Y, A * E Y = E Y * A)
    (hA' : ∀ Y, A' * E Y = E Y * A') (h1 : A * A' = 1) (h2 : A' * A = 1) (hB : E B = B)
    (hX : A * B * X = X * (A * B)) : A * B * E X = E X * (A * B) := by
  have hl : E (B * X) = B * E X := by
    have h := hE.mul_left B X
    rwa [hB] at h
  have hr : E (A' * (X * A) * B) = E (A' * (X * A)) * B := by
    have h := hE.mul_right (A' * (X * A)) B
    rwa [hB] at h
  have hBX : B * X = A' * (X * A) * B := by
    calc B * X = A' * A * (B * X) := by rw [h2, Matrix.one_mul]
      _ = A' * (A * B * X) := by simp only [Matrix.mul_assoc]
      _ = A' * (X * A) * B := by rw [hX]; simp only [Matrix.mul_assoc]
  have hcyc : E (A' * (X * A)) = E X := by
    rw [Matrix.ext_iff_trace_mul_right]
    intro Z
    rw [hE.trace_mul, hE.trace_mul, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← hA',
      ← Matrix.mul_assoc, Matrix.mul_assoc X, h1, Matrix.mul_one]
  have hc : B * E X = E X * B := by rw [← hl, hBX, hr, hcyc]
  rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]

/-- **The composition of two commuting conditional expectations is a conditional expectation.** -/
theorem comp_of_comm {F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : IsCondExp E) (hF : IsCondExp F)
    (hc : ∀ X, E (F X) = F (E X)) : IsCondExp (E ∘ₗ F) where
  idem X := by
    simp only [LinearMap.comp_apply]
    rw [← hc (F X), hF.idem, hE.idem]
  map_one := by simp only [LinearMap.comp_apply, hF.map_one, hE.map_one]
  map_conjTranspose X := by simp only [LinearMap.comp_apply, hF.map_conjTranspose, hE.map_conjTranspose]
  posSemidef X hX := hE.posSemidef _ (hF.posSemidef _ hX)
  mul_left A X := by
    simp only [LinearMap.comp_apply]
    have hB : F (E (F A)) = E (F A) := by rw [← hc, hF.idem]
    calc E (F (E (F A) * X)) = E (F (F (E (F A)) * X)) := by rw [hB]
      _ = E (F (E (F A)) * F X) := by rw [hF.mul_left]
      _ = E (E (F A) * F X) := by rw [hB]
      _ = E (F A) * E (F X) := hE.mul_left _ _
  mul_right X B := by
    simp only [LinearMap.comp_apply]
    have hB : F (E (F B)) = E (F B) := by rw [← hc, hF.idem]
    calc E (F (X * E (F B))) = E (F (X * F (E (F B)))) := by rw [hB]
      _ = E (F X * F (E (F B))) := by rw [hF.mul_right]
      _ = E (F X * E (F B)) := by rw [hB]
      _ = E (F X) * E (F B) := hE.mul_right _ _
  trace_mul X Y := by
    simp only [LinearMap.comp_apply]
    rw [hE.trace_mul, hF.trace_mul, hc]

end IsCondExp

/-- The identity map is a conditional expectation. -/
theorem isCondExp_linearMap_id : IsCondExp (LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) where
  idem _ := rfl
  map_one := rfl
  map_conjTranspose _ := rfl
  posSemidef _ h := h
  mul_left _ _ := rfl
  mul_right _ _ := rfl
  trace_mul _ _ := rfl

/-- **Pythagorean identity for the relative entropy.** If `tr(ρ' log ρ') = tr(ρ log ρ')` and
`tr(ρ' log σ') = tr(ρ log σ')`, then `D(ρ‖σ') = D(ρ‖ρ') + D(ρ'‖σ')`. -/
theorem Drel_pythagoras {ρ ρ' σ' : Matrix n n ℂ} (h1 : (ρ' * mlog ρ').trace = (ρ * mlog ρ').trace)
    (h2 : (ρ' * mlog σ').trace = (ρ * mlog σ').trace) : Drel ρ σ' = Drel ρ ρ' + Drel ρ' σ' := by
  unfold Drel
  simp only [Matrix.mul_sub, trace_sub, Complex.sub_re, h1, h2]
  ring

end CondExp

/-! ## The commutant of a representation -/

section Commutant

variable {G : Type*} [Group G] [TopologicalSpace G] {n : Type*} [Fintype n] [DecidableEq n]

/-- `X` lies in the commutant of the representation `π`: `π(g) X = X π(g)` for all `g`. -/
def InRepCommutant (π : G →ₜ* Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) : Prop :=
  ∀ g, (π g : Matrix n n ℂ) * X = X * (π g : Matrix n n ℂ)

/-- A matrix commuting with a unitary `U` commutes with `U†`. -/
theorem mul_conjTranspose_comm_of_comm {U B : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (h : U * B = B * U) : B * Uᴴ = Uᴴ * B :=
  calc B * Uᴴ = Uᴴ * U * B * Uᴴ := by rw [conjTranspose_mul_self_of_mem_unitaryGroup hU, Matrix.one_mul]
    _ = Uᴴ * (U * B) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = Uᴴ * (B * U) * Uᴴ := by rw [h]
    _ = Uᴴ * B * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = Uᴴ * B := by rw [mul_conjTranspose_self_of_mem_unitaryGroup hU, Matrix.mul_one]

/-- `U X U† = X` for a unitary `U` implies `U X = X U`. -/
theorem mul_comm_of_conj_eq {U X : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (h : U * X * Uᴴ = X) :
    U * X = X * U :=
  calc U * X = U * X * (Uᴴ * U) := by rw [conjTranspose_mul_self_of_mem_unitaryGroup hU, Matrix.mul_one]
    _ = U * X * Uᴴ * U := by simp only [Matrix.mul_assoc]
    _ = X * U := by rw [h]

namespace InRepCommutant

variable {π : G →ₜ* Matrix.unitaryGroup n ℂ}

theorem conj_eq {X : Matrix n n ℂ} (h : InRepCommutant π X) (g : G) :
    (π g : Matrix n n ℂ) * X * (π g : Matrix n n ℂ)ᴴ = X := by
  rw [h g, Matrix.mul_assoc, mul_conjTranspose_self_of_mem_unitaryGroup (π g).2, Matrix.mul_one]

theorem conjTranspose_comm {X : Matrix n n ℂ} (h : InRepCommutant π X) (g : G) :
    X * (π g : Matrix n n ℂ)ᴴ = (π g : Matrix n n ℂ)ᴴ * X :=
  mul_conjTranspose_comm_of_comm (π g).2 (h g)

theorem one : InRepCommutant π (1 : Matrix n n ℂ) := fun g => by rw [Matrix.mul_one, Matrix.one_mul]

theorem mul {X Y : Matrix n n ℂ} (hX : InRepCommutant π X) (hY : InRepCommutant π Y) :
    InRepCommutant π (X * Y) := fun g => by
  rw [← Matrix.mul_assoc, hX g, Matrix.mul_assoc, hY g, Matrix.mul_assoc]

theorem conjTranspose {X : Matrix n n ℂ} (h : InRepCommutant π X) : InRepCommutant π Xᴴ := fun g => by
  have e := congrArg Matrix.conjTranspose (h.conjTranspose_comm g)
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at e
  exact e

open scoped Matrix.Norms.L2Operator MatrixOrder in
/-- **The logarithm of an element of the commutant lies in the commutant.** -/
theorem mlog {X : Matrix n n ℂ} (h : InRepCommutant π X) : InRepCommutant π (mlog X) := fun g => by
  rw [mlog_eq_log]
  unfold CFC.log
  exact ((Commute.cfc_real (show Commute X (π g : Matrix n n ℂ) from (h g).symm) Real.log).eq).symm

end InRepCommutant

end Commutant

/-! ## Group twirls are conditional expectations -/

section GroupTwirl

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  {n : Type*} [Fintype n] [DecidableEq n]

omit [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] in
theorem continuous_conj_rep (π : G →ₜ* Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    Continuous fun g => (π g : Matrix n n ℂ) * X * (π g : Matrix n n ℂ)ᴴ :=
  ((continuous_rep π).matrix_mul continuous_const).matrix_mul (continuous_rep π).matrix_conjTranspose

/-- The commutant is fixed by the twirl. -/
theorem groupTwirl_of_inRepCommutant {π : G →ₜ* Matrix.unitaryGroup n ℂ} {Y : Matrix n n ℂ}
    (h : InRepCommutant π Y) : groupTwirl μ π Y = Y := by
  rw [groupTwirl_apply]
  simp only [h.conj_eq]
  exact mint_const μ Y

/-- The twirl is unital. -/
theorem groupTwirl_one (π : G →ₜ* Matrix.unitaryGroup n ℂ) : groupTwirl μ π 1 = 1 :=
  groupTwirl_of_inRepCommutant μ InRepCommutant.one

/-- The twirl is trace preserving. -/
theorem trace_groupTwirl (π : G →ₜ* Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    (groupTwirl μ π X).trace = X.trace := by
  rw [groupTwirl_apply, trace_mint (continuous_conj_rep π X)]
  have e : ∀ g, ((π g : Matrix n n ℂ) * X * (π g : Matrix n n ℂ)ᴴ).trace = X.trace := fun g => by
    rw [trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_mul_self_of_mem_unitaryGroup (π g).2,
      Matrix.one_mul]
  simp only [e]
  simp

/-- **Left bimodule property** over the commutant: `E(A X) = A E(X)`. -/
theorem groupTwirl_mul_left {π : G →ₜ* Matrix.unitaryGroup n ℂ} {A : Matrix n n ℂ} (hA : InRepCommutant π A)
    (X : Matrix n n ℂ) : groupTwirl μ π (A * X) = A * groupTwirl μ π X := by
  rw [groupTwirl_apply, groupTwirl_apply, mint_mul_left A (continuous_conj_rep π X)]
  congr 1
  funext g
  simp only [← Matrix.mul_assoc, hA g]

/-- **Right bimodule property** over the commutant: `E(X B) = E(X) B`. -/
theorem groupTwirl_mul_right {π : G →ₜ* Matrix.unitaryGroup n ℂ} {B : Matrix n n ℂ} (hB : InRepCommutant π B)
    (X : Matrix n n ℂ) : groupTwirl μ π (X * B) = groupTwirl μ π X * B := by
  rw [groupTwirl_apply, groupTwirl_apply, mint_mul_right B (continuous_conj_rep π X)]
  congr 1
  funext g
  simp only [Matrix.mul_assoc, hB.conjTranspose_comm g]

/-- `E(X)† = E(X†)`. -/
theorem conjTranspose_groupTwirl (π : G →ₜ* Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    (groupTwirl μ π X)ᴴ = groupTwirl μ π Xᴴ := by
  rw [groupTwirl_apply, groupTwirl_apply, conjTranspose_mint]
  congr 1
  funext g
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The twirl maps positive semidefinite matrices to positive semidefinite matrices. -/
theorem posSemidef_groupTwirl (π : G →ₜ* Matrix.unitaryGroup n ℂ) {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    (groupTwirl μ π X).PosSemidef := by
  rw [groupTwirl_apply]
  exact posSemidef_mint (continuous_conj_rep π X) fun g => hX.mul_mul_conjTranspose_same _

/-- `tr(C E(X)) = tr(C X)` for `C` in the commutant. -/
theorem trace_mul_groupTwirl_of_inRepCommutant {π : G →ₜ* Matrix.unitaryGroup n ℂ} {C : Matrix n n ℂ}
    (hC : InRepCommutant π C) (X : Matrix n n ℂ) : (C * groupTwirl μ π X).trace = (C * X).trace := by
  rw [← groupTwirl_mul_left μ hC, trace_groupTwirl]

/-- `tr(E(X) C) = tr(X C)` for `C` in the commutant. -/
theorem trace_groupTwirl_mul_of_inRepCommutant {π : G →ₜ* Matrix.unitaryGroup n ℂ} {C : Matrix n n ℂ}
    (hC : InRepCommutant π C) (X : Matrix n n ℂ) : (groupTwirl μ π X * C).trace = (X * C).trace := by
  rw [← groupTwirl_mul_right μ hC, trace_groupTwirl]

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- **The image of the twirl lies in the commutant** (left invariance of `μ`). -/
theorem inRepCommutant_groupTwirl (π : G →ₜ* Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    InRepCommutant π (groupTwirl μ π X) := fun h => by
  refine mul_comm_of_conj_eq (π h).2 ?_
  rw [groupTwirl_apply]
  have hcov : ∀ U : G, (π h : Matrix n n ℂ) * ((π U : Matrix n n ℂ) * X * (π U : Matrix n n ℂ)ᴴ) *
      (π h : Matrix n n ℂ)ᴴ = (π (h * U) : Matrix n n ℂ) * X * (π (h * U) : Matrix n n ℂ)ᴴ := fun U => by
    have hmul : (π (h * U) : Matrix n n ℂ) = (π h : Matrix n n ℂ) * (π U : Matrix n n ℂ) := by
      rw [map_mul]; rfl
    rw [hmul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  exact integral_conj_invariant_of_integrable (μ := μ)
    (fun U : G => (π U : Matrix n n ℂ) * X * (π U : Matrix n n ℂ)ᴴ)
    (fun a b => integrable_of_cont ((continuous_conj_rep π X).matrix_elem a b)) _ h hcov

/-- The twirl is idempotent. -/
theorem groupTwirl_groupTwirl (π : G →ₜ* Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    groupTwirl μ π (groupTwirl μ π X) = groupTwirl μ π X :=
  groupTwirl_of_inRepCommutant μ (inRepCommutant_groupTwirl μ π X)

/-- **Hilbert–Schmidt self-adjointness** of the twirl: `tr(E(X) Y) = tr(X E(Y))`. -/
theorem trace_groupTwirl_mul (π : G →ₜ* Matrix.unitaryGroup n ℂ) (X Y : Matrix n n ℂ) :
    (groupTwirl μ π X * Y).trace = (X * groupTwirl μ π Y).trace := by
  rw [← trace_mul_groupTwirl_of_inRepCommutant μ (inRepCommutant_groupTwirl μ π X) Y,
    trace_groupTwirl_mul_of_inRepCommutant μ (inRepCommutant_groupTwirl μ π Y) X]

/-- **Every group twirl is a conditional expectation** (onto the commutant of `π`). -/
theorem isCondExp_groupTwirl (π : G →ₜ* Matrix.unitaryGroup n ℂ) : IsCondExp (groupTwirl μ π) where
  idem := groupTwirl_groupTwirl μ π
  map_one := groupTwirl_one μ π
  map_conjTranspose X := (conjTranspose_groupTwirl μ π X).symm
  posSemidef _ hX := posSemidef_groupTwirl μ π hX
  mul_left A X := groupTwirl_mul_left μ (inRepCommutant_groupTwirl μ π A) X
  mul_right X B := groupTwirl_mul_right μ (inRepCommutant_groupTwirl μ π B) X
  trace_mul := trace_groupTwirl_mul μ π

/-- The twirl maps positive definite matrices to positive definite matrices. -/
theorem posDef_groupTwirl (π : G →ₜ* Matrix.unitaryGroup n ℂ) {X : Matrix n n ℂ} (hX : X.PosDef) :
    (groupTwirl μ π X).PosDef :=
  (isCondExp_groupTwirl μ π).posDef hX

/-- `log E(σ)` is fixed by the twirl. -/
theorem groupTwirl_mlog_groupTwirl (π : G →ₜ* Matrix.unitaryGroup n ℂ) (σ : Matrix n n ℂ) :
    groupTwirl μ π (mlog (groupTwirl μ π σ)) = mlog (groupTwirl μ π σ) :=
  groupTwirl_of_inRepCommutant μ (inRepCommutant_groupTwirl μ π σ).mlog

/-- **Eisert (4.7), identity part, for twirls:** `D(ρ‖E σ) = D(ρ‖E ρ) + D(E ρ‖E σ)` for all matrices. -/
theorem Drel_groupTwirl_chain (π : G →ₜ* Matrix.unitaryGroup n ℂ) (ρ σ : Matrix n n ℂ) :
    Drel ρ (groupTwirl μ π σ) = Drel ρ (groupTwirl μ π ρ) + Drel (groupTwirl μ π ρ) (groupTwirl μ π σ) :=
  (isCondExp_groupTwirl μ π).Drel_chain ρ σ (groupTwirl_mlog_groupTwirl μ π ρ)
    (groupTwirl_mlog_groupTwirl μ π σ)

/-- **Eisert (4.6) for twirls:** `D(ρ‖E ρ) = S(E ρ) − S(ρ)` for a density matrix `ρ`. -/
theorem Drel_groupTwirl_eq_vnEntropy_sub (π : G →ₜ* Matrix.unitaryGroup n ℂ) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace.re = 1) :
    Drel ρ (groupTwirl μ π ρ) = vnEntropy (groupTwirl μ π ρ) - vnEntropy ρ :=
  (isCondExp_groupTwirl μ π).Drel_eq_vnEntropy_sub hρ htr (groupTwirl_mlog_groupTwirl μ π ρ)

end GroupTwirl

/-! ## Haar twirls -/

section HaarTwirls

/-- The degree-one Haar twirl over `U(ι)` is a CE. -/
theorem isCondExp_twirlι (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsCondExp (groupTwirl (haarι ι) (ContinuousMonoidHom.id (UGι ι))) :=
  isCondExp_groupTwirl _ _

open Weingarten in
/-- The `k`-fold Haar twirl `twirlK k` (as the group twirl of `U ↦ U^{⊗k}`) is a CE. -/
theorem isCondExp_twirlK (d k : ℕ) : IsCondExp (groupTwirl haarU (tpowRep d k)) :=
  isCondExp_groupTwirl _ _

open Weingarten in
/-- The mixed twirl of `U ↦ U^{⊗p} ⊗ Ū^{⊗p'}` is a CE. -/
theorem isCondExp_groupTwirl_mixedRep (d p p' : ℕ) : IsCondExp (groupTwirl haarU (mixedRep d p p')) :=
  isCondExp_groupTwirl _ _

open Weingarten in
/-- **Eisert (4.7), identity part, for `twirlK`:** `D(ρ‖E σ) = D(ρ‖E ρ) + D(E ρ‖E σ)`. -/
theorem Drel_twirlK_chain {d : ℕ} (k : ℕ) (ρ σ : Matrix (Idx d k) (Idx d k) ℂ) :
    Drel ρ (twirlK k σ) = Drel ρ (twirlK k ρ) + Drel (twirlK k ρ) (twirlK k σ) :=
  Drel_groupTwirl_chain haarU (tpowRep d k) ρ σ

open Weingarten in
/-- **Eisert (4.6) for `twirlK`:** `D(ρ‖E ρ) = S(E ρ) − S(ρ)` for a density matrix `ρ`. -/
theorem Drel_twirlK_eq_vnEntropy_sub {d : ℕ} (k : ℕ) {ρ : Matrix (Idx d k) (Idx d k) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace.re = 1) :
    Drel ρ (twirlK k ρ) = vnEntropy (twirlK k ρ) - vnEntropy ρ :=
  Drel_groupTwirl_eq_vnEntropy_sub haarU (tpowRep d k) hρ htr

end HaarTwirls

end Rqc
