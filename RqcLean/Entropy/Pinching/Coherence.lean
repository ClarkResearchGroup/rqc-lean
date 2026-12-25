import RqcLean.Entropy.Pinching.Family

/-!
# Coherence after pinching by a family of commuting projections

Let `Q b` (`b : Fin M`) be a family of commuting orthogonal projections (`IsProjFamily Q`), `famPinch Q` the
pinching by all of its patterns and `cylProj Q T` the projector "every member of `T` carries `1 − Q b`". Let `P` be
an orthogonal projection with `P Q_b = 0` for every `b` (so `P ≤ cylProj Q T`), and `Z` the binary pinching by `P`.

## Main results

* Algebra of the cylinder projectors and of the family pinching: `commute_cylProj`,
  `IsProjFamily.conjTranspose_cylProj`, `IsProjFamily.cylProj_mul_self`, `IsProjFamily.mul_cylProj_eq`
  (`P · cylProj Q T = P`), `IsProjFamily.famPinch_eq_self` (`famPinch Q` fixes what commutes with the family),
  `IsProjFamily.commute_famPinch`, `IsProjFamily.commute_famPinch_cylProj`,
  `IsProjFamily.commute_of_mul_eq_zero`.
* `Drel_pinch_le_add_pinch`: for commuting conditional expectations `F`, `Z`,
  `D(ρ‖Zρ) ≤ D(ρ‖Fρ) + D(Fρ‖Z Fρ)`.
* `Drel_eq_add_pinch_of_absorb`: if `E Z = E`, then `D(ρ‖Eρ) = D(ρ‖Zρ) + D(Zρ‖E Zρ)` (chain rule).
* `Drel_pinch_le_log_two`, `Drel_le_log_two_add_pinch`: `D(σ‖pinch P σ) ≤ log 2`, hence
  `D(ρ‖Eρ) ≤ log 2 + D(Zρ‖E Zρ)` when `E` absorbs the pinching by `P`.
* **`IsProjFamily.Drel_pinch_le_sum_add_binEntropy`** (coherence by pinching over a family): if
  `tr(famPinch Q ρ · (cylProj Q univ − P)) ≤ τ ≤ 1/2`, then
  `D(ρ‖Zρ) ≤ Σ_b D(ρ‖pinch (Q b) ρ) + h(τ)`, `h` the binary entropy.
* `IsProjFamily.weight_famPinch_le`: the weight `tr(famPinch Q (Φρ) · (cylProj Q univ − P))` is at most the
  supremum of `tr(cylProj Q univ · Φρ₀)` over the states `ρ₀` supported on `1 − P`, for a map `Φ` that commutes with
  left and right multiplication by `P`.
-/

open Matrix
open scoped ComplexOrder

namespace Rqc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-! ## Cylinder projectors and the family pinching -/

/-- A matrix that commutes with every `Q b` commutes with every cylinder projector. -/
theorem commute_cylProj {A : Mat} {M : ℕ} {Q : Fin M → Mat} (hA : ∀ b, Commute A (Q b)) (T : Finset (Fin M)) :
    Commute A (cylProj Q T) := by
  rw [cylProj, commute_iff_eq, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun s _ => (commute_patProj hA s).eq

/-- The cylinder projectors are Hermitian. -/
theorem IsProjFamily.conjTranspose_cylProj {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q)
    (T : Finset (Fin M)) : (cylProj Q T)ᴴ = cylProj Q T :=
  (hQ.posSemidef_cylProj T).isHermitian.eq

/-- The cylinder projectors are idempotent. -/
theorem IsProjFamily.cylProj_mul_self {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q) (T : Finset (Fin M)) :
    cylProj Q T * cylProj Q T = cylProj Q T := by
  induction T using Finset.induction_on with
  | empty => rw [cylProj_empty, Matrix.one_mul]
  | insert c T _hc ih =>
    have hcomm : Commute (1 - Q c) (cylProj Q T) :=
      commute_cylProj (fun b => (Commute.one_left (Q b)).sub_left (hQ.comm c b)) T
    have hc2 : (1 - Q c) * (1 - Q c) = 1 - Q c := projSel_mul_self (hQ.idem c) false
    rw [hQ.cylProj_insert c T, mul_mul_mul_of_commute hcomm.symm, hc2, ih]

/-- If `P Q_b = 0` for every `b`, then `P · cylProj Q T = P`. -/
theorem IsProjFamily.mul_cylProj_eq {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q) {P : Mat}
    (hPQ : ∀ b, P * Q b = 0) (T : Finset (Fin M)) : P * cylProj Q T = P := by
  induction T using Finset.induction_on with
  | empty => rw [cylProj_empty, Matrix.mul_one]
  | insert c T _hc ih =>
    rw [hQ.cylProj_insert c T, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hPQ c, sub_zero, ih]

omit [DecidableEq ι] in
/-- A Hermitian `P` with `P Q_b = 0` commutes with every `Q b`. -/
theorem IsProjFamily.commute_of_mul_eq_zero {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q) {P : Mat}
    (hPh : Pᴴ = P) (hPQ : ∀ b, P * Q b = 0) (b : Fin M) : Commute P (Q b) := by
  have hQP : Q b * P = 0 := by
    have h := congrArg conjTranspose (hPQ b)
    rwa [conjTranspose_mul, hQ.herm b, hPh, conjTranspose_zero] at h
  rw [commute_iff_eq, hPQ b, hQP]

/-- The pinching by a family fixes every matrix that commutes with all members of the family. -/
theorem IsProjFamily.famPinch_eq_self {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q) {X : Mat}
    (hX : ∀ b, Commute X (Q b)) : famPinch Q X = X := by
  have h := famPinch_mul_mul_of_commute Q hX (fun b => Commute.one_left (Q b)) 1
  simpa only [Matrix.mul_one, hQ.isCondExp_famPinch.map_one] using h

/-- The image of the pinching by a family commutes with every member of the family. -/
theorem IsProjFamily.commute_famPinch {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q) (X : Mat) (b : Fin M) :
    Commute (famPinch Q X) (Q b) := by
  rw [commute_iff_eq, famPinch_apply, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 := hQ.mul_patProj b s
  have h2 := hQ.patProj_mul b s
  rw [Matrix.mul_assoc (patProj Q s * X), ← Matrix.mul_assoc (Q b), ← Matrix.mul_assoc (Q b)]
  by_cases hs : s b = true
  · rw [ite_eq_left hs] at h1 h2
    rw [h1, h2]
  · rw [ite_eq_right hs] at h1 h2
    rw [h1, h2, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]

/-- The image of the pinching by a family commutes with every cylinder projector of the family. -/
theorem IsProjFamily.commute_famPinch_cylProj {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q) (X : Mat)
    (T : Finset (Fin M)) : Commute (famPinch Q X) (cylProj Q T) :=
  commute_cylProj (fun b => hQ.commute_famPinch X b) T

/-! ## Relative entropies of pinchings -/

/-- For commuting conditional expectations `F` and `Z` and a state `ρ ≻ 0`,
`D(ρ‖Zρ) ≤ D(ρ‖Fρ) + D(Fρ‖Z Fρ)`. -/
theorem Drel_pinch_le_add_pinch {F Z : Mat →ₗ[ℂ] Mat} (hF : IsCondExp F) (hZ : IsCondExp Z)
    (hFZ : ∀ X, Z (F X) = F (Z X)) {ρ : Mat} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Drel ρ (Z ρ) ≤ Drel ρ (F ρ) + Drel (F ρ) (Z (F ρ)) := by
  have hZtr : (Z ρ).trace.re = 1 := by rw [hZ.trace]; exact htr
  have hFZtr : (F (Z ρ)).trace.re = 1 := by rw [hF.trace]; exact hZtr
  have h12 := Drel_eq_pinch_add hF hZ hFZ hρ.posSemidef htr
  have hnn : 0 ≤ Drel (Z ρ) (F (Z ρ)) :=
    Drel_nonneg (hZ.posSemidef ρ hρ.posSemidef) (hF.posDef (hZ.posDef hρ)) hZtr hFZtr
  linarith

/-- **Chain rule through an absorbed conditional expectation.** If `E Z = E`, then for every state `ρ`
`D(ρ‖Eρ) = D(ρ‖Zρ) + D(Zρ‖E Zρ)`. -/
theorem Drel_eq_add_pinch_of_absorb {E Z : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) (hZ : IsCondExp Z)
    (hEZ : ∀ X, E (Z X) = E X) {ρ : Mat} (hρ : ρ.PosSemidef) (htr : ρ.trace.re = 1) :
    Drel ρ (E ρ) = Drel ρ (Z ρ) + Drel (Z ρ) (E (Z ρ)) := by
  have hZtr : (Z ρ).trace.re = 1 := by rw [hZ.trace]; exact htr
  rw [hE.Drel_eq_vnEntropy_sub' hρ htr, hZ.Drel_eq_vnEntropy_sub' hρ htr,
    hE.Drel_eq_vnEntropy_sub' (hZ.posSemidef ρ hρ) hZtr, hEZ]
  ring

/-- The binary pinching costs at most `log 2`: `D(σ‖pinch P σ) ≤ log 2` for a state `σ ≻ 0`. -/
theorem Drel_pinch_le_log_two {σ P : Mat} (hσ : σ.PosDef) (htr : σ.trace.re = 1) (hP : Pᴴ = P)
    (hPP : P * P = P) : Drel σ (pinch P σ) ≤ Real.log 2 :=
  (Drel_pinch_le_binEntropy hσ htr hP hPP).trans Real.binEntropy_le_log_two

/-- If the conditional expectation `E` absorbs the pinching by `P` (`E ∘ pinch P = E`), then
`D(ρ‖Eρ) ≤ log 2 + D(Zρ‖E Zρ)`, `Z = pinch P`. -/
theorem Drel_le_log_two_add_pinch {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {P : Mat} (hP : Pᴴ = P)
    (hPP : P * P = P) (hEZ : ∀ X, E (pinch P X) = E X) {ρ : Mat} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Drel ρ (E ρ) ≤ Real.log 2 + Drel (pinch P ρ) (E (pinch P ρ)) := by
  have h := Drel_eq_add_pinch_of_absorb hE (isCondExp_pinch hP hPP) hEZ hρ.posSemidef htr
  have h2 := Drel_pinch_le_log_two hρ htr hP hPP
  linarith

/-! ## Coherence by pinching over a family -/

/-- **Coherence by pinching over a family of commuting projections.** Let `P` be an orthogonal projection with
`P Q_b = 0` for every `b`, `ρ ≻ 0` a state and `R = cylProj Q univ` (every member fails). If
`tr(famPinch Q ρ · (R − P)) ≤ τ ≤ 1/2`, then

  `D(ρ‖pinch P ρ) ≤ Σ_b D(ρ‖pinch (Q b) ρ) + h(τ)`,

`h` the binary entropy. -/
theorem IsProjFamily.Drel_pinch_le_sum_add_binEntropy {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q)
    {P : Mat} (hPh : Pᴴ = P) (hPP : P * P = P) (hPQ : ∀ b, P * Q b = 0) {ρ : Mat} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) {τ : ℝ}
    (hw : (famPinch Q ρ * (cylProj Q Finset.univ - P)).trace.re ≤ τ) (hτ : τ ≤ 1 / 2) :
    Drel ρ (pinch P ρ) ≤ ∑ b, Drel ρ (pinch (Q b) ρ) + Real.binEntropy τ := by
  have hF := hQ.isCondExp_famPinch
  have hZ := isCondExp_pinch hPh hPP
  have hFZ : ∀ X, pinch P (famPinch Q X) = famPinch Q (pinch P X) := fun X =>
    (famPinch_pinch_of_commute Q (hQ.commute_of_mul_eq_zero hPh hPQ) X).symm
  have h8 := Drel_pinch_le_add_pinch hF hZ hFZ hρ htr
  have h1 := IsProjFamily.Drel_famPinch_le_sum hρ hQ
  have h2 := Drel_pinch_le_binEntropy_of_le_of_le (hF.posDef hρ) (by rw [hF.trace]; exact htr) hPh hPP
    (hQ.conjTranspose_cylProj Finset.univ) (hQ.cylProj_mul_self Finset.univ) (hQ.mul_cylProj_eq hPQ Finset.univ)
    (hQ.commute_famPinch_cylProj ρ Finset.univ).eq hw hτ
  linarith

/-- **Weight of "every member fails" after the pinching.** Let `P` be an orthogonal projection with `P Q_b = 0`
for every `b`, and `Φ` a linear map that commutes with left and right multiplication by `P`. If
`tr(cylProj Q univ · Φρ₀) ≤ τ` for every state `ρ₀` supported on `1 − P`, then
`tr(famPinch Q (Φρ) · (cylProj Q univ − P)) ≤ τ` for every state `ρ`. -/
theorem IsProjFamily.weight_famPinch_le {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q) {P : Mat}
    (hPh : Pᴴ = P) (hPP : P * P = P) (hPQ : ∀ b, P * Q b = 0) {Φ : Mat →ₗ[ℂ] Mat}
    (hΦl : ∀ Y, P * Φ Y = Φ (P * Y)) (hΦr : ∀ Y, Φ Y * P = Φ (Y * P)) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hw : ∀ ρ₀ : Mat, ρ₀ ∈ stateSet ι → (1 - P) * ρ₀ = ρ₀ → (cylProj Q Finset.univ * Φ ρ₀).trace.re ≤ τ)
    {ρ : Mat} (hρ : ρ ∈ stateSet ι) :
    (famPinch Q (Φ ρ) * (cylProj Q Finset.univ - P)).trace.re ≤ τ := by
  have hPR := hQ.mul_cylProj_eq hPQ Finset.univ
  have hRP : cylProj Q Finset.univ * P = P := by
    have h := congrArg conjTranspose hPR
    rwa [conjTranspose_mul, hPh, hQ.conjTranspose_cylProj] at h
  exact weight_le_of_supp hQ.isCondExp_famPinch hPh hPP hPR hRP
    (hQ.famPinch_eq_self (hQ.commute_of_mul_eq_zero hPh hPQ))
    (hQ.famPinch_eq_self fun b => (commute_cylProj (fun c => hQ.comm b c) Finset.univ).symm)
    hΦl hΦr hτ0 hw hρ

end Rqc
