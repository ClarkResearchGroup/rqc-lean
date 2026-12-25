import Misc.RqcLean.Entropy.FamilyPinch
import RqcLean.Entropy.Sector.PositiveLift

/-!
# The pattern conditional expectation of a projection family

Let `E` be a conditional expectation (`IsCondExp E`) and `Q b` (`b : Fin M`) a family of commuting orthogonal
projections that commute with the range of `E`, such that every pattern projector `P_s = patProj Q s` has a
positive definite weight `E(P_s) ≻ 0` (`PatData E Q`). The **pattern conditional expectation** is

  `patCE E Q X = Σ_s P_s · E(P_s)⁻¹ · E(P_s X P_s)`,

the conditional expectation onto `⊕_s P_s · Fix E`. The coefficient of the pattern `s` is
`patCoeff E Q s X = E(P_s)⁻¹ E(P_s X P_s)`, an element of `Fix E`.

## Main results

* `PatData.isCondExp_patCE`: `patCE E Q` is a conditional expectation (all seven fields of `IsCondExp`).
* `PatData.E_patCE`, `PatData.patCE_E`: `E ∘ patCE = E = patCE ∘ E`.
* `PatData.patCE_patProj_mul`: `patCE (P_s a) = P_s a` for `E a = a`;
  `PatData.patCE_famPinch`, `PatData.famPinch_patCE`: `patCE` commutes with (and absorbs) the family pinching.
* `PatData.E_patCoeff`, `PatData.posSemidef_patCoeff`, `PatData.posDef_patCoeff`: the coefficients lie in `Fix E`
  and are positive (definite for `ρ ≻ 0`).
* `PatData.patCE_mul_fixed_proj`: `patCE (R X R) = R (patCE X) R` for `R ∈ Fix E` commuting with the family.
* **Index bound** `PatData.posSemidef_smul_patCE_sub`: if `X ≤ c · E X` for all `X ⪰ 0`, then `X ≤ c · patCE X`
  for every pattern-diagonal `X ⪰ 0` (`famPinch Q X = X`), since `E(P_s)⁻¹ ⪰ 1`.
* **Tower** `PatData.patCE_sub`: for a sub-family `Q ∘ σ`, `patCE (Q ∘ σ) ∘ patCE Q = patCE (Q ∘ σ)` and
  `patCE Q ∘ patCE (Q ∘ σ) = patCE (Q ∘ σ)`. It rests on `IsProjFamily.patProj_mul_patProj_comp`:
  `P_s · patProj (Q ∘ σ) u` is `P_s` if `s ∘ σ = u` and `0` otherwise.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace Rqc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-! ## Algebraic helpers -/

/-- The inverse of an invertible matrix commutes with every matrix the matrix commutes with. -/
theorem commute_nonsing_inv_left_of_commute {W c : Mat} (hW : IsUnit W.det) (h : Commute W c) :
    Commute W⁻¹ c := by
  have h1 : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W hW
  have h2 : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W hW
  show W⁻¹ * c = c * W⁻¹
  calc W⁻¹ * c = W⁻¹ * (c * W) * W⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]
    _ = W⁻¹ * (W * c) * W⁻¹ := by rw [h.eq]
    _ = c * W⁻¹ := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]

omit [DecidableEq ι] in
/-- `P a = P a P` for an idempotent `P` that commutes with `a`. -/
theorem proj_mul_eq_proj_mul_mul_of_commute {P a : Mat} (hPP : P * P = P) (h : Commute a P) :
    P * a = P * a * P := by
  rw [Matrix.mul_assoc, h.eq, ← Matrix.mul_assoc, hPP]

omit [DecidableEq ι] in
/-- Cyclicity of the trace for a block: `tr(P A P Y) = tr(A (P Y P))`. -/
theorem trace_proj_mul_mul_proj_mul (P A Y : Mat) : (P * A * P * Y).trace = (A * (P * Y * P)).trace := by
  rw [show P * A * P * Y = P * (A * P * Y) by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm P,
    show A * P * Y * P = A * (P * Y * P) by simp only [Matrix.mul_assoc]]

/-- For a projection family, `P_s · (factor t of Q b)` is `P_s` if `s b = t`, and `0` otherwise. -/
theorem IsProjFamily.patProj_mul_projSel {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q) (s : Fin M → Bool)
    (b : Fin M) (t : Bool) : patProj Q s * projSel (Q b) t = if s b = t then patProj Q s else 0 := by
  have h := hQ.projSel_mul_patProj b s
  have hc : Commute (projSel (Q b) t) (patProj Q s) :=
    commute_patProj (fun c => commute_projSel_left (hQ.comm b c) t) s
  rw [← hc.eq]
  by_cases hst : s b = t
  · rw [ite_eq_left hst, ← hst, h]
  · rw [ite_eq_right hst, ← h, ← Matrix.mul_assoc, projSel_mul_of_ne (hQ.idem b) (Ne.symm hst),
      Matrix.zero_mul]

/-- **Patterns of a sub-family.** For any `g : Fin M' → Fin M`, `P_s · patProj (Q ∘ g) u` is `P_s` if
`s (g i) = u i` for all `i`, and `0` otherwise. -/
theorem IsProjFamily.patProj_mul_patProj_comp {M : ℕ} {Q : Fin M → Mat} (hQ : IsProjFamily Q)
    (s : Fin M → Bool) : ∀ {M' : ℕ} (g : Fin M' → Fin M) (u : Fin M' → Bool),
      patProj Q s * patProj (Q ∘ g) u = if ∀ i, s (g i) = u i then patProj Q s else 0 := by
  intro M'
  induction M' with
  | zero =>
    intro g u
    rw [patProj_zero, Matrix.mul_one]
    exact (ite_eq_left (fun i : Fin 0 => Fin.elim0 i)).symm
  | succ M' ih =>
    intro g u
    have hsplit : patProj (Q ∘ g) u = patProj (Q ∘ fun i : Fin M' => g i.castSucc) (fun i => u i.castSucc) *
        projSel (Q (g (Fin.last M'))) (u (Fin.last M')) := patProj_succ _ _
    rw [hsplit, ← Matrix.mul_assoc, ih]
    by_cases h1 : ∀ i : Fin M', s (g i.castSucc) = u i.castSucc
    · rw [ite_eq_left h1, hQ.patProj_mul_projSel]
      by_cases h2 : s (g (Fin.last M')) = u (Fin.last M')
      · have hall : ∀ i : Fin (M' + 1), s (g i) = u i := fun i =>
          Fin.lastCases (motive := fun i => s (g i) = u i) h2 h1 i
        rw [ite_eq_left h2, ite_eq_left hall]
      · have hall : ¬∀ i : Fin (M' + 1), s (g i) = u i := fun hall => h2 (hall (Fin.last M'))
        rw [ite_eq_right h2, ite_eq_right hall]
    · have hall : ¬∀ i : Fin (M' + 1), s (g i) = u i := fun hall => h1 fun i => hall i.castSucc
      rw [ite_eq_right h1, Matrix.zero_mul, ite_eq_right hall]

/-! ## Pattern data, the coefficients and the pattern conditional expectation -/

/-- Data of the pattern conditional expectation: `E` is a conditional expectation, `Q` a family of commuting
projections that commute with the range of `E`, and every pattern projector has a positive definite weight. -/
structure PatData (E : Mat →ₗ[ℂ] Mat) {M : ℕ} (Q : Fin M → Mat) : Prop where
  ce : IsCondExp E
  fam : IsProjFamily Q
  comm : ∀ b X, Q b * E X = E X * Q b
  pd : ∀ s, (E (patProj Q s)).PosDef

/-- The coefficient of the pattern `s`: `E(P_s)⁻¹ E(P_s X P_s)` (an element of `Fix E`). -/
def patCoeff (E : Mat →ₗ[ℂ] Mat) {M : ℕ} (Q : Fin M → Mat) (s : Fin M → Bool) (X : Mat) : Mat :=
  (E (patProj Q s))⁻¹ * E (patProj Q s * X * patProj Q s)

/-- The pattern-preserving conditional expectation `X ↦ Σ_s P_s E(P_s)⁻¹ E(P_s X P_s)`. -/
def patCE (E : Mat →ₗ[ℂ] Mat) {M : ℕ} (Q : Fin M → Mat) : Mat →ₗ[ℂ] Mat where
  toFun X := ∑ s, patProj Q s * patCoeff E Q s X
  map_add' X Y := by
    simp only [patCoeff, Matrix.mul_add, Matrix.add_mul, map_add, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [patCoeff, Matrix.mul_smul, Matrix.smul_mul, map_smul, RingHom.id_apply, Finset.smul_sum]

theorem patCE_apply (E : Mat →ₗ[ℂ] Mat) {M : ℕ} (Q : Fin M → Mat) (X : Mat) :
    patCE E Q X = ∑ s, patProj Q s * patCoeff E Q s X := rfl

namespace PatData

/-! ### Commutation and the weights `E(P_s)` -/

/-- A fixed point of `E` commutes with every member of the family. -/
theorem commute_Q_of_fixed {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) (b : Fin M)
    {c : Mat} (hc : E c = c) : Commute c (Q b) := by
  have h1 := h.comm b c
  rw [hc] at h1
  exact h1.symm

/-- A fixed point of `E` commutes with every pattern projector. -/
theorem commute_fixed {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) (s : Fin M → Bool)
    {c : Mat} (hc : E c = c) : Commute c (patProj Q s) :=
  commute_patProj (fun b => h.commute_Q_of_fixed b hc) s

/-- `E (Y c) = E Y · c` for a fixed point `c`. -/
theorem map_mul_fixed {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) {c : Mat}
    (hc : E c = c) (Y : Mat) : E (Y * c) = E Y * c := by
  have h1 := h.ce.mul_right Y c
  rwa [hc] at h1

/-- `E (c Y) = c · E Y` for a fixed point `c`. -/
theorem map_fixed_mul {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) {c : Mat}
    (hc : E c = c) (Y : Mat) : E (c * Y) = c * E Y := by
  have h1 := h.ce.mul_left c Y
  rwa [hc] at h1

/-- The product of two fixed points is a fixed point. -/
theorem map_mul_of_fixed {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) {a c : Mat}
    (ha : E a = a) (hc : E c = c) : E (a * c) = a * c := by
  rw [h.map_fixed_mul ha, hc]

/-- The weight `E(P_s)` is central in the range of `E`. -/
theorem commute_patW {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) (s : Fin M → Bool)
    {c : Mat} (hc : E c = c) : Commute (E (patProj Q s)) c := by
  have h1 := h.map_mul_fixed hc (patProj Q s)
  have h2 := h.map_fixed_mul hc (patProj Q s)
  rw [(h.commute_fixed s hc).eq] at h2
  show E (patProj Q s) * c = c * E (patProj Q s)
  rw [← h1, h2]

theorem isUnit_det_patW {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) (s : Fin M → Bool) :
    IsUnit (E (patProj Q s)).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (h.pd s).isUnit

theorem patW_mul_inv {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) (s : Fin M → Bool) :
    E (patProj Q s) * (E (patProj Q s))⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (h.isUnit_det_patW s)

theorem inv_mul_patW {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) (s : Fin M → Bool) :
    (E (patProj Q s))⁻¹ * E (patProj Q s) = 1 :=
  Matrix.nonsing_inv_mul _ (h.isUnit_det_patW s)

/-- The inverse weight `E(P_s)⁻¹` is a fixed point of `E`. -/
theorem map_patW_inv {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) (s : Fin M → Bool) :
    E ((E (patProj Q s))⁻¹) = (E (patProj Q s))⁻¹ := by
  have h1 := h.ce.mul_right ((E (patProj Q s))⁻¹) (patProj Q s)
  rw [h.inv_mul_patW s, h.ce.map_one] at h1
  exact (Matrix.inv_eq_left_inv h1.symm).symm

/-- The inverse weight `E(P_s)⁻¹` is central in the range of `E`. -/
theorem commute_inv_fixed {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q)
    (s : Fin M → Bool) {c : Mat} (hc : E c = c) : Commute (E (patProj Q s))⁻¹ c :=
  commute_nonsing_inv_left_of_commute (h.isUnit_det_patW s) (h.commute_patW s hc)

/-- `E(P_s)⁻¹ ⪰ 0`. -/
theorem posSemidef_patW_inv {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q)
    (s : Fin M → Bool) : ((E (patProj Q s))⁻¹).PosSemidef := by
  have h1 := (h.pd s).posSemidef.conjTranspose_mul_mul_same ((E (patProj Q s))⁻¹)
  rwa [Matrix.conjTranspose_nonsing_inv, (h.pd s).isHermitian.eq, Matrix.mul_assoc, h.patW_mul_inv s,
    Matrix.mul_one] at h1

/-- `E(P_s)⁻¹ − 1 ⪰ 0`, since `E(P_s) ≤ E(1) = 1`. -/
theorem posSemidef_patW_inv_sub_one {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q)
    (s : Fin M → Bool) : ((E (patProj Q s))⁻¹ - 1).PosSemidef := by
  have hfix : E (1 - E (patProj Q s)) = 1 - E (patProj Q s) := by
    rw [map_sub, h.ce.map_one, h.ce.idem]
  have hpsd : (1 - E (patProj Q s)).PosSemidef := by
    have h1 : (1 - patProj Q s).PosSemidef :=
      posSemidef_of_proj (by rw [conjTranspose_sub, conjTranspose_one, h.fam.conjTranspose_patProj])
        (compl_mul_compl (h.fam.patProj_mul_self s))
    have h2 := h.ce.posSemidef _ h1
    rwa [map_sub, h.ce.map_one] at h2
  have heq : (E (patProj Q s))⁻¹ - 1 = (E (patProj Q s))⁻¹ * (1 - E (patProj Q s)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, h.inv_mul_patW s]
  rw [heq]
  exact posSemidef_mul_of_commute (h.posSemidef_patW_inv s) hpsd (h.commute_inv_fixed s hfix)

/-! ### The coefficients -/

/-- The coefficients lie in the range of `E`. -/
theorem E_patCoeff {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) (s : Fin M → Bool)
    (X : Mat) : E (patCoeff E Q s X) = patCoeff E Q s X :=
  h.map_mul_of_fixed (h.map_patW_inv s) (h.ce.idem _)

theorem commute_patCoeff {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) (s t : Fin M → Bool)
    (X : Mat) : Commute (patCoeff E Q s X) (patProj Q t) :=
  h.commute_fixed t (h.E_patCoeff s X)

theorem conjTranspose_patCoeff {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q)
    (s : Fin M → Bool) (X : Mat) : (patCoeff E Q s X)ᴴ = patCoeff E Q s Xᴴ := by
  have hW : (E (patProj Q s))ᴴ = E (patProj Q s) := (h.pd s).isHermitian.eq
  have hB : (patProj Q s * X * patProj Q s)ᴴ = patProj Q s * Xᴴ * patProj Q s := by
    rw [conjTranspose_mul, conjTranspose_mul, h.fam.conjTranspose_patProj, Matrix.mul_assoc]
  unfold patCoeff
  rw [conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hW, ← h.ce.map_conjTranspose, hB]
  exact (h.commute_inv_fixed s (h.ce.idem _)).eq.symm

theorem posSemidef_patCoeff {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q)
    (s : Fin M → Bool) {X : Mat} (hX : X.PosSemidef) : (patCoeff E Q s X).PosSemidef := by
  have hB : (patProj Q s * X * patProj Q s).PosSemidef := by
    have h1 := hX.mul_mul_conjTranspose_same (patProj Q s)
    rwa [h.fam.conjTranspose_patProj] at h1
  exact posSemidef_mul_of_commute (h.posSemidef_patW_inv s) (h.ce.posSemidef _ hB)
    (h.commute_inv_fixed s (h.ce.idem _))

/-- The coefficients of a positive definite matrix are positive definite. -/
theorem posDef_patCoeff {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q)
    (s : Fin M → Bool) {ρ : Mat} (hρ : ρ.PosDef) : (patCoeff E Q s ρ).PosDef := by
  obtain ⟨r, hr, hρr⟩ := exists_pos_posSemidef_sub_smul_one_of_posDef hρ
  have hP := h.fam.patProj_mul_self s
  have hB : (patProj Q s * (ρ - r • (1 : Mat)) * patProj Q s).PosSemidef := by
    have h1 := hρr.mul_mul_conjTranspose_same (patProj Q s)
    rwa [h.fam.conjTranspose_patProj] at h1
  have hBe : patProj Q s * (ρ - r • (1 : Mat)) * patProj Q s =
      patProj Q s * ρ * patProj Q s - r • patProj Q s := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP]
  have hD : (E (patProj Q s * ρ * patProj Q s) - r • E (patProj Q s)).PosSemidef := by
    have h1 := h.ce.posSemidef _ hB
    rwa [hBe, map_sub, LinearMap.map_smul_of_tower] at h1
  have hDf : E (E (patProj Q s * ρ * patProj Q s) - r • E (patProj Q s)) =
      E (patProj Q s * ρ * patProj Q s) - r • E (patProj Q s) := by
    rw [map_sub, LinearMap.map_smul_of_tower, h.ce.idem, h.ce.idem]
  have hdec : patCoeff E Q s ρ = (E (patProj Q s))⁻¹ *
      (E (patProj Q s * ρ * patProj Q s) - r • E (patProj Q s)) + r • (1 : Mat) := by
    rw [patCoeff, Matrix.mul_sub, Matrix.mul_smul, h.inv_mul_patW s, sub_add_cancel]
  rw [hdec]
  exact Matrix.PosDef.posSemidef_add
    (posSemidef_mul_of_commute (h.posSemidef_patW_inv s) hD (h.commute_inv_fixed s hDf))
    (Matrix.PosDef.one.smul hr)

/-! ### The pattern conditional expectation -/

/-- `patCE X = Σ_s P_s (patCoeff s X) P_s`. -/
theorem patCE_apply_sandwich {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) (X : Mat) :
    patCE E Q X = ∑ s, patProj Q s * patCoeff E Q s X * patProj Q s := by
  rw [patCE_apply]
  exact Finset.sum_congr rfl fun s _ =>
    proj_mul_eq_proj_mul_mul_of_commute (h.fam.patProj_mul_self s) (h.commute_patCoeff s s X)

/-- `patCE (P_t a) = P_t a` for a fixed point `a` of `E`. -/
theorem patCE_patProj_mul {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) (t : Fin M → Bool)
    {a : Mat} (ha : E a = a) : patCE E Q (patProj Q t * a) = patProj Q t * a := by
  rw [patCE_apply, Finset.sum_eq_single t]
  · have hb : patProj Q t * (patProj Q t * a) * patProj Q t = patProj Q t * a := by
      rw [← Matrix.mul_assoc, h.fam.patProj_mul_self t, Matrix.mul_assoc, (h.commute_fixed t ha).eq,
        ← Matrix.mul_assoc, h.fam.patProj_mul_self t]
    rw [patCoeff, hb, h.map_mul_fixed ha, ← Matrix.mul_assoc (E (patProj Q t))⁻¹, h.inv_mul_patW t,
      Matrix.one_mul]
  · intro s _ hst
    have hb : patProj Q s * (patProj Q t * a) * patProj Q s = 0 := by
      rw [← Matrix.mul_assoc, h.fam.patProj_mul_of_ne hst, Matrix.zero_mul, Matrix.zero_mul]
    rw [patCoeff, hb, map_zero, Matrix.mul_zero, Matrix.mul_zero]
  · intro hn
    exact absurd (Finset.mem_univ t) hn

/-- `patCE (P_t) = P_t`. -/
theorem patCE_patProj {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) (t : Fin M → Bool) :
    patCE E Q (patProj Q t) = patProj Q t := by
  have h1 := h.patCE_patProj_mul t (a := 1) h.ce.map_one
  rwa [Matrix.mul_one] at h1

omit [DecidableEq ι] in
theorem mul_mul_mul_aux {P I c e : Mat} (hPP : P * P = P) (hcP : Commute c P) (hcI : Commute c I) :
    P * (I * (c * e)) = P * c * (P * (I * e)) := by
  rw [Matrix.mul_assoc P c, hcP.left_comm, ← Matrix.mul_assoc P P, hPP, hcI.left_comm]

/-- Bimodularity: `patCE (P_t c X) = P_t c · patCE X` for a fixed point `c` of `E`. -/
theorem patCE_patProj_mul_mul {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q)
    (t : Fin M → Bool) {c : Mat} (hc : E c = c) (X : Mat) :
    patCE E Q (patProj Q t * c * X) = patProj Q t * c * patCE E Q X := by
  rw [patCE_apply, patCE_apply, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold patCoeff
  by_cases hst : s = t
  · rw [hst]
    have hb : patProj Q t * (patProj Q t * c * X) * patProj Q t = c * (patProj Q t * X * patProj Q t) := by
      rw [← Matrix.mul_assoc (patProj Q t) (patProj Q t * c), ← Matrix.mul_assoc (patProj Q t) (patProj Q t),
        h.fam.patProj_mul_self t, ← (h.commute_fixed t hc).eq]
      simp only [Matrix.mul_assoc]
    rw [hb, h.map_fixed_mul hc]
    exact mul_mul_mul_aux (h.fam.patProj_mul_self t) (h.commute_fixed t hc) (h.commute_inv_fixed t hc).symm
  · have hb : patProj Q s * (patProj Q t * c * X) * patProj Q s = 0 := by
      rw [← Matrix.mul_assoc (patProj Q s) (patProj Q t * c), ← Matrix.mul_assoc (patProj Q s) (patProj Q t),
        h.fam.patProj_mul_of_ne hst, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    rw [hb, map_zero, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_assoc (patProj Q t) c,
      (h.commute_fixed s hc).left_comm, ← Matrix.mul_assoc (patProj Q t) (patProj Q s),
      h.fam.patProj_mul_of_ne (Ne.symm hst), Matrix.zero_mul]

theorem patCE_conjTranspose {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) (X : Mat) :
    patCE E Q Xᴴ = (patCE E Q X)ᴴ := by
  rw [patCE_apply, patCE_apply, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [conjTranspose_mul, h.conjTranspose_patCoeff, h.fam.conjTranspose_patProj]
  exact (h.commute_patCoeff s s Xᴴ).eq.symm

theorem patCE_mul_left {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) (A X : Mat) :
    patCE E Q (patCE E Q A * X) = patCE E Q A * patCE E Q X := by
  rw [patCE_apply E Q A, Finset.sum_mul, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => h.patCE_patProj_mul_mul s (h.E_patCoeff s A) X

/-- Hilbert–Schmidt self-adjointness of one pattern term. -/
theorem trace_patTerm {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) (s : Fin M → Bool)
    (X Y : Mat) : (patProj Q s * patCoeff E Q s X * patProj Q s * Y).trace =
      (X * (patProj Q s * patCoeff E Q s Y * patProj Q s)).trace := by
  have hI := h.map_patW_inv s
  have hcomm : patCoeff E Q s Y = E (patProj Q s * Y * patProj Q s) * (E (patProj Q s))⁻¹ := by
    rw [patCoeff]
    exact (h.commute_inv_fixed s (h.ce.idem _)).eq
  rw [trace_proj_mul_mul_proj_mul, patCoeff, Matrix.mul_assoc ((E (patProj Q s))⁻¹),
    Matrix.trace_mul_comm ((E (patProj Q s))⁻¹), Matrix.mul_assoc (E (patProj Q s * X * patProj Q s)),
    h.ce.trace_mul, h.map_mul_fixed hI, ← hcomm, trace_proj_mul_mul_proj_mul]

/-- **The pattern conditional expectation is a conditional expectation.** -/
theorem isCondExp_patCE {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) :
    IsCondExp (patCE E Q) where
  idem X := by
    rw [patCE_apply E Q X, map_sum]
    exact Finset.sum_congr rfl fun s _ => h.patCE_patProj_mul s (h.E_patCoeff s X)
  map_one := by
    calc patCE E Q 1 = patCE E Q (∑ s, patProj Q s * 1) := by
          rw [← Finset.sum_mul, sum_patProj, Matrix.one_mul]
      _ = ∑ s, patProj Q s * 1 := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun s _ => h.patCE_patProj_mul s h.ce.map_one
      _ = 1 := by rw [← Finset.sum_mul, sum_patProj, Matrix.one_mul]
  map_conjTranspose X := h.patCE_conjTranspose X
  posSemidef X hX := by
    rw [h.patCE_apply_sandwich X]
    refine Matrix.posSemidef_sum _ fun s _ => ?_
    have h1 := (h.posSemidef_patCoeff s hX).mul_mul_conjTranspose_same (patProj Q s)
    rwa [h.fam.conjTranspose_patProj] at h1
  mul_left A X := h.patCE_mul_left A X
  mul_right X B := by
    have hc : ∀ Z, patCE E Q Z = (patCE E Q Zᴴ)ᴴ := fun Z => by
      rw [h.patCE_conjTranspose, conjTranspose_conjTranspose]
    calc patCE E Q (X * patCE E Q B) = (patCE E Q (X * patCE E Q B)ᴴ)ᴴ := hc _
      _ = (patCE E Q (patCE E Q Bᴴ * Xᴴ))ᴴ := by rw [conjTranspose_mul, ← h.patCE_conjTranspose B]
      _ = (patCE E Q Bᴴ * patCE E Q Xᴴ)ᴴ := by rw [h.patCE_mul_left]
      _ = patCE E Q X * patCE E Q B := by
          rw [conjTranspose_mul, h.patCE_conjTranspose X, h.patCE_conjTranspose B, conjTranspose_conjTranspose,
            conjTranspose_conjTranspose]
  trace_mul X Y := by
    rw [h.patCE_apply_sandwich X, h.patCE_apply_sandwich Y, Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum,
      Matrix.trace_sum]
    exact Finset.sum_congr rfl fun s _ => h.trace_patTerm s X Y

/-- `patCE ∘ E = E`. -/
theorem patCE_E {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) (X : Mat) :
    patCE E Q (E X) = E X := by
  calc patCE E Q (E X) = patCE E Q (∑ s, patProj Q s * E X) := by
        rw [← Finset.sum_mul, sum_patProj, Matrix.one_mul]
    _ = ∑ s, patProj Q s * E X := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun s _ => h.patCE_patProj_mul s (h.ce.idem X)
    _ = E X := by rw [← Finset.sum_mul, sum_patProj, Matrix.one_mul]

/-- `E ∘ patCE = E`. -/
theorem E_patCE {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) (X : Mat) :
    E (patCE E Q X) = E X :=
  h.isCondExp_patCE.comp_eq_of_comp_eq h.ce h.patCE_E X

/-- `patCE` only sees the pattern-diagonal blocks. -/
theorem patCE_famPinch {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) (X : Mat) :
    patCE E Q (famPinch Q X) = patCE E Q X := by
  simp only [patCE_apply, patCoeff, h.fam.patProj_mul_famPinch_mul]

theorem famPinch_patProj {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) (t : Fin M → Bool) :
    famPinch Q (patProj Q t) = patProj Q t := by
  rw [famPinch_apply, Finset.sum_eq_single t]
  · rw [h.fam.patProj_mul_self t, h.fam.patProj_mul_self t]
  · intro s _ hst
    rw [h.fam.patProj_mul_of_ne hst, Matrix.zero_mul]
  · intro hn
    exact absurd (Finset.mem_univ t) hn

/-- The range of `patCE` is pattern diagonal. -/
theorem famPinch_patCE {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) (X : Mat) :
    famPinch Q (patCE E Q X) = patCE E Q X := by
  rw [patCE_apply, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h1 := famPinch_mul_mul_of_commute Q (B := 1) (C := patCoeff E Q t X) (fun b => Commute.one_left (Q b))
    (fun b => h.commute_Q_of_fixed b (h.E_patCoeff t X)) (patProj Q t)
  rw [Matrix.one_mul, Matrix.one_mul, h.famPinch_patProj t] at h1
  exact h1

/-- `P_s · patCE X = P_s · patCoeff s X`. -/
theorem patProj_mul_patCE {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) (s : Fin M → Bool)
    (X : Mat) : patProj Q s * patCE E Q X = patProj Q s * patCoeff E Q s X := by
  rw [patCE_apply, Matrix.mul_sum, Finset.sum_eq_single s]
  · rw [← Matrix.mul_assoc, h.fam.patProj_mul_self s]
  · intro t _ hts
    rw [← Matrix.mul_assoc, h.fam.patProj_mul_of_ne (Ne.symm hts), Matrix.zero_mul]
  · intro hn
    exact absurd (Finset.mem_univ s) hn

/-- `patCE (R X R) = R (patCE X) R` for a fixed point `R` of `E` that commutes with the family. -/
theorem patCE_mul_fixed_proj {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) {R : Mat}
    (hR : E R = R) (hRs : ∀ b, Commute R (Q b)) (X : Mat) :
    patCE E Q (R * X * R) = R * patCE E Q X * R := by
  rw [patCE_apply, patCE_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hRP : Commute R (patProj Q s) := commute_patProj hRs s
  have hIR : Commute (E (patProj Q s))⁻¹ R := h.commute_inv_fixed s hR
  have hb : patProj Q s * (R * X * R) * patProj Q s = R * (patProj Q s * X * patProj Q s) * R := by
    simp only [Matrix.mul_assoc]
    rw [hRP.eq, hRP.symm.left_comm]
  rw [patCoeff, patCoeff, hb, h.ce.map_mul_mul_of_fixed hR hR]
  simp only [Matrix.mul_assoc]
  rw [hIR.left_comm, hRP.symm.left_comm]

/-! ### Index bound -/

theorem smul_sub_aux {P I e Y : Mat} {c : ℂ} (hPP : P * P = P) (hPY : P * Y * P = Y) (hPe : Commute e P) :
    c • (P * (I * e)) - Y = P * (c • e - Y) * P + P * ((I - 1) * (c • e)) := by
  have h1 : P * (c • e - Y) * P = c • (P * e) - Y := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← proj_mul_eq_proj_mul_mul_of_commute hPP hPe, hPY]
  have h2 : P * ((I - 1) * (c • e)) = c • (P * (I * e)) - c • (P * e) := by
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul, smul_sub]
  rw [h1, h2]
  abel

theorem posSemidef_smul_term {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) {c : ℝ}
    (hc : ∀ X : Mat, X.PosSemidef → ((c : ℂ) • E X - X).PosSemidef) {X : Mat} (hX : X.PosSemidef)
    (s : Fin M → Bool) :
    ((c : ℂ) • (patProj Q s * patCoeff E Q s X) - patProj Q s * X * patProj Q s).PosSemidef := by
  have hPh := h.fam.conjTranspose_patProj s
  have hPP := h.fam.patProj_mul_self s
  have hY : (patProj Q s * X * patProj Q s).PosSemidef := by
    have h1 := hX.mul_mul_conjTranspose_same (patProj Q s)
    rwa [hPh] at h1
  have hPY : patProj Q s * (patProj Q s * X * patProj Q s) * patProj Q s = patProj Q s * X * patProj Q s := by
    rw [proj_mul_block hPP, block_mul_proj hPP]
  have hcY := hc _ hY
  have hEY : ((c : ℂ) • E (patProj Q s * X * patProj Q s)).PosSemidef := by
    have h1 := hcY.add hY
    rwa [sub_add_cancel] at h1
  have hfix : E ((c : ℂ) • E (patProj Q s * X * patProj Q s)) = (c : ℂ) • E (patProj Q s * X * patProj Q s) := by
    rw [map_smul, h.ce.idem]
  have hIfix : E ((E (patProj Q s))⁻¹ - 1) = (E (patProj Q s))⁻¹ - 1 := by
    rw [map_sub, h.map_patW_inv s, h.ce.map_one]
  have hinner : (((E (patProj Q s))⁻¹ - 1) * ((c : ℂ) • E (patProj Q s * X * patProj Q s))).PosSemidef :=
    posSemidef_mul_of_commute (h.posSemidef_patW_inv_sub_one s) hEY
      ((h.commute_inv_fixed s hfix).sub_left (Commute.one_left _))
  have hcomm : Commute (patProj Q s)
      (((E (patProj Q s))⁻¹ - 1) * ((c : ℂ) • E (patProj Q s * X * patProj Q s))) :=
    (h.commute_fixed s (h.map_mul_of_fixed hIfix hfix)).symm
  rw [patCoeff, smul_sub_aux hPP hPY (h.commute_fixed s (h.ce.idem _))]
  refine Matrix.PosSemidef.add ?_ (posSemidef_mul_of_commute (h.fam.posSemidef_patProj s) hinner hcomm)
  have h1 := hcY.mul_mul_conjTranspose_same (patProj Q s)
  rwa [hPh] at h1

/-- **Index bound.** If `X ≤ c · E X` for every `X ⪰ 0`, then `X ≤ c · patCE X` for every pattern-diagonal
`X ⪰ 0`. -/
theorem posSemidef_smul_patCE_sub {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) {c : ℝ}
    (hc : ∀ X : Mat, X.PosSemidef → ((c : ℂ) • E X - X).PosSemidef) {X : Mat} (hX : X.PosSemidef)
    (hXs : famPinch Q X = X) : ((c : ℂ) • patCE E Q X - X).PosSemidef := by
  have hsum : (c : ℂ) • patCE E Q X - X =
      ∑ s, ((c : ℂ) • (patProj Q s * patCoeff E Q s X) - patProj Q s * X * patProj Q s) := by
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← patCE_apply, ← famPinch_apply, hXs]
  rw [hsum]
  exact Matrix.posSemidef_sum _ fun s _ => h.posSemidef_smul_term hc hX s

/-! ### Sub-families: the tower of pattern conditional expectations -/

/-- `patCE Q` fixes `patProj (Q ∘ σ) u · a` for a fixed point `a` of `E`. -/
theorem patCE_patProj_comp_mul {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) {M' : ℕ}
    (σ : Fin M' → Fin M) (u : Fin M' → Bool) {a : Mat} (ha : E a = a) :
    patCE E Q (patProj (Q ∘ σ) u * a) = patProj (Q ∘ σ) u * a := by
  have hterm : ∀ s, patCE E Q (patProj Q s * patProj (Q ∘ σ) u * a) = patProj Q s * patProj (Q ∘ σ) u * a := by
    intro s
    rw [h.fam.patProj_mul_patProj_comp s σ u]
    by_cases hc : ∀ i, s (σ i) = u i
    · rw [ite_eq_left hc, h.patCE_patProj_mul s ha]
    · rw [ite_eq_right hc, Matrix.zero_mul, map_zero]
  calc patCE E Q (patProj (Q ∘ σ) u * a) = patCE E Q (∑ s, patProj Q s * patProj (Q ∘ σ) u * a) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, sum_patProj, Matrix.one_mul]
    _ = ∑ s, patProj Q s * patProj (Q ∘ σ) u * a := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun s _ => hterm s
    _ = patProj (Q ∘ σ) u * a := by rw [← Finset.sum_mul, ← Finset.sum_mul, sum_patProj, Matrix.one_mul]

/-- **Tower of pattern conditional expectations.** For a sub-family `Q ∘ σ` (over the same `E`):
`patCE (Q ∘ σ) ∘ patCE Q = patCE (Q ∘ σ)` and `patCE Q ∘ patCE (Q ∘ σ) = patCE (Q ∘ σ)`. -/
theorem patCE_sub {E : Mat →ₗ[ℂ] Mat} {M : ℕ} {Q : Fin M → Mat} (h : PatData E Q) {M' : ℕ}
    (σ : Fin M' → Fin M) (h' : PatData E (Q ∘ σ)) (X : Mat) :
    patCE E (Q ∘ σ) (patCE E Q X) = patCE E (Q ∘ σ) X ∧
      patCE E Q (patCE E (Q ∘ σ) X) = patCE E (Q ∘ σ) X := by
  have h2 : ∀ Y, patCE E Q (patCE E (Q ∘ σ) Y) = patCE E (Q ∘ σ) Y := fun Y => by
    rw [patCE_apply E (Q ∘ σ) Y, map_sum]
    exact Finset.sum_congr rfl fun u _ => h.patCE_patProj_comp_mul σ u (h'.E_patCoeff u Y)
  exact ⟨h.isCondExp_patCE.comp_eq_of_comp_eq h'.isCondExp_patCE h2 X, h2 X⟩

end PatData

end Rqc

end
