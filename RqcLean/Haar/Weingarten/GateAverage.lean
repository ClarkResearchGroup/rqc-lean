import RqcLean.Haar.GateRoot
import RqcLean.Haar.Weingarten.SiteCasimir
import RqcLean.Matrix.InvariantSubspace
import RqcLean.Matrix.Projections.WeightedChain

/-!
# The average of a negative power of a Casimir operator over one gate

`P` is a unitary representation of the unitary group of `α × (Fin 2 × Fin 2)` with its infinitesimal version
(`LieAction`): `α` stands for the configurations of the first `i - 1` qubits and `Fin 2 × Fin 2` for the qubits `i` and
`i + 1`. `V_{i-1}`, `V_i` and `V_{i+1}` are the Casimir operators of the first `i - 1`, `i` and `i + 1` qubits, divided
by the dimension.

## Main result

* **`LieAction.exists_integral_conj_le`**: with `t = 1/512`, the average of `R(g) (L + V_i)^(-t) R(g)*` over a Haar
  random gate `g` on the qubits `i` and `i + 1` is at most `κ^(-t) (L + V_{i-1})^(-t/9) (L + V_{i+1})^(-8t/9)`, with
  absolute constants `κ > 2^(-7/9)` and `L`. This is Lemma 26 of Li (arXiv 2612.28380).

## Steps

* `LieAction.isGateForm`: on a joint eigenspace of the Casimir operators of `α` and of everything, the operators
  `quadQ` satisfy the assumptions of the estimate for one eigenspace, `exists_gate_root_const`.
* `LieAction.gateConj_apply_isometry`: on such a joint eigenspace with eigenvalues `v'` and `v > 0`, the operator
  `R(g) (L + V_i)^s R(g)*` is `(L + v'/4 + 4 v Q(g))^s`.
* `LieAction.integral_re_inner_gateConj_le_of_pos`: the inequality for the quadratic forms at one joint eigenvector with
  `v > 0`. For `v = 0` the vector is an eigenvector of `R(g) (L + V_i)^s R(g)*` with eigenvalue `L^s`
  (`LieAction.gateConj_apply_of_cas_eq_zero`).
* The operator inequality follows, because all operators commute with the two Casimir operators
  (`le_of_joint_eigenvectors`).
-/

open Matrix MeasureTheory
open scoped Kronecker InnerProductSpace

local notation "ι₄" => Fin 2 × Fin 2

noncomputable section

namespace Rqc.Weingarten

/-! ### Conjugation and the functional calculus -/

section Conj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]

/-- Conjugation by a unitary operator commutes with the functional calculus. -/
theorem conj_cfc_eq (u : unitary (H →L[ℂ] H)) {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (f : ℝ → ℝ) :
    (u : H →L[ℂ] H) * cfc f A * star (u : H →L[ℂ] H) =
      cfc f ((u : H →L[ℂ] H) * A * star (u : H →L[ℂ] H)) := by
  have h1 : star (u : H →L[ℂ] H) * (u : H →L[ℂ] H) = 1 := Unitary.coe_star_mul_self u
  have h2 : (u : H →L[ℂ] H) * star (u : H →L[ℂ] H) = 1 := Unitary.coe_mul_star_self u
  ext x
  have h3 := cfc_apply_of_intertwine ((star (u : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H) hA (hA.conjugate (u : H →L[ℂ] H))
    (fun y => by
      change (A * star (u : H →L[ℂ] H)) y = (star (u : H →L[ℂ] H) * (u * A * star (u : H →L[ℂ] H))) y
      rw [← mul_assoc, ← mul_assoc, h1, one_mul]) f x
  have h4 : cfc f A (star (u : H →L[ℂ] H) x) =
    star (u : H →L[ℂ] H) (cfc f ((u : H →L[ℂ] H) * A * star (u : H →L[ℂ] H)) x) := h3
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h4, ← mul_apply_eq_comp, h2]
  rfl

omit [FiniteDimensional ℂ H] in
/-- if a self-adjoint operator commutes with `T`, it commutes with the adjoint of `T` -/
theorem commute_star_left_of_isSelfAdjoint {T A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (h : Commute T A) :
    Commute (star T) A := by
  have h1 := h.star_star
  rwa [hA.star_eq] at h1

omit [FiniteDimensional ℂ H] in
/-- `(L + A)^s` is the power `x ↦ x^s` of the operator `L + A`. -/
theorem shiftRpow_eq_cfc_rpow {L : ℝ} (hL : 0 < L) {A : H →L[ℂ] H} (hA : 0 ≤ A) (s : ℝ) :
    shiftRpow L A s = cfc (fun x : ℝ => x ^ s) (L • (1 : H →L[ℂ] H) + A) := by
  have h := cfc_affine_rpow_eq hA hL zero_le_one s
  simp only [one_mul, one_smul] at h
  exact h

end Conj

namespace LieAction

variable {α H : Type} [Fintype α] [DecidableEq α] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H] (P : LieAction (α × (Fin 2 × Fin 2)) H)

/-! ### The joint eigenspaces -/

/-- The joint eigenspace of the Casimir operators of everything (eigenvalue `c`) and of `α` (normalised, eigenvalue
`v'`). -/
def casSpace (c v' : ℝ) : Submodule ℂ H := jointEigenspace P.cas (P.V (Equiv.refl (α × ι₄))) c v'

instance completeSpace_casSpace (c v' : ℝ) : CompleteSpace (P.casSpace c v') := FiniteDimensional.complete ℂ _

theorem quadQ_mem_casSpace {c v' : ℝ} (h k : Matrix ι₄ ι₄ ℂ) :
    ∀ x ∈ P.casSpace c v', P.quadQ c h k x ∈ P.casSpace c v' :=
  mem_jointEigenspace_of_commute (P.commute_quadQ_cas c h k) (P.commute_quadQ_casOn_fst c h k).lieAction_V

theorem siteQ_mem_casSpace {c v' : ℝ} (g : UGι ι₄) :
    ∀ x ∈ P.casSpace c v', P.siteQ c halfPauli g x ∈ P.casSpace c v' :=
  mem_jointEigenspace_of_commute (P.commute_siteQ_cas _ g) (P.commute_siteQ_casOn _ g).lieAction_V

/-- **The assumptions of the estimate for one eigenspace hold** for the operators `quadQ c T_s T_t` on a joint
eigenspace, where `T` is an orthonormal basis of the traceless matrices on two qubits. -/
theorem isGateForm [Nonempty α] {υ : Type} [Fintype υ] [DecidableEq υ] {T : υ → Matrix ι₄ ι₄ ℂ}
    (hT : IsTracelessBasis T) {c v v' : ℝ} (hv : 0 < v) (hc : c = Fintype.card (α × ι₄) * v) {ψ : H} (hψ0 : ψ ≠ 0)
    (hψ : ψ ∈ P.casSpace c v') :
    IsGateForm 8 v v' (fun s t => compress (P.casSpace c v') (P.quadQ c (T s) (T t)))
      (fun g => siteP T halfPauli g) (fun g => compress (P.casSpace c v') (P.siteQ c halfPauli g)) := by
  have hcard : (0 : ℝ) < Fintype.card (α × ι₄) := by exact_mod_cast Fintype.card_pos
  have hc0 : 0 < c := by rw [hc]; positivity
  have h16 : (Fintype.card ι₄ : ℝ) ^ 2 * v = 16 * v := by
    rw [Fintype.card_prod, Fintype.card_fin]
    norm_num
  have hs0 := P.quadTop_eigenvalue_mem hv hψ0 (hc ▸ hψ.1) hψ.2
  rw [h16] at hs0
  have hT1 : ∀ s, entrySq (T s) ≤ 1 := fun s =>
    (entrySq_eq_one_of_trace ((hT.conjTranspose_mul_trace s s).trans (ite_eq_left rfl))).le
  have hT2 : ∀ s, ∑ i, ∑ j, ‖T s i j‖ ^ 2 ≤ 1 := fun s => (entrySq_eq_sum_sum (T s)).symm.trans_le (hT1 s)
  have htop : compress (P.casSpace c v') (P.quadTop c) =
      (1 - v' / (16 * v)) • (1 : P.casSpace c v' →L[ℂ] P.casSpace c v') :=
    compress_eq_smul_one fun x hx => by rw [P.quadTop_apply hv hc hx.1 hx.2, h16]
  refine
    { v_pos := hv
      v'_nonneg := P.eigenvalue_V_nonneg hψ0 hψ.2
      trace_nonneg := hs0.1
      symm := fun s t => by rw [P.quadQ_comm]
      selfAdjoint := fun s t => isSelfAdjoint_compress _ (P.isSelfAdjoint_quadQ _ _ _)
      norm_le_one := fun s t => norm_compress_le (P.quadQ_mem_casSpace _ _) zero_le_one fun x hx => by
        rw [one_mul]
        exact P.norm_quadQ_apply_le hc0 (hT1 s) (hT1 t) hx.1
      sum_nonneg := fun x => ?_
      sum_diag := by rw [← map_sum, P.sum_quadQ_eq_quadTop c hT, htop]
      norm_commutator_le := fun s t s' t' => norm_compress_commutator_le (P.quadQ_mem_casSpace _ _)
        (P.quadQ_mem_casSpace _ _) (by positivity) fun x hx =>
          P.norm_commutator_quadQ_le hv (hT2 s) (hT2 t) (hT2 s') (hT2 t') hc hx.1
      continuous_coeff := fun s t => continuous_siteP T halfPauli s t
      abs_coeff_le := fun g s t => ?_
      eq_sum := fun g => ?_
      nonneg := fun g => compress_nonneg _ (P.siteQ_nonneg _ g hc0.le)
      le_one := fun g => ?_
      exists_convex := fun D hD hD1 => ?_ }
  · have h := compress_nonneg (P.casSpace c v') (P.quadQ_self_nonneg hc0.le (h := ∑ s, ((x s : ℝ) : ℂ) • T s))
    rw [site_quadQ_sum_smul_sum_smul] at h
    simp only [map_sum, map_smul] at h
    simp only [real_smul_clm_eq]
    exact h
  · have h1 := sum_siteP_sq g hT isTracelessFamily_halfPauli
    have h2 : siteP T halfPauli g s t ^ 2 ≤ ∑ s, ∑ t, siteP T halfPauli g s t ^ 2 :=
      (Finset.single_le_sum (f := fun t => siteP T halfPauli g s t ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ t)).trans
        (Finset.single_le_sum (f := fun s => ∑ t, siteP T halfPauli g s t ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ s))
    rw [h1, Fintype.card_fin] at h2
    refine abs_le_of_sq_le_sq (h2.trans ?_) (by norm_num)
    norm_num
  · rw [P.siteQ_eq_sum_siteP g hT isTracelessFamily_halfPauli]
    simp only [map_sum, map_smul, real_smul_clm_eq]
  · refine (compress_mono _ (P.siteQ_halfPauli_le hc0.le g)).trans ?_
    rw [htop]
    simpa only [one_smul] using
      GateRoot.smul_one_le_smul_one (S := P.casSpace c v') hs0.2
  · obtain ⟨p, ω, h⟩ := exists_sum_siteP_mul_eq_gateXi hT.toIsTracelessFamily hD hD1
    exact ⟨υ, inferInstance, p, ω, h⟩

/-! ### The conjugated power on a joint eigenspace -/

/-- `R(g) (L + V_i)^s R(g)*`, where `V_i` belongs to `α` and the first qubit and `g` acts on the two qubits. -/
def gateConj (L s : ℝ) (g : UGι ι₄) : H →L[ℂ] H :=
  (P.R (embSndU (Equiv.refl (α × ι₄)) g) : H →L[ℂ] H) *
    shiftRpow L (P.V (Equiv.prodAssoc α (Fin 2) (Fin 2)).symm) s *
    star (P.R (embSndU (Equiv.refl (α × ι₄)) g) : H →L[ℂ] H)

theorem isSelfAdjoint_gateConj (L s : ℝ) (g : UGι ι₄) : IsSelfAdjoint (P.gateConj L s g) :=
  (isSelfAdjoint_shiftRpow _ _).conjugate _

theorem continuous_gateConj (L s : ℝ) : Continuous (P.gateConj L s) := by
  have h1 : Continuous fun g : UGι ι₄ => embSndU (Equiv.refl (α × ι₄)) g := by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    exact continuous_const.mul (continuous_subtype_val.matrix_elem _ _)
  have h2 : Continuous fun g : UGι ι₄ => (P.R (embSndU (Equiv.refl (α × ι₄)) g) : H →L[ℂ] H) :=
    P.continuous_R.comp h1
  exact (h2.mul continuous_const).mul h2.star

/-- Let `J` map a space `E` isometrically into the joint eigenspace with eigenvalues `v'` and `v > 0`, and let `Q` be
the operator `Q(g)` on `E`. Then the operator `R(g) (L + V_i)^s R(g)*` is `(L + v'/4 + 4 v Q)^s` on `E`. -/
theorem gateConj_apply_isometry [Nonempty α] {L : ℝ} (hL : 0 < L) (s : ℝ) {c v v' : ℝ} (hv : 0 < v) (hv' : 0 ≤ v')
    (hc : c = Fintype.card (α × ι₄) * v) (g : UGι ι₄) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] (J : E →ₗᵢ[ℂ] H) (hJ : ∀ x, J x ∈ P.casSpace c v') {Q : E →L[ℂ] E}
    (hQ : 0 ≤ Q) (hJQ : ∀ x, P.siteQ c halfPauli g (J x) = J (Q x)) (x : E) :
    P.gateConj L s g (J x) = J (cfc (fun u : ℝ => (L + v' / 4 + 4 * v * u) ^ s) Q x) := by
  have hX : 0 ≤ (P.R (embSndU (Equiv.refl (α × ι₄)) g) : H →L[ℂ] H) * P.V (Equiv.prodAssoc α (Fin 2) (Fin 2)).symm *
      star (P.R (embSndU (Equiv.refl (α × ι₄)) g) : H →L[ℂ] H) :=
    star_right_conjugate_nonneg (P.V_nonneg (Equiv.prodAssoc α (Fin 2) (Fin 2)).symm) _
  have h1 : P.gateConj L s g = cfc (fun y : ℝ => y ^ s) (L • (1 : H →L[ℂ] H) +
      (P.R (embSndU (Equiv.refl (α × ι₄)) g) : H →L[ℂ] H) * P.V (Equiv.prodAssoc α (Fin 2) (Fin 2)).symm *
      star (P.R (embSndU (Equiv.refl (α × ι₄)) g) : H →L[ℂ] H)) := by
    rw [← shiftRpow_eq_cfc_rpow hL hX]
    exact conj_cfc_eq _ (P.isSelfAdjoint_V _) _
  rw [h1, cfc_affine_rpow_eq hQ (by positivity) (by positivity) s]
  refine cfc_comp_isometry J
    (((IsSelfAdjoint.all L).smul (IsSelfAdjoint.one _)).add (IsSelfAdjoint.of_nonneg hX))
    (((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)).add ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.of_nonneg hQ)))
    (fun y => ?_) _ x
  have h2 : P.V (Equiv.refl (α × ι₄)) (J y) = (v' : ℂ) • J y := (hJ y).2
  rw [P.conj_V_qubit hv hc g, real_smul_clm_eq, real_smul_clm_eq, real_smul_clm_eq]
  simp only [_root_.add_apply, _root_.smul_apply, one_apply_eq_self, map_add, map_smul, h2, hJQ, smul_smul]
  rw [← add_assoc, ← add_smul]
  congr 2
  push_cast
  ring

/-! ### One joint eigenvector -/

/-- If `ψ` is in the kernel of the Casimir operator, then `R(g) (L + V_i)^s R(g)* ψ = L^s ψ`. -/
theorem gateConj_apply_of_cas_eq_zero {L : ℝ} (hL : 0 < L) (s : ℝ) (g : UGι ι₄) {ψ : H} (h : P.cas ψ = 0) :
    P.gateConj L s g ψ = ((L ^ s : ℝ) : ℂ) • ψ := by
  have h1 : P.cas (star (P.R (embSndU (Equiv.refl (α × ι₄)) g) : H →L[ℂ] H) ψ) = 0 := by
    have h2 := commute_star_left_of_isSelfAdjoint P.isSelfAdjoint_cas
      (P.commute_R_cas (embSndU (Equiv.refl (α × ι₄)) g))
    rw [← mul_apply_eq_comp, ← h2.eq, mul_apply_eq_comp, h, map_zero]
  have h3 := P.V_apply_eq_zero_of_cas (Equiv.prodAssoc α (Fin 2) (Fin 2)).symm h1
  have h4 := shiftRpow_apply_of_eigenvector hL (P.V_nonneg (Equiv.prodAssoc α (Fin 2) (Fin 2)).symm) (v := 0)
    (h3.trans (by rw [Complex.ofReal_zero, zero_smul])) s
  have h5 : (P.R (embSndU (Equiv.refl (α × ι₄)) g) : H →L[ℂ] H) *
      star (P.R (embSndU (Equiv.refl (α × ι₄)) g) : H →L[ℂ] H) = 1 := Unitary.coe_mul_star_self _
  rw [gateConj, mul_apply_eq_comp, mul_apply_eq_comp, h4, map_smul, ← mul_apply_eq_comp, h5, add_zero]
  rfl

/-- **One joint eigenvector with `v > 0`.** `J` maps `E` isometrically into the joint eigenspace, `Q g` is the operator
`Q(g)` on `E`, and `K` is a bound for the average on `E`. -/
theorem integral_re_inner_gateConj_le_of_pos [Nonempty α] {L : ℝ} (hL : 0 < L) (s : ℝ) {c v v' K C₁ : ℝ}
    (hc : c = Fintype.card (α × ι₄) * v) {E υ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] [Fintype υ] {Y : υ → υ → E →L[ℂ] E} {p : UGι ι₄ → υ → υ → ℝ}
    {Q : UGι ι₄ → E →L[ℂ] E} (hform : IsGateForm C₁ v v' Y p Q) (J : E →ₗᵢ[ℂ] H)
    (hJ : ∀ x, J x ∈ P.casSpace c v') (hJQ : ∀ g x, P.siteQ c halfPauli g (J x) = J (Q g x))
    (hK : ∫ g, cfc (fun u : ℝ => (L + v' / 4 + 4 * v * u) ^ s) (Q g) ∂haarι ι₄ ≤ K • (1 : E →L[ℂ] E)) (x : E) :
    ∫ g, (⟪J x, P.gateConj L s g (J x)⟫_ℂ).re ∂haarι ι₄ ≤ K * ‖J x‖ ^ 2 := by
  have hv := hform.v_pos
  have hv' := hform.v'_nonneg
  have h1 : ∀ g, (⟪J x, P.gateConj L s g (J x)⟫_ℂ).re =
      (⟪x, cfc (fun u : ℝ => (L + v' / 4 + 4 * v * u) ^ s) (Q g) x⟫_ℂ).re := fun g => by
    rw [P.gateConj_apply_isometry hL s hv hv' hc g J hJ (hform.nonneg g) (hJQ g) x, J.inner_map_map]
  have hint : Integrable (fun g => cfc (fun u : ℝ => (L + v' / 4 + 4 * v * u) ^ s) (Q g)) (haarι ι₄) :=
    integrable_of_continuous _ (GateRoot.continuous_cfc_Q hform (by positivity) (by positivity) s)
  simp only [h1]
  rw [← re_inner_integral_apply hint x, J.norm_map]
  refine (re_inner_le_of_le hK x).trans_eq (site_re_inner_eigen (a := K) (ψ := x) ?_)
  rw [real_smul_clm_eq]
  rfl

end LieAction

/-- **The average over one gate.** -/
theorem LieAction.exists_integral_conj_le : ∃ κ L : ℝ, (2 : ℝ) ^ (-(7 / 9) : ℝ) < κ ∧ κ < 1 ∧ 1 ≤ L ∧
    ∀ {α H : Type} [Fintype α] [DecidableEq α] [Nonempty α] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] [CompleteSpace H] (P : LieAction (α × (Fin 2 × Fin 2)) H),
      ∫ g, (P.R (embSndU (Equiv.refl (α × (Fin 2 × Fin 2))) g) : H →L[ℂ] H) *
          shiftRpow L (P.V (Equiv.prodAssoc α (Fin 2) (Fin 2)).symm) (-(1 / 512)) *
          star (P.R (embSndU (Equiv.refl (α × (Fin 2 × Fin 2))) g) : H →L[ℂ] H) ∂haarι (Fin 2 × Fin 2) ≤
        κ ^ (-(1 / 512) : ℝ) •
          (shiftRpow L (P.V (Equiv.refl (α × (Fin 2 × Fin 2)))) (-(1 / 9 * (1 / 512))) *
            shiftRpow L ((((Fintype.card (α × (Fin 2 × Fin 2)) : ℝ)⁻¹ : ℝ) : ℂ) • P.cas) (-(8 / 9 * (1 / 512)))) := by
  obtain ⟨κ, hκ1, hκ2, hκ⟩ := exists_gate_root_const
  obtain ⟨L, hL1, hL⟩ := hκ (Fintype.card (Fin (Fintype.card ι₄ * Fintype.card ι₄ - 1))) 8
  refine ⟨κ, L, hκ1, hκ2, hL1, ?_⟩
  intro α H _ _ _ _ _ _ _ P
  have hκ0 : 0 < κ := lt_trans (by positivity) hκ1
  have hL0 : 0 < L := by linarith only [hL1]
  have hcard : (0 : ℝ) < Fintype.card (α × ι₄) := by exact_mod_cast Fintype.card_pos
  set W : H →L[ℂ] H := (((Fintype.card (α × ι₄) : ℝ)⁻¹ : ℝ) : ℂ) • P.cas with hW
  have hW0 : 0 ≤ W := by
    have h := LieAction.site_smul_le_smul (inv_nonneg.2 hcard.le) P.cas_nonneg
    rwa [smul_zero] at h
  have hG0 := P.V_nonneg (Equiv.refl (α × ι₄))
  -- the commutation relations
  have hGC : Commute (P.V (Equiv.refl (α × ι₄))) P.cas := (P.commute_casOn_cas _).smul_left _
  have hXC : Commute (P.V (Equiv.prodAssoc α (Fin 2) (Fin 2)).symm) P.cas := (P.commute_casOn_cas _).smul_left _
  have hGX : Commute (P.V (Equiv.refl (α × ι₄))) (P.V (Equiv.prodAssoc α (Fin 2) (Fin 2)).symm) := by
    have h := P.commute_casOn_casOn_of_nested (Equiv.prodAssoc α (Fin 2) (Fin 2)).symm (Equiv.refl (α × Fin 2))
    rw [show nestEquiv (Equiv.prodAssoc α (Fin 2) (Fin 2)).symm (Equiv.refl (α × Fin 2)) = Equiv.refl (α × ι₄) from
      Equiv.ext fun _ => rfl] at h
    exact (h.smul_right _).smul_left _
  have hWC : Commute W P.cas := (Commute.refl P.cas).smul_left _
  have hWG : Commute W (P.V (Equiv.refl (α × ι₄))) := hGC.symm.smul_left _
  have hint : Integrable (P.gateConj L (-(1 / 512))) (haarι ι₄) :=
    integrable_of_continuous _ (P.continuous_gateConj _ _)
  -- an operator that commutes with the gates and with `V_i` commutes with the average
  have havg : ∀ Z : H →L[ℂ] H, IsSelfAdjoint Z →
      (∀ g : UGι ι₄, Commute (P.R (embSndU (Equiv.refl (α × ι₄)) g) : H →L[ℂ] H) Z) →
      Commute (P.V (Equiv.prodAssoc α (Fin 2) (Fin 2)).symm) Z →
      Commute (∫ g, P.gateConj L (-(1 / 512)) g ∂haarι ι₄) Z := by
    intro Z hZ h1 h2
    have h3 : ∀ g, ‖Z * P.gateConj L (-(1 / 512)) g - P.gateConj L (-(1 / 512)) g * Z‖ ≤ 0 := fun g => by
      have h4 : Commute (P.gateConj L (-(1 / 512)) g) Z :=
        ((h1 g).mul_left (commute_shiftRpow h2.symm _).symm).mul_left (commute_star_left_of_isSelfAdjoint hZ (h1 g))
      rw [h4.eq, sub_self, norm_zero]
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 (norm_commutator_integral_le hint Z h3))).symm
  change ∫ g, P.gateConj L (-(1 / 512)) g ∂haarι ι₄ ≤ _
  have hcomm : Commute (shiftRpow L (P.V (Equiv.refl (α × ι₄))) (-(1 / 9 * (1 / 512))))
      (shiftRpow L W (-(8 / 9 * (1 / 512)))) := commute_shiftRpow_shiftRpow hWG.symm _ _
  refine le_of_joint_eigenvectors (V := P.cas) (W := P.V (Equiv.refl (α × ι₄)))
    (isSelfAdjoint_integral fun g => P.isSelfAdjoint_gateConj _ _ g)
    ((IsSelfAdjoint.all _).smul (((isSelfAdjoint_shiftRpow _ _).commute_iff (isSelfAdjoint_shiftRpow _ _)).1 hcomm))
    P.isSelfAdjoint_cas (P.isSelfAdjoint_V _) hGC.symm
    (havg _ P.isSelfAdjoint_cas (fun g => P.commute_R_cas _) hXC)
    (havg _ (P.isSelfAdjoint_V _) (fun g => P.commute_R_embSnd_V g) hGX.symm)
    (((commute_shiftRpow hGC.symm _).symm.mul_left (commute_shiftRpow hWC.symm _).symm).smul_left _)
    (((commute_shiftRpow (Commute.refl _) _).symm.mul_left (commute_shiftRpow hWG.symm _).symm).smul_left _) ?_
  intro c v' ψ hψ0 hψ hψ'
  -- the eigenvalues
  obtain ⟨v, hv⟩ : ∃ v : ℝ, c = Fintype.card (α × ι₄) * v := ⟨c / Fintype.card (α × ι₄), by field_simp⟩
  have hc0 : 0 ≤ c := LieAction.site_eigenvalue_le P.cas_nonneg hψ0 (a := 0) (by simp) hψ
  have hv0 : 0 ≤ v := by
    rw [hv] at hc0
    exact (mul_nonneg_iff_of_pos_left hcard).1 hc0
  have hv'0 := P.eigenvalue_V_nonneg hψ0 hψ'
  have hWψ : W ψ = (v : ℂ) • ψ := by
    rw [hW, _root_.smul_apply, hψ, smul_smul, ← Complex.ofReal_mul, hv, inv_mul_cancel_left₀ hcard.ne']
  -- the right-hand side at `ψ`
  have hrhs : (⟪ψ, (κ ^ (-(1 / 512) : ℝ) • (shiftRpow L (P.V (Equiv.refl (α × ι₄))) (-(1 / 9 * (1 / 512))) *
      shiftRpow L W (-(8 / 9 * (1 / 512))))) ψ⟫_ℂ).re =
      κ ^ (-(1 / 512) : ℝ) * (L + v') ^ (-(1 / 9 * (1 / 512)) : ℝ) * (L + v) ^ (-(8 / 9 * (1 / 512)) : ℝ) *
        ‖ψ‖ ^ 2 := by
    refine LieAction.site_re_inner_eigen ?_
    rw [real_smul_clm_eq, _root_.smul_apply, mul_apply_eq_comp, shiftRpow_apply_of_eigenvector hL0 hW0 hWψ, map_smul,
      shiftRpow_apply_of_eigenvector hL0 hG0 hψ', smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 2
    ring
  rw [hrhs, re_inner_integral_apply hint ψ]
  rcases hv0.eq_or_lt with h0 | hvpos
  · -- the kernel of the Casimir operator
    have hcas : P.cas ψ = 0 := by rw [hψ, hv, ← h0, mul_zero, Complex.ofReal_zero, zero_smul]
    have hv'1 : v' = 0 := by
      have h := P.V_apply_eq_zero_of_cas (Equiv.refl (α × ι₄)) hcas
      rw [hψ', smul_eq_zero, Complex.ofReal_eq_zero] at h
      exact h.resolve_right hψ0
    have h1 : ∀ g, (⟪ψ, P.gateConj L (-(1 / 512)) g ψ⟫_ℂ).re = L ^ (-(1 / 512) : ℝ) * ‖ψ‖ ^ 2 := fun g =>
      LieAction.site_re_inner_eigen (P.gateConj_apply_of_cas_eq_zero hL0 _ g hcas)
    simp only [h1]
    rw [integral_const, probReal_univ, one_smul, ← h0, hv'1, add_zero, mul_assoc (κ ^ _), ← Real.rpow_add hL0]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [show (-(1 / 9 * (1 / 512)) + -(8 / 9 * (1 / 512)) : ℝ) = -(1 / 512) by norm_num]
    exact le_mul_of_one_le_left (by positivity)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hκ0 hκ2.le (by norm_num))
  · obtain ⟨T, hT⟩ := exists_isTracelessBasis ι₄
    have hform := P.isGateForm hT hvpos hv hψ0 ⟨hψ, hψ'⟩
    exact P.integral_re_inner_gateConj_le_of_pos hL0 _ hv hform (P.casSpace c v').subtypeₗᵢ (fun x => x.2)
      (fun g x => (coe_compress_apply (P.siteQ_mem_casSpace g) x).symm) (hL L le_rfl rfl hform) ⟨ψ, hψ, hψ'⟩

end Rqc.Weingarten

end
