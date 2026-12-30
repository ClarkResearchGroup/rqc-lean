import RqcLean.Haar.GateRoot
import RqcLean.Haar.Weingarten.SiteCasimir
import RqcLean.Matrix.InvariantSubspace
import RqcLean.Matrix.Projections.WeightedChain

/-!
# The average of a negative power of a Casimir operator over one gate

`P` is a unitary representation of the unitary group of `α × (δ₁ × δ₂)` with its infinitesimal version (`LieAction`):
`α` stands for the configurations of the first `i - 1` sites of a chain, `δ₁` for those of site `i` and `δ₂` for those
of site `i + 1`. `V_{i-1}`, `V_i` and `V_{i+1}` are the Casimir operators of the first `i - 1`, `i` and `i + 1` sites,
divided by the dimension.

## Main results

* **`LieAction.integral_conj_le_site`**: let `t = 1/512`, and let the scalar functions
  `ξ_ω(g) = ∑ a, (tr (ω g E_a g†))²` of a random gate have `E ξ_ω^(-t) ≤ λ^(-t)` and `E ξ_ω^(-1/4) < ∞`, uniformly in
  `ω` (`SiteMoments`). For `κ < λ |δ₂|² ≤ 1` and all `L` above an explicit number (`gateRootConst`) the average of
  `R(g) (L + V_i)^(-t) R(g)*` over a Haar random gate `g` on the sites `i` and `i + 1` is at most
  `κ^(-t) (L + V_{i+1})^(-t)`.
* **`LieAction.exists_integral_conj_le`**: for two qubits the average is at most
  `κ^(-t) (L + V_{i-1})^(-t/9) (L + V_{i+1})^(-8t/9)`, with absolute constants `κ > 2^(-7/9)` and `L`. This is Lemma 26
  of Li (arXiv 2612.28380).

## Steps

* `LieAction.isGateForm`: on a joint eigenspace of the Casimir operators of `α` and of everything, the operators
  `quadQ` satisfy the assumptions `IsGateForm` of the estimate for one eigenspace.
* `LieAction.gateConj_apply_isometry`: on such a joint eigenspace with eigenvalues `v'` and `v > 0`, the operator
  `R(g) (L + V_i)^s R(g)*` is `(L + v'/|δ₁|² + |δ₂|² v Q(g))^s`.
* `LieAction.integral_re_inner_gateConj_le_of_pos`: the inequality for the quadratic forms at one joint eigenvector with
  `v > 0`. For `v = 0` the vector is an eigenvector of `R(g) (L + V_i)^s R(g)*` with eigenvalue `L^s`
  (`LieAction.gateConj_apply_of_cas_eq_zero`).
* `LieAction.integral_conj_le_of_gateForm`: the operator inequality follows, because all operators commute with the two
  Casimir operators (`le_of_joint_eigenvectors`).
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

/-! ### The scalar functions of the gate -/

section Moments

variable {W δ : Type*} [Fintype W] [Fintype δ] [DecidableEq δ]

/-- `ξ_ω(g) = ∑ a, (tr (ω g E_a g†))²` -/
def siteXi (E : W → Matrix δ δ ℂ) (ω : Matrix δ δ ℂ) (g : UGι δ) : ℝ :=
  ∑ a, ((ω * (g : Matrix δ δ ℂ) * E a * (g : Matrix δ δ ℂ)ᴴ).trace.re) ^ 2

theorem siteXi_nonneg (E : W → Matrix δ δ ℂ) (ω : Matrix δ δ ℂ) (g : UGι δ) : 0 ≤ siteXi E ω g :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_siteXi (E : W → Matrix δ δ ℂ) (ω : Matrix δ δ ℂ) : Continuous (siteXi E ω) := by
  have h : Continuous fun g : UGι δ => (g : Matrix δ δ ℂ) := continuous_subtype_val
  refine continuous_finsetSum _ fun a _ => (Complex.continuous_re.comp ?_).pow 2
  exact (((continuous_const.mul h).mul continuous_const).mul h.matrix_conjTranspose).matrix_trace

/-- The negative moments `E ξ_ω^(-1/512) ≤ lam^(-1/512)` and `E ξ_ω^(-1/4) ≤ M₄` over a Haar random gate, for all
traceless Hermitian `ω` with `tr ω² = 1`. -/
def SiteMoments (E : W → Matrix δ δ ℂ) (lam M₄ : ℝ) : Prop :=
  ∀ ω : Matrix δ δ ℂ, ω.IsHermitian → ω.trace = 0 → (ω * ω).trace = 1 →
    ∫⁻ g, ENNReal.ofReal (siteXi E ω g) ^ (-(1 / 512) : ℝ) ∂haarι δ ≤ ENNReal.ofReal lam ^ (-(1 / 512) : ℝ) ∧
    ∫⁻ g, ENNReal.ofReal (siteXi E ω g) ^ (-(1 / 4) : ℝ) ∂haarι δ ≤ ENNReal.ofReal M₄

/-- A bound for the negative moments of all `ξ_i` holds for the convex combinations `∑_i p_i ξ_i`, for every law `μ` of
the gate. -/
theorem lintegral_convex_siteXi_le {υ : Type*} [Fintype υ] {μ : Measure (UGι δ)} {E : W → Matrix δ δ ℂ} {p : υ → ℝ}
    {ω : υ → Matrix δ δ ℂ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {t : ℝ} (ht : 0 < t) {B : ENNReal}
    (h : ∀ i, ∫⁻ g, ENNReal.ofReal (siteXi E (ω i) g) ^ (-t) ∂μ ≤ B) :
    ∫⁻ g, ENNReal.ofReal (∑ i, p i * siteXi E (ω i) g) ^ (-t) ∂μ ≤ B := by
  calc _ ≤ ∫⁻ g, ∑ i, ENNReal.ofReal (p i) * negPow t (siteXi E (ω i) g) ∂μ :=
        lintegral_mono fun g => negPow_sum_le hp hp1 (fun i => siteXi_nonneg _ _ _) ht
    _ = ∑ i, ENNReal.ofReal (p i) * ∫⁻ g, negPow t (siteXi E (ω i) g) ∂μ := by
        have hm : ∀ i, Measurable fun g => ENNReal.ofReal (p i) * negPow t (siteXi E (ω i) g) :=
          fun i => ((measurable_negPow t).comp (continuous_siteXi E (ω i)).measurable).const_mul _
        rw [lintegral_finsetSum _ fun i _ => hm i]
        exact Finset.sum_congr rfl fun i _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ∑ i, ENNReal.ofReal (p i) * B := by
        gcongr with i
        exact h i
    _ = B := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => hp i, hp1, ENNReal.ofReal_one, one_mul]

/-- The negative moments for two qubits. -/
theorem siteMoments_halfPauli : SiteMoments halfPauli (10 / 89) 2 := by
  intro ω h1 h2 h3
  have hp : ∀ _ : Unit, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have hs : ∑ _ : Unit, (1 : ℝ) = 1 := by simp
  have e : ∀ g, ∑ _ : Unit, (1 : ℝ) * gateXi ω g = siteXi halfPauli ω g := fun g => by
    rw [Fintype.sum_unique, one_mul]
    rfl
  have a1 := lintegral_convex_gateXi_rpow_neg_512 (ω := fun _ : Unit => ω) hp hs (fun _ => h1) (fun _ => h2) fun _ => h3
  have a2 := lintegral_convex_gateXi_rpow_neg_quarter (ω := fun _ : Unit => ω) hp hs (fun _ => h1) (fun _ => h2)
    fun _ => h3
  simp only [e] at a1 a2
  exact ⟨a1, a2.trans (ENNReal.ofReal_le_ofReal (by norm_num))⟩

end Moments

namespace LieAction

variable {α δ₁ δ₂ W H : Type} [Fintype α] [DecidableEq α] [Fintype δ₁] [DecidableEq δ₁] [Fintype δ₂] [DecidableEq δ₂]
  [Fintype W] [DecidableEq W] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]
  (P : LieAction (α × (δ₁ × δ₂)) H) {G : GateConst} {e : W → Matrix δ₁ δ₁ ℂ}

/-! ### The joint eigenspaces -/

/-- The joint eigenspace of the Casimir operators of everything (eigenvalue `c`) and of `α` (normalised, eigenvalue
`v'`). -/
def casSpace (c v' : ℝ) : Submodule ℂ H := jointEigenspace P.cas (P.V (Equiv.refl (α × (δ₁ × δ₂)))) c v'

instance completeSpace_casSpace (c v' : ℝ) : CompleteSpace (P.casSpace c v') := FiniteDimensional.complete ℂ _

theorem quadQ_mem_casSpace {c v' : ℝ} (h k : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ) :
    ∀ x ∈ P.casSpace c v', P.quadQ c h k x ∈ P.casSpace c v' :=
  mem_jointEigenspace_of_commute (P.commute_quadQ_cas c h k) (P.commute_quadQ_casOn_fst c h k).lieAction_V

omit [DecidableEq W] in
theorem siteQ_mem_casSpace {c v' : ℝ} (E : W → Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ) (g : UGι (δ₁ × δ₂)) :
    ∀ x ∈ P.casSpace c v', P.siteQ c E g x ∈ P.casSpace c v' :=
  mem_jointEigenspace_of_commute (P.commute_siteQ_cas _ g) (P.commute_siteQ_casOn _ g).lieAction_V

/-- **The assumptions of the estimate for one eigenspace hold** for the operators `quadQ c T_s T_t` on a joint
eigenspace, where `T` is an orthonormal basis of the traceless matrices on two sites and `e` one on the first site. -/
theorem isGateForm [Nonempty α] [Nonempty δ₁] [Nonempty δ₂] (hA : G.A = (Fintype.card δ₁ : ℝ) ^ 2)
    (hB : G.B = (Fintype.card δ₂ : ℝ) ^ 2) (hK : (Fintype.card W : ℝ) ≤ G.K ^ 2) (he : IsTracelessBasis e)
    (hmom : SiteMoments (fun a => siteEmb δ₂ (e a)) G.lam G.M₄) {υ : Type} [Fintype υ] [DecidableEq υ]
    {T : υ → Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ} (hT : IsTracelessBasis T) {c v v' : ℝ} (hv : 0 < v)
    (hc : c = Fintype.card (α × (δ₁ × δ₂)) * v) {ψ : H} (hψ0 : ψ ≠ 0)
    (hψ : ψ ∈ P.casSpace c v') :
    IsGateForm G 8 v v' (fun s t => compress (P.casSpace c v') (P.quadQ c (T s) (T t)))
      (fun g => siteP T (fun a => siteEmb δ₂ (e a)) g)
      (fun g => compress (P.casSpace c v') (P.siteQ c (fun a => siteEmb δ₂ (e a)) g)) := by
  have hcard : (0 : ℝ) < Fintype.card (α × (δ₁ × δ₂)) := by exact_mod_cast Fintype.card_pos
  have hc0 : 0 < c := by rw [hc]; positivity
  have h16 : (Fintype.card (δ₁ × δ₂) : ℝ) ^ 2 * v = G.A * G.B * v := by
    rw [Fintype.card_prod, Nat.cast_mul, mul_pow, hA, hB]
  have hE : IsTracelessFamily fun a => siteEmb δ₂ (e a) := he.toIsTracelessFamily.siteEmb
  have hs0 := P.quadTop_eigenvalue_mem hv hψ0 (hc ▸ hψ.1) hψ.2
  rw [h16] at hs0
  have hT1 : ∀ s, entrySq (T s) ≤ 1 := fun s =>
    (entrySq_eq_one_of_trace ((hT.conjTranspose_mul_trace s s).trans (ite_eq_left rfl))).le
  have hT2 : ∀ s, ∑ i, ∑ j, ‖T s i j‖ ^ 2 ≤ 1 := fun s => (entrySq_eq_sum_sum (T s)).symm.trans_le (hT1 s)
  have htop : compress (P.casSpace c v') (P.quadTop c) =
      (1 - v' / (G.A * G.B * v)) • (1 : P.casSpace c v' →L[ℂ] P.casSpace c v') :=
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
      continuous_coeff := fun s t => continuous_siteP T (fun a => siteEmb δ₂ (e a)) s t
      abs_coeff_le := fun g s t => ?_
      eq_sum := fun g => ?_
      nonneg := fun g => compress_nonneg _ (P.siteQ_nonneg _ g hc0.le)
      le_one := fun g => ?_
      moments := fun D hD hD1 => ?_ }
  · have h := compress_nonneg (P.casSpace c v') (P.quadQ_self_nonneg hc0.le (h := ∑ s, ((x s : ℝ) : ℂ) • T s))
    rw [site_quadQ_sum_smul_sum_smul] at h
    simp only [map_sum, map_smul] at h
    simp only [real_smul_clm_eq]
    exact h
  · have h1 := sum_siteP_sq g hT hE
    have h2 : siteP T (fun a => siteEmb δ₂ (e a)) g s t ^ 2 ≤ ∑ s, ∑ t, siteP T (fun a => siteEmb δ₂ (e a)) g s t ^ 2 :=
      (Finset.single_le_sum (f := fun t => siteP T (fun a => siteEmb δ₂ (e a)) g s t ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ t)).trans
        (Finset.single_le_sum (f := fun s => ∑ t, siteP T (fun a => siteEmb δ₂ (e a)) g s t ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ s))
    rw [h1] at h2
    exact abs_le_of_sq_le_sq (h2.trans hK) (zero_le_one.trans G.one_le_K)
  · rw [P.siteQ_eq_sum_siteP g hT hE]
    simp only [map_sum, map_smul, real_smul_clm_eq]
  · refine (compress_mono _ (P.siteQ_le hc0.le he g)).trans ?_
    rw [htop]
    simpa only [one_smul] using
      GateRoot.smul_one_le_smul_one (S := P.casSpace c v') hs0.2
  · obtain ⟨p, ω, h1, h2, h3, h4, h5, h6⟩ := exists_sum_siteP_mul_eq (W := W) hT.toIsTracelessFamily hD
    have h7 : ∀ g, ∑ s, ∑ t, siteP T (fun a => siteEmb δ₂ (e a)) g s t * D s t =
        ∑ i, p i * siteXi (fun a => siteEmb δ₂ (e a)) (ω i) g := fun g => h6 _ g
    simp only [h7]
    have h8 := fun i => hmom (ω i) (h3 i) (h4 i) (h5 i)
    exact ⟨fun g => Finset.sum_nonneg fun i _ => mul_nonneg (h1 i) (siteXi_nonneg _ _ _),
      lintegral_convex_siteXi_le h1 (h2.trans hD1) (by norm_num) fun i => (h8 i).1,
      lintegral_convex_siteXi_le h1 (h2.trans hD1) (by norm_num) fun i => (h8 i).2⟩

/-! ### The conjugated power on a joint eigenspace -/

/-- `R(g) (L + V_i)^s R(g)*`, where `V_i` belongs to `α` and the first site and `g` acts on the two sites. -/
def gateConj (L s : ℝ) (g : UGι (δ₁ × δ₂)) : H →L[ℂ] H :=
  (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g) : H →L[ℂ] H) *
    shiftRpow L (P.V (Equiv.prodAssoc α δ₁ δ₂).symm) s *
    star (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g) : H →L[ℂ] H)

theorem isSelfAdjoint_gateConj (L s : ℝ) (g : UGι (δ₁ × δ₂)) : IsSelfAdjoint (P.gateConj L s g) :=
  (isSelfAdjoint_shiftRpow _ _).conjugate _

theorem continuous_gateConj (L s : ℝ) : Continuous (P.gateConj L s) := by
  have h1 : Continuous fun g : UGι (δ₁ × δ₂) => embSndU (Equiv.refl (α × (δ₁ × δ₂))) g := by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    exact continuous_const.mul (continuous_subtype_val.matrix_elem _ _)
  have h2 : Continuous fun g : UGι (δ₁ × δ₂) => (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g) : H →L[ℂ] H) :=
    P.continuous_R.comp h1
  exact (h2.mul continuous_const).mul h2.star

/-- Let `J` map a space `E` isometrically into the joint eigenspace with eigenvalues `v'` and `v > 0`, and let `Q` be
the operator `Q(g)` on `E`. Then the operator `R(g) (L + V_i)^s R(g)*` is `(L + v'/|δ₁|² + |δ₂|² v Q)^s` on `E`. -/
theorem gateConj_apply_isometry [Nonempty α] [Nonempty δ₁] [Nonempty δ₂] (hA : G.A = (Fintype.card δ₁ : ℝ) ^ 2)
    (hB : G.B = (Fintype.card δ₂ : ℝ) ^ 2) (he : IsTracelessBasis e) {L : ℝ} (hL : 0 < L) (s : ℝ)
    {c v v' : ℝ} (hv : 0 < v) (hv' : 0 ≤ v') (hc : c = Fintype.card (α × (δ₁ × δ₂)) * v) (g : UGι (δ₁ × δ₂))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] (J : E →ₗᵢ[ℂ] H) (hJ : ∀ x, J x ∈ P.casSpace c v') {Q : E →L[ℂ] E}
    (hQ : 0 ≤ Q) (hJQ : ∀ x, P.siteQ c (fun a => siteEmb δ₂ (e a)) g (J x) = J (Q x)) (x : E) :
    P.gateConj L s g (J x) = J (cfc (fun u : ℝ => (L + v' / G.A + G.B * v * u) ^ s) Q x) := by
  have hX : 0 ≤ (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g) : H →L[ℂ] H) * P.V (Equiv.prodAssoc α δ₁ δ₂).symm *
      star (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g) : H →L[ℂ] H) :=
    star_right_conjugate_nonneg (P.V_nonneg (Equiv.prodAssoc α δ₁ δ₂).symm) _
  have h1 : P.gateConj L s g = cfc (fun y : ℝ => y ^ s) (L • (1 : H →L[ℂ] H) +
      (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g) : H →L[ℂ] H) * P.V (Equiv.prodAssoc α δ₁ δ₂).symm *
      star (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g) : H →L[ℂ] H)) := by
    rw [← shiftRpow_eq_cfc_rpow hL hX]
    exact conj_cfc_eq _ (P.isSelfAdjoint_V _) _
  have hA0 : 0 < G.A := by linarith only [G.one_le_A]
  have hB0 : 0 < G.B := by linarith only [G.one_le_B]
  rw [h1, cfc_affine_rpow_eq hQ (by positivity) (by positivity) s]
  refine cfc_comp_isometry J
    (((IsSelfAdjoint.all L).smul (IsSelfAdjoint.one _)).add (IsSelfAdjoint.of_nonneg hX))
    (((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)).add ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.of_nonneg hQ)))
    (fun y => ?_) _ x
  have h2 : P.V (Equiv.refl (α × (δ₁ × δ₂))) (J y) = (v' : ℂ) • J y := (hJ y).2
  rw [P.conj_V_site hv hc he g, ← hA, ← hB, real_smul_clm_eq, real_smul_clm_eq, real_smul_clm_eq]
  simp only [_root_.add_apply, _root_.smul_apply, one_apply_eq_self, map_add, map_smul, h2, hJQ, smul_smul]
  rw [← add_assoc, ← add_smul]
  congr 2
  push_cast
  ring

/-! ### One joint eigenvector -/

/-- If `ψ` is in the kernel of the Casimir operator, then `R(g) (L + V_i)^s R(g)* ψ = L^s ψ`. -/
theorem gateConj_apply_of_cas_eq_zero {L : ℝ} (hL : 0 < L) (s : ℝ) (g : UGι (δ₁ × δ₂)) {ψ : H} (h : P.cas ψ = 0) :
    P.gateConj L s g ψ = ((L ^ s : ℝ) : ℂ) • ψ := by
  have h1 : P.cas (star (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g) : H →L[ℂ] H) ψ) = 0 := by
    have h2 := commute_star_left_of_isSelfAdjoint P.isSelfAdjoint_cas
      (P.commute_R_cas (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g))
    rw [← mul_apply_eq_comp, ← h2.eq, mul_apply_eq_comp, h, map_zero]
  have h3 := P.V_apply_eq_zero_of_cas (Equiv.prodAssoc α δ₁ δ₂).symm h1
  have h4 := shiftRpow_apply_of_eigenvector hL (P.V_nonneg (Equiv.prodAssoc α δ₁ δ₂).symm) (v := 0)
    (h3.trans (by rw [Complex.ofReal_zero, zero_smul])) s
  have h5 : (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g) : H →L[ℂ] H) *
      star (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g) : H →L[ℂ] H) = 1 := Unitary.coe_mul_star_self _
  rw [gateConj, mul_apply_eq_comp, mul_apply_eq_comp, h4, map_smul, ← mul_apply_eq_comp, h5, add_zero]
  rfl

/-- **One joint eigenvector with `v > 0`.** `J` maps `E` isometrically into the joint eigenspace, `Q g` is the operator
`Q(g)` on `E`, and `K` is a bound for the average on `E`. -/
theorem integral_re_inner_gateConj_le_of_pos [Nonempty α] [Nonempty δ₁] [Nonempty δ₂]
    {μ : Measure (UGι (δ₁ × δ₂))} [IsProbabilityMeasure μ] (hA : G.A = (Fintype.card δ₁ : ℝ) ^ 2)
    (hB : G.B = (Fintype.card δ₂ : ℝ) ^ 2) (he : IsTracelessBasis e)
    {L : ℝ} (hL : 0 < L) (s : ℝ) {c v v' K C₁ : ℝ}
    (hc : c = Fintype.card (α × (δ₁ × δ₂)) * v) {E υ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] [Fintype υ] {Y : υ → υ → E →L[ℂ] E} {p : UGι (δ₁ × δ₂) → υ → υ → ℝ}
    {Q : UGι (δ₁ × δ₂) → E →L[ℂ] E} (hform : IsGateForm G C₁ v v' Y p Q) (J : E →ₗᵢ[ℂ] H)
    (hJ : ∀ x, J x ∈ P.casSpace c v') (hJQ : ∀ g x, P.siteQ c (fun a => siteEmb δ₂ (e a)) g (J x) = J (Q g x))
    (hK : ∫ g, cfc (fun u : ℝ => (L + v' / G.A + G.B * v * u) ^ s) (Q g) ∂μ ≤
      K • (1 : E →L[ℂ] E)) (x : E) :
    ∫ g, (⟪J x, P.gateConj L s g (J x)⟫_ℂ).re ∂μ ≤ K * ‖J x‖ ^ 2 := by
  have hv := hform.v_pos
  have hv' := hform.v'_nonneg
  have hA0 : 0 < G.A := by linarith only [G.one_le_A]
  have hB0 : 0 < G.B := by linarith only [G.one_le_B]
  have h1 : ∀ g, (⟪J x, P.gateConj L s g (J x)⟫_ℂ).re =
      (⟪x, cfc (fun u : ℝ => (L + v' / G.A + G.B * v * u) ^ s) (Q g) x⟫_ℂ).re := fun g => by
    rw [P.gateConj_apply_isometry hA hB he hL s hv hv' hc g J hJ (hform.nonneg g) (hJQ g) x, J.inner_map_map]
  have hint : Integrable (fun g => cfc (fun u : ℝ => (L + v' / G.A + G.B * v * u) ^ s) (Q g)) μ :=
    integrable_of_continuous _ (GateRoot.continuous_cfc_Q hform (by positivity) (by positivity) s)
  simp only [h1]
  rw [← re_inner_integral_apply hint x, J.norm_map]
  refine (re_inner_le_of_le hK x).trans_eq (site_re_inner_eigen (a := K) (ψ := x) ?_)
  rw [real_smul_clm_eq]
  rfl

end LieAction

/-- **The average over one gate.** Let the average of `(L + v'/A + B v Q g)^(-1/512)` be bounded by
`κ^(-1/512) (L + v')^(-p/512) (L + v)^(-p'/512)`, `p + p' = 1`, for every gate form with the constants `G` of the two
sites. Then the same bound holds between the operators `V_{i-1}`, `V_i` and `V_{i+1}` in every representation. -/
theorem LieAction.integral_conj_le_of_gateForm {α δ₁ δ₂ W H : Type} [Fintype α] [DecidableEq α] [Fintype δ₁]
    [DecidableEq δ₁] [Fintype δ₂] [DecidableEq δ₂] [Fintype W] [DecidableEq W] [Nonempty α] [Nonempty δ₁] [Nonempty δ₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]
    (P : LieAction (α × (δ₁ × δ₂)) H) {G : GateConst} {e : W → Matrix δ₁ δ₁ ℂ}
    (hA : G.A = (Fintype.card δ₁ : ℝ) ^ 2) (hB : G.B = (Fintype.card δ₂ : ℝ) ^ 2)
    (hK : (Fintype.card W : ℝ) ≤ G.K ^ 2) (he : IsTracelessBasis e)
    (hmom : SiteMoments (fun a => siteEmb δ₂ (e a)) G.lam G.M₄) {κ L p p' : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hL0 : 0 < L)
    (hpp : p + p' = 1)
    (hroot : ∀ {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S] [FiniteDimensional ℂ S]
      {v v' : ℝ} {Y : Fin (Fintype.card (δ₁ × δ₂) * Fintype.card (δ₁ × δ₂) - 1) →
        Fin (Fintype.card (δ₁ × δ₂) * Fintype.card (δ₁ × δ₂) - 1) → S →L[ℂ] S}
      {c : UGι (δ₁ × δ₂) → Fin (Fintype.card (δ₁ × δ₂) * Fintype.card (δ₁ × δ₂) - 1) →
        Fin (Fintype.card (δ₁ × δ₂) * Fintype.card (δ₁ × δ₂) - 1) → ℝ} {Q : UGι (δ₁ × δ₂) → S →L[ℂ] S},
      IsGateForm G 8 v v' Y c Q →
      ∫ g, cfc (fun u : ℝ => (L + v' / G.A + G.B * v * u) ^ (-(1 / 512) : ℝ)) (Q g) ∂haarι (δ₁ × δ₂) ≤
        (κ ^ (-(1 / 512) : ℝ) * (L + v') ^ (-(p * (1 / 512)) : ℝ) * (L + v) ^ (-(p' * (1 / 512)) : ℝ)) •
          (1 : S →L[ℂ] S)) :
    ∫ g, (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g) : H →L[ℂ] H) *
        shiftRpow L (P.V (Equiv.prodAssoc α δ₁ δ₂).symm) (-(1 / 512)) *
        star (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g) : H →L[ℂ] H) ∂haarι (δ₁ × δ₂) ≤
      κ ^ (-(1 / 512) : ℝ) •
        (shiftRpow L (P.V (Equiv.refl (α × (δ₁ × δ₂)))) (-(p * (1 / 512))) *
          shiftRpow L ((((Fintype.card (α × (δ₁ × δ₂)) : ℝ)⁻¹ : ℝ) : ℂ) • P.cas) (-(p' * (1 / 512)))) := by
  have hcard : (0 : ℝ) < Fintype.card (α × (δ₁ × δ₂)) := by exact_mod_cast Fintype.card_pos
  set W : H →L[ℂ] H := (((Fintype.card (α × (δ₁ × δ₂)) : ℝ)⁻¹ : ℝ) : ℂ) • P.cas with hW
  have hW0 : 0 ≤ W := by
    have h := LieAction.site_smul_le_smul (inv_nonneg.2 hcard.le) P.cas_nonneg
    rwa [smul_zero] at h
  have hG0 := P.V_nonneg (Equiv.refl (α × (δ₁ × δ₂)))
  -- the commutation relations
  have hGC : Commute (P.V (Equiv.refl (α × (δ₁ × δ₂)))) P.cas := (P.commute_casOn_cas _).smul_left _
  have hXC : Commute (P.V (Equiv.prodAssoc α δ₁ δ₂).symm) P.cas := (P.commute_casOn_cas _).smul_left _
  have hGX : Commute (P.V (Equiv.refl (α × (δ₁ × δ₂)))) (P.V (Equiv.prodAssoc α δ₁ δ₂).symm) := by
    have h := P.commute_casOn_casOn_of_nested (Equiv.prodAssoc α δ₁ δ₂).symm (Equiv.refl (α × δ₁))
    rw [show nestEquiv (Equiv.prodAssoc α δ₁ δ₂).symm (Equiv.refl (α × δ₁)) = Equiv.refl (α × (δ₁ × δ₂)) from
      Equiv.ext fun _ => rfl] at h
    exact (h.smul_right _).smul_left _
  have hWC : Commute W P.cas := (Commute.refl P.cas).smul_left _
  have hWG : Commute W (P.V (Equiv.refl (α × (δ₁ × δ₂)))) := hGC.symm.smul_left _
  have hint : Integrable (P.gateConj L (-(1 / 512))) (haarι (δ₁ × δ₂)) :=
    integrable_of_continuous _ (P.continuous_gateConj _ _)
  -- an operator that commutes with the gates and with `V_i` commutes with the average
  have havg : ∀ Z : H →L[ℂ] H, IsSelfAdjoint Z →
      (∀ g : UGι (δ₁ × δ₂), Commute (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g) : H →L[ℂ] H) Z) →
      Commute (P.V (Equiv.prodAssoc α δ₁ δ₂).symm) Z →
      Commute (∫ g, P.gateConj L (-(1 / 512)) g ∂haarι (δ₁ × δ₂)) Z := by
    intro Z hZ h1 h2
    have h3 : ∀ g, ‖Z * P.gateConj L (-(1 / 512)) g - P.gateConj L (-(1 / 512)) g * Z‖ ≤ 0 := fun g => by
      have h4 : Commute (P.gateConj L (-(1 / 512)) g) Z :=
        ((h1 g).mul_left (commute_shiftRpow h2.symm _).symm).mul_left (commute_star_left_of_isSelfAdjoint hZ (h1 g))
      rw [h4.eq, sub_self, norm_zero]
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 (norm_commutator_integral_le hint Z h3))).symm
  change ∫ g, P.gateConj L (-(1 / 512)) g ∂haarι (δ₁ × δ₂) ≤ _
  have hcomm : Commute (shiftRpow L (P.V (Equiv.refl (α × (δ₁ × δ₂)))) (-(p * (1 / 512))))
      (shiftRpow L W (-(p' * (1 / 512)))) := commute_shiftRpow_shiftRpow hWG.symm _ _
  refine le_of_joint_eigenvectors (V := P.cas) (W := P.V (Equiv.refl (α × (δ₁ × δ₂))))
    (isSelfAdjoint_integral fun g => P.isSelfAdjoint_gateConj _ _ g)
    ((IsSelfAdjoint.all _).smul (((isSelfAdjoint_shiftRpow _ _).commute_iff (isSelfAdjoint_shiftRpow _ _)).1 hcomm))
    P.isSelfAdjoint_cas (P.isSelfAdjoint_V _) hGC.symm
    (havg _ P.isSelfAdjoint_cas (fun g => P.commute_R_cas _) hXC)
    (havg _ (P.isSelfAdjoint_V _) (fun g => P.commute_R_embSnd_V g) hGX.symm)
    (((commute_shiftRpow hGC.symm _).symm.mul_left (commute_shiftRpow hWC.symm _).symm).smul_left _)
    (((commute_shiftRpow (Commute.refl _) _).symm.mul_left (commute_shiftRpow hWG.symm _).symm).smul_left _) ?_
  intro c v' ψ hψ0 hψ hψ'
  -- the eigenvalues
  obtain ⟨v, hv⟩ : ∃ v : ℝ, c = Fintype.card (α × (δ₁ × δ₂)) * v := ⟨c / Fintype.card (α × (δ₁ × δ₂)), by field_simp⟩
  have hc0 : 0 ≤ c := LieAction.site_eigenvalue_le P.cas_nonneg hψ0 (a := 0) (by simp) hψ
  have hv0 : 0 ≤ v := by
    rw [hv] at hc0
    exact (mul_nonneg_iff_of_pos_left hcard).1 hc0
  have hv'0 := P.eigenvalue_V_nonneg hψ0 hψ'
  have hWψ : W ψ = (v : ℂ) • ψ := by
    rw [hW, _root_.smul_apply, hψ, smul_smul, ← Complex.ofReal_mul, hv, inv_mul_cancel_left₀ hcard.ne']
  -- the right-hand side at `ψ`
  have hrhs : (⟪ψ, (κ ^ (-(1 / 512) : ℝ) • (shiftRpow L (P.V (Equiv.refl (α × (δ₁ × δ₂)))) (-(p * (1 / 512))) *
      shiftRpow L W (-(p' * (1 / 512))))) ψ⟫_ℂ).re =
      κ ^ (-(1 / 512) : ℝ) * (L + v') ^ (-(p * (1 / 512)) : ℝ) * (L + v) ^ (-(p' * (1 / 512)) : ℝ) *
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
      have h := P.V_apply_eq_zero_of_cas (Equiv.refl (α × (δ₁ × δ₂))) hcas
      rw [hψ', smul_eq_zero, Complex.ofReal_eq_zero] at h
      exact h.resolve_right hψ0
    have h1 : ∀ g, (⟪ψ, P.gateConj L (-(1 / 512)) g ψ⟫_ℂ).re = L ^ (-(1 / 512) : ℝ) * ‖ψ‖ ^ 2 := fun g =>
      LieAction.site_re_inner_eigen (P.gateConj_apply_of_cas_eq_zero hL0 _ g hcas)
    simp only [h1]
    rw [integral_const, probReal_univ, one_smul, ← h0, hv'1, add_zero, mul_assoc (κ ^ _), ← Real.rpow_add hL0]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [show (-(p * (1 / 512)) + -(p' * (1 / 512)) : ℝ) = -(1 / 512) by linear_combination (-(1 / 512) : ℝ) * hpp]
    exact le_mul_of_one_le_left (by positivity)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hκ0 hκ1 (by norm_num))
  · obtain ⟨T, hT⟩ := exists_isTracelessBasis (δ₁ × δ₂)
    have hform := P.isGateForm hA hB hK he hmom hT hvpos hv hψ0 ⟨hψ, hψ'⟩
    exact P.integral_re_inner_gateConj_le_of_pos hA hB he hL0 _ hv hform (P.casSpace c v').subtypeₗᵢ (fun x => x.2)
      (fun g x => (coe_compress_apply (P.siteQ_mem_casSpace _ g) x).symm) (hroot hform) ⟨ψ, hψ, hψ'⟩

/-- The constants of the gate form of a gate on two sites with the configurations `δ₁` and `δ₂`, for a basis of `w`
traceless matrices on the first site and the negative moments `lam` and `M₄`. -/
def siteGateConst (δ₁ δ₂ : Type) [Fintype δ₁] [Fintype δ₂] [Nonempty δ₁] [Nonempty δ₂] (w : ℕ) {lam : ℝ} (M₄ : ℝ)
    (hlam : 0 < lam) (hlamB : lam * (Fintype.card δ₂ : ℝ) ^ 2 ≤ 1) : GateConst where
  A := (Fintype.card δ₁ : ℝ) ^ 2
  B := (Fintype.card δ₂ : ℝ) ^ 2
  K := w + 1
  lam := lam
  M₄ := max 1 M₄
  one_le_A := one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  one_le_B := one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  one_le_K := le_add_of_nonneg_left (Nat.cast_nonneg _)
  lam_pos := hlam
  lam_le_one := (le_mul_of_one_le_right hlam.le (one_le_pow₀ (by exact_mod_cast Fintype.card_pos))).trans hlamB
  one_le_M₄ := le_max_left _ _

/-- **The average over one gate, sites of any dimension.** Suppose that the scalar functions of the gate have the
negative moments `SiteMoments` with a constant `lam`, and let `κ < lam |δ₂|² ≤ 1`. Then for all `L` above the explicit
number `gateRootConst` the average of `R(g) (L + V_i)^(-1/512) R(g)*` is at most `κ^(-1/512) (L + V_{i+1})^(-1/512)`.
The factor with `V_{i-1}` has exponent `0`; it is there so that the statement has the same form as for qubits. -/
theorem LieAction.integral_conj_le_site {δ₁ δ₂ W : Type} [Fintype δ₁] [DecidableEq δ₁] [Fintype δ₂]
    [DecidableEq δ₂] [Fintype W] [DecidableEq W] [Nonempty δ₁] [Nonempty δ₂] {e : W → Matrix δ₁ δ₁ ℂ}
    (he : IsTracelessBasis e) {lam M₄ κ : ℝ} (hmom : SiteMoments (fun a => siteEmb δ₂ (e a)) lam M₄) (hlam : 0 < lam)
    (hlamB : lam * (Fintype.card δ₂ : ℝ) ^ 2 ≤ 1) (hκ0 : 0 < κ) (hκ : κ < lam * (Fintype.card δ₂ : ℝ) ^ 2) {L : ℝ}
    (hL : gateRootConst (siteGateConst δ₁ δ₂ (Fintype.card W) M₄ hlam hlamB) κ
      (Fintype.card (δ₁ × δ₂) * Fintype.card (δ₁ × δ₂) - 1) 8 ≤ L)
    {α H : Type} [Fintype α] [DecidableEq α] [Nonempty α] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] (P : LieAction (α × (δ₁ × δ₂)) H) :
    ∫ g, (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g) : H →L[ℂ] H) *
        shiftRpow L (P.V (Equiv.prodAssoc α δ₁ δ₂).symm) (-(1 / 512)) *
        star (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g) : H →L[ℂ] H) ∂haarι (δ₁ × δ₂) ≤
      κ ^ (-(1 / 512) : ℝ) •
        (shiftRpow L (P.V (Equiv.refl (α × (δ₁ × δ₂)))) (-(0 * (1 / 512))) *
          shiftRpow L ((((Fintype.card (α × (δ₁ × δ₂)) : ℝ)⁻¹ : ℝ) : ℂ) • P.cas) (-(1 * (1 / 512)))) := by
  set G : GateConst := siteGateConst δ₁ δ₂ (Fintype.card W) M₄ hlam hlamB with hG
  have hmom' : SiteMoments (fun a => siteEmb δ₂ (e a)) G.lam G.M₄ := fun ω h1 h2 h3 =>
    ⟨(hmom ω h1 h2 h3).1, (hmom ω h1 h2 h3).2.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩
  have hL0 : 0 < L := zero_lt_one.trans_le ((one_le_gateRootConst _ _ _ _).trans hL)
  refine P.integral_conj_le_of_gateForm (G := G) rfl rfl ?_ he hmom' hκ0 (hκ.le.trans hlamB) hL0 (by norm_num)
    fun {S _ _ _ _ v v' Y p Q} hform => ?_
  · change (Fintype.card W : ℝ) ≤ (Fintype.card W + 1) ^ 2
    have h : (0 : ℝ) ≤ Fintype.card W := Nat.cast_nonneg _
    nlinarith only [h]
  · refine (gate_root_const_site G hκ0 hκ hlamB _ 8 hL (Fintype.card_fin _) hform).trans_eq ?_
    rw [zero_mul, neg_zero, Real.rpow_zero, mul_one, one_mul]

/-- **The average over one gate on two qubits.** -/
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
  have hκ0 : 0 < κ := lt_trans (by positivity) hκ1
  have hL0 : 0 < L := by linarith only [hL1]
  have hmom : SiteMoments (fun a => siteEmb (Fin 2) ((((√2)⁻¹ : ℝ) : ℂ) • pauliMat a)) qubitGateConst.lam
      qubitGateConst.M₄ := by
    simp only [siteEmb_pauliMat]
    exact siteMoments_halfPauli
  have h4 : (4 : ℝ) = (Fintype.card (Fin 2) : ℝ) ^ 2 := by
    rw [Fintype.card_fin]
    norm_num
  refine ⟨κ, L, hκ1, hκ2, hL1, fun {α H} _ _ _ _ _ _ _ P => ?_⟩
  refine P.integral_conj_le_of_gateForm (G := qubitGateConst) h4 h4 ?_ isTracelessBasis_pauliMat hmom hκ0 hκ2.le hL0
    (by norm_num) fun {S _ _ _ _ v v' Y p Q} hform => hL L le_rfl rfl hform
  change ((Fintype.card (Fin 3) : ℕ) : ℝ) ≤ 3 ^ 2
  rw [Fintype.card_fin]
  norm_num

end Rqc.Weingarten

end
