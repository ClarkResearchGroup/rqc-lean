import Designs.TwoCopies.VoterReduction.MixedConj
import Misc.Designs.Sharpenings.HubGraph.Defs
import Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsFinalHiding

/-!
# The untouched sites are hidden from queries in the same direction

**`hideSame : HideSame`**: `identityHiding` for all pairs of queries in the same direction. The proof is that of
`identityHiding`, with the value `valQ` of an effect for two forward queries `U` or `Uᵀ`. Two backward queries are the complex
conjugates of two forward queries (`accept_conjExp`).
-/

open Matrix MeasureTheory Finset
open scoped ComplexOrder

noncomputable section

namespace StrongDesign.HubGraph

open BlockEquilibration StrongKDesign Graphical WeakPairs WeakPairs.Cover

open private offMat_conj w₀_bounds choi2_embedBlock extId_posSemidef coe_smul_mat embedBlock_unitary
  continuous_embed embedBlock_refl pow_inv_le bracket_le from Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsFinalHiding

variable {n N m q : ℕ}

section Value

variable {α : Type} [Fintype α] [DecidableEq α]

/-- `val` for two forward queries of any type. -/
def valQ (Q₁ Q₂ : Query) (x : Experiment n q α) (E : Matrix (Reg n q × α) (Reg n q × α) ℂ) :
    Matrix (KIdx n q) (KIdx n q) ℂ →ₗ[ℝ] ℝ where
  toFun J := (E * outMap (Nfam x.V) x.ρ true (kap (n := n) (q := q) Q₁ Q₂) J).trace.re
  map_add' u v := by simp only [map_add, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  map_smul' c u := by
    simp only [map_smul, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, RingHom.id_apply]

theorem valQ_nonneg (Q₁ Q₂ : Query) (x : Experiment n q α) {E : Matrix (Reg n q × α) (Reg n q × α) ℂ} (hE : E.PosSemidef)
    {J : Matrix (KIdx n q) (KIdx n q) ℂ} (hJ : J.PosSemidef) : 0 ≤ valQ Q₁ Q₂ x E J :=
  re_trace_mul_nonneg hE (outMap_posSemidef (Nfam x.V) x.ρ_psd true (kap (n := n) (q := q) Q₁ Q₂) hJ)

theorem valQ_le_one (Q₁ Q₂ : Query) (x : Experiment n q α) {J : Matrix (KIdx n q) (KIdx n q) ℂ} (hJ : J.PosSemidef) :
    valQ Q₁ Q₂ x x.E J ≤ valQ Q₁ Q₂ x 1 J := by
  have h := valQ_nonneg Q₁ Q₂ x x.E_le_one hJ
  have e : valQ Q₁ Q₂ x (1 - x.E) J = valQ Q₁ Q₂ x 1 J - valQ Q₁ Q₂ x x.E J := by
    change (_ : Matrix (Reg n q × α) (Reg n q × α) ℂ).trace.re = _ - _
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    rfl
  rw [e] at h
  exact sub_nonneg.1 h

/-- The averaged acceptance probability is the value of the Choi matrix. -/
theorem integral_accept_eq_valQ {G : Type*} [MeasurableSpace G] [TopologicalSpace G] [CompactSpace G]
    [OpensMeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] {Q₁ Q₂ : Query} (h₁ : Q₁.forward = true)
    (h₂ : Q₂.forward = true) (x : Experiment n q α) {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ} (hΨ : Continuous Ψ) :
    ∫ g, accept Q₁ Q₂ x (Ψ g) ∂μ = valQ Q₁ Q₂ x x.E (choi2 (n := n) (q := q) fun F => ∫ g, F (Ψ g) ∂μ) := by
  have h3 := integral_re_trace_mul μ x.E (fun g => output Q₁ Q₂ x (Ψ g)) fun i j =>
    Rqc.integrable_of_continuous μ (continuous_output_entry Q₁ Q₂ x hΨ i j)
  have h4 := avg_output μ Q₁ Q₂ (h₂.trans h₁.symm) x hΨ
  rw [h₁] at h4
  exact h3.trans (congrArg (fun M => (x.E * M).trace.re) h4)

/-- `val_one_one_le` for two forward queries of any type. -/
theorem valQ_one_one_le (hn : 2 ≤ n) (hq : 2 ≤ q) (Q₁ Q₂ : Query) (h₁ : Q₁.forward = true) (h₂ : Q₂.forward = true)
    (x : Experiment n q α) : valQ Q₁ Q₂ x 1 (1 : Matrix (KIdx n q) (KIdx n q) ℂ) ≤ (q : ℝ) ^ (2 * n) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hq1 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨K, hK⟩ : ∃ K : Config n → Config n → ℝ, K = fun σ τ =>
      ((q : ℝ) ^ (2 * n) + 0 * (parity σ * parity τ)) * piWeight (q : ℝ) τ := ⟨_, rfl⟩
  have hK' : ∀ σ τ, K σ τ = (q : ℝ) ^ (2 * n) * piWeight (q : ℝ) τ := fun σ τ => by
    rw [hK]
    beta_reduce
    rw [zero_mul, add_zero]
  have e : mp (Xchoi (n := n) (q := q)) K = (1 : Matrix (KIdx n q) (KIdx n q) ℂ) := by
    ext a b
    rw [hK, mp_Xchoi_affine hq, Matrix.one_apply, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_pow,
      Complex.ofReal_natCast, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq0), one_mul]
  have hcol : ∀ τ, ∑ σ, piWeight (q : ℝ) σ * K σ τ ≤ (q : ℝ) ^ (2 * n) * piWeight (q : ℝ) τ := fun τ => by
    refine le_of_eq ?_
    simp only [hK']
    rw [← Finset.sum_mul, SLab.sum_piWeight (q : ℝ) hq1, one_mul]
  have hrow : ∀ σ, ∑ τ, K σ τ ≤ (q : ℝ) ^ (2 * n) := fun σ => by
    refine le_of_eq ?_
    simp only [hK']
    rw [← Finset.mul_sum, SLab.sum_piWeight (q : ℝ) hq1, mul_one]
  have hf : ∀ Q : Query, Q.forward = true → Q = .fwd ∨ Q = .trans := fun Q hQ => by
    cases Q
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hQ (by decide)
    · exact absurd hQ (by decide)
  rw [← e]
  rcases hf Q₁ h₁ with rfl | rfl <;> rcases hf Q₂ h₂ with rfl | rfl
  · exact kernelVal_one_le_cols hn hq Query.fwd Query.fwd rfl (fun _ => rfl) x K hcol
  · exact kernelVal_one_le_rows hn hq Query.fwd Query.trans rfl (fun _ => rfl) x K hrow
  · exact kernelVal_one_le_cols hn hq Query.trans Query.fwd rfl (fun _ => rfl) x K hcol
  · exact kernelVal_one_le_rows hn hq Query.trans Query.trans rfl (fun _ => rfl) x K hrow

/-- **The Cauchy-Schwarz inequality** for the value of an effect at a Hermitian matrix. -/
theorem valQ_sq_le (hn : 2 ≤ n) (hq : 2 ≤ q) {Q₁ Q₂ : Query} (h₁ : Q₁.forward = true) (h₂ : Q₂.forward = true)
    (x : Experiment n q α) {J : Matrix (KIdx n q) (KIdx n q) ℂ}
    (hJ : Jᴴ = J) : valQ Q₁ Q₂ x x.E J ^ 2 ≤ (q : ℝ) ^ (2 * n) * valQ Q₁ Q₂ x 1 (J * J) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  have hD : (0 : ℝ) < (q : ℝ) ^ (2 * n) := pow_pos hq0 _
  have hJJ : (J * J).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self J
    rwa [hJ] at h
  have h1 : ∀ s : ℝ, 0 ≤ valQ Q₁ Q₂ x x.E (J * J) - 2 * s * valQ Q₁ Q₂ x x.E J + s * s * valQ Q₁ Q₂ x x.E 1 := by
    intro s
    have hc : (J - s • (1 : Matrix (KIdx n q) (KIdx n q) ℂ))ᴴ = J - s • (1 : Matrix (KIdx n q) (KIdx n q) ℂ) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hJ, star_trivial]
    have h := Matrix.posSemidef_conjTranspose_mul_self (J - s • (1 : Matrix (KIdx n q) (KIdx n q) ℂ))
    rw [hc] at h
    have e : (J - s • (1 : Matrix (KIdx n q) (KIdx n q) ℂ)) * (J - s • (1 : Matrix (KIdx n q) (KIdx n q) ℂ)) =
        J * J - (2 * s) • J + (s * s) • (1 : Matrix (KIdx n q) (KIdx n q) ℂ) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        smul_sub, smul_smul]
      rw [two_mul, add_smul]
      abel
    rw [e] at h
    have h2 := valQ_nonneg Q₁ Q₂ x x.E_psd h
    rwa [map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
  have h2 : valQ Q₁ Q₂ x x.E 1 ≤ (q : ℝ) ^ (2 * n) := (valQ_le_one Q₁ Q₂ x Matrix.PosSemidef.one).trans
    (valQ_one_one_le hn hq Q₁ Q₂ h₁ h₂ x)
  have h3 := valQ_le_one Q₁ Q₂ x hJJ
  have h4 := h1 (valQ Q₁ Q₂ x x.E J / (q : ℝ) ^ (2 * n))
  generalize valQ Q₁ Q₂ x x.E J = v at h4 ⊢
  generalize valQ Q₁ Q₂ x x.E 1 = v₁ at h2 h4
  generalize valQ Q₁ Q₂ x x.E (J * J) = w at h3 h4
  generalize valQ Q₁ Q₂ x 1 (J * J) = w' at h3 ⊢
  generalize (q : ℝ) ^ (2 * n) = D at hD h2 h4 ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = v / D := ⟨_, rfl⟩
  have hsD : s * D = v := by rw [hs, div_mul_cancel₀ _ hD.ne']
  rw [← hs] at h4
  have h5 : s * s * v₁ ≤ s * s * D := mul_le_mul_of_nonneg_left h2 (mul_self_nonneg s)
  have h6 : 0 ≤ w' - s * v := by
    have h7 : s * s * D = s * v := by rw [mul_assoc, hsD]
    linarith only [h3, h4, h5, h7]
  have h8 := mul_nonneg hD.le h6
  have h9 : D * (w' - s * v) = D * w' - v ^ 2 := by
    rw [← hsD]
    ring
  rw [h9] at h8
  exact sub_nonneg.1 h8

end Value

section Near

variable {α : Type} [Fintype α] [DecidableEq α]

theorem embAccQ_nonneg (Q₁ Q₂ : Query) (x : Experiment n q α) (s : Fin N ↪ Fin n) : 0 ≤ embAccQ Q₁ Q₂ x s := by
  unfold embAccQ
  exact integral_nonneg fun _ => accept_nonneg _ _ x _

theorem embAccQ_le_one (Q₁ Q₂ : Query) (x : Experiment n q α) (s : Fin N ↪ Fin n) : embAccQ Q₁ Q₂ x s ≤ 1 := by
  have h := integral_mono (μ := haar (Reg N q))
    (integrable_haar_of_continuous (continuous_accept Q₁ Q₂ x (continuous_embed s)))
    (integrable_const (1 : ℝ)) fun U => accept_le_one Q₁ Q₂ x (embedBlock_unitary s U)
  have h1 : ∫ _ : UG (Reg N q), (1 : ℝ) ∂haar (Reg N q) = 1 := by simp
  exact h.trans h1.le

theorem haarAccQ_eq_embAccQ (Q₁ Q₂ : Query) (x : Experiment n q α) :
    haarAccQ Q₁ Q₂ x = embAccQ Q₁ Q₂ x (Function.Embedding.refl (Fin n)) := by
  unfold haarAccQ embAccQ
  exact integral_congr_ae (Filter.Eventually.of_forall fun U =>
    congrArg (accept Q₁ Q₂ x) (embedBlock_refl (U : Matrix (Reg n q) (Reg n q) ℂ)).symm)

/-- A Haar unitary on `N` sites, and the explicit matrix. -/
theorem abs_embAccQ_sub_valQ_le {Q₁ Q₂ : Query} (h₁ : Q₁.forward = true) (h₂ : Q₂.forward = true) (hq : 2 ≤ q)
    (hN : 2 ≤ N) (x : Experiment n q α) (s : Fin N ↪ Fin n) :
    |embAccQ Q₁ Q₂ x s - valQ Q₁ Q₂ x x.E (extId s (mp (Xchoi (n := N) (q := q)) (w₀ q)))| ≤ (q : ℝ)⁻¹ ^ N := by
  have hr0 : 0 ≤ (q : ℝ)⁻¹ ^ N := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg q)) N
  have eH : choiH (n := N) (q := q) = mp (Xchoi (n := N) (q := q)) (sectorKernel (n := N) (q : ℝ)) := by
    unfold choiH
    rw [← haarMoment_Xchoi, BlockEquilibration.haarMoment_eq (by omega) hq]
  have h0 : embAccQ Q₁ Q₂ x s =
      valQ Q₁ Q₂ x x.E (extId s (mp (Xchoi (n := N) (q := q)) (sectorKernel (n := N) (q : ℝ)))) := by
    rw [← eH, ← choi2_embedBlock]
    exact integral_accept_eq_valQ (haar (Reg N q)) h₁ h₂ x (continuous_embed s)
  have pos : ∀ (c d : ℝ) (u v : Config N → Config N → ℝ), (∀ σ τ, 0 ≤ c * u σ τ - d * v σ τ) →
      0 ≤ c * valQ Q₁ Q₂ x x.E (extId s (mp (Xchoi (n := N) (q := q)) u)) -
        d * valQ Q₁ Q₂ x x.E (extId s (mp (Xchoi (n := N) (q := q)) v)) := by
    intro c d u v h
    have h1 : (mp (Xchoi (n := N) (q := q)) fun σ τ => c * u σ τ - d * v σ τ).PosSemidef :=
      posSemidef_measurePrepare hq _ h Xchoi_posSemidef
    have h2 := valQ_nonneg Q₁ Q₂ x x.E_psd (extId_posSemidef s h1)
    rwa [← mp_lin, coe_smul_mat, coe_smul_mat, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul] at h2
  have h1 := pos (1 + (q : ℝ)⁻¹ ^ N) 1 (sectorKernel (n := N) (q : ℝ)) (w₀ q) fun σ τ => (w₀_bounds (N := N) hq σ τ).1
  have h2 := pos 1 (1 - (q : ℝ)⁻¹ ^ N) (w₀ q) (sectorKernel (n := N) (q : ℝ)) fun σ τ => (w₀_bounds (N := N) hq σ τ).2
  rw [← h0] at h1 h2
  have h3 := mul_le_of_le_one_right hr0 (embAccQ_le_one Q₁ Q₂ x s)
  rw [abs_le]
  constructor
  · linarith only [h1, h3]
  · linarith only [h2, h3]

theorem abs_offAccQ_sub_valQ_le {Q₁ Q₂ : Query} (h₁ : Q₁.forward = true) (h₂ : Q₂.forward = true) (hq : 2 ≤ q)
    (hn : 4 ≤ n) (x : Experiment n q α) {Z : Finset (Fin n)}
    (hZ : 2 * Z.card ≤ n) : |offAccQ Q₁ Q₂ x Z - valQ Q₁ Q₂ x x.E (offMat q Z)| ≤ (q : ℝ)⁻¹ ^ (n / 2) := by
  have hc : Z.card + Zᶜ.card = n := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  rw [offMat_eq hq (s := siteOf Z) (fun v => exists_siteOf) hc]
  exact (abs_embAccQ_sub_valQ_le h₁ h₂ hq (by omega) x (siteOf Z)).trans (pow_inv_le hq (by omega))

theorem abs_haarAccQ_sub_valQ_le {Q₁ Q₂ : Query} (h₁ : Q₁.forward = true) (h₂ : Q₂.forward = true) (hq : 2 ≤ q)
    (hn : 4 ≤ n) (x : Experiment n q α) :
    |haarAccQ Q₁ Q₂ x - valQ Q₁ Q₂ x x.E (offMat q (∅ : Finset (Fin n)))| ≤ (q : ℝ)⁻¹ ^ (n / 2) := by
  rw [offMat_eq hq (s := Function.Embedding.refl (Fin n)) (Z := ∅)
    (fun v => ⟨fun _ => Finset.notMem_empty v, fun _ => ⟨v, rfl⟩⟩) (by rw [Finset.card_empty, Nat.zero_add]),
    haarAccQ_eq_embAccQ]
  exact (abs_embAccQ_sub_valQ_le h₁ h₂ hq (by omega) x _).trans (pow_inv_le hq (by omega))

/-- The value of the effect `1` at `offMat`. -/
theorem abs_valQ_one_sub_le {Q₁ Q₂ : Query} (h₁ : Q₁.forward = true) (h₂ : Q₂.forward = true) (hq : 2 ≤ q)
    (hn : 4 ≤ n) (x : Experiment n q α) {Z : Finset (Fin n)}
    (hZ : 2 * Z.card ≤ n) : |1 - valQ Q₁ Q₂ x 1 (offMat q Z)| ≤ (q : ℝ)⁻¹ ^ (n / 2) := by
  let y : Experiment n q α :=
    { x with E := 1, E_psd := Matrix.PosSemidef.one, E_le_one := by simpa using Matrix.PosSemidef.zero }
  have h1 : offAccQ Q₁ Q₂ y Z = 1 := by
    have h2 : ∀ U : UG (Reg (Zᶜ.card) q), accept Q₁ Q₂ y
        (embedBlock (siteOf Z) (U : Matrix (Reg (Zᶜ.card) q) (Reg (Zᶜ.card) q) ℂ)) = 1 := by
      intro U
      change ((1 : Matrix (Reg n q × α) (Reg n q × α) ℂ) * output Q₁ Q₂ y _).trace.re = 1
      rw [Matrix.one_mul, output_trace Q₁ Q₂ y (embedBlock_unitary (siteOf Z) U), Complex.one_re]
    unfold offAccQ embAccQ
    simp_rw [h2]
    simp
  have h := abs_offAccQ_sub_valQ_le h₁ h₂ hq hn y hZ
  rw [h1] at h
  exact h

/-! ## The second moment -/

private theorem valQ_one_mul (Q₁ Q₂ : Query) (x : Experiment n q α) (Z Z' : Finset (Fin n)) :
    valQ Q₁ Q₂ x 1 ((offMat q Z - offMat q ∅) * (offMat q Z' - offMat q ∅)) =
      ((q : ℝ) ^ (2 * n))⁻¹ * (2 * (q : ℝ) ^ (4 * (Z ∩ Z').card) * valQ Q₁ Q₂ x 1 (offMat q (Z ∪ Z')) -
        2 * valQ Q₁ Q₂ x 1 (offMat q Z) - 2 * valQ Q₁ Q₂ x 1 (offMat q Z') + 2 * valQ Q₁ Q₂ x 1 (offMat q ∅)) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, offMat_mul, map_sub, map_smul, smul_eq_mul, Finset.inter_empty,
    Finset.empty_inter, Finset.union_empty, Finset.empty_union, Finset.card_empty, Nat.mul_zero, pow_zero]
  ring

/-- **The square of the averaged difference** of the explicit matrices. -/
private theorem sq_sum_valQ_le {Q₁ Q₂ : Query} (h₁ : Q₁.forward = true) (h₂ : Q₂.forward = true)
    (hq : 2 ≤ q) (hn : 4 ≤ n) {ι : Type} [Fintype ι] (p : ι → ℝ) (Z : ι → Finset (Fin n))
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i ≤ 1) (hZ : ∀ i, 4 * (Z i).card ≤ n) {V : ℝ}
    (hV : ∑ i, ∑ j, p i * p j * ((q : ℝ) ^ (4 * (Z i ∩ Z j).card) - 1) ≤ V) (x : Experiment n q α) :
    (∑ i, p i * (valQ Q₁ Q₂ x x.E (offMat q (Z i)) - valQ Q₁ Q₂ x x.E (offMat q ∅))) ^ 2 ≤
      2 * V + (2 * V + 8) * (q : ℝ)⁻¹ ^ (n / 2) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hD : (q : ℝ) ^ (2 * n) ≠ 0 := pow_ne_zero _ hq0.ne'
  have hr0 : 0 ≤ (q : ℝ)⁻¹ ^ (n / 2) := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg q)) _
  obtain ⟨r, hr⟩ : ∃ r, r = (q : ℝ)⁻¹ ^ (n / 2) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = ∑ i, p i • (offMat q (Z i) - offMat q (∅ : Finset (Fin n))) := ⟨_, rfl⟩
  have e1 : valQ Q₁ Q₂ x x.E J = ∑ i, p i * (valQ Q₁ Q₂ x x.E (offMat q (Z i)) - valQ Q₁ Q₂ x x.E (offMat q ∅)) := by
    rw [hJ, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_sub, smul_eq_mul]
  have hJJ : Jᴴ = J := by
    rw [hJ, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, offMat_conj, offMat_conj, star_trivial]
  have e2 : valQ Q₁ Q₂ x 1 (J * J) = ∑ i, ∑ j, p i * (p j *
      valQ Q₁ Q₂ x 1 ((offMat q (Z i) - offMat q ∅) * (offMat q (Z j) - offMat q ∅))) := by
    rw [hJ, Matrix.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mul, map_smul, smul_eq_mul, Matrix.mul_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_smul, map_smul, smul_eq_mul]
  have h1 := valQ_sq_le (by omega) hq h₁ h₂ x hJJ
  rw [e1, e2] at h1
  refine h1.trans ?_
  rw [Finset.mul_sum]
  have h2 : ∀ i j, (q : ℝ) ^ (2 * n) * (p i * (p j *
      valQ Q₁ Q₂ x 1 ((offMat q (Z i) - offMat q ∅) * (offMat q (Z j) - offMat q ∅)))) ≤
      (2 + 2 * r) * (p i * p j * ((q : ℝ) ^ (4 * (Z i ∩ Z j).card) - 1)) + 8 * r * (p i * p j) := by
    intro i j
    have hi := hZ i
    have hj := hZ j
    have hu : 2 * (Z i ∪ Z j).card ≤ n := by
      have := Finset.card_union_le (Z i) (Z j)
      omega
    have hb := bracket_le (X := (q : ℝ) ^ (4 * (Z i ∩ Z j).card)) (one_le_pow₀ hq1)
      (abs_valQ_one_sub_le h₁ h₂ hq hn x hu) (abs_valQ_one_sub_le h₁ h₂ hq hn x (Z := Z i) (by omega))
      (abs_valQ_one_sub_le h₁ h₂ hq hn x (Z := Z j) (by omega))
      (abs_valQ_one_sub_le h₁ h₂ hq hn x (Z := (∅ : Finset (Fin n))) (by rw [Finset.card_empty]; omega))
    rw [← hr] at hb
    have hpp : 0 ≤ p i * p j := mul_nonneg (hp i) (hp j)
    have h3 := mul_le_mul_of_nonneg_left hb hpp
    rw [valQ_one_mul]
    have h4 : ∀ B : ℝ, (q : ℝ) ^ (2 * n) * (p i * (p j * (((q : ℝ) ^ (2 * n))⁻¹ * B))) = p i * p j * B := by
      intro B
      calc (q : ℝ) ^ (2 * n) * (p i * (p j * (((q : ℝ) ^ (2 * n))⁻¹ * B)))
          = p i * p j * B * ((q : ℝ) ^ (2 * n) * ((q : ℝ) ^ (2 * n))⁻¹) := by ring
        _ = p i * p j * B := by rw [mul_inv_cancel₀ hD, mul_one]
    rw [h4]
    refine h3.trans (le_of_eq ?_)
    ring
  have h5 : ∑ i, (q : ℝ) ^ (2 * n) * ∑ j, p i * (p j *
      valQ Q₁ Q₂ x 1 ((offMat q (Z i) - offMat q ∅) * (offMat q (Z j) - offMat q ∅))) ≤
      ∑ i, ∑ j, ((2 + 2 * r) * (p i * p j * ((q : ℝ) ^ (4 * (Z i ∩ Z j).card) - 1)) + 8 * r * (p i * p j)) :=
    Finset.sum_le_sum fun i _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => h2 i j
  refine h5.trans ?_
  have h6 : ∑ i, ∑ j, ((2 + 2 * r) * (p i * p j * ((q : ℝ) ^ (4 * (Z i ∩ Z j).card) - 1)) + 8 * r * (p i * p j)) =
      (2 + 2 * r) * (∑ i, ∑ j, p i * p j * ((q : ℝ) ^ (4 * (Z i ∩ Z j).card) - 1)) +
        8 * r * ((∑ i, p i) * ∑ j, p j) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [h6, ← hr]
  rw [← hr] at hr0
  have hs0 : 0 ≤ ∑ i, p i := Finset.sum_nonneg fun i _ => hp i
  have h7 : (∑ i, p i) * ∑ j, p j ≤ 1 := (mul_le_mul hp1 hp1 hs0 zero_le_one).trans_eq (one_mul 1)
  have h8 := mul_le_mul_of_nonneg_left hV (show 0 ≤ 2 + 2 * r by linarith only [hr0])
  have h9 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 8 * r by linarith only [hr0])
  linarith only [h8, h9]

/-- `HideSame` for two forward queries. -/
private theorem hideSame_forward {Q₁ Q₂ : Query} (h₁ : Q₁.forward = true) (h₂ : Q₂.forward = true) (hq : 2 ≤ q)
    (hn : 4 ≤ n) {ι : Type} [Fintype ι] (p : ι → ℝ) (Z : ι → Finset (Fin n)) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i ≤ 1)
    (hZ : ∀ i, 4 * (Z i).card ≤ n) {V : ℝ}
    (hV : ∑ i, ∑ j, p i * p j * ((q : ℝ) ^ (4 * (Z i ∩ Z j).card) - 1) ≤ V) (x : Experiment n q α) :
    |∑ i, p i * (offAccQ Q₁ Q₂ x (Z i) - haarAccQ Q₁ Q₂ x)| ≤
      2 * ((q : ℝ)⁻¹) ^ (n / 2) + √(2 * V + (2 * V + 8) * ((q : ℝ)⁻¹) ^ (n / 2)) := by
  have hr0 : 0 ≤ (q : ℝ)⁻¹ ^ (n / 2) := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg q)) _
  have h3 := Real.abs_le_sqrt (sq_sum_valQ_le h₁ h₂ hq hn p Z hp hp1 hZ hV x)
  have e : ∑ i, p i * (offAccQ Q₁ Q₂ x (Z i) - haarAccQ Q₁ Q₂ x) =
      ∑ i, p i * ((offAccQ Q₁ Q₂ x (Z i) - valQ Q₁ Q₂ x x.E (offMat q (Z i))) -
        (haarAccQ Q₁ Q₂ x - valQ Q₁ Q₂ x x.E (offMat q ∅))) +
        ∑ i, p i * (valQ Q₁ Q₂ x x.E (offMat q (Z i)) - valQ Q₁ Q₂ x x.E (offMat q ∅)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : |∑ i, p i * ((offAccQ Q₁ Q₂ x (Z i) - valQ Q₁ Q₂ x x.E (offMat q (Z i))) -
      (haarAccQ Q₁ Q₂ x - valQ Q₁ Q₂ x x.E (offMat q ∅)))| ≤ 2 * (q : ℝ)⁻¹ ^ (n / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h4 : ∀ i, |p i * ((offAccQ Q₁ Q₂ x (Z i) - valQ Q₁ Q₂ x x.E (offMat q (Z i))) -
        (haarAccQ Q₁ Q₂ x - valQ Q₁ Q₂ x x.E (offMat q ∅)))| ≤ p i * (2 * (q : ℝ)⁻¹ ^ (n / 2)) := by
      intro i
      rw [abs_mul, abs_of_nonneg (hp i)]
      refine mul_le_mul_of_nonneg_left ?_ (hp i)
      have hi := hZ i
      have a1 := abs_le.1 (abs_offAccQ_sub_valQ_le h₁ h₂ hq hn x (Z := Z i) (by omega))
      have a2 := abs_le.1 (abs_haarAccQ_sub_valQ_le h₁ h₂ hq hn x)
      rw [abs_le]
      constructor
      · linarith only [a1.1, a2.2]
      · linarith only [a1.2, a2.1]
    refine (Finset.sum_le_sum fun i _ => h4 i).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (by linarith only [hr0]) hp1
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add h2 h3)

theorem offAccQ_conj (Q₁ Q₂ : Query) (x : Experiment n q α) (Z : Finset (Fin n)) :
    offAccQ (cq Q₁) (cq Q₂) (conjExp x) Z = offAccQ Q₁ Q₂ x Z := by
  unfold offAccQ embAccQ
  exact integral_congr_ae (Filter.Eventually.of_forall fun U =>
    accept_conjExp Q₁ Q₂ x (embedBlock (siteOf Z) (U : Matrix (Reg Zᶜ.card q) (Reg Zᶜ.card q) ℂ)))

theorem haarAccQ_conj (Q₁ Q₂ : Query) (x : Experiment n q α) :
    haarAccQ (cq Q₁) (cq Q₂) (conjExp x) = haarAccQ Q₁ Q₂ x := by
  unfold haarAccQ
  exact integral_congr_ae (Filter.Eventually.of_forall fun U =>
    accept_conjExp Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ))

end Near

/-- **The identity on a small random set of sites is hidden from two queries in the same direction.** -/
theorem hideSame : HideSame := by
  intro n q Q₁ Q₂ hq hn hQ ι _ p Z hp hp1 hZ V hV α _ _ x
  by_cases h₁ : Q₁.forward = true
  · exact hideSame_forward h₁ (hQ.symm.trans h₁) hq hn p Z hp hp1 hZ hV x
  · have h₁' : Q₁.forward = false := Bool.eq_false_iff.2 h₁
    have h₂' : Q₂.forward = false := hQ.symm.trans h₁'
    have h3 : (cq Q₁).forward = true := by rw [cq_forward, h₁']; rfl
    have h4 : (cq Q₂).forward = true := by rw [cq_forward, h₂']; rfl
    have h := hideSame_forward h3 h4 hq hn p Z hp hp1 hZ hV (conjExp x)
    simp only [offAccQ_conj, haarAccQ_conj] at h
    exact h

end StrongDesign.HubGraph

end
