import Designs.Model.TwoQueries.CircuitMeasure

/-!
# Strong designs: Theorem 1 for queries of the same type

Main result: `StrongDesign.theorem1Same : Theorem1Same`. If `RelErr S ε` and both queries are forward (`U`, `Uᵀ`) or
both backward (`U†`, `Ū`), every experiment has advantage at most `ε`.

Proof. The output `σ_U = Y ρ Yᴴ` is `∑_t c_t(U) • N_t` sandwiched around `ρ`, with `N_t` fixed matrices
(`Nfam`, `Y_eq`, `output_eq_sum`) and `c_t(U)` the entry `(U ⊗ U)_{κ t}` (forward, `coef_fwd`) or its complex conjugate
(backward, `coef_bwd`). Hence the average `∑_{t,t'} P_{t t'} N_t ρ N_{t'}ᴴ = Phi (Nfam V) ρ P` (`avg_output`) with `P` the
Choi matrix `choi2` pulled back along `kap` (`Pm`), entrywise conjugated for backward queries. `Phi` preserves positivity
(`Phi_posSemidef`, `Pm_posSemidef`), so `RelErr` gives `(1 − ε) Σ_H ≤ Σ_S ≤ (1 + ε) Σ_H` in the Loewner order, and
`0 ≤ tr(E Σ_H) ≤ 1` (`accept_nonneg`, `accept_le_one`) finishes.
-/
open MeasureTheory Matrix
open scoped Kronecker ComplexOrder
noncomputable section
namespace StrongDesign

section Linear
variable {B T : Type*} [Fintype B] [Fintype T]

def Phi (N : T → Matrix B B ℂ) (ρ : Matrix B B ℂ) (P : Matrix T T ℂ) : Matrix B B ℂ :=
  ∑ t, ∑ t', P t t' • (N t * ρ * (N t')ᴴ)

theorem Phi_sub (N : T → Matrix B B ℂ) (ρ : Matrix B B ℂ) (P Q : Matrix T T ℂ) :
    Phi N ρ (P - Q) = Phi N ρ P - Phi N ρ Q := by
  simp [Phi, sub_smul, Finset.sum_sub_distrib]

theorem Phi_smul (N : T → Matrix B B ℂ) (ρ : Matrix B B ℂ) (c : ℂ) (P : Matrix T T ℂ) :
    Phi N ρ (c • P) = c • Phi N ρ P := by
  simp [Phi, smul_smul, Finset.smul_sum]

theorem Phi_eq_mul (N : T → Matrix B B ℂ) (ρ : Matrix B B ℂ) (P : Matrix T T ℂ) :
    Phi N ρ P = (Matrix.of fun (b : B) (tc : T × B) => N tc.1 b tc.2) * (P ⊗ₖ ρ) *
      (Matrix.of fun (b : B) (tc : T × B) => N tc.1 b tc.2)ᴴ := by
  ext b b'
  simp only [Phi, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Fintype.sum_prod_type, kroneckerMap_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun c' _ => ?_
  ring

theorem Phi_posSemidef (N : T → Matrix B B ℂ) {ρ : Matrix B B ℂ} {P : Matrix T T ℂ}
    (hρ : ρ.PosSemidef) (hP : P.PosSemidef) : (Phi N ρ P).PosSemidef := by
  rw [Phi_eq_mul]
  exact (hP.kronecker hρ).mul_mul_conjTranspose_same _

theorem expand_sandwich (c : T → ℂ) (N : T → Matrix B B ℂ) (ρ : Matrix B B ℂ) :
    (∑ t, c t • N t) * ρ * (∑ t, c t • N t)ᴴ =
      ∑ t, ∑ t', (c t * star (c t')) • (N t * ρ * (N t')ᴴ) := by
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
  rw [mul_comm]

end Linear

/-! ## Queries -/

variable {n q : ℕ}

/-- The index pair of `U` that the entry `(i, j)` of the queried matrix is read from. -/
def Query.idx {ι : Type*} : Query → ι × ι → ι × ι
  | .fwd, p => p
  | .trans, p => p.swap
  | .adj, p => p.swap
  | .conj, p => p

theorem Query.apply_fwd {ι : Type*} {Q : Query} (h : Q.forward = true) (U : Matrix ι ι ℂ) (i j : ι) :
    Q.apply U i j = U (Q.idx (i, j)).1 (Q.idx (i, j)).2 := by
  cases Q <;> simp_all [Query.forward, Query.apply, Query.idx]

theorem Query.apply_bwd {ι : Type*} {Q : Query} (h : Q.forward = false) (U : Matrix ι ι ℂ) (i j : ι) :
    Q.apply U i j = star (U (Q.idx (i, j)).1 (Q.idx (i, j)).2) := by
  cases Q <;> simp_all [Query.forward, Query.apply, Query.idx]

theorem Query.continuous_apply {ι : Type*} [Fintype ι] (Q : Query) :
    Continuous (Q.apply : Matrix ι ι ℂ → Matrix ι ι ℂ) := by
  cases Q
  · exact continuous_id
  · exact continuous_id.matrix_transpose
  · exact continuous_id.matrix_conjTranspose
  · exact continuous_id.matrix_map Complex.continuous_conj

theorem Query.apply_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Query) {U : Matrix ι ι ℂ}
    (hU : U ∈ unitary (Matrix ι ι ℂ)) : Q.apply U ∈ unitary (Matrix ι ι ℂ) := by
  have hU' : U ∈ Matrix.unitaryGroup ι ℂ := hU
  cases Q
  · exact hU
  · exact Matrix.transpose_mem_unitaryGroup_iff.mpr hU'
  · exact Matrix.transpose_mem_unitaryGroup_iff.mpr (Matrix.map_star_mem_unitaryGroup_iff.mpr hU')
  · exact Matrix.map_star_mem_unitaryGroup_iff.mpr hU'


/-! ## Expansion of the output in the entries of `U` -/

section Expansion

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `|a⟩⟨b| ⊗ 1` on register and ancilla. -/
def Dm (α : Type*) [Fintype α] [DecidableEq α] (a b : Reg n q) : Matrix (Reg n q × α) (Reg n q × α) ℂ :=
  Matrix.single a b (1 : ℂ) ⊗ₖ (1 : Matrix α α ℂ)

theorem kron_one_expand (A : Matrix (Reg n q) (Reg n q) ℂ) :
    A ⊗ₖ (1 : Matrix α α ℂ) = ∑ a, ∑ b, A a b • Dm α a b := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Dm, kroneckerMap_apply, Matrix.sum_apply, Matrix.single_apply, ite_and]

/-- The matrices `|a⟩⟨b| V |c⟩⟨d|` (ancilla tensored), indexed by `t = ((c, d), (a, b))`. -/
def Nfam (V : Matrix (Reg n q × α) (Reg n q × α) ℂ) :
    (Reg n q × Reg n q) × (Reg n q × Reg n q) → Matrix (Reg n q × α) (Reg n q × α) ℂ :=
  fun t => Dm α t.2.1 t.2.2 * V * Dm α t.1.1 t.1.2

/-- The coefficient of `Nfam V t` in `Y`, `t = ((c, d), (a, b))`: the product of the entry `(c, d)` of `Q₁ U` and
the entry `(a, b)` of `Q₂ U`. -/
def coef (Q₁ Q₂ : Query) (U : Matrix (Reg n q) (Reg n q) ℂ) (t : (Reg n q × Reg n q) × (Reg n q × Reg n q)) : ℂ :=
  Q₁.apply U t.1.1 t.1.2 * Q₂.apply U t.2.1 t.2.2

theorem Y_eq (Q₁ Q₂ : Query) (V : Matrix (Reg n q × α) (Reg n q × α) ℂ) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    (Q₂.apply U ⊗ₖ (1 : Matrix α α ℂ)) * V * (Q₁.apply U ⊗ₖ (1 : Matrix α α ℂ)) =
      ∑ t, coef Q₁ Q₂ U t • Nfam V t := by
  rw [kron_one_expand (Q₂.apply U), kron_one_expand (Q₁.apply U)]
  simp only [Fintype.sum_prod_type, coef, Nfam, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [Finset.smul_sum, smul_smul]

/-- The pair of entries of `U ⊗ U` that `coef t` is built from. -/
def kap (Q₁ Q₂ : Query) (t : (Reg n q × Reg n q) × (Reg n q × Reg n q)) :
    (Reg n q × Reg n q) × (Reg n q × Reg n q) :=
  (((Q₂.idx t.2).1, (Q₁.idx t.1).1), ((Q₂.idx t.2).2, (Q₁.idx t.1).2))

theorem coef_fwd {Q₁ Q₂ : Query} (h₁ : Q₁.forward = true) (h₂ : Q₂.forward = true)
    (U : Matrix (Reg n q) (Reg n q) ℂ) (t : (Reg n q × Reg n q) × (Reg n q × Reg n q)) :
    coef Q₁ Q₂ U t = (U ⊗ₖ U) (kap Q₁ Q₂ t).1 (kap Q₁ Q₂ t).2 := by
  simp only [coef, kap, Query.apply_fwd h₁, Query.apply_fwd h₂, kroneckerMap_apply]
  rw [mul_comm]

theorem coef_bwd {Q₁ Q₂ : Query} (h₁ : Q₁.forward = false) (h₂ : Q₂.forward = false)
    (U : Matrix (Reg n q) (Reg n q) ℂ) (t : (Reg n q × Reg n q) × (Reg n q × Reg n q)) :
    coef Q₁ Q₂ U t = star ((U ⊗ₖ U) (kap Q₁ Q₂ t).1 (kap Q₁ Q₂ t).2) := by
  simp only [coef, kap, Query.apply_bwd h₁, Query.apply_bwd h₂, kroneckerMap_apply, star_mul']
  rw [mul_comm]

theorem continuous_coef (Q₁ Q₂ : Query) {G : Type*} [TopologicalSpace G] {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ}
    (hΨ : Continuous Ψ) (t : (Reg n q × Reg n q) × (Reg n q × Reg n q)) :
    Continuous fun g => coef Q₁ Q₂ (Ψ g) t :=
  (((Q₁.continuous_apply.comp hΨ).matrix_elem _ _)).mul ((Q₂.continuous_apply.comp hΨ).matrix_elem _ _)

/-- The matrix of coefficients in `Phi`: the Choi matrix restricted along `kap`, conjugated entrywise for
backward queries. -/
def Pm {K T : Type*} (fw : Bool) (κ : T → K) (J : Matrix K K ℂ) : Matrix T T ℂ :=
  if fw then J.submatrix κ κ else (J.submatrix κ κ).map star

theorem output_eq_sum (Q₁ Q₂ : Query) (x : Experiment n q α) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    output Q₁ Q₂ x U = ∑ t, ∑ t', (coef Q₁ Q₂ U t * star (coef Q₁ Q₂ U t')) •
      (Nfam x.V t * x.ρ * (Nfam x.V t')ᴴ) := by
  unfold output
  simp only
  rw [Y_eq, expand_sandwich]

theorem continuous_output_entry (Q₁ Q₂ : Query) (x : Experiment n q α) {G : Type*} [TopologicalSpace G]
    {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ} (hΨ : Continuous Ψ) (i j : Reg n q × α) :
    Continuous fun g => output Q₁ Q₂ x (Ψ g) i j := by
  simp_rw [output_eq_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine continuous_finsetSum _ fun t _ => continuous_finsetSum _ fun t' _ => ?_
  exact ((continuous_coef Q₁ Q₂ hΨ t).mul (Complex.continuous_conj.comp (continuous_coef Q₁ Q₂ hΨ t'))).mul
    continuous_const

/-- The average of the output state over an ensemble `Ψ_* μ`, as the image of its Choi matrix. -/
theorem avg_output {G : Type*} [MeasurableSpace G] [TopologicalSpace G] [CompactSpace G]
    [OpensMeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] (Q₁ Q₂ : Query)
    (h : Q₂.forward = Q₁.forward) (x : Experiment n q α) {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ}
    (hΨ : Continuous Ψ) :
    (Matrix.of fun i j => ∫ g, output Q₁ Q₂ x (Ψ g) i j ∂μ) =
      Phi (Nfam x.V) x.ρ (Pm Q₁.forward (kap Q₁ Q₂)
        (choi2 (n := n) (q := q) fun F => ∫ g, F (Ψ g) ∂μ)) := by
  have hout := fun g => output_eq_sum Q₁ Q₂ x (Ψ g)
  have hint : ∀ t t', Integrable (fun g => coef Q₁ Q₂ (Ψ g) t * star (coef Q₁ Q₂ (Ψ g) t')) μ := fun t t' =>
    Rqc.integrable_of_continuous _ ((continuous_coef Q₁ Q₂ hΨ t).mul
      (Complex.continuous_conj.comp (continuous_coef Q₁ Q₂ hΨ t')))
  ext i j
  simp only [hout, Matrix.of_apply, Phi, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun t' _ => (hint t t').mul_const _]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_finsetSum _ fun t' _ => (hint t t').mul_const _]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [integral_mul_const]
  congr 1
  unfold Pm
  cases hf : Q₁.forward
  · have h2 : Q₂.forward = false := h.trans hf
    simp only [Bool.false_eq_true, ite_false, Matrix.map_apply, Matrix.submatrix_apply, choi2, Matrix.of_apply]
    rw [show ∀ z : ℂ, star z = starRingEnd ℂ z from fun _ => rfl, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp only [coef_bwd hf h2, Complex.star_def, map_mul, Complex.conj_conj]
  · have h2 : Q₂.forward = true := h.trans hf
    simp only [ite_true, Matrix.submatrix_apply, choi2, Matrix.of_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp only [coef_fwd hf h2]

end Expansion

/-! ## Positivity -/

section Positivity

theorem Pm_sub_smul {K T : Type*} [Fintype K] (fw : Bool) (κ : T → K) (J J' : Matrix K K ℂ) (c : ℝ) :
    Pm fw κ J - ((c : ℝ) : ℂ) • Pm fw κ J' = Pm fw κ (J - ((c : ℝ) : ℂ) • J') := by
  unfold Pm
  cases fw
  · ext i j; simp [map_sub, map_mul, Complex.conj_ofReal]
  · ext i j; simp

theorem Pm_smul_sub {K T : Type*} [Fintype K] (fw : Bool) (κ : T → K) (J J' : Matrix K K ℂ) (c : ℝ) :
    ((c : ℝ) : ℂ) • Pm fw κ J - Pm fw κ J' = Pm fw κ (((c : ℝ) : ℂ) • J - J') := by
  unfold Pm
  cases fw
  · ext i j; simp [map_sub, map_mul, Complex.conj_ofReal]
  · ext i j; simp

theorem Pm_posSemidef {K T : Type*} [Fintype K] [Fintype T] (fw : Bool) (κ : T → K) {J : Matrix K K ℂ}
    (hJ : J.PosSemidef) : (Pm fw κ J).PosSemidef := by
  unfold Pm
  have h := hJ.submatrix κ
  cases fw
  · have : (J.submatrix κ κ).map star = (J.submatrix κ κ)ᵀ := by
      ext i j
      exact h.1.apply j i
    simp only [Bool.false_eq_true, ite_false, this]
    exact h.transpose
  · simpa using h

theorem re_trace_mul_nonneg {B : Type*} [Fintype B] [DecidableEq B] {E X : Matrix B B ℂ}
    (hE : E.PosSemidef) (hX : X.PosSemidef) : 0 ≤ (E * X).trace.re := by
  open scoped MatrixOrder in
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  rw [hb, Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]
  exact (Complex.nonneg_iff.mp (hX.mul_mul_conjTranspose_same b).trace_nonneg).1

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem output_posSemidef (Q₁ Q₂ : Query) (x : Experiment n q α) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    (output Q₁ Q₂ x U).PosSemidef :=
  x.ρ_psd.mul_mul_conjTranspose_same _

theorem kron_one_mem_unitary {A : Matrix (Reg n q) (Reg n q) ℂ} (hA : A ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ)) :
    A ⊗ₖ (1 : Matrix α α ℂ) ∈ unitary (Matrix (Reg n q × α) (Reg n q × α) ℂ) := by
  rw [Unitary.mem_iff] at hA ⊢
  obtain ⟨h1, h2⟩ := hA
  rw [Matrix.star_eq_conjTranspose] at h1 h2 ⊢
  constructor
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, h1]; simp
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, h2]; simp

theorem output_trace (Q₁ Q₂ : Query) (x : Experiment n q α) {U : Matrix (Reg n q) (Reg n q) ℂ}
    (hU : U ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ)) : (output Q₁ Q₂ x U).trace = 1 := by
  have hY : ((Q₂.apply U ⊗ₖ (1 : Matrix α α ℂ)) * x.V * (Q₁.apply U ⊗ₖ (1 : Matrix α α ℂ))) ∈
      unitary (Matrix (Reg n q × α) (Reg n q × α) ℂ) :=
    mul_mem (mul_mem (kron_one_mem_unitary (Q₂.apply_mem_unitary hU)) x.V_unitary)
      (kron_one_mem_unitary (Q₁.apply_mem_unitary hU))
  have h1 := (Unitary.mem_iff.mp hY).1
  rw [Matrix.star_eq_conjTranspose] at h1
  unfold output
  simp only
  rw [Matrix.trace_mul_cycle, h1, Matrix.one_mul, x.ρ_trace]

theorem accept_nonneg (Q₁ Q₂ : Query) (x : Experiment n q α) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    0 ≤ accept Q₁ Q₂ x U :=
  re_trace_mul_nonneg x.E_psd (output_posSemidef Q₁ Q₂ x U)

theorem accept_le_one (Q₁ Q₂ : Query) (x : Experiment n q α) {U : Matrix (Reg n q) (Reg n q) ℂ}
    (hU : U ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ)) : accept Q₁ Q₂ x U ≤ 1 := by
  have h := re_trace_mul_nonneg x.E_le_one (output_posSemidef Q₁ Q₂ x U)
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, output_trace Q₁ Q₂ x hU] at h
  unfold accept
  simp at h
  linarith

end Positivity

/-! ## Theorem 1, same types -/

/-- Theorem 1 for two forward or two backward queries: relative error `ε` bounds the advantage by `ε`. -/
theorem theorem1Same : Theorem1Same := by
  intro n q L S ε hε hR Q₁ Q₂ hQ α _ _ x
  have hQ' : Q₂.forward = Q₁.forward := hQ.symm
  obtain ⟨h1, h2⟩ := hR
  have eS := avg_output (gateMeasure q L) Q₁ Q₂ hQ' x (continuous_circuit (q := q) S)
  have eH := avg_output (haar (Reg n q)) Q₁ Q₂ hQ' x
    (Ψ := fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ)) continuous_subtype_val
  set JS := choi2 (n := n) (q := q) fun F => ∫ g, F (circuit S g) ∂ gateMeasure q L with hJS
  set JH := choi2 (n := n) (q := q)
    fun F => ∫ U, F (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ haar (Reg n q) with hJH
  set SS := Matrix.of fun i j => ∫ g, output Q₁ Q₂ x (circuit S g) i j ∂ gateMeasure q L with hSS
  set SH := Matrix.of fun i j => ∫ U : UG (Reg n q), output Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) i j
    ∂ haar (Reg n q) with hSH
  have hA : (SS - ((1 - ε : ℝ) : ℂ) • SH).PosSemidef := by
    rw [eS, eH, ← Phi_smul, ← Phi_sub, Pm_sub_smul]
    exact Phi_posSemidef _ x.ρ_psd (Pm_posSemidef _ _ h1)
  have hB : (((1 + ε : ℝ) : ℂ) • SH - SS).PosSemidef := by
    rw [eS, eH, ← Phi_smul, ← Phi_sub, Pm_smul_sub]
    exact Phi_posSemidef _ x.ρ_psd (Pm_posSemidef _ _ h2)
  have fS : ∫ g, accept Q₁ Q₂ x (circuit S g) ∂gateMeasure q L = (x.E * SS).trace.re :=
    integral_re_trace_mul _ x.E _ fun i j =>
      integrable_gate_of_continuous (continuous_output_entry Q₁ Q₂ x (continuous_circuit S) i j)
  have fH : ∫ U : UG (Reg n q), accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) =
      (x.E * SH).trace.re :=
    integral_re_trace_mul _ x.E _ fun i j =>
      integrable_haar_of_continuous (continuous_output_entry Q₁ Q₂ x
        (Ψ := fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ)) continuous_subtype_val i j)
  have tA := re_trace_mul_nonneg x.E_psd hA
  have tB := re_trace_mul_nonneg x.E_psd hB
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul] at tA tB
  simp only [smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at tA tB
  have hH0 : 0 ≤ ∫ U : UG (Reg n q), accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) :=
    integral_nonneg fun U => accept_nonneg Q₁ Q₂ x _
  have hH1 : ∫ U : UG (Reg n q), accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := haar (Reg n q))
      (f := fun U : UG (Reg n q) => accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ)) (C := 1)
      (Filter.Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_of_nonneg (accept_nonneg Q₁ Q₂ x _)]
        exact accept_le_one Q₁ Q₂ x U.2)
    simpa using (le_abs_self _).trans this
  unfold advantage
  rw [fS, fH]
  rw [fH] at hH0 hH1
  rw [abs_le]
  have hm : ε * (x.E * SH).trace.re ≤ ε := mul_le_of_le_one_right hε hH1
  constructor <;> nlinarith

end StrongDesign
