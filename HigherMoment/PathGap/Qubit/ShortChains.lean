import PathGap.Qubit.CliffordBound
import PathGap.Qubit.PairCompare
import RqcLean.Matrix.Projections.SpinTriangle

/-!
# Four, five and six qubits: the brickwork norm from the finite data

The bound `(4/5) cos (π / n)` on the norm of the product of the two Haar layers for `n = 4, 5, 6`, at every order `t`,
from the comparison of Haar and Clifford layers through commuting pairs of labels (`PathGap/Qubit/PairCompare.lean`).
The finite data enter as inhabitants of `PairCertificate`. For `n = 4` the bound on the pair defect on the eigenspaces
of the Casimir operator is a hypothesis as well; for `n = 5` and `n = 6` it follows from the inequality for
anticommuting pairs. The source is Z. Dong and X. Fan, arXiv:2609.40164, Section 6.

## Main results

* `haarBound_of_casimirSpace`: `HaarBound c` follows from the bound `|⟨y₀, y₁⟩| ≤ c ‖y₀‖ ‖y₁‖` for vectors of the two
  completed Haar layers in one eigenspace of the Casimir operator, for a nonzero eigenvalue;
* **`brickworkBound_four_of_certificates`**, **`brickworkBound_five_of_certificate`**,
  **`brickworkBound_six_of_certificate`**: `BrickworkBound 2 t n ((4/5) cos (π / n))` for `n = 4, 5, 6`.
-/

open Matrix Rqc Rqc.PauliLabel

noncomputable section

namespace PathGap.Qubit

variable {n t : ℕ}

/-! ## The Casimir operator on vectorised operators -/

/-- The Casimir operator on vectorised operators. -/
private def casOp (n t : ℕ) : OpVec n t →ₗ[ℂ] OpVec n t := hsOp Rqc.Weingarten.casimirL

private lemma casOp_vecE (X : Op n 2 t) : casOp n t (vecE X) = vecE (Rqc.Weingarten.casimir X) := by
  rw [casOp, hsOp_vecE]
  rfl

private lemma casOp_isSymmetric : (casOp n t).IsSymmetric := fun x y => by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  obtain ⟨Y, rfl⟩ := vecE.surjective y
  rw [casOp_vecE, casOp_vecE, inner_vecE, inner_vecE]
  exact Rqc.Weingarten.trace_casimir_conjTranspose_mul X Y

private lemma mem_casimirSpace {L : ℝ} {x : OpVec n t} : x ∈ casimirSpace t L ↔ casOp n t x = (L : ℂ) • x := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  rw [casimirSpace, casOp, hsOp_vecE]
  refine (Submodule.mem_map_equiv _).trans ?_
  rw [LinearEquiv.symm_apply_apply, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero, ← map_smul, vecE.injective.eq_iff]

private lemma casOp_C (r : PauliLabel n) (x : OpVec n t) :
    casOp n t ((opSystem n t).C r x) = (opSystem n t).C r (casOp n t x) := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  rw [opSystem_C_vecE, casOp_vecE, casOp_vecE, opSystem_C_vecE, quarterConj_apply, quarterConj_apply,
    Rqc.Weingarten.casimir_conj (quarter_mem_unitaryGroup r)]

private lemma lieActι_eq_sum (M : Matrix (Reg n 2) (Reg n 2) ℂ) : Rqc.Weingarten.lieActι t M
    = ∑ a, ∑ b, M a b • Rqc.Weingarten.lieActι t (Matrix.single a b (1 : ℂ)) := by
  have h : ∀ a b, Matrix.single a b (M a b) = M a b • Matrix.single a b (1 : ℂ) := fun a b => by simp
  let φ : Matrix (Reg n 2) (Reg n 2) ℂ →ₗ[ℂ] Op n 2 t :=
    ⟨⟨Rqc.Weingarten.lieActι t, Rqc.Weingarten.lieActι_add t⟩, Rqc.Weingarten.lieActι_smul t⟩
  change φ M = ∑ a, ∑ b, M a b • φ (Matrix.single a b (1 : ℂ))
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [h, map_sum, map_smul]

/-- The Casimir operator maps the operators fixed by the rotations about `p` to such operators. -/
private lemma casOp_mem_axisE {p : PauliLabel n} {x : OpVec n t} (hx : x ∈ axisE t p) : casOp n t x ∈ axisE t p := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  have key : ∀ (M : Matrix (Reg n 2) (Reg n 2) ℂ) (Y : Op n 2 t),
      Rqc.Weingarten.lieActι t M * Y - Y * Rqc.Weingarten.lieActι t M
        = ∑ a, ∑ b, M a b • Rqc.Weingarten.genAct a b Y := fun M Y => by
    rw [lieActι_eq_sum M]
    simp only [Rqc.Weingarten.genAct_eq_commutator, Finset.sum_mul, Finset.mul_sum, smul_sub, Finset.sum_sub_distrib,
      Matrix.smul_mul, Matrix.mul_smul]
  rw [mem_axisE_iff, adE_vecE, key] at hx
  rw [casOp_vecE, mem_axisE_iff, adE_vecE, key]
  have h : ∑ a, ∑ b, hPauli p a b • Rqc.Weingarten.genAct a b (Rqc.Weingarten.casimir X)
      = Rqc.Weingarten.casimirL (∑ a, ∑ b, hPauli p a b • Rqc.Weingarten.genAct a b X) := by
    simp only [map_sum, map_smul, ← Rqc.Weingarten.casimir_genAct]
    rfl
  rw [h, vecE.map_eq_zero_iff.1 hx, map_zero, map_zero]

private lemma casOp_F (p : PauliLabel n) (x : OpVec n t) :
    casOp n t ((opSystem n t).F p x) = (opSystem n t).F p (casOp n t x) := by
  rw [opSystem_F, defectL_apply, defectL_apply, map_sub, fixProj_map_comm casOp_isSymmetric fun _ => casOp_mem_axisE]

private lemma C_mem_casimirSpace (L : ℝ) (r : PauliLabel n) :
    ∀ x ∈ casimirSpace t L, (opSystem n t).C r x ∈ casimirSpace t L := fun x hx => by
  rw [mem_casimirSpace] at hx ⊢
  rw [casOp_C, hx, map_smul]

private lemma F_mem_casimirSpace (L : ℝ) (p : PauliLabel n) :
    ∀ x ∈ casimirSpace t L, (opSystem n t).F p x ∈ casimirSpace t L := fun x hx => by
  rw [mem_casimirSpace] at hx ⊢
  rw [casOp_F, hx, map_smul]

/-- Vectors on which the Casimir operator vanishes are fixed by both Haar layers. -/
private lemma mem_haarAll_of_casOp_eq_zero {x : OpVec n t} (hx : casOp n t x = 0) : x ∈ (opSystem n t).haarAll := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  have h1 : (inner ℂ (vecE X) (casOp n t (vecE X))).re = ∑ a, ∑ b, ‖vecE (Rqc.Weingarten.genAct b a X)‖ ^ 2 := by
    rw [casOp_vecE, Rqc.Weingarten.casimir]
    simp only [map_sum, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [inner_vecE, ← Rqc.Weingarten.trace_genAct_conjTranspose_mul, ← inner_vecE]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hx, inner_zero_right, Complex.zero_re, eq_comm,
    Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _] at h1
  have h2 : ∀ a b, Rqc.Weingarten.genAct b a X = 0 := fun a b => by
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).1 (h1 a (Finset.mem_univ a)) b
      (Finset.mem_univ b)
    rw [pow_eq_zero_iff two_ne_zero, norm_eq_zero] at h3
    exact vecE.map_eq_zero_iff.1 h3
  have h4 : ∀ p : PauliLabel n, (opSystem n t).F p (vecE X) = 0 := fun p => by
    rw [opSystem_F, defectL_eq_zero_iff, mem_axisE_iff, adE_vecE, lieActι_eq_sum]
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, ← Finset.sum_sub_distrib, ← smul_sub,
      ← Rqc.Weingarten.genAct_eq_commutator, h2, smul_zero, Finset.sum_const_zero, map_zero]
  exact ⟨fun p _ => h4 p, fun p _ => h4 p⟩

/-! ## Reduction to one eigenspace -/

/-- A bound on the inner product of two vectors from the bounds for their components in the eigenspaces of a symmetric
operator. -/
private lemma norm_inner_le_of_eigProjL {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {A : V →ₗ[ℂ] V} (hA : A.IsSymmetric) {c : ℝ} (hc : 0 ≤ c) {x y : V}
    (h : ∀ L, ‖inner ℂ (eigProjL A L x) (eigProjL A L y)‖ ≤ c * ‖eigProjL A L x‖ * ‖eigProjL A L y‖) :
    ‖inner ℂ x y‖ ≤ c * ‖x‖ * ‖y‖ := by
  have hfin : (Complex.ofReal ⁻¹' {μ : ℂ | Module.End.HasEigenvalue A μ}).Finite :=
    (Module.End.finite_hasEigenvalue A).preimage Complex.ofReal_injective.injOn
  have h0 : ∀ L, L ∉ hfin.toFinset → ∀ z, eigProjL A L z = 0 := fun L hL z => by
    by_contra hne
    exact hL (hfin.mem_toFinset.2 (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (apply_eigProjL A L z), hne⟩))
  set s := hfin.toFinset
  have h1 : ∀ x y : V, inner ℂ x y = ∑ L ∈ s, inner ℂ (eigProjL A L x) (eigProjL A L y) := fun x y => by
    conv_lhs => rw [eq_sum_eigProjL hA y s fun L hL => h0 L hL y, inner_sum]
    exact Finset.sum_congr rfl fun L _ => by
      rw [(eigProjL_isSymmetricProjection A L).isSymmetric, symProj_idem (eigProjL_isSymmetricProjection A L)]
  have h2 : ∀ x : V, ∑ L ∈ s, ‖eigProjL A L x‖ ^ 2 = ‖x‖ ^ 2 := fun x => by
    have h3 := congrArg Complex.re (h1 x x)
    rw [Complex.re_sum] at h3
    refine Eq.trans (Finset.sum_congr rfl fun L _ => ?_) (h3.symm.trans (inner_self_eq_norm_sq (𝕜 := ℂ) x))
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  have h3 : ∑ L ∈ s, ‖eigProjL A L x‖ * ‖eigProjL A L y‖ ≤ ‖x‖ * ‖y‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, ← h2 x, ← h2 y]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  calc ‖inner ℂ x y‖ ≤ ∑ L ∈ s, ‖inner ℂ (eigProjL A L x) (eigProjL A L y)‖ := by rw [h1]; exact norm_sum_le _ _
    _ ≤ ∑ L ∈ s, c * (‖eigProjL A L x‖ * ‖eigProjL A L y‖) :=
      Finset.sum_le_sum fun L _ => (h L).trans_eq (mul_assoc _ _ _)
    _ ≤ c * ‖x‖ * ‖y‖ := by rw [← Finset.mul_sum, mul_assoc]; exact mul_le_mul_of_nonneg_left h3 hc

/-- `HaarBound c` follows from the bound for vectors of the two completed Haar layers in one eigenspace of the Casimir
operator, for a nonzero eigenvalue. -/
theorem haarBound_of_casimirSpace (hn : 2 ≤ n) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ L : ℝ, L ≠ 0 → ∀ y₀ ∈ casimirSpace t L, ∀ y₁ ∈ casimirSpace t L,
      y₀ ∈ (opSystem n t).haarFixOn {p | OnBlock 0 p} → y₁ ∈ (opSystem n t).haarFixOn {p | OnBlock 1 p} →
        ‖inner ℂ y₀ y₁‖ ≤ c * ‖y₀‖ * ‖y₁‖) : (opSystem n t).HaarBound c := by
  refine (opSystem n t).haarBound_of_inner_le hn hc fun y₀ hy0 y₁ hy1 g0 _ => ?_
  refine norm_inner_le_of_eigProjL (A := casOp n t) casOp_isSymmetric hc fun L => ?_
  have hF : ∀ {A : Set (PauliLabel n)} {y : OpVec n t}, y ∈ (opSystem n t).haarFixOn A →
      eigProjL (casOp n t) L y ∈ (opSystem n t).haarFixOn A := fun {A y} hy p hp => by
    rw [← eigProjL_comm ((opSystem n t).F_proj p).isSymmetric (casOp_F p), hy p hp, map_zero]
  rcases eq_or_ne L 0 with rfl | hL
  · have h1 : eigProjL (casOp n t) 0 y₀ = 0 := by
      have h2 := mem_haarAll_of_casOp_eq_zero (SpinTriple.apply_eigProjL_zero (casOp n t) y₀)
      have h3 := fixProj_eq_zero_iff.1 g0 _ h2
      rw [← inner_self_eq_zero (𝕜 := ℂ), ← h3, (eigProjL_isSymmetricProjection _ _).isSymmetric,
        (eigProjL_isSymmetricProjection _ _).isSymmetric, symProj_idem (eigProjL_isSymmetricProjection _ _)]
    rw [h1, inner_zero_left, norm_zero, norm_zero, mul_zero, zero_mul]
  · exact h L hL _ (mem_casimirSpace.2 (apply_eigProjL _ _ _)) _ (mem_casimirSpace.2 (apply_eigProjL _ _ _)) (hF hy0)
      (hF hy1)

/-! ## Four sites -/

/-- The alternative for the pair defect on the vectors of `cliffAll` in an eigenspace of the Casimir operator, for four
sites: it is at least `252`, or it is at least `234` and the products of three independent commuting defects vanish. -/
def PairDefectBound (t : ℕ) : Prop := ∀ C : ℝ, C ≠ 0 →
  (∀ v ∈ casimirSpace t (4 * C) ⊓ (opSystem 4 t).cliffAll,
    252 * ‖v‖ ^ 2 ≤ (inner ℂ v ((opSystem 4 t).pairDefect v)).re) ∨
  ((∀ v ∈ casimirSpace t (4 * C) ⊓ (opSystem 4 t).cliffAll,
      234 * ‖v‖ ^ 2 ≤ (inner ℂ v ((opSystem 4 t).pairDefect v)).re) ∧
    ∀ v ∈ casimirSpace t (4 * C) ⊓ (opSystem 4 t).cliffAll, ∀ p q s, IndepCommuting p q s →
      (opSystem 4 t).F p ((opSystem 4 t).F q ((opSystem 4 t).F s v)) = 0)

private lemma cos_nonneg' (hn : 2 ≤ n) : 0 ≤ 4 / 5 * Real.cos (Real.pi / n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine mul_nonneg (by norm_num) (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
  · have := Real.pi_pos
    have : 0 ≤ Real.pi / n := by positivity
    linarith
  · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn'

/-- `HaarBound ((4/5) cos (π / 4))` for four sites, from the bound on the pair defect and the finite data. -/
theorem haarBound_four_of_certificates (hR : PairDefectBound t) (cert : PairCertificate 4 (2 / 5) (4 / 5) 252 0)
    {κ₇ : ℝ} (cert' : PairCertificate 4 (2 / 5) (4 / 5) 234 κ₇) :
    (opSystem 4 t).HaarBound (4 / 5 * Real.cos (Real.pi / (4 : ℕ))) := by
  have hc := cos_nonneg' (n := 4) (by norm_num)
  have hαβ : (2 / 5 : ℝ) * (4 / 5) = (4 / 5 * Real.cos (Real.pi / (4 : ℕ))) ^ 2 := by
    rw [Nat.cast_ofNat, Real.cos_pi_div_four]
    linear_combination -(4 / 25 : ℝ) * Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hC := opSystem_cliffordBound (n := 4) (by norm_num) t
  refine haarBound_of_casimirSpace (by norm_num) hc fun L hL y₀ h0 y₁ h1 hy0 hy1 => ?_
  have hL' : L = 4 * (L / 4) := by ring
  rcases hR (L / 4) (div_ne_zero hL (by norm_num)) with h | ⟨h, hT⟩
  · rw [← hL'] at h
    exact (opSystem 4 t).pair_comparison (by norm_num) cert (by norm_num) (by norm_num) hc hαβ (C_mem_casimirSpace L)
      (F_mem_casimirSpace L) hC h (fun h => absurd rfl h) h0 h1 hy0 hy1
  · rw [← hL'] at h hT
    exact (opSystem 4 t).pair_comparison (by norm_num) cert' (by norm_num) (by norm_num) hc hαβ (C_mem_casimirSpace L)
      (F_mem_casimirSpace L) hC h (fun _ => hT) h0 h1 hy0 hy1

/-- **Four qubits**: the brickwork bound `(4/5) cos (π / 4)`, from the bound on the pair defect and the finite data. -/
theorem brickworkBound_four_of_certificates (hR : PairDefectBound t)
    (cert : PairCertificate 4 (2 / 5) (4 / 5) 252 0) {κ₇ : ℝ} (cert' : PairCertificate 4 (2 / 5) (4 / 5) 234 κ₇) :
    BrickworkBound 2 t 4 (4 / 5 * Real.cos (Real.pi / (4 : ℕ))) :=
  (brickworkBound_iff_haarBound (by norm_num) (cos_nonneg' (by norm_num))).2
    (haarBound_four_of_certificates hR cert cert')

/-! ## Five and six sites -/

/-- **Five qubits**: the brickwork bound `(4/5) cos (π / 5) = (1 + √5) / 5`, from the finite data. -/
theorem brickworkBound_five_of_certificate (cert : PairCertificate 5 ((1 + √5) / 5) ((1 + √5) / 5) 3000 0) (t : ℕ) :
    BrickworkBound 2 t 5 (4 / 5 * Real.cos (Real.pi / (5 : ℕ))) := by
  have hc := cos_nonneg' (n := 5) (by norm_num)
  refine (brickworkBound_iff_haarBound (by norm_num) hc).2 ?_
  refine (opSystem 5 t).haarBound_of_pairCertificate (by norm_num) cert (by norm_num) (by positivity) (by positivity) hc
    ?_ (opSystem_cliffordBound (by norm_num) t)
  rw [Nat.cast_ofNat, Real.cos_pi_div_five]
  ring

/-- **Six qubits**: the brickwork bound `(4/5) cos (π / 6)`, from the finite data. -/
theorem brickworkBound_six_of_certificate (cert : PairCertificate 6 (2 / 5) (6 / 5) 50000 0) (t : ℕ) :
    BrickworkBound 2 t 6 (4 / 5 * Real.cos (Real.pi / (6 : ℕ))) := by
  have hc := cos_nonneg' (n := 6) (by norm_num)
  refine (brickworkBound_iff_haarBound (by norm_num) hc).2 ?_
  refine (opSystem 6 t).haarBound_of_pairCertificate (by norm_num) cert (by norm_num) (by norm_num) (by norm_num) hc
    ?_ (opSystem_cliffordBound (by norm_num) t)
  rw [Nat.cast_ofNat, Real.cos_pi_div_six]
  linear_combination -(4 / 25 : ℝ) * Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)

end PathGap.Qubit

end
