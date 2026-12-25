import Mathlib
import Misc.NewEigenvalues.Pointwise.Statement

/-!
# Pointwise eigenvalue facts (E1)-(E6) and Weyl monotonicity: proofs

Proves the Props of `Misc/NewEigenvalues/Pointwise/Statement.lean`:

* `nuOrder`, `weylMono` (via the spectral theorem and a dimension count for the middle eigenvalue),
* `e1`, `e2`, `e3`, `e4RankOne`, `e4`, `e5`, `e5Det`, `e6Sy`, `e6Exp`.
-/

open Matrix Real

noncomputable section

private theorem spectral3 (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsSymm) :
    ∃ (μ : Fin 3 → ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ),
      Antitone μ ∧ Uᵀ * U = 1 ∧ A = U * diagonal μ * Uᵀ := by
  have hH : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hA
  let e : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := Fintype.equivOfCardEq (Fintype.card_fin _)
  let ι : Fin 3 → Fin (Fintype.card (Fin 3)) := Fin.cast (Fintype.card_fin 3).symm
  let f : Fin 3 → Fin 3 := fun i => e (ι i)
  have hf : Function.Injective f := fun i j h => by
    have := e.injective h
    simpa [ι] using this
  let V : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hV : Vᵀ * V = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [V, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r i => V r (f i)
  have hU : Uᵀ * U = 1 := by
    ext i j
    have := congrFun (congrFun hV (f i)) (f j)
    simp only [U, mul_apply, transpose_apply, of_apply, one_apply] at this ⊢
    rw [this]
    simp [hf.eq_iff]
  refine ⟨fun i => hH.eigenvalues₀ (ι i), U, ?_, hU, ?_⟩
  · intro i j hij
    exact hH.eigenvalues₀_antitone (Fin.le_def.mpr hij)
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hAU : A * U = U * diagonal (fun i => hH.eigenvalues₀ (ι i)) := by
    ext r i
    have h := congrFun (hH.mulVec_eigenvectorBasis (f i)) r
    have h2 : (hH.eigenvalues (f i)) = hH.eigenvalues₀ (ι i) := by
      simp only [Matrix.IsHermitian.eigenvalues]
      exact congrArg _ (e.symm_apply_apply (ι i))
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, h2] at h
    simp only [U, mul_apply, of_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    have h' : ∀ x, V x (f i) = (hH.eigenvectorBasis (f i)).ofLp x := fun x => rfl
    simp only [h']
    rw [mul_comm]; exact h
  calc A = A * (U * Uᵀ) := by rw [hU', mul_one]
    _ = _ := by rw [← mul_assoc, hAU]

namespace NewEigenvalues

/-! ### Rayleigh quotients -/

private lemma sph_isCompact (n : ℕ) : IsCompact {v : Fin n → ℝ | v ⬝ᵥ v = 1} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq (by unfold dotProduct; fun_prop) continuous_const
  · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun v hv => ?_⟩
    have hv' : v ⬝ᵥ v = 1 := hv
    simp only [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    have h1 : v i * v i ≤ v ⬝ᵥ v :=
      Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith

private lemma bdd_range {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove (Set.range fun v : {v : Fin n → ℝ // v ⬝ᵥ v = 1} => (v : Fin n → ℝ) ⬝ᵥ (A *ᵥ v)) ∧
    BddBelow (Set.range fun v : {v : Fin n → ℝ // v ⬝ᵥ v = 1} => (v : Fin n → ℝ) ⬝ᵥ (A *ᵥ v)) := by
  have hg : Continuous fun v : Fin n → ℝ => v ⬝ᵥ (A *ᵥ v) := by
    unfold dotProduct mulVec; fun_prop
  have hsub : (Set.range fun v : {v : Fin n → ℝ // v ⬝ᵥ v = 1} => (v : Fin n → ℝ) ⬝ᵥ (A *ᵥ v)) ⊆
      (fun v : Fin n → ℝ => v ⬝ᵥ (A *ᵥ v)) '' {v : Fin n → ℝ | v ⬝ᵥ v = 1} := by
    rintro _ ⟨v, rfl⟩
    exact ⟨v, v.2, rfl⟩
  exact ⟨((sph_isCompact n).bddAbove_image hg.continuousOn).mono hsub,
    ((sph_isCompact n).bddBelow_image hg.continuousOn).mono hsub⟩

instance sphNonempty (n : ℕ) : Nonempty {v : Fin (n + 1) → ℝ // v ⬝ᵥ v = 1} :=
  ⟨⟨Pi.single 0 1, by simp⟩⟩

lemma le_numax (A : Matrix (Fin 3) (Fin 3) ℝ) {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) :
    v ⬝ᵥ (A *ᵥ v) ≤ numax A :=
  le_ciSup (f := fun v : Sph3 => (v : Fin 3 → ℝ) ⬝ᵥ (A *ᵥ v)) (bdd_range A).1 ⟨v, hv⟩

lemma numin_le (A : Matrix (Fin 3) (Fin 3) ℝ) {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) :
    numin A ≤ v ⬝ᵥ (A *ᵥ v) :=
  ciInf_le (f := fun v : Sph3 => (v : Fin 3 → ℝ) ⬝ᵥ (A *ᵥ v)) (bdd_range A).2 ⟨v, hv⟩

lemma rmin_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {v : Fin n → ℝ} (hv : v ⬝ᵥ v = 1) :
    rmin A ≤ v ⬝ᵥ (A *ᵥ v) :=
  ciInf_le (f := fun v : {v : Fin n → ℝ // v ⬝ᵥ v = 1} => (v : Fin n → ℝ) ⬝ᵥ (A *ᵥ v))
    (bdd_range A).2 ⟨v, hv⟩

lemma numax_le_of (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ)
    (h : ∀ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 → v ⬝ᵥ (A *ᵥ v) ≤ c) : numax A ≤ c :=
  ciSup_le fun v => h v v.2

lemma le_numin_of (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ)
    (h : ∀ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 → c ≤ v ⬝ᵥ (A *ᵥ v)) : c ≤ numin A :=
  le_ciInf fun v => h v v.2

lemma le_rmin_of {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (c : ℝ)
    (h : ∀ v : Fin (n + 1) → ℝ, v ⬝ᵥ v = 1 → c ≤ v ⬝ᵥ (A *ᵥ v)) : c ≤ rmin A :=
  le_ciInf fun v => h v v.2

private lemma quad_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (u : Fin n → ℝ) :
    (c • u) ⬝ᵥ (A *ᵥ (c • u)) = c ^ 2 * (u ⬝ᵥ (A *ᵥ u)) := by
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

private lemma exists_unit {n : ℕ} (z : Fin n → ℝ) (hz : z ⬝ᵥ z ≠ 0) :
    ∃ (u : Fin n → ℝ) (c : ℝ), u ⬝ᵥ u = 1 ∧ z = c • u ∧ c ^ 2 = z ⬝ᵥ z := by
  have hpos : 0 < z ⬝ᵥ z := lt_of_le_of_ne (dotProduct_self_star_nonneg z) (Ne.symm hz)
  have hc : 0 < √(z ⬝ᵥ z) := Real.sqrt_pos.2 hpos
  refine ⟨(√(z ⬝ᵥ z))⁻¹ • z, √(z ⬝ᵥ z), ?_, ?_, Real.sq_sqrt hpos.le⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

lemma quad_le_numax (A : Matrix (Fin 3) (Fin 3) ℝ) (z : Fin 3 → ℝ) :
    z ⬝ᵥ (A *ᵥ z) ≤ numax A * (z ⬝ᵥ z) := by
  by_cases hz : z ⬝ᵥ z = 0
  · have : z = 0 := dotProduct_self_eq_zero.1 hz
    subst this; simp
  · obtain ⟨u, c, hu, rfl, hc⟩ := exists_unit z hz
    rw [quad_smul, ← hc]
    nlinarith [le_numax A hu, sq_nonneg c, show u ⬝ᵥ u = 1 from hu,
      mul_le_mul_of_nonneg_left (le_numax A hu) (sq_nonneg c)]

lemma numin_mul_le (A : Matrix (Fin 3) (Fin 3) ℝ) (z : Fin 3 → ℝ) :
    numin A * (z ⬝ᵥ z) ≤ z ⬝ᵥ (A *ᵥ z) := by
  by_cases hz : z ⬝ᵥ z = 0
  · have : z = 0 := dotProduct_self_eq_zero.1 hz
    subst this; simp
  · obtain ⟨u, c, hu, rfl, hc⟩ := exists_unit z hz
    rw [quad_smul, ← hc]
    nlinarith [mul_le_mul_of_nonneg_left (numin_le A hu) (sq_nonneg c)]

lemma rmin_mul_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    rmin A * (z ⬝ᵥ z) ≤ z ⬝ᵥ (A *ᵥ z) := by
  by_cases hz : z ⬝ᵥ z = 0
  · have : z = 0 := dotProduct_self_eq_zero.1 hz
    subst this; simp
  · obtain ⟨u, c, hu, rfl, hc⟩ := exists_unit z hz
    rw [quad_smul, ← hc]
    nlinarith [mul_le_mul_of_nonneg_left (rmin_le A hu) (sq_nonneg c)]

lemma numax_mono {A B : Matrix (Fin 3) (Fin 3) ℝ} (h : LoewnerLe A B) : numax A ≤ numax B :=
  numax_le_of A _ fun v hv => (h v).trans (le_numax B hv)

lemma numin_mono {A B : Matrix (Fin 3) (Fin 3) ℝ} (h : LoewnerLe A B) : numin A ≤ numin B :=
  le_numin_of B _ fun v hv => (numin_le A hv).trans (h v)

/-! ### Spectral decomposition -/

private lemma spec_qf {μ : Fin 3 → ℝ} {U : Matrix (Fin 3) (Fin 3) ℝ} (v : Fin 3 → ℝ) :
    v ⬝ᵥ ((U * diagonal μ * Uᵀ) *ᵥ v) = ∑ i, μ i * (Uᵀ *ᵥ v) i ^ 2 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma spec_norm {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : Uᵀ * U = 1) (v : Fin 3 → ℝ) :
    (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) = v ⬝ᵥ v := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hU', one_mulVec, dotProduct_comm]

private lemma sum_sq_eq (w : Fin 3 → ℝ) : w ⬝ᵥ w = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  simp [dotProduct, Fin.sum_univ_three, sq]

private lemma spec_q {A : Matrix (Fin 3) (Fin 3) ℝ} {μ : Fin 3 → ℝ} {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hAU : A = U * diagonal μ * Uᵀ) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (A *ᵥ v) = μ 0 * (Uᵀ *ᵥ v) 0 ^ 2 + μ 1 * (Uᵀ *ᵥ v) 1 ^ 2 + μ 2 * (Uᵀ *ᵥ v) 2 ^ 2 := by
  rw [hAU, spec_qf, Fin.sum_univ_three]

private lemma spec_n {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : Uᵀ * U = 1) (v : Fin 3 → ℝ) :
    v ⬝ᵥ v = (Uᵀ *ᵥ v) 0 ^ 2 + (Uᵀ *ᵥ v) 1 ^ 2 + (Uᵀ *ᵥ v) 2 ^ 2 := by
  rw [← spec_norm hU, sum_sq_eq]

private lemma spec_nu (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsSymm) :
    ∃ (μ : Fin 3 → ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ), Antitone μ ∧ Uᵀ * U = 1 ∧
      A = U * diagonal μ * Uᵀ ∧ numax A = μ 0 ∧ numin A = μ 2 ∧ numid A = μ 1 := by
  obtain ⟨μ, U, hμ, hU, hAU⟩ := spectral3 A hA
  have h01 : μ 1 ≤ μ 0 := hμ (by decide)
  have h12 : μ 2 ≤ μ 1 := hμ (by decide)
  have hq := spec_q hAU
  have hn := spec_n hU
  have hcol : ∀ j, ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ Uᵀ *ᵥ v = Pi.single j 1 := fun j => by
    refine ⟨U *ᵥ Pi.single j 1, ?_, ?_⟩
    · rw [← spec_norm hU, mulVec_mulVec, hU, one_mulVec]; simp [dotProduct, Pi.single_apply]
    · rw [mulVec_mulVec, hU, one_mulVec]
  have hmax : numax A = μ 0 := by
    apply le_antisymm
    · refine numax_le_of A _ fun v hv => ?_
      rw [hq]; have := hn v; rw [hv] at this
      have e := congrArg (μ 0 * ·) this
      simp only [mul_one] at e
      nlinarith [mul_nonneg (sub_nonneg.2 h01) (sq_nonneg ((Uᵀ *ᵥ v) 1)),
        mul_nonneg (sub_nonneg.2 (h12.trans h01)) (sq_nonneg ((Uᵀ *ᵥ v) 2))]
    · obtain ⟨v, hv, hw⟩ := hcol 0
      have := le_numax A hv
      rw [hq, hw] at this
      simpa using this
  have hmin : numin A = μ 2 := by
    apply le_antisymm
    · obtain ⟨v, hv, hw⟩ := hcol 2
      have := numin_le A hv
      rw [hq, hw] at this
      simpa using this
    · refine le_numin_of A _ fun v hv => ?_
      rw [hq]; have := hn v; rw [hv] at this
      have e := congrArg (μ 2 * ·) this
      simp only [mul_one] at e
      nlinarith [mul_nonneg (sub_nonneg.2 h12) (sq_nonneg ((Uᵀ *ᵥ v) 1)),
        mul_nonneg (sub_nonneg.2 (h12.trans h01)) (sq_nonneg ((Uᵀ *ᵥ v) 0))]
  have htr : A.trace = μ 0 + μ 1 + μ 2 := by
    have : A.trace = (diagonal μ).trace := by
      rw [hAU, trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    rw [this, trace_diagonal, Fin.sum_univ_three]
  refine ⟨μ, U, hμ, hU, hAU, hmax, hmin, ?_⟩
  unfold numid; rw [htr, hmax, hmin]; ring

theorem nuOrder : NuOrder := by
  intro N hN
  obtain ⟨μ, U, hμ, -, -, h0, h2, h1⟩ := spec_nu N hN
  rw [h0, h1, h2]
  exact ⟨hμ (by decide), hμ (by decide)⟩


theorem weylMono : WeylMono := by
  intro A B hA hB hAB
  obtain ⟨μ, U, hμ, hU, hAU, hmaxA, hminA, hidA⟩ := spec_nu A hA
  obtain ⟨ν, V, hν, hV, hBV, hmaxB, hminB, hidB⟩ := spec_nu B hB
  refine ⟨numax_mono hAB, ?_, numin_mono hAB⟩
  rw [hidA, hidB]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![fun j => U j 2, fun j => V j 0, 0]
  have hdet : M.det = 0 := det_eq_zero_of_row_eq_zero 2 (by intro j; simp [M])
  obtain ⟨v, hv0, hMv⟩ := exists_mulVec_eq_zero_iff.2 hdet
  have h2 : (Uᵀ *ᵥ v) 2 = 0 := by
    have := congrFun hMv 0
    simpa [M, mulVec, dotProduct] using this
  have h0 : (Vᵀ *ᵥ v) 0 = 0 := by
    have := congrFun hMv 1
    simpa [M, mulVec, dotProduct] using this
  have hvv : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (dotProduct_self_star_nonneg v)
      (fun h => hv0 (dotProduct_self_eq_zero.1 h.symm))
  have hu := spec_n hU v
  have hq := spec_q hAU v
  have hn := spec_n hV v
  have hq' := spec_q hBV v
  have h01 : μ 1 ≤ μ 0 := hμ (by decide)
  have hν12 : ν 2 ≤ ν 1 := hν (by decide)
  rw [h2] at hu hq
  rw [h0] at hn hq'
  have hle := hAB v
  have ea := congrArg (μ 1 * ·) hu
  have eb := congrArg (ν 1 * ·) hn
  have e1 : μ 1 * (v ⬝ᵥ v) ≤ ν 1 * (v ⬝ᵥ v) := by
    nlinarith [mul_nonneg (sub_nonneg.2 h01) (sq_nonneg ((Uᵀ *ᵥ v) 0)),
      mul_nonneg (sub_nonneg.2 hν12) (sq_nonneg ((Vᵀ *ᵥ v) 2))]
  exact le_of_mul_le_mul_right e1 hvv

private lemma qf_diag (a b c : ℝ) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (diagonal ![a, b, c] *ᵥ v) = a * v 0 ^ 2 + b * v 1 ^ 2 + c * v 2 ^ 2 := by
  simp [dotProduct, mulVec_diagonal, Fin.sum_univ_three, sq]
  ring

private lemma numid_diag (a b c : ℝ) (hab : b ≤ a) (hbc : c ≤ b) :
    numax (diagonal ![a, b, c]) = a ∧ numin (diagonal ![a, b, c]) = c ∧
      numid (diagonal ![a, b, c]) = b := by
  have hmax : numax (diagonal ![a, b, c]) = a := by
    apply le_antisymm
    · refine numax_le_of _ _ fun v hv => ?_
      rw [qf_diag]; rw [sum_sq_eq] at hv
      have e := congrArg (a * ·) hv
      simp only [mul_one] at e
      nlinarith [mul_nonneg (sub_nonneg.2 hab) (sq_nonneg (v 1)),
        mul_nonneg (sub_nonneg.2 (hbc.trans hab)) (sq_nonneg (v 2))]
    · have := le_numax (diagonal ![a, b, c]) (v := ![1, 0, 0]) (by simp [dotProduct, Fin.sum_univ_three])
      rw [qf_diag] at this; simpa using this
  have hmin : numin (diagonal ![a, b, c]) = c := by
    apply le_antisymm
    · have := numin_le (diagonal ![a, b, c]) (v := ![0, 0, 1]) (by simp [dotProduct, Fin.sum_univ_three])
      rw [qf_diag] at this; simpa using this
    · refine le_numin_of _ _ fun v hv => ?_
      rw [qf_diag]; rw [sum_sq_eq] at hv
      have e := congrArg (c * ·) hv
      simp only [mul_one] at e
      nlinarith [mul_nonneg (sub_nonneg.2 hbc) (sq_nonneg (v 1)),
        mul_nonneg (sub_nonneg.2 (hbc.trans hab)) (sq_nonneg (v 0))]
  refine ⟨hmax, hmin, ?_⟩
  unfold numid
  rw [hmax, hmin]
  simp [trace_diagonal, Fin.sum_univ_three]
  ring

/-! ### The decoupled matrix -/

private lemma decN_symm (l₁ l₂ s : ℝ) (W : Matrix (Fin 3) (Fin 2) ℝ) :
    (decN l₁ l₂ s W).IsSymm := by
  simp [Matrix.IsSymm, decN, transpose_add, transpose_smul, transpose_mul, diagonal_transpose]

private lemma qf_gram {m k : Type*} [Fintype m] [Fintype k] (Y : Matrix m k ℝ) (v : m → ℝ) :
    v ⬝ᵥ ((Y * Yᵀ) *ᵥ v) = (Yᵀ *ᵥ v) ⬝ᵥ (Yᵀ *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

private lemma decN_qf (l₁ l₂ s : ℝ) (W : Matrix (Fin 3) (Fin 2) ℝ) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (decN l₁ l₂ s W *ᵥ v) = l₁ * v 0 ^ 2 + l₂ * v 1 ^ 2 +
      s * (((decY l₁ l₂ W)ᵀ *ᵥ v) ⬝ᵥ ((decY l₁ l₂ W)ᵀ *ᵥ v)) := by
  have := qf_diag l₁ l₂ 0 v
  unfold decN
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, qf_gram, this, smul_eq_mul]
  ring

private lemma gram_nonneg {m k : Type*} [Fintype m] [Fintype k] (Y : Matrix m k ℝ) (v : m → ℝ) :
    0 ≤ (Yᵀ *ᵥ v) ⬝ᵥ (Yᵀ *ᵥ v) := dotProduct_self_star_nonneg _

private lemma gram_le (W : Matrix (Fin 3) (Fin 2) ℝ) (hW : LoewnerLe (W * Wᵀ) 1)
    (d v : Fin 3 → ℝ) :
    ((diagonal d * W)ᵀ *ᵥ v) ⬝ᵥ ((diagonal d * W)ᵀ *ᵥ v) ≤
      (d 0 * v 0) ^ 2 + (d 1 * v 1) ^ 2 + (d 2 * v 2) ^ 2 := by
  have h1 : (diagonal d * W)ᵀ *ᵥ v = Wᵀ *ᵥ (diagonal d *ᵥ v) := by
    rw [transpose_mul, diagonal_transpose, mulVec_mulVec]
  rw [h1, ← qf_gram]
  have := hW (diagonal d *ᵥ v)
  rw [one_mulVec, sum_sq_eq] at *
  simpa [mulVec_diagonal, sum_sq_eq] using this

private lemma gram_dec {l₁ l₂ : ℝ} (W : Matrix (Fin 3) (Fin 2) ℝ) (hW : LoewnerLe (W * Wᵀ) 1)
    (hl1 : l₁ ≤ 1) (hl2 : l₂ ≤ 1) (v : Fin 3 → ℝ) :
    ((decY l₁ l₂ W)ᵀ *ᵥ v) ⬝ᵥ ((decY l₁ l₂ W)ᵀ *ᵥ v) ≤
      (1 - l₁) * v 0 ^ 2 + (1 - l₂) * v 1 ^ 2 + v 2 ^ 2 := by
  have := gram_le W hW ![√(1 - l₁), √(1 - l₂), 1] v
  simp only [mul_pow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Real.sq_sqrt (sub_nonneg.2 hl1), Real.sq_sqrt (sub_nonneg.2 hl2)] at this
  simpa [decY] using this

private lemma unit0 : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by
  simp [dotProduct, Fin.sum_univ_three]

private lemma unit2 : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 := by
  simp [dotProduct, Fin.sum_univ_three]

private lemma row0_le {W : Matrix (Fin 3) (Fin 2) ℝ} (hW : LoewnerLe (W * Wᵀ) 1) :
    W 0 0 ^ 2 + W 0 1 ^ 2 ≤ 1 := by
  have := hW ![1, 0, 0]
  simp [mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.mul_apply] at this
  nlinarith [this]

private lemma decN_le_hi {l₁ l₂ s : ℝ} {W : Matrix (Fin 3) (Fin 2) ℝ} (h : DecHyp l₁ l₂ s W) :
    LoewnerLe (decN l₁ l₂ s W)
      (diagonal ![l₁ + s * (1 - l₁), l₂ + s * (1 - l₂), s]) := by
  obtain ⟨hl2, hl21, hl1, hs0, hs12, hW⟩ := h
  intro v
  rw [decN_qf, qf_diag]
  have := gram_dec W hW hl1 (hl21.trans hl1) v
  nlinarith [mul_le_mul_of_nonneg_left this hs0]

theorem e1 : E1 := by
  intro l₁ l₂ s W h
  have h' := h
  obtain ⟨hl2, hl21, hl1, hs0, hs12, hW⟩ := h
  have hs1 : s ≤ 1 := by linarith
  have hD := numid_diag (l₁ + s * (1 - l₁)) (l₂ + s * (1 - l₂)) s
    (by nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hl21)])
    (by nlinarith [mul_nonneg (sub_nonneg.2 hs1) hl2])
  have hw := weylMono _ _ (decN_symm l₁ l₂ s W) (isSymm_diagonal _) (decN_le_hi h')
  refine ⟨?_, ?_, ?_⟩
  · have := le_numax (decN l₁ l₂ s W) unit0
    rw [decN_qf] at this
    simp at this
    nlinarith [gram_nonneg (decY l₁ l₂ W) ![1, 0, 0]]
  · rw [← hD.1]; exact hw.1
  · rw [← hD.2.2]; exact hw.2.1

private lemma qf_diag2 (a b : ℝ) (u : Fin 2 → ℝ) :
    u ⬝ᵥ (diagonal ![a, b] *ᵥ u) = a * u 0 ^ 2 + b * u 1 ^ 2 := by
  simp [dotProduct, mulVec_diagonal, Fin.sum_univ_two, sq]
  ring

private lemma decT_qf (l₁ l₂ s : ℝ) (W : Matrix (Fin 3) (Fin 2) ℝ) (u : Fin 2 → ℝ) :
    u ⬝ᵥ (decT l₁ l₂ s W *ᵥ u) = l₂ * u 0 ^ 2 +
      s * (((decPt l₁ l₂ W)ᵀ *ᵥ u) ⬝ᵥ ((decPt l₁ l₂ W)ᵀ *ᵥ u)) := by
  have := qf_diag2 l₂ 0 u
  unfold decT
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, qf_gram, this, smul_eq_mul]
  ring

private lemma yT_embed (l₁ l₂ : ℝ) (W : Matrix (Fin 3) (Fin 2) ℝ) (u : Fin 2 → ℝ) :
    (decY l₁ l₂ W)ᵀ *ᵥ ![0, u 0, u 1] = (decPt l₁ l₂ W)ᵀ *ᵥ u := by
  ext k
  simp [mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, decPt]

theorem e2 : E2 := by
  intro l₁ l₂ s W h
  refine ⟨?_, ?_⟩
  · have := numin_le (decN l₁ l₂ s W) unit2
    rw [decN_qf] at this
    have hy : (decY l₁ l₂ W)ᵀ *ᵥ ![0, 0, 1] = ![W 2 0, W 2 1] := by
      ext k; fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_three, decY]
    rw [hy] at this
    simp [dotProduct, Fin.sum_univ_two] at this
    nlinarith [this]
  · refine le_rmin_of _ _ fun u hu => ?_
    have hv : (![0, u 0, u 1] : Fin 3 → ℝ) ⬝ᵥ ![0, u 0, u 1] = 1 := by
      simpa [dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] using hu
    have := numin_le (decN l₁ l₂ s W) hv
    rw [decN_qf, yT_embed, decT_qf] at *
    simpa using this

private lemma trN_eq {l₁ l₂ s : ℝ} (W : Matrix (Fin 3) (Fin 2) ℝ) (hl1 : l₁ ≤ 1) :
    (decN l₁ l₂ s W).trace = l₁ + (decT l₁ l₂ s W).trace +
      s * (1 - l₁) * (W 0 0 ^ 2 + W 0 1 ^ 2) := by
  have ha : √(1 - l₁) * √(1 - l₁) = 1 - l₁ := Real.mul_self_sqrt (by linarith)
  simp [trace_fin_three, trace_fin_two, decN, decT, decPt, decY, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_three, diagonal_apply]
  linear_combination (s * (W 0 0 ^ 2 + W 0 1 ^ 2)) * ha

theorem e3 : E3 := by
  intro l₁ l₂ s W h
  have h' := h
  obtain ⟨hl2, hl21, hl1, hs0, hs12, hW⟩ := h
  obtain ⟨hlo, hhi, -⟩ := e1 l₁ l₂ s W h'
  have hq := row0_le hW
  have hq0 : 0 ≤ W 0 0 ^ 2 + W 0 1 ^ 2 := by positivity
  have hc : 0 ≤ s * (1 - l₁) := mul_nonneg hs0 (sub_nonneg.2 hl1)
  have htr := trN_eq (s := s) (l₂ := l₂) W hl1
  unfold numid
  constructor
  · nlinarith [mul_nonneg hc hq0]
  · nlinarith [mul_le_mul_of_nonneg_left hq hc]

/-! ### (E4) -/

private lemma rank_sc {δ : ℝ} (hδ : 0 < δ) (α β : ℝ) :
    (1 - δ) * α ^ 2 + (1 - 1 / δ) * β ^ 2 ≤ (α + β) ^ 2 := by
  have h : (α + β) ^ 2 - ((1 - δ) * α ^ 2 + (1 - 1 / δ) * β ^ 2) = (δ * α + β) ^ 2 / δ := by
    field_simp
    ring
  nlinarith [div_nonneg (sq_nonneg (δ * α + β)) hδ.le]

theorem e4RankOne : E4RankOne := by
  intro n u v δ hδ0 hδ1 z
  have key : ∀ a : Fin n → ℝ, z ⬝ᵥ (vecMulVec a a *ᵥ z) = (a ⬝ᵥ z) ^ 2 := by
    intro a
    rw [vecMulVec_mulVec]
    simp [dotProduct_comm, sq]
  rw [add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul,
    key, key, key, add_dotProduct, smul_eq_mul, smul_eq_mul]
  exact rank_sc hδ0 _ _

private lemma yT_apply (Y : Matrix (Fin 3) (Fin 2) ℝ) (v : Fin 3 → ℝ) (k : Fin 2) :
    (Yᵀ *ᵥ v) k = Y 0 k * v 0 + Y 1 k * v 1 + Y 2 k * v 2 := by
  simp [mulVec, dotProduct, Fin.sum_univ_three]

private lemma pT_apply (l₁ l₂ : ℝ) (W : Matrix (Fin 3) (Fin 2) ℝ) (u : Fin 2 → ℝ) (k : Fin 2) :
    ((decPt l₁ l₂ W)ᵀ *ᵥ u) k = decY l₁ l₂ W 1 k * u 0 + decY l₁ l₂ W 2 k * u 1 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two, decPt]

private lemma dot2 (x : Fin 2 → ℝ) : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 := by
  simp [dotProduct, Fin.sum_univ_two, sq]

private lemma row0_Y {l₁ l₂ : ℝ} {W : Matrix (Fin 3) (Fin 2) ℝ} (hW : LoewnerLe (W * Wᵀ) 1)
    (hl1 : l₁ ≤ 1) :
    decY l₁ l₂ W 0 0 ^ 2 + decY l₁ l₂ W 0 1 ^ 2 ≤ 1 - l₁ := by
  have h := row0_le hW
  have h0 : 0 ≤ 1 - l₁ := sub_nonneg.2 hl1
  simp only [decY, diagonal_mul, Matrix.cons_val_zero, mul_pow, Real.sq_sqrt h0]
  nlinarith [mul_le_mul_of_nonneg_left h h0]

private lemma e4_core {s δ l₁ l₂ r m : ℝ} (Y : Matrix (Fin 3) (Fin 2) ℝ) (v : Fin 3 → ℝ)
    (hδ0 : 0 < δ) (hs0 : 0 ≤ s) (hinv : 0 ≤ 1 / δ - 1)
    (hrow : Y 0 0 ^ 2 + Y 0 1 ^ 2 ≤ 1 - l₁)
    (hrm : r * (v 1 ^ 2 + v 2 ^ 2) ≤ l₂ * v 1 ^ 2 + s * (1 - δ) *
      ((Y 1 0 * v 1 + Y 2 0 * v 2) ^ 2 + (Y 1 1 * v 1 + Y 2 1 * v 2) ^ 2))
    (hv' : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1)
    (hm1 : m ≤ l₁ - s * (1 - l₁) * (1 / δ - 1)) (hm2 : m ≤ r) :
    m ≤ l₁ * v 0 ^ 2 + l₂ * v 1 ^ 2 +
      s * ((Y 0 0 * v 0 + Y 1 0 * v 1 + Y 2 0 * v 2) ^ 2 +
        (Y 0 1 * v 0 + Y 1 1 * v 1 + Y 2 1 * v 2) ^ 2) := by
  have hα : (Y 0 0 * v 0) ^ 2 + (Y 0 1 * v 0) ^ 2 ≤ (1 - l₁) * v 0 ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hrow (sq_nonneg (v 0))]
  have hk0 := rank_sc hδ0 (Y 1 0 * v 1 + Y 2 0 * v 2) (Y 0 0 * v 0)
  have hk1 := rank_sc hδ0 (Y 1 1 * v 1 + Y 2 1 * v 2) (Y 0 1 * v 0)
  have hS : (1 - δ) * ((Y 1 0 * v 1 + Y 2 0 * v 2) ^ 2 + (Y 1 1 * v 1 + Y 2 1 * v 2) ^ 2) -
      (1 / δ - 1) * ((1 - l₁) * v 0 ^ 2) ≤
      (Y 0 0 * v 0 + Y 1 0 * v 1 + Y 2 0 * v 2) ^ 2 +
        (Y 0 1 * v 0 + Y 1 1 * v 1 + Y 2 1 * v 2) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hα hinv]
  have hsS := mul_le_mul_of_nonneg_left hS hs0
  have p1 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg (v 0))
  have p2 := mul_le_mul_of_nonneg_right hm2 (add_nonneg (sq_nonneg (v 1)) (sq_nonneg (v 2)))
  have e : m = m * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by rw [hv', mul_one]
  nlinarith [p1, p2, hsS, hrm, e]

theorem e4 : E4 := by
  intro l₁ l₂ s W δ lstar h hδ0 hδ1
  obtain ⟨hl2, hl21, hl1, hs0, hs12, hW⟩ := h
  have hinv : 0 ≤ 1 / δ - 1 := by
    rw [sub_nonneg, le_div_iff₀ hδ0]; linarith
  refine ⟨?_, ?_⟩
  · refine le_numin_of _ _ fun v hv => ?_
    have hrow := row0_Y (l₂ := l₂) hW hl1
    have hN : v ⬝ᵥ (decN l₁ l₂ s W *ᵥ v) = l₁ * v 0 ^ 2 + l₂ * v 1 ^ 2 +
        s * ((decY l₁ l₂ W 0 0 * v 0 + decY l₁ l₂ W 1 0 * v 1 + decY l₁ l₂ W 2 0 * v 2) ^ 2 +
          (decY l₁ l₂ W 0 1 * v 0 + decY l₁ l₂ W 1 1 * v 1 + decY l₁ l₂ W 2 1 * v 2) ^ 2) := by
      rw [decN_qf, dot2, yT_apply, yT_apply]
    have hT : (![v 1, v 2] : Fin 2 → ℝ) ⬝ᵥ (decT l₁ l₂ (s * (1 - δ)) W *ᵥ ![v 1, v 2]) =
        l₂ * v 1 ^ 2 + s * (1 - δ) * ((decY l₁ l₂ W 1 0 * v 1 + decY l₁ l₂ W 2 0 * v 2) ^ 2 +
          (decY l₁ l₂ W 1 1 * v 1 + decY l₁ l₂ W 2 1 * v 2) ^ 2) := by
      rw [decT_qf, dot2, pT_apply, pT_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hrm := rmin_mul_le (decT l₁ l₂ (s * (1 - δ)) W) ![v 1, v 2]
    rw [hT, dot2] at hrm
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hrm
    have hv' : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by rw [← sum_sq_eq]; exact hv
    rw [hN]
    exact e4_core (decY l₁ l₂ W) v hδ0 hs0 hinv hrow hrm hv' (min_le_left _ _) (min_le_right _ _)
  · intro hl
    have h3 : s * ((1 - l₁) * (1 / δ - 1)) ≤ 1 / 2 * ((1 - l₁) * (1 / δ - 1)) :=
      mul_le_mul_of_nonneg_right hs12 (mul_nonneg (sub_nonneg.2 hl1) hinv)
    have h4 : (1 - l₁) * (1 / δ - 1) ≤ (1 - lstar) * (1 / δ - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hinv
    nlinarith

/-! ### (E5) -/

theorem e5 : E5 := by
  intro T hT hP ha
  have h10 : T 1 0 = T 0 1 := by
    have := congrFun (congrFun hT 0) 1
    simpa using this
  have hqf : ∀ x : Fin 2 → ℝ, x ⬝ᵥ (T *ᵥ x) = T 0 0 * x 0 ^ 2 + 2 * T 0 1 * x 0 * x 1 +
      T 1 1 * x 1 ^ 2 := by
    intro x
    simp [mulVec, dotProduct, Fin.sum_univ_two, h10]
    ring
  have hpsd : ∀ x : Fin 2 → ℝ, 0 ≤ T 0 0 * x 0 ^ 2 + 2 * T 0 1 * x 0 * x 1 + T 1 1 * x 1 ^ 2 :=
    fun x => by rw [← hqf]; simpa using hP x
  have hc : 0 ≤ T 1 1 := by simpa using hpsd ![0, 1]
  have hdet : 0 ≤ T.det := by
    have := hpsd ![-T 0 1, T 0 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [det_fin_two, h10]
    by_contra hneg
    replace hneg := not_le.1 hneg
    nlinarith [mul_pos ha (neg_pos.2 hneg)]
  have htr : 0 < T.trace := by rw [trace_fin_two]; linarith
  have hlow : T.det / T.trace ≤ rmin T := by
    refine le_rmin_of _ _ fun x hx => ?_
    rw [div_le_iff₀ htr, hqf, trace_fin_two, det_fin_two, h10]
    have hx' : x 0 ^ 2 + x 1 ^ 2 = 1 := by rw [← dot2]; exact hx
    have e := congrArg ((T 0 0 * T 1 1 - T 0 1 * T 0 1) * ·) hx'
    nlinarith [sq_nonneg (T 0 0 * x 0 + T 0 1 * x 1), sq_nonneg (T 0 1 * x 0 + T 1 1 * x 1)]
  refine ⟨hlow, ?_⟩
  have hr0 : 0 ≤ rmin T := (div_nonneg hdet htr.le).trans hlow
  have hz := rmin_mul_le T ![-T 0 1, T 0 0]
  rw [hqf, dot2] at hz
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hz
  rw [le_div_iff₀ ha]
  have hd : T.det = T 0 0 * T 1 1 - T 0 1 * T 0 1 := by rw [det_fin_two, h10]
  have : T 0 0 * (rmin T * T 0 0) ≤ T 0 0 * T.det := by
    rw [hd]; nlinarith [mul_nonneg hr0 (sq_nonneg (T 0 1))]
  exact le_of_mul_le_mul_left this ha

theorem e5Det : E5Det := by
  intro l₁ l₂ s W hl2
  have ha : √(1 - l₂) * √(1 - l₂) = 1 - l₂ := Real.mul_self_sqrt (by linarith)
  simp [det_fin_two, decT, decPt, decY, Matrix.mul_apply, Fin.sum_univ_two,
    diagonal_apply]
  linear_combination (s ^ 2 * (W 1 0 * W 2 1 - W 1 1 * W 2 0) ^ 2) * ha

/-! ### (E6) -/

private lemma Nmat_qf (X : Matrix (Fin 3) (Fin 6) ℝ) (s : ℝ) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (Nmat X s *ᵥ v) = ∑ j, (Xᵀ *ᵥ v) j * (![s, s, 1, 1, 0, 0] j * (Xᵀ *ᵥ v) j) := by
  unfold Nmat
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]

theorem e6Sy : E6Sy := by
  intro X s hX hs0 hs12
  have hsym : (Nmat X s).IsSymm := by
    simp [Matrix.IsSymm, Nmat, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
  obtain ⟨h32, h21⟩ := nuOrder _ hsym
  have hd : ∀ j, 0 ≤ (![s, s, 1, 1, 0, 0] : Fin 6 → ℝ) j ∧ (![s, s, 1, 1, 0, 0] : Fin 6 → ℝ) j ≤ 1 := by
    intro j; fin_cases j <;> simp <;> constructor <;> linarith
  have hq : ∀ v : Fin 3 → ℝ, 0 ≤ v ⬝ᵥ (Nmat X s *ᵥ v) ∧ v ⬝ᵥ (Nmat X s *ᵥ v) ≤ v ⬝ᵥ v := by
    intro v
    have hvv : v ⬝ᵥ v = ∑ j, (Xᵀ *ᵥ v) j * (Xᵀ *ᵥ v) j := by
      have := qf_gram X v
      rw [hX, one_mulVec] at this
      rw [this]; rfl
    rw [Nmat_qf, hvv]
    constructor
    · exact Finset.sum_nonneg fun j _ => by
        have := (hd j).1
        nlinarith [sq_nonneg ((Xᵀ *ᵥ v) j)]
    · refine Finset.sum_le_sum fun j _ => ?_
      have := (hd j).2
      have := (hd j).1
      nlinarith [sq_nonneg ((Xᵀ *ᵥ v) j)]
  have hmax : numax (Nmat X s) ≤ 1 := numax_le_of _ _ fun v hv => by
    have := (hq v).2; linarith
  have hmin : 0 ≤ numin (Nmat X s) := le_numin_of _ _ fun v hv => (hq v).1
  unfold sy gap
  split_ifs with hg
  · have : numid (Nmat X s) - numin (Nmat X s) ≤ 0 := by
      linarith
    exact (min_le_left _ _).trans this
  · have hgpos : 0 < numax (Nmat X s) - numin (Nmat X s) := by
      rcases lt_or_eq_of_le (sub_nonneg.2 (h32.trans h21)) with h | h
      · exact h
      · exact absurd h.symm hg
    rw [min_comm, le_div_iff₀ hgpos]
    have hm : 0 ≤ min (numax (Nmat X s) - numid (Nmat X s)) (numid (Nmat X s) - numin (Nmat X s)) :=
      le_min (by linarith) (by linarith)
    nlinarith

theorem e6Exp : E6Exp := by
  intro a b k hg
  have h1 : 1 - a - b ≤ exp (1 - a - b - 1) := by
    have := Real.add_one_le_exp (1 - a - b - 1)
    linarith
  calc (1 - a - b) ^ (2 * k) ≤ (exp (1 - a - b - 1)) ^ (2 * k) := pow_le_pow_left₀ hg h1 _
    _ = exp (-(2 * k) * a - 2 * k * b) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring

end NewEigenvalues
