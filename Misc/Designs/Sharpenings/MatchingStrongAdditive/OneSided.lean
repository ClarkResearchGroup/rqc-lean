import Designs.Strong.Relative.FromTwoDesigns.TraceBound
import Designs.Weak.Relative.HigherMoments.TwoCopyControl.Schedules
import Misc.Designs.Sharpenings.MatchingStrongAdditive.PartialTranspose
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.Proof

/-!
# The sectors with copies of only one kind

For `p` copies of `U` alone, or of `Ū` alone, the weak designs with additive error (`addMatchingSharp`) need only `log n/(2
log (1/r)) + C` layers. The sector of `Ū` is the complex conjugate of the one of `U`.
-/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace StrongKDesign.MatchAdd

open StrongDesign MatchWeak
open ApproxDesign (moment scheduleLaw)

/-! ## The sector `(p, 0)` -/

/-- The averaged channel of random matchings is the average over the random schedule. -/
theorem matchOut_eq_schedCE {n q : ℕ} (p p' : ℕ) (α : Type) [Fintype α] [DecidableEq α] (T : ℕ)
    (X : SecOp n q p p' α) : matchOut p p' α n T X = schedCE p p' α (matchingSchedule n T) X := by
  rw [matchOut_apply, schedCE_apply]
  change _ = ∑ σ : Fin T → Equiv.Perm (Fin n),
    (((Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹ : ℝ) : ℂ) • chanList p p' α (matchSched σ) X
  exact Finset.sum_congr rfl fun σ _ => (Complex.coe_smul _ _).symm

/-- The difference to the Haar average is Hermitian. -/
theorem isHermitian_matchOut_sub_haarCE {n q p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α] (T : ℕ)
    {ρ : SecOp n q p p' α} (hρ : ρ.PosSemidef) : (matchOut p p' α n T ρ - haarCE p p' α ρ).IsHermitian :=
  (posSemidef_matchOut p p' α T hρ).isHermitian.sub ((isCondExp_haarCE p p' α).posSemidef _ hρ).isHermitian

/-- The trace norm in the sector `(p, 0)` from the diamond norm for `p` parallel queries. -/
theorem traceNorm_fwd_of_diamondLe {n q p T : ℕ} (hq : 1 ≤ q) {ε : ℝ}
    (h : ApproxDesign.DiamondLe (ApproxDesign.scheduleLaw q (matchingSchedule n T)) (fun _ : Fin p => .fwd) ε)
    (α : Type) [Fintype α] [DecidableEq α] {ρ : SecOp n q p 0 α} (hρ : ρ ∈ Rqc.stateSet (PReg n q p 0 × α)) :
    ApproxDesign.traceNorm (matchOut p 0 α n T ρ - haarCE p 0 α ρ) ≤ ε := by
  have _ := hq
  have him : ρ.trace.im = 0 := ((Complex.le_def.mp hρ.1.trace_nonneg).2).symm
  have htr : ρ.trace = 1 := Complex.ext (by rw [hρ.2, Complex.one_re]) (by rw [him, Complex.one_im])
  have h2 := h α (ρ.submatrix (ApproxDesign.fwdEquiv n q p α) (ApproxDesign.fwdEquiv n q p α)) (hρ.1.submatrix _)
    ((Rqc.trace_submatrix_equiv _ _).trans htr)
  change ApproxDesign.traceNorm (moment (scheduleLaw q (matchingSchedule n T)) p _ - moment (haar (Reg n q)) p _) ≤ ε at h2
  rw [moment_submatrix_fwdEquiv, moment_submatrix_fwdEquiv, groupTwirl_scheduleLaw_parRepA, ← matchOut_eq_schedCE] at h2
  exact (traceNorm_le_submatrix (ApproxDesign.fwdEquiv n q p α) (isHermitian_matchOut_sub_haarCE T hρ.1)).trans h2

/-! ## The transposition from the sector `(0, p)` to the sector `(p, 0)` -/

/-- A Hermitian matrix has at most the trace norm of its transpose. -/
theorem traceNorm_le_transpose {m : Type} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    ApproxDesign.traceNorm A ≤ ApproxDesign.traceNorm Aᵀ := by
  obtain ⟨S, hS, hS1, h⟩ := ApproxDesign.exists_sign_eq_traceNorm hA
  have h1 : (Aᵀ).IsHermitian := by
    show (Aᴴ)ᵀ = Aᵀ
    rw [hA.eq]
  have h2 : (Sᵀ)ᴴ = Sᵀ := by
    show (Sᴴ)ᵀ = Sᵀ
    rw [hS]
  have h3 : Sᵀ * Sᵀ = 1 := by rw [← Matrix.transpose_mul, hS1, Matrix.transpose_one]
  have h4 := re_trace_sign_mul_le h1 h2 h3
  rwa [← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm, h] at h4

/-- The transpose of a twirl is the twirl over the complex conjugate representation. -/
theorem groupTwirl_transpose_submatrix {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] (μ : MeasureTheory.Measure G) [MeasureTheory.IsProbabilityMeasure μ] {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) {π : G →ₜ* Matrix.unitaryGroup ι ℂ}
    {σ : G →ₜ* Matrix.unitaryGroup κ ℂ}
    (h : ∀ g, (σ g : Matrix κ κ ℂ) = (((π g : Matrix ι ι ℂ)ᴴ)ᵀ).submatrix e e) (X : Matrix ι ι ℂ) :
    Rqc.groupTwirl μ σ (Xᵀ.submatrix e e) = ((Rqc.groupTwirl μ π X)ᵀ).submatrix e e := by
  have key : ∀ g, (σ g : Matrix κ κ ℂ) * Xᵀ.submatrix e e * (σ g : Matrix κ κ ℂ)ᴴ =
      (((π g : Matrix ι ι ℂ) * X * (π g : Matrix ι ι ℂ)ᴴ)ᵀ).submatrix e e := by
    intro g
    have h2 : (((π g : Matrix ι ι ℂ)ᴴ)ᵀ)ᴴ = (π g : Matrix ι ι ℂ)ᵀ := by
      ext a b
      simp only [conjTranspose_apply, transpose_apply, star_star]
    rw [h g, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, h2, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.mul_assoc]
  rw [Rqc.groupTwirl_apply, Rqc.groupTwirl_apply]
  ext i j
  simp only [Rqc.mint, submatrix_apply, transpose_apply, of_apply, key]

/-- The sector `(p, 0)` read as the sector `(0, p)`. -/
def oneSidedSwap (n q p : ℕ) (α : Type) : PReg n q p 0 × α ≃ PReg n q 0 p × α where
  toFun z := ((z.1.2, z.1.1), z.2)
  invFun z := ((z.1.2, z.1.1), z.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The transposition, from the operators on the sector `(0, p)` to the ones on the sector `(p, 0)`. -/
def flipOp {n q p : ℕ} {α : Type} : SecOp n q 0 p α →ₗ[ℂ] SecOp n q p 0 α where
  toFun X := Xᵀ.submatrix (oneSidedSwap n q p α) (oneSidedSwap n q p α)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flipOp_apply {n q p : ℕ} {α : Type} (X : SecOp n q 0 p α) :
    flipOp X = Xᵀ.submatrix (oneSidedSwap n q p α) (oneSidedSwap n q p α) := rfl

section Flip

variable {n q p : ℕ} {α : Type} [Fintype α] [DecidableEq α]

theorem parRepA_oneSidedSwap (U : UG (Reg n q)) :
    (parRepA p 0 α U : Matrix (PReg n q p 0 × α) (PReg n q p 0 × α) ℂ) =
      (((parRepA 0 p α U : Matrix (PReg n q 0 p × α) (PReg n q 0 p × α) ℂ)ᴴ)ᵀ).submatrix
        (oneSidedSwap n q p α) (oneSidedSwap n q p α) := by
  ext ⟨⟨x, x'⟩, a⟩ ⟨⟨y, y'⟩, b⟩
  simp only [coe_parRepA, submatrix_apply, transpose_apply, conjTranspose_apply, kroneckerMap_apply, parRep, of_apply,
    oneSidedSwap, Equiv.coe_fn_mk, one_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one, one_mul, star_mul',
    star_prod, star_star]
  by_cases h : a = b
  · simp [h]
  · simp [h]

theorem gateCE_flipOp (e : Edge n) (X : SecOp n q 0 p α) : gateCE p 0 α e (flipOp X) = flipOp (gateCE 0 p α e X) := by
  rw [flipOp_apply, flipOp_apply]
  exact groupTwirl_transpose_submatrix (haar (Fin q × Fin q)) (oneSidedSwap n q p α)
    (π := (parRepA 0 p α).comp (gateRep e)) (σ := (parRepA p 0 α).comp (gateRep e))
    (fun u => parRepA_oneSidedSwap (gateRep e u)) X

theorem haarCE_flipOp (X : SecOp n q 0 p α) : haarCE p 0 α (flipOp X) = flipOp (haarCE 0 p α X) := by
  rw [flipOp_apply, flipOp_apply]
  exact groupTwirl_transpose_submatrix (haar (Reg n q)) (oneSidedSwap n q p α) (π := parRepA 0 p α)
    (σ := parRepA p 0 α) (fun U => parRepA_oneSidedSwap U) X

theorem chanList_flipOp (l : List (Edge n)) (X : SecOp n q 0 p α) :
    chanList p 0 α l (flipOp X) = flipOp (chanList 0 p α l X) := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih => rw [chanList_cons, chanList_cons, gateCE_flipOp, ih]

theorem matchOut_flipOp (T : ℕ) (X : SecOp n q 0 p α) :
    matchOut p 0 α n T (flipOp X) = flipOp (matchOut 0 p α n T X) := by
  rw [matchOut_apply, matchOut_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [LinearMap.map_smul_of_tower, chanList_flipOp]

omit [DecidableEq α] in
theorem flipOp_mem_stateSet {ρ : SecOp n q 0 p α} (hρ : ρ ∈ Rqc.stateSet (PReg n q 0 p × α)) :
    flipOp ρ ∈ Rqc.stateSet (PReg n q p 0 × α) := by
  refine ⟨hρ.1.transpose.submatrix (oneSidedSwap n q p α), ?_⟩
  rw [flipOp_apply, Rqc.trace_submatrix_equiv, Matrix.trace_transpose]
  exact hρ.2

end Flip

/-- The sector `(0, p)` from the sector `(p, 0)`. -/
theorem traceNorm_conj_of_fwd {n q p T : ℕ} (hq : 1 ≤ q) {ε : ℝ} (α : Type) [Fintype α] [DecidableEq α]
    (h : ∀ ρ : SecOp n q p 0 α, ρ ∈ Rqc.stateSet (PReg n q p 0 × α) →
      ApproxDesign.traceNorm (matchOut p 0 α n T ρ - haarCE p 0 α ρ) ≤ ε)
    {ρ : SecOp n q 0 p α} (hρ : ρ ∈ Rqc.stateSet (PReg n q 0 p × α)) :
    ApproxDesign.traceNorm (matchOut 0 p α n T ρ - haarCE 0 p α ρ) ≤ ε := by
  have _ := hq
  have h1 := h (flipOp ρ) (flipOp_mem_stateSet hρ)
  rw [matchOut_flipOp, haarCE_flipOp, ← map_sub] at h1
  have hH := isHermitian_matchOut_sub_haarCE T hρ.1
  exact ((traceNorm_le_transpose hH).trans (traceNorm_le_submatrix (oneSidedSwap n q p α) hH.transpose)).trans h1

/-- **Sectors with copies of one kind.** -/
theorem exists_traceNorm_oneSided {q : ℕ} (hq : 2 ≤ q) (p : ℕ) {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) : ∃ n₀ : ℕ,
    ∀ n T : ℕ, n₀ ≤ n → Even n → (1 + η) * (1 / (2 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) * Real.log n) ≤ T →
      ∀ (α : Type) [Fintype α] [DecidableEq α],
        (∀ ρ : SecOp n q p 0 α, ρ ∈ Rqc.stateSet (PReg n q p 0 × α) →
          ApproxDesign.traceNorm (matchOut p 0 α n T ρ - haarCE p 0 α ρ) ≤ θ) ∧
        ∀ ρ : SecOp n q 0 p α, ρ ∈ Rqc.stateSet (PReg n q 0 p × α) →
          ApproxDesign.traceNorm (matchOut 0 p α n T ρ - haarCE 0 p α ρ) ≤ θ := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq5 : (5 : ℝ) ≤ (q : ℝ) ^ 2 + 1 := by nlinarith only [hq']
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log (((q : ℝ) ^ 2 + 1) / 2) := ⟨_, rfl⟩
  have hL : 0 < L := by
    rw [hLdef]
    exact Real.log_pos (by linarith only [hq5])
  -- a rate a little larger than `2/(q² + 1)`
  have hη2 : 1 < 1 + η / 2 := by linarith only [hη]
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = L / (1 + η / 2) := ⟨_, rfl⟩
  have hl0 : 0 < l := by
    rw [hl]
    exact div_pos hL (by linarith only [hη])
  have hlL : l < L := by
    rw [hl]
    exact div_lt_self hL hη2
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.exp (-l) := ⟨_, rfl⟩
  have hr1 : r < 1 := by
    rw [hr]
    exact (Real.exp_lt_exp.2 (neg_lt_zero.2 hl0)).trans_eq Real.exp_zero
  have hrL : 2 / ((q : ℝ) ^ 2 + 1) < r := by
    have h1 : Real.exp (-L) = 2 / ((q : ℝ) ^ 2 + 1) := by
      rw [Real.exp_neg, hLdef, Real.exp_log (by linarith only [hq5]), inv_div]
    rw [← h1, hr]
    exact Real.exp_lt_exp.2 (neg_lt_neg hlL)
  have hlog : Real.log (1 / r) = l := by rw [hr, one_div, Real.log_inv, Real.log_exp, neg_neg]
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min θ 1 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact lt_min hθ one_pos
  have hε1 : ε ≤ 1 := by
    rw [hε]
    exact min_le_right _ _
  have hεθ : ε ≤ θ := by
    rw [hε]
    exact min_le_left _ _
  obtain ⟨C, n₁, h⟩ := addMatchingSharp q p r hq hrL hr1
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.log (1 / ε) / l + C := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = η / (4 * L) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  refine ⟨max n₁ ⌈Real.exp (M / c)⌉₊, fun n T hn he hT α _ _ => ?_⟩
  have h2 : M ≤ c * Real.log n := by
    have h1 : Real.exp (M / c) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
    have h3 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp, div_le_iff₀ hc0] at h3
    linarith only [h3]
  have hT' : (Real.log n / 2 + Real.log (1 / ε)) / Real.log (1 / r) + C ≤ T := by
    have e1 : (1 + η) * (1 / (2 * L) * Real.log n) = Real.log n / 2 / l + c * Real.log n := by
      rw [hl, hc, div_div_eq_mul_div]
      ring
    rw [← hLdef, e1] at hT
    rw [hlog, add_div]
    linarith only [hT, h2, hM]
  have hd := h n T ε ((le_max_left _ _).trans hn) he hε0 hε1 hT'
  have hf : ∀ ρ : SecOp n q p 0 α, ρ ∈ Rqc.stateSet (PReg n q p 0 × α) →
      ApproxDesign.traceNorm (matchOut p 0 α n T ρ - haarCE p 0 α ρ) ≤ θ := fun ρ hρ =>
    (traceNorm_fwd_of_diamondLe (by omega) hd α hρ).trans hεθ
  exact ⟨hf, fun ρ hρ => traceNorm_conj_of_fwd (by omega) α hf hρ⟩

end StrongKDesign.MatchAdd

end
