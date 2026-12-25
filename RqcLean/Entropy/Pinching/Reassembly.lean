import RqcLean.Channel.PolarIsometry
import RqcLean.Entropy.DPI
import RqcLean.Matrix.HilbertSchmidt.ConditionalExpectation
import RqcLean.Entropy.JensenShannon.Hellinger
import Mathlib.Data.Matrix.Block

/-!
# Reassembly of a state from its diagonal blocks

A block structure is a labelling `b : ι → κ` of the basis, with block projections `P_k = blockP b k`. Let `ρ` be a
state, `A = Σ_k P_k ρ P_k`, `E` a conditional expectation that fixes every `P_k` and kills the off-block operators of
the harmonic part `H`, and `Λ` a unital positive trace-preserving map that commutes with right multiplication by fixed
points of `E` and contracts `ker E` by `c` in squared Hilbert–Schmidt norm. If `H ρ = ρ` and
`tr (√A − √(E A))² ≤ δ²`, then every POVM has `Σ_o |tr M_o (Λρ − Eρ)| ≤ 2δ + √(c (|κ| − 1))` (**`tv_reassemble`**).

The proof writes `ρ = √A C √A` with `C ⪰ 0` and identity diagonal blocks, so that `C ≤ |κ|`; Uhlmann's
theorem is not needed.

Also here: `dualOf Λ`, the adjoint of a linear map for the trace pairing (`trace_dualOf_mul`, `posSemidef_dualOf`), and
`StrongKDesign.blockPinch_eq_blockDiagonal'`: on a direct sum the pinching keeps the diagonal blocks.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace Rqc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Hilbert–Schmidt tests -/

section HS

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq ι] [DecidableEq m] in
/-- Cauchy–Schwarz for the Hilbert–Schmidt pairing. -/
theorem abs_re_trace_conjTranspose_mul_le (A B : Matrix m ι ℂ) :
    |(Aᴴ * B).trace.re| ≤ Real.sqrt (Aᴴ * A).trace.re * Real.sqrt (Bᴴ * B).trace.re := by
  have hsq : ∀ A : Matrix m ι ℂ, (Aᴴ * A).trace.re = ∑ x : ι × m, ‖A x.2 x.1‖ ^ 2 := fun A => by
    rw [StrongKDesign.re_trace_conjTranspose_mul_eq_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re]
  have h1 : |(Aᴴ * B).trace.re| ≤ ∑ x : ι × m, ‖A x.2 x.1‖ * ‖B x.2 x.1‖ := by
    rw [StrongKDesign.re_trace_conjTranspose_mul_eq_sum, Fintype.sum_prod_type]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    rw [norm_mul, norm_star]
  rw [hsq, hsq]
  exact h1.trans (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)

/-- **A POVM tested on `X† Y`**: `Σ_o |tr M_o X† Y| ≤ ‖X‖₂ ‖Y‖₂`. -/
theorem sum_abs_povm_le {Ω : Type*} [Fintype Ω] (M : Ω → Matrix ι ι ℂ) (hM : ∀ o, (M o).PosSemidef)
    (hsum : ∑ o, M o = 1) (X Y : Matrix ι ι ℂ) :
    ∑ o, |(M o * (Xᴴ * Y)).trace.re| ≤
      Real.sqrt (Xᴴ * X).trace.re * Real.sqrt (Yᴴ * Y).trace.re := by
  have hR : ∀ o, (Rqc.msqrt (M o))ᴴ * Rqc.msqrt (M o) = M o := fun o => by
    rw [Rqc.msqrt_conjTranspose, Rqc.msqrt_mul_msqrt_of_posSemidef (hM o)]
  have htr : ∀ (o : Ω) (U V : Matrix ι ι ℂ),
      (M o * (Uᴴ * V)).trace = ((U * Rqc.msqrt (M o))ᴴ * (V * Rqc.msqrt (M o))).trace := fun o U V => by
    conv_lhs => rw [← hR o]
    rw [conjTranspose_mul, Rqc.msqrt_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hsumU : ∀ U : Matrix ι ι ℂ,
      ∑ o, ((U * Rqc.msqrt (M o))ᴴ * (U * Rqc.msqrt (M o))).trace.re = (Uᴴ * U).trace.re := fun U => by
    simp only [← htr, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hsum, Matrix.one_mul]
  have hnn : ∀ U : Matrix ι ι ℂ, 0 ≤ (Uᴴ * U).trace.re := fun U =>
    (Complex.le_def.mp (posSemidef_conjTranspose_mul_self U).trace_nonneg).1
  calc ∑ o, |(M o * (Xᴴ * Y)).trace.re|
      ≤ ∑ o, Real.sqrt ((X * Rqc.msqrt (M o))ᴴ * (X * Rqc.msqrt (M o))).trace.re *
          Real.sqrt ((Y * Rqc.msqrt (M o))ᴴ * (Y * Rqc.msqrt (M o))).trace.re :=
        Finset.sum_le_sum fun o _ => by rw [htr]; exact abs_re_trace_conjTranspose_mul_le _ _
    _ ≤ _ := by
        refine (Real.sum_sqrt_mul_sqrt_le _ (fun o => hnn _) (fun o => hnn _)).trans_eq ?_
        rw [hsumU, hsumU]

/-- `Σ_o |tr M_o (X†X − Y†Y)| ≤ ‖X + Y‖₂ ‖X − Y‖₂`. -/
theorem sum_abs_povm_sq_sub_le {Ω : Type*} [Fintype Ω] (M : Ω → Matrix ι ι ℂ) (hM : ∀ o, (M o).PosSemidef)
    (hsum : ∑ o, M o = 1) (X Y : Matrix ι ι ℂ) :
    ∑ o, |(M o * (Xᴴ * X)).trace.re - (M o * (Yᴴ * Y)).trace.re| ≤
      Real.sqrt ((X + Y)ᴴ * (X + Y)).trace.re * Real.sqrt ((X - Y)ᴴ * (X - Y)).trace.re := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun o _ => ?_)) (sum_abs_povm_le M hM hsum (X + Y) (X - Y))
  have hsw : (M o * (Yᴴ * X)).trace.re = (M o * (Xᴴ * Y)).trace.re := by
    have h : (M o * (Yᴴ * X))ᴴ = (Xᴴ * Y) * M o := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, (hM o).isHermitian.eq]
    have h2 := congrArg (fun Z : Matrix ι ι ℂ => Z.trace.re) h
    simp only [trace_conjTranspose, Complex.star_def, Complex.conj_re] at h2
    rw [h2, Matrix.trace_mul_comm]
  simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, trace_add, trace_sub,
    Complex.add_re, Complex.sub_re, hsw]
  ring

/-- The Heisenberg dual of `Λ`: `tr (dualOf Λ M · X) = tr (M · Λ X)`. -/
def dualOf (Λ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (M * Λ (single j i 1)).trace

theorem trace_dualOf_mul (Λ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (M X : Matrix ι ι ℂ) :
    (dualOf Λ M * X).trace = (M * Λ X).trace := by
  conv_rhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, Matrix.mul_sum, trace_sum]
  rw [Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : single j i (X j i) = X j i • single j i (1 : ℂ) := by rw [smul_single, smul_eq_mul, mul_one]
  rw [h, map_smul, Matrix.mul_smul, trace_smul, smul_eq_mul, mul_comm]
  rfl

theorem dualOf_sum {Ω : Type*} [Fintype Ω] (Λ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (M : Ω → Matrix ι ι ℂ) :
    ∑ o, dualOf Λ (M o) = dualOf Λ (∑ o, M o) := by
  ext i j
  simp only [dualOf, Matrix.sum_apply, of_apply, Matrix.sum_mul, trace_sum]

theorem dualOf_one {Λ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (htr : ∀ X, (Λ X).trace = X.trace) :
    dualOf Λ 1 = 1 := by
  refine Matrix.ext_iff_trace_mul_right.2 fun X => ?_
  rw [trace_dualOf_mul, Matrix.one_mul, Matrix.one_mul, htr]

theorem posSemidef_dualOf {Λ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hpos : ∀ X, X.PosSemidef → (Λ X).PosSemidef)
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) : (dualOf Λ M).PosSemidef := by
  have key : ∀ v : ι → ℂ, star v ⬝ᵥ (dualOf Λ M *ᵥ v) = (M * Λ (vecMulVec v (star v))).trace := fun v => by
    rw [← trace_dualOf_mul, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have hnn : ∀ v : ι → ℂ, 0 ≤ (M * Λ (vecMulVec v (star v))).trace := fun v => by
    have hY := hpos _ (posSemidef_vecMulVec_self_star v)
    have hR : (Rqc.msqrt M)ᴴ = Rqc.msqrt M := Rqc.msqrt_conjTranspose M
    have h := (hY.conjTranspose_mul_mul_same (Rqc.msqrt M)).trace_nonneg
    rwa [hR, Matrix.trace_mul_cycle, Rqc.msqrt_mul_msqrt_of_posSemidef hM] at h
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => by rw [key]; exact hnn v
  have hstar : ∀ X : Matrix ι ι ℂ, X.PosSemidef → star (M * Λ X).trace = (M * Λ X).trace := fun X hX => by
    rw [← trace_conjTranspose, conjTranspose_mul, (hpos X hX).isHermitian.eq, hM.isHermitian.eq,
      Matrix.trace_mul_comm]
  refine (isSymmetric_toEuclideanLin_iff.1 ?_)
  rw [LinearMap.isSymmetric_iff_inner_map_self_real]
  intro w
  set v : ι → ℂ := w.ofLp with hv
  have hw : inner ℂ (toEuclideanLin (dualOf Λ M) w) w = star (star v ⬝ᵥ (dualOf Λ M *ᵥ v)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [toLpLin_apply, ← hv]
    rw [star_dotProduct, star_star, dotProduct_comm]
  rw [hw, key, hstar _ (posSemidef_vecMulVec_self_star v)]
  exact hstar _ (posSemidef_vecMulVec_self_star v)

end HS

/-! ## Block projections -/

section Blocks

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : ι → κ)

/-- The projection onto the block `k`. -/
def blockP (k : κ) : Matrix ι ι ℂ := diagonal fun i => if b i = k then 1 else 0

omit [Fintype κ] in
omit [Fintype ι] in
theorem conjTranspose_blockP (k : κ) : (blockP b k)ᴴ = blockP b k := by
  rw [blockP, diagonal_conjTranspose]
  congr 1
  funext i
  simp only [Pi.star_apply]
  split_ifs <;> simp

omit [Fintype κ] in
theorem blockP_mul_blockP (j k : κ) : blockP b j * blockP b k = if j = k then blockP b k else 0 := by
  rw [blockP, blockP, diagonal_mul_diagonal]
  split_ifs with h
  · subst h
    congr 1
    funext i
    split_ifs <;> simp
  · rw [← diagonal_zero]
    congr 1
    funext i
    split_ifs with h1 h2 <;> simp_all

omit [Fintype ι] in
theorem sum_blockP : ∑ k, blockP b k = 1 := by
  ext i j
  rw [Matrix.sum_apply]
  by_cases h : i = j
  · subst h
    simp [blockP, one_apply]
  · simp [blockP, h]

/-- The pinching onto the block diagonal. -/
def blockPinch (X : Matrix ι ι ℂ) : Matrix ι ι ℂ := ∑ k, blockP b k * X * blockP b k

theorem blockP_mul_blockPinch (k : κ) (X : Matrix ι ι ℂ) :
    blockP b k * blockPinch b X = blockP b k * X * blockP b k := by
  rw [blockPinch, Matrix.mul_sum, Finset.sum_eq_single k]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, blockP_mul_blockP, ite_eq_left rfl]
  · intro j _ hj
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, blockP_mul_blockP, ite_eq_right hj.symm, Matrix.zero_mul,
      Matrix.zero_mul]
  · simp

theorem blockPinch_mul_blockP (k : κ) (X : Matrix ι ι ℂ) :
    blockPinch b X * blockP b k = blockP b k * X * blockP b k := by
  rw [blockPinch, Matrix.sum_mul, Finset.sum_eq_single k]
  · rw [Matrix.mul_assoc, blockP_mul_blockP, ite_eq_left rfl]
  · intro j _ hj
    rw [Matrix.mul_assoc, blockP_mul_blockP, ite_eq_right hj, Matrix.mul_zero]
  · simp

theorem commute_blockP_blockPinch (k : κ) (X : Matrix ι ι ℂ) : Commute (blockP b k) (blockPinch b X) := by
  show blockP b k * blockPinch b X = blockPinch b X * blockP b k
  rw [blockP_mul_blockPinch, blockPinch_mul_blockP]

/-- A matrix commuting with every block projection passes through the pinching. -/
theorem blockPinch_mul_mul {S T : Matrix ι ι ℂ} (hS : ∀ k, Commute (blockP b k) S)
    (hT : ∀ k, Commute (blockP b k) T) (X : Matrix ι ι ℂ) :
    blockPinch b (S * X * T) = S * blockPinch b X * T := by
  rw [blockPinch, blockPinch, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc blockP b k * (S * X * T) * blockP b k
      = (blockP b k * S) * X * (T * blockP b k) := by simp only [Matrix.mul_assoc]
    _ = S * (blockP b k * X * blockP b k) * T := by
      rw [(hS k).eq, ← (hT k).eq]; simp only [Matrix.mul_assoc]

theorem blockPinch_one : blockPinch b (1 : Matrix ι ι ℂ) = 1 := by
  simp only [blockPinch, Matrix.mul_one, blockP_mul_blockP, ite_true]
  exact sum_blockP b

theorem trace_blockPinch (X : Matrix ι ι ℂ) : (blockPinch b X).trace = X.trace := by
  rw [blockPinch, trace_sum]
  have h : ∀ k, (blockP b k * X * blockP b k).trace = (blockP b k * X).trace := fun k => by
    rw [Matrix.trace_mul_cycle, blockP_mul_blockP, ite_eq_left rfl]
  simp only [h, ← trace_sum, ← Matrix.sum_mul, sum_blockP, Matrix.one_mul]

omit [Fintype κ] in
theorem posSemidef_blockP_conj {X : Matrix ι ι ℂ} (hX : X.PosSemidef) (k : κ) :
    (blockP b k * X * blockP b k).PosSemidef := by
  have := hX.conjTranspose_mul_mul_same (blockP b k)
  rwa [conjTranspose_blockP] at this

theorem posSemidef_blockPinch {X : Matrix ι ι ℂ} (hX : X.PosSemidef) : (blockPinch b X).PosSemidef :=
  posSemidef_sum _ fun k _ => posSemidef_blockP_conj b hX k

/-- **`C ≤ |κ|`** for `C ⪰ 0` with identity diagonal blocks. -/
theorem posSemidef_card_sub {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (h1 : blockPinch b C = 1) :
    ((Fintype.card κ : ℂ) • (1 : Matrix ι ι ℂ) - C).PosSemidef := by
  have hsum : ∑ j, ∑ k, (blockP b j - blockP b k) * C * (blockP b j - blockP b k) =
      (2 : ℂ) • ((Fintype.card κ : ℂ) • (1 : Matrix ι ι ℂ) - C) := by
    have e : ∀ j k, (blockP b j - blockP b k) * C * (blockP b j - blockP b k) =
        blockP b j * C * blockP b j - blockP b j * C * blockP b k -
          (blockP b k * C * blockP b j - blockP b k * C * blockP b k) := fun j k => by
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
    have hA : ∑ j, ∑ k, blockP b j * C * blockP b k = C := by
      simp only [← Matrix.mul_sum, ← Matrix.sum_mul, sum_blockP, Matrix.mul_one, Matrix.one_mul]
    have hB : ∑ j : κ, ∑ k, blockP b k * C * blockP b j = C := by
      rw [Finset.sum_comm]; exact hA
    have hD : ∑ k, blockP b k * C * blockP b k = 1 := h1
    rw [hA, hB, hD, ← Finset.smul_sum, hD, ← Nat.cast_smul_eq_nsmul ℂ, two_smul]
    abel
  have hpsd : (∑ j, ∑ k, (blockP b j - blockP b k) * C * (blockP b j - blockP b k)).PosSemidef :=
    posSemidef_sum _ fun j _ => posSemidef_sum _ fun k _ => by
      have := hC.conjTranspose_mul_mul_same (blockP b j - blockP b k)
      rwa [conjTranspose_sub, conjTranspose_blockP, conjTranspose_blockP] at this
  rw [hsum] at hpsd
  have h := hpsd.smul (a := (2⁻¹ : ℂ)) (by rw [Complex.le_def]; norm_num)
  rwa [smul_smul, inv_mul_cancel₀ (two_ne_zero' ℂ), one_smul] at h

end Blocks

/-! ## The reassembly -/

/-- `h C − C² ⪰ 0` when `0 ≤ C ≤ h`. -/
theorem posSemidef_smul_sub_sq {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {h : ℕ}
    (hle : ((h : ℂ) • (1 : Matrix ι ι ℂ) - C).PosSemidef) : ((h : ℂ) • C - C * C).PosSemidef := by
  have hR : (Rqc.msqrt C)ᴴ = Rqc.msqrt C := Rqc.msqrt_conjTranspose C
  have hRR : Rqc.msqrt C * Rqc.msqrt C = C := Rqc.msqrt_mul_msqrt_of_posSemidef hC
  have := hle.conjTranspose_mul_mul_same (Rqc.msqrt C)
  rw [hR, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRR] at this
  have e : Rqc.msqrt C * C * Rqc.msqrt C = C * C := by
    calc Rqc.msqrt C * C * Rqc.msqrt C
        = (Rqc.msqrt C * Rqc.msqrt C) * (Rqc.msqrt C * Rqc.msqrt C) := by
          conv_lhs => enter [1, 2]; rw [← hRR]
          simp only [Matrix.mul_assoc]
      _ = C * C := by rw [hRR]
  rwa [e] at this

/-- **Reassembly from the diagonal blocks**: if `√A` and `√(E A)` are close, `A` the block-diagonal part of `ρ`, and `Λ`
contracts `ker E`, then `Λ ρ` and `E ρ` are close in total variation for every POVM. -/
theorem tv_reassemble {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [Fintype Ω] (b : ι → κ)
    {E Λ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : IsCondExp E) (hEP : ∀ k, E (blockP b k) = blockP b k)
    (hΛpos : ∀ X, X.PosSemidef → (Λ X).PosSemidef) (hΛtr : ∀ X, (Λ X).trace = X.trace) (hΛ1 : Λ 1 = 1)
    (hΛr : ∀ X F, E F = F → Λ (X * F) = Λ X * F) {c : ℝ} (hc0 : 0 ≤ c)
    (hcon : ∀ X, E X = 0 → StrongKDesign.hsN (Λ X) ≤ c * StrongKDesign.hsN X)
    {H : Matrix ι ι ℂ} (hHh : Hᴴ = H) (hHP : ∀ k, Commute (blockP b k) H)
    (hoff : ∀ X, H * X * H = X → blockPinch b X = 0 → E X = 0)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace.re = 1) (hHρ : H * ρ = ρ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hhell : ((Rqc.msqrt (blockPinch b ρ) - Rqc.msqrt (E (blockPinch b ρ))) ^ 2).trace.re ≤ δ ^ 2)
    (M : Ω → Matrix ι ι ℂ) (hM : ∀ o, (M o).PosSemidef) (hsum : ∑ o, M o = 1) :
    ∑ o, |(M o * Λ ρ).trace.re - (M o * E ρ).trace.re| ≤
      2 * δ + Real.sqrt (c * ((Fintype.card κ - 1 : ℕ) : ℝ)) := by
  set A := blockPinch b ρ with hAdef
  set τ := E A with hτdef
  set h := Fintype.card κ with hh
  have hρh : ρᴴ = ρ := hρ.isHermitian.eq
  have hρH : ρ * H = ρ := by
    have := congrArg conjTranspose hHρ
    rwa [conjTranspose_mul, hHh, hρh] at this
  have hHρH : H * ρ * H = ρ := by rw [hHρ, hρH]
  have hA : A.PosSemidef := posSemidef_blockPinch b hρ
  have hAh : Aᴴ = A := hA.isHermitian.eq
  have hAsa : IsSelfAdjoint A := hA.isHermitian
  have hτ : τ.PosSemidef := hE.posSemidef _ hA
  have htrA : A.trace = ρ.trace := trace_blockPinch b ρ
  have hHAH : H * A * H = A := by
    rw [hAdef, ← blockPinch_mul_mul b hHP hHP, hHρH]
  have htrρ : ρ.trace = 1 := by
    have him : ρ.trace.im = 0 := ((Complex.le_def.mp hρ.trace_nonneg).2).symm
    exact Complex.ext (by rw [htr, Complex.one_re]) (by rw [him, Complex.one_im])
  have htrτ : τ.trace = 1 := by rw [hτdef, hE.trace, htrA, htrρ]
  -- functions of `A`
  have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ A) := fun f => (Matrix.finite_real_spectrum).continuousOn f
  have hsp : ∀ x ∈ spectrum ℝ A, 0 ≤ x := fun x hx => by
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hA.eigenvalues_nonneg i
  set g : Matrix ι ι ℂ := cfc (fun x : ℝ => (Real.sqrt x)⁻¹) A with hg
  set Q : Matrix ι ι ℂ := cfc (fun x : ℝ => (Real.sqrt x)⁻¹ * Real.sqrt x) A with hQ
  set S : Matrix ι ι ℂ := Rqc.msqrt A with hS
  have hind : ∀ x ∈ spectrum ℝ A, ((Real.sqrt x)⁻¹ * Real.sqrt x = 0 ∧ x = 0) ∨
      (Real.sqrt x)⁻¹ * Real.sqrt x = 1 := fun x hx => by
    rcases (hsp x hx).eq_or_lt with h0 | h0
    · exact Or.inl ⟨by rw [← h0]; simp, h0.symm⟩
    · exact Or.inr (inv_mul_cancel₀ (Real.sqrt_pos.2 h0).ne')
  have hgS : g * S = Q := by
    rw [hg, hS, Rqc.msqrt, hQ, ← cfc_mul _ _ A (hcont _) (hcont _)]
  have hSg : S * g = Q := by
    rw [hg, hS, Rqc.msqrt, hQ, ← cfc_mul _ _ A (hcont _) (hcont _)]
    exact cfc_congr fun x _ => mul_comm _ _
  have hQQ : Q * Q = Q := by
    rw [hQ, ← cfc_mul _ _ A (hcont _) (hcont _)]
    refine cfc_congr fun x hx => ?_
    rcases hind x hx with ⟨h0, -⟩ | h1
    · simp [h0]
    · simp [h1]
  have hQA : Q * A = A := by
    conv_rhs => rw [← cfc_id' ℝ A hAsa]
    conv_lhs => arg 2; rw [← cfc_id' ℝ A hAsa]
    rw [hQ, ← cfc_mul _ _ A (hcont _) (hcont _)]
    refine cfc_congr fun x hx => ?_
    rcases hind x hx with ⟨-, h0⟩ | h1
    · simp [h0]
    · simp [h1]
  have hQS : Q * S = S := by
    rw [hQ, hS, Rqc.msqrt, ← cfc_mul _ _ A (hcont _) (hcont _)]
    refine cfc_congr fun x hx => ?_
    rcases hind x hx with ⟨-, h0⟩ | h1
    · simp [h0]
    · simp [h1]
  have hgh : gᴴ = g := (cfc_predicate _ A : IsSelfAdjoint g).star_eq
  have hQh : Qᴴ = Q := (cfc_predicate _ A : IsSelfAdjoint Q).star_eq
  have hSh : Sᴴ = S := Rqc.msqrt_conjTranspose A
  have hSS : S * S = A := Rqc.msqrt_mul_msqrt_of_posSemidef hA
  have hgAg : g * A * g = Q := by
    rw [← hSS, ← Matrix.mul_assoc, hgS, Matrix.mul_assoc, hSg, hQQ]
  have hPg : ∀ k, Commute (blockP b k) g := fun k =>
    ((commute_blockP_blockPinch b k ρ).symm.cfc_real _).symm
  have hPQ : ∀ k, Commute (blockP b k) Q := fun k =>
    ((commute_blockP_blockPinch b k ρ).symm.cfc_real _).symm
  have hPS : ∀ k, Commute (blockP b k) S := fun k =>
    ((commute_blockP_blockPinch b k ρ).symm.cfc_real _).symm
  -- `Q ρ = ρ`
  have h1Q : (1 - Q)ᴴ = 1 - Q := by rw [conjTranspose_sub, conjTranspose_one, hQh]
  have hP1Q : ∀ k, Commute (blockP b k) (1 - Q) := fun k => (Commute.one_right _).sub_right (hPQ k)
  have hρQ : ρ * (1 - Q) = 0 := by
    have hpin : blockPinch b ((1 - Q) * ρ * (1 - Q)) = 0 := by
      rw [blockPinch_mul_mul b hP1Q hP1Q, ← hAdef, Matrix.sub_mul, Matrix.one_mul, hQA, sub_self, Matrix.zero_mul]
    have hR : (Rqc.msqrt ρ)ᴴ = Rqc.msqrt ρ := Rqc.msqrt_conjTranspose ρ
    have hRR : Rqc.msqrt ρ * Rqc.msqrt ρ = ρ := Rqc.msqrt_mul_msqrt_of_posSemidef hρ
    have h0 : ((Rqc.msqrt ρ * (1 - Q))ᴴ * (Rqc.msqrt ρ * (1 - Q))).trace = 0 := by
      have e : (Rqc.msqrt ρ * (1 - Q))ᴴ * (Rqc.msqrt ρ * (1 - Q)) = (1 - Q) * ρ * (1 - Q) := by
        rw [conjTranspose_mul, hR, h1Q]
        conv_rhs => rw [← hRR]
        simp only [Matrix.mul_assoc]
      rw [e, ← trace_blockPinch b, hpin, trace_zero]
    have h2 := trace_conjTranspose_mul_self_eq_zero_iff.1 h0
    conv_lhs => rw [← hRR, Matrix.mul_assoc, h2, Matrix.mul_zero]
  have hρQ' : ρ * Q = ρ := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hρQ
    exact hρQ.symm
  have hQρ : Q * ρ = ρ := by
    have := congrArg conjTranspose hρQ'
    rwa [conjTranspose_mul, hQh, hρh] at this
  -- the correlation matrix
  set C : Matrix ι ι ℂ := g * ρ * g + (1 - Q) with hC
  have hCpsd : C.PosSemidef := by
    refine PosSemidef.add ?_ ?_
    · have := hρ.conjTranspose_mul_mul_same g
      rwa [hgh] at this
    · have e : 1 - Q = (1 - Q)ᴴ * (1 - Q) := by
        rw [h1Q, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hQQ, sub_self, sub_zero]
      rw [e]
      exact posSemidef_conjTranspose_mul_self _
  have hCpin : blockPinch b C = 1 := by
    have e : blockPinch b C = blockPinch b (g * ρ * g) + (1 - Q) := by
      have e2 : blockPinch b (1 - Q) = 1 - Q := by
        have := blockPinch_mul_mul b hP1Q (fun k => Commute.one_right _) 1
        simpa only [Matrix.mul_one, blockPinch_one] using this
      rw [← e2]
      simp only [hC, blockPinch, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
    rw [e, blockPinch_mul_mul b hPg hPg, ← hAdef, hgAg, add_sub_cancel]
  have hSCS : S * C * S = ρ := by
    rw [hC, Matrix.mul_add, Matrix.add_mul]
    have e1 : S * (g * ρ * g) * S = ρ := by
      calc S * (g * ρ * g) * S = (S * g) * ρ * (g * S) := by simp only [Matrix.mul_assoc]
        _ = ρ := by rw [hSg, hgS, hQρ, hρQ']
    have e2 : S * (1 - Q) * S = 0 := by
      rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hQS, sub_self, Matrix.mul_zero]
    rw [e1, e2, add_zero]
  have hCle : ((h : ℂ) • (1 : Matrix ι ι ℂ) - C).PosSemidef := posSemidef_card_sub b hCpsd hCpin
  -- harmonic support of `C − 1`
  have hHg : Commute H g := by
    have hHA : H * A = A := by
      have hHH : H * (H * A * H) = H * A * H := by
        have hHH2 : H * ρ = ρ := hHρ
        have : H * (H * ρ * H) = H * ρ * H := by rw [hHρH, hHρ]
        have e : H * A * H = blockPinch b (H * ρ * H) := by rw [hHAH, hAdef, hHρH]
        have e' : H * (H * A * H) = blockPinch b (H * (H * ρ * H) * 1) := by
          rw [e, blockPinch_mul_mul b hHP (fun k => Commute.one_right _), Matrix.mul_one]
        rw [e', Matrix.mul_one, this, ← e]
      rwa [hHAH] at hHH
    have hAH : A * H = A := by
      have := congrArg conjTranspose hHA
      rwa [conjTranspose_mul, hHh, hAh] at this
    have : Commute A H := by
      show A * H = H * A
      rw [hHA, hAH]
    exact (this.cfc_real _).symm
  have hsw : ∀ X : Matrix ι ι ℂ, H * (g * X * g) * H = g * (H * X * H) * g := fun X => by
    calc H * (g * X * g) * H = (H * g) * X * (g * H) := by simp only [Matrix.mul_assoc]
      _ = (g * H) * X * (H * g) := by rw [hHg.eq]
      _ = g * (H * X * H) * g := by simp only [Matrix.mul_assoc]
  have hHQ : H * Q * H = Q := by
    rw [← hgAg, hsw, hHAH]
  have hC1 : C - 1 = g * ρ * g - Q := by rw [hC]; abel
  have hEC : E (C - 1) = 0 := by
    refine hoff _ ?_ ?_
    · rw [hC1, Matrix.mul_sub, Matrix.sub_mul, hHQ, hsw, hHρH]
    · have e : blockPinch b (C - 1) = blockPinch b C - blockPinch b 1 := by
        simp only [blockPinch, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
      rw [e, hCpin, blockPinch_one, sub_self]
  have hEρ : E ρ = τ := by
    have h0 : E (ρ - A) = 0 := by
      refine hoff _ ?_ ?_
      · rw [Matrix.mul_sub, Matrix.sub_mul, hHρH, hHAH]
      · have e : blockPinch b (ρ - A) = blockPinch b ρ - blockPinch b A := by
          simp only [blockPinch, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
        have e2 : blockPinch b A = A := by
          have : ∀ k, blockP b k * A * blockP b k = blockP b k * ρ * blockP b k := fun k => by
            rw [hAdef, blockP_mul_blockPinch, Matrix.mul_assoc (blockP b k * ρ), blockP_mul_blockP, ite_eq_left rfl]
          rw [hAdef, blockPinch, ← hAdef]
          simp only [this]
          rfl
        rw [e, e2, ← hAdef, sub_self]
    rwa [map_sub, sub_eq_zero] at h0
  -- the fixed square root `T`
  set T : Matrix ι ι ℂ := Rqc.msqrt τ with hT
  have hTh : Tᴴ = T := Rqc.msqrt_conjTranspose τ
  have hTT : T * T = τ := Rqc.msqrt_mul_msqrt_of_posSemidef hτ
  have hET : E T = T := hE.cfc_mem_fixed (hE.idem A) _
  have hPτ : ∀ k, Commute (blockP b k) τ := fun k => by
    show blockP b k * τ = τ * blockP b k
    have h1 := hE.mul_left (blockP b k) A
    have h2 := hE.mul_right A (blockP b k)
    rw [hEP] at h1 h2
    rw [hτdef, ← h1, ← h2, (commute_blockP_blockPinch b k ρ).eq]
  have hPT : ∀ k, Commute (blockP b k) T := fun k => ((hPτ k).symm.cfc_real _).symm
  have htrτC : (τ * C).trace = 1 := by
    rw [← trace_blockPinch b]
    have := blockPinch_mul_mul b hPτ (fun k => Commute.one_right _) C
    rw [Matrix.mul_one, Matrix.mul_one] at this
    rw [this, hCpin, Matrix.mul_one, htrτ]
  -- `X = √C √A`, `Y = √C T`
  set K : Matrix ι ι ℂ := Rqc.msqrt C with hK
  have hKh : Kᴴ = K := Rqc.msqrt_conjTranspose C
  have hKK : K * K = C := Rqc.msqrt_mul_msqrt_of_posSemidef hCpsd
  have hsq : ∀ U : Matrix ι ι ℂ, Uᴴ = U → (K * U)ᴴ * (K * U) = U * C * U := fun U hU => by
    rw [conjTranspose_mul, hU, hKh, ← hKK]; simp only [Matrix.mul_assoc]
  set X := K * S with hX
  set Y := K * T with hY
  have hXX : Xᴴ * X = ρ := by rw [hX, hsq S hSh, hSCS]
  have hYY : Yᴴ * Y = T * C * T := hsq T hTh
  have htrTCT : (T * C * T).trace = 1 := by
    rw [Matrix.trace_mul_cycle, hTT, htrτC]
  have hXY : ((X - Y)ᴴ * (X - Y)).trace.re ≤ δ ^ 2 := by
    have e : X - Y = K * (S - T) := by rw [hX, hY, Matrix.mul_sub]
    have hSTh : (S - T)ᴴ = S - T := by rw [conjTranspose_sub, hSh, hTh]
    have hP : ∀ k, Commute (blockP b k) (S - T) := fun k => (hPS k).sub_right (hPT k)
    have h1 : ((S - T) * C * (S - T)).trace = ((S - T) ^ 2).trace := by
      rw [← trace_blockPinch b, blockPinch_mul_mul b hP hP, hCpin, Matrix.mul_one, sq]
    rw [e, hsq _ hSTh, h1]
    exact hhell
  have hXYp : ((X + Y)ᴴ * (X + Y)).trace.re ≤ 4 := by
    have e : ((X + Y)ᴴ * (X + Y)) + ((X - Y)ᴴ * (X - Y)) = (2 : ℂ) • (Xᴴ * X) + (2 : ℂ) • (Yᴴ * Y) := by
      rw [conjTranspose_add, conjTranspose_sub, two_smul, two_smul]
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub]
      abel
    have h2 := congrArg (fun Z : Matrix ι ι ℂ => Z.trace.re) e
    simp only [trace_add, trace_smul, hXX, hYY, htrρ, htrTCT, Complex.add_re, smul_eq_mul, mul_one] at h2
    have h3 : 0 ≤ ((X - Y)ᴴ * (X - Y)).trace.re :=
      (Complex.le_def.mp (posSemidef_conjTranspose_mul_self (X - Y)).trace_nonneg).1
    have h4 : (2 : ℂ).re = 2 := by norm_num
    rw [h4] at h2
    linarith
  -- first part: `Λρ` against `Λ(TCT)`
  have part1 : ∑ o, |(M o * Λ ρ).trace.re - (M o * Λ (T * C * T)).trace.re| ≤ 2 * δ := by
    have h1 := sum_abs_povm_sq_sub_le (fun o => dualOf Λ (M o)) (fun o => posSemidef_dualOf hΛpos (hM o))
      (by rw [dualOf_sum, hsum, dualOf_one hΛtr]) X Y
    simp only [hXX, hYY, trace_dualOf_mul] at h1
    refine h1.trans ?_
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h5 : Real.sqrt (δ ^ 2) = δ := Real.sqrt_sq hδ
    calc _ ≤ Real.sqrt 4 * Real.sqrt (δ ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt hXYp) (Real.sqrt_le_sqrt hXY) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = 2 * δ := by rw [h4, h5]
  -- second part: `Λ(TCT)` against `τ`
  set Z := Λ (T * (C - 1)) with hZ
  have hΛT : Λ T = T := by
    have := hΛr 1 T hET
    rwa [Matrix.one_mul, hΛ1, Matrix.one_mul] at this
  have hΛTCT : Λ (T * C * T) = Z * T + τ := by
    have e : T * C = T * (C - 1) + T := by rw [Matrix.mul_sub, Matrix.mul_one, sub_add_cancel]
    rw [hΛr _ T hET, e, map_add, hΛT, ← hZ, Matrix.add_mul, hTT]
  have hZ0 : E (T * (C - 1)) = 0 := by
    have h1 := hE.mul_left T (C - 1)
    rw [hET] at h1
    rw [h1, hEC, Matrix.mul_zero]
  have hhs : StrongKDesign.hsN (T * (C - 1)) ≤ ((h - 1 : ℕ) : ℝ) := by
    have hC1h : (C - 1)ᴴ = C - 1 := by rw [conjTranspose_sub, conjTranspose_one, hCpsd.isHermitian.eq]
    have e : (T * (C - 1))ᴴ * (T * (C - 1)) = (C - 1) * τ * (C - 1) := by
      rw [conjTranspose_mul, hC1h, hTh, ← hTT]; simp only [Matrix.mul_assoc]
    have e2 : ((C - 1) * τ * (C - 1)).trace = (τ * (C * C)).trace - 1 := by
      have e3 : (C - 1) * (C - 1) = C * C - C - C + 1 := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
        abel
      rw [Matrix.trace_mul_cycle, e3, Matrix.trace_mul_comm, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.mul_one, trace_add, trace_sub, trace_sub, htrτC, htrτ]
      ring
    have h2 : (τ * (C * C)).trace.re ≤ h := by
      have hpsd := (posSemidef_smul_sub_sq hCpsd hCle).conjTranspose_mul_mul_same T
      rw [hTh] at hpsd
      have h3 := (Complex.le_def.mp hpsd.trace_nonneg).1
      have e4 : (T * ((h : ℂ) • C - C * C) * T).trace = (h : ℂ) - (τ * (C * C)).trace := by
        rw [Matrix.trace_mul_cycle, hTT, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, htrτC,
          smul_eq_mul, mul_one]
      rw [e4, Complex.sub_re, Complex.natCast_re, Complex.zero_re] at h3
      linarith
    have hh1 : 1 ≤ h := by
      have : Nonempty ι := by
        by_contra hne
        rw [not_nonempty_iff] at hne
        simp [Matrix.trace] at htr
      exact Fintype.card_pos_iff.2 ⟨b this.some⟩
    rw [StrongKDesign.hsN, e, e2, Complex.sub_re, Complex.one_re, Nat.cast_sub hh1, Nat.cast_one]
    linarith
  have part2 : ∑ o, |(M o * Λ (T * C * T)).trace.re - (M o * τ).trace.re| ≤
      Real.sqrt (c * ((h - 1 : ℕ) : ℝ)) := by
    have h1 := sum_abs_povm_le M hM hsum Zᴴ T
    rw [conjTranspose_conjTranspose, hTh, hTT, htrτ, Complex.one_re, Real.sqrt_one, mul_one] at h1
    have h2 : (Z * Zᴴ).trace.re = StrongKDesign.hsN Z := by rw [StrongKDesign.hsN, Matrix.trace_mul_comm]
    rw [h2] at h1
    have h3 : StrongKDesign.hsN Z ≤ c * ((h - 1 : ℕ) : ℝ) :=
      (hcon _ hZ0).trans (mul_le_mul_of_nonneg_left hhs hc0)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun o _ => ?_)) (h1.trans (Real.sqrt_le_sqrt h3))
    rw [hΛTCT, Matrix.mul_add, trace_add, Complex.add_re, add_sub_cancel_right]
  calc ∑ o, |(M o * Λ ρ).trace.re - (M o * E ρ).trace.re|
      ≤ ∑ o, (|(M o * Λ ρ).trace.re - (M o * Λ (T * C * T)).trace.re| +
          |(M o * Λ (T * C * T)).trace.re - (M o * τ).trace.re|) :=
        Finset.sum_le_sum fun o _ => by rw [hEρ]; exact abs_sub_le _ _ _
    _ ≤ 2 * δ + Real.sqrt (c * ((h - 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_add_distrib]; exact add_le_add part1 part2

end Rqc

/-! ## The pinching of a direct sum -/

namespace StrongKDesign

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {K : κ → Type*} [∀ x, Fintype (K x)] [∀ x, DecidableEq (K x)]

/-- On a direct sum, the pinching onto the summands keeps the diagonal blocks. -/
theorem blockPinch_eq_blockDiagonal' (X : Matrix (Σ y, K y) (Σ y, K y) ℂ) :
    Rqc.blockPinch Sigma.fst X = blockDiagonal' fun x => X.submatrix (Sigma.mk x) (Sigma.mk x) := by
  ext ⟨y, i⟩ ⟨z, j⟩
  have h : ∀ k, (Rqc.blockP (Sigma.fst : (Σ y, K y) → κ) k * X * Rqc.blockP (Sigma.fst : (Σ y, K y) → κ) k) ⟨y, i⟩ ⟨z, j⟩ =
      (if y = k then 1 else 0) * X ⟨y, i⟩ ⟨z, j⟩ * (if z = k then 1 else 0) := fun k => by
    rw [Rqc.blockP, mul_diagonal, diagonal_mul]
  rw [Rqc.blockPinch, Matrix.sum_apply]
  simp only [h]
  by_cases hyz : y = z
  · subst hyz
    rw [blockDiagonal'_apply_eq, Finset.sum_eq_single y]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  · rw [blockDiagonal'_apply_ne _ _ _ hyz, Finset.sum_eq_zero]
    intro k _
    by_cases h1 : y = k
    · have h2 : z ≠ k := fun h2 => hyz (h1.trans h2.symm)
      simp [h2]
    · simp [h1]

end StrongKDesign

end
