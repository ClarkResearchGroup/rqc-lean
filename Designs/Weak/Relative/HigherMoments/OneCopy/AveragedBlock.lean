import Designs.Strong.Relative.DegreeDecay.ShortChain
import Designs.Weak.Relative.HigherMoments.OneCopy.BlockVariance
import Designs.Weak.Relative.HigherMoments.OneCopy.GateConstant
import Designs.Weak.Relative.HigherMoments.OneCopy.RegionCasimir
import RqcLean.Haar.Weingarten.SiteMomentBound

/-!
# An averaged block that meets a region

Let `S` be a region and `A` a block of any size that meets `S`. After the average over all unitaries on `A`, a small
Casimir operator of `S` implies a small one of `S ∪ A`, up to a factor that depends on the local dimension `q` only: not
on the size of the block, of the region, or on the number of copies.

## Main results

* `integral_gate_shiftRpow_le`, `proj_gate_shiftRpow_le`: the bound for the average over one gate (`GateConstant.lean`),
  for a region and one more site in any position;
* `exists_variance_regionV_le`: in a vector that is invariant under the unitaries on a block `a ∪ {y}`, the Casimir
  operator of `R ∪ a` has variance at most `43 q⁶ v² / q^(2 |a|)`, where `v` is the value of that of `R ∪ a ∪ {y}`;
* `averaged_site_le`: enlarging the region by one site of the block costs a factor `1 + K q^(-|a| / 2)`;
* **`averaged_block_mul_le`**: `E_A (L + V_S)^(-r) E_A ≤ C (L + V_(S ∪ A))^(-r) E_A` with `r = 1/1024`, for all blocks
  `A` that meet `S`. Here `C = blockConst q = exp(4 (9 + 86 q⁶))`, and `L` is any shift for which the bound for one gate
  holds, for example `gateL q`;
* **`norm_gate_averagedBlock_le`**: one gate between a region and an averaged block, with the constant
  `(blockConst q + 10) L` and the exponent `1/2048`.

## Proof idea

The block is added to the region one site at a time. If the region already contains a part `a` of the block, then by
`LieAction.exists_mean_variance_le` the Casimir operator of the region is concentrated near that of the region with one
more site, with relative deviation of order `q^(-|a|)`. The exceptional part is controlled by the bound for one gate.
The product of the factors `1 + K q^(-|a| / 2)` converges.
-/

open Matrix MeasureTheory
open scoped Kronecker InnerProductSpace

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc (hsCLM vecE splitReg shiftRpow specLow SiteReg CompReg haarι reindexUG)

/-! ## Splittings of the register into a region, a block and the rest -/

/-- Linear maps on matrices agree if they agree on the matrix units. -/
theorem linearMap_ext_single {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module ℂ E]
    {F F' : Matrix ι ι ℂ →ₗ[ℂ] E} (h : ∀ i j, F (Matrix.single i j 1) = F' (Matrix.single i j 1)) : F = F' := by
  refine LinearMap.ext fun M => ?_
  have e : M = ∑ i, ∑ j, M i j • Matrix.single i j (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [e]
  simp only [map_sum, map_smul, h]

section Splitting

variable {n q : ℕ} {κ κ₁ κ₂ : Type} [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂]
  [DecidableEq κ₂] {R A B C : Finset (Fin n)}

/-- The register as a region `R`, a disjoint block `A` with configurations relabelled by `f`, and the rest. -/
def blockSplit (h : Disjoint R A) (f : SiteReg A q ≃ κ) : Reg n q ≃ (SiteReg R q × κ) × CompReg (R ∪ A) q :=
  (unionSplit h q).trans (((Equiv.refl _).prodCongr f).prodCongr (Equiv.refl _))

omit [Fintype κ] [DecidableEq κ] in
theorem embFst_blockSplit (h : Disjoint R A) (f : SiteReg A q ≃ κ) (X : Matrix (SiteReg R q) (SiteReg R q) ℂ)
    (Z : Matrix κ κ ℂ) : embFst (blockSplit h f) (X ⊗ₖ Z) =
      embFst (splitReg R q) X * embFst (splitReg A q) (Z.submatrix f f) :=
  embFst_unionSplit_kronecker h X (Z.submatrix f f)

omit [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] in
/-- A matrix on one part of a block, in the coordinates of the block. -/
theorem embFst_union_kronecker_one (h : Disjoint B C) (f₁ : SiteReg B q ≃ κ₁) (f₂ : SiteReg C q ≃ κ₂)
    (K : Matrix κ₁ κ₁ ℂ) :
    embFst (splitReg (B ∪ C) q) ((K ⊗ₖ (1 : Matrix κ₂ κ₂ ℂ)).submatrix ((unionReg h q).trans (f₁.prodCongr f₂))
      ((unionReg h q).trans (f₁.prodCongr f₂))) = embFst (splitReg B q) (K.submatrix f₁ f₁) := by
  have h1 := embFst_splitReg_union h (K.submatrix f₁ f₁) ((1 : Matrix κ₂ κ₂ ℂ).submatrix f₂ f₂)
  refine h1.trans ?_
  rw [Matrix.submatrix_one_equiv, embFst_one, Matrix.mul_one]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]
  (P : LieAction (Reg n q) H)

theorem V_blockSplit (h : Disjoint R A) (f : SiteReg A q ≃ κ) :
    P.V (blockSplit h f) = P.V (splitReg (R ∪ A) q) :=
  (P.V_congr ((unionReg h q).trans ((Equiv.refl _).prodCongr f)) fun _ => rfl).symm

theorem V_restrict_blockSplit_refl (h : Disjoint R A) (f : SiteReg A q ≃ κ) :
    (P.restrict (blockSplit h f)).V (Equiv.refl (SiteReg R q × κ)) = P.V (splitReg R q) := by
  rw [LieAction.V_restrict]
  refine (P.V_congr (Equiv.refl _) fun M => ?_).symm
  rw [← embFst_embFst, embFst_refl, embFst_blockSplit, Matrix.submatrix_one_equiv, embFst_one, Matrix.mul_one]
  rfl

/-- The region together with a part `B` of the block. -/
theorem V_restrict_blockSplit_blockHat (h : Disjoint R A) (f : SiteReg A q ≃ κ) (h' : Disjoint R B)
    (f₁ : SiteReg B q ≃ κ₁) (g : κ ≃ κ₁ × κ₂)
    (hB : ∀ K : Matrix κ₁ κ₁ ℂ, embFst (splitReg A q) ((embFst g K).submatrix f f) =
      embFst (splitReg B q) (K.submatrix f₁ f₁)) :
    (P.restrict (blockSplit h f)).V (LieAction.blockHat (SiteReg R q) g) = P.V (splitReg (R ∪ B) q) := by
  have hL : embFst (blockSplit h' f₁) =
      (embFst (blockSplit h f)) ∘ₗ (embFst (LieAction.blockHat (SiteReg R q) g)) :=
    linearMap_ext_single fun r s => by
      rw [LinearMap.comp_apply, single_prod_eq_kronecker, LieAction.embFst_blockHat, embFst_blockSplit,
        embFst_blockSplit, hB]
  rw [LieAction.V_restrict, ← V_blockSplit P h' f₁]
  refine (P.V_congr (Equiv.refl _) fun M => ?_).symm
  rw [← embFst_embFst]
  exact LinearMap.congr_fun hL M

theorem R_restrict_blockSplit (h : Disjoint R A) (f : SiteReg A q ≃ κ) (w : Matrix.unitaryGroup κ ℂ) :
    (P.restrict (blockSplit h f)).R (embSndU (Equiv.refl (SiteReg R q × κ)) w) =
      P.R (embFstU (splitReg A q) (reindexUG f.symm w)) := by
  have e : embFstU (blockSplit h f) (embSndU (Equiv.refl (SiteReg R q × κ)) w) =
      embFstU (splitReg A q) (reindexUG f.symm w) :=
    Subtype.ext ((embFst_blockSplit h f 1 (w : Matrix κ κ ℂ)).trans (by
      rw [embFst_one, Matrix.one_mul]
      rfl))
  exact congrArg P.R e

/-- `casOn e = |κ| V e`. -/
theorem casOn_eq_smul_V {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Nonempty κ]
    (Q : LieAction ι H) (e : ι ≃ κ × σ) (x : H) : Q.casOn e x = ((Fintype.card κ : ℝ) : ℂ) • Q.V e x := by
  have hd : ((Fintype.card κ : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_natCast]
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [LieAction.V, _root_.smul_apply, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hd, one_smul]

end Splitting

/-! ## One gate -/

/-- The configurations of one site. -/
def oneSite {n : ℕ} (x : Fin n) (q : ℕ) : SiteReg ({x} : Finset (Fin n)) q ≃ Fin q where
  toFun f := f ⟨x, Finset.mem_singleton_self x⟩
  invFun a _ := a
  left_inv f := funext fun i => congrArg f (Subtype.ext (Finset.mem_singleton.1 i.2).symm)
  right_inv _ := rfl

/-- The configurations of two sites. -/
def twoSites {n : ℕ} {x y : Fin n} (h : Disjoint ({x} : Finset (Fin n)) {y}) (q : ℕ) :
    SiteReg ({x} ∪ {y} : Finset (Fin n)) q ≃ Fin q × Fin q :=
  (unionReg h q).trans ((oneSite x q).prodCongr (oneSite y q))

section Gate

variable {n q : ℕ} {L : ℝ} {R : Finset (Fin n)} {x y : Fin n} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H] (P : LieAction (Reg n q) H)

/-- `R ∪ {x}` in the coordinates of the splitting into `R`, the sites `x` and `y`, and the rest. -/
theorem V_restrict_twoSites (hR : Disjoint R ({x} ∪ {y})) (hxy : Disjoint ({x} : Finset (Fin n)) {y}) :
    (P.restrict (blockSplit hR (twoSites hxy q))).V (Equiv.prodAssoc (SiteReg R q) (Fin q) (Fin q)).symm =
      P.V (splitReg (R ∪ {x}) q) := by
  have e : (Equiv.prodAssoc (SiteReg R q) (Fin q) (Fin q)).symm =
      LieAction.blockHat (SiteReg R q) (Equiv.refl (Fin q × Fin q)) := Equiv.ext fun _ => rfl
  rw [e]
  exact V_restrict_blockSplit_blockHat P hR (twoSites hxy q) (Finset.disjoint_union_right.1 hR).1 (oneSite x q)
    (Equiv.refl (Fin q × Fin q)) fun K => embFst_union_kronecker_one hxy (oneSite x q) (oneSite y q) K

theorem shiftRpow_card_smul_cas (hR : Disjoint R ({x} ∪ {y})) (hxy : Disjoint ({x} : Finset (Fin n)) {y}) (s : ℝ) :
    shiftRpow L ((((Fintype.card (SiteReg R q × (Fin q × Fin q)) : ℝ)⁻¹ : ℝ) : ℂ) •
      (P.restrict (blockSplit hR (twoSites hxy q))).cas) s = shiftRpow L (P.V (splitReg (R ∪ ({x} ∪ {y})) q)) s :=
  congrArg (fun T => shiftRpow L T s) (V_blockSplit P hR (twoSites hxy q))

/-- **The average over one gate at a region.** The gate acts on a site `x` of the region and a site `y` outside. -/
theorem integral_gate_shiftRpow_le (hq : 1 ≤ q) (hb : GateAverageBound q (1 / 10) L 0 1) (hR : Disjoint R ({x} ∪ {y}))
    (hxy : Disjoint ({x} : Finset (Fin n)) {y}) :
    ∫ g, (P.R (embFstU (splitReg ({x} ∪ {y}) q) (reindexUG (twoSites hxy q).symm g)) : H →L[ℂ] H) *
        shiftRpow L (P.V (splitReg (R ∪ {x}) q)) (-(1 / 512)) *
        star (P.R (embFstU (splitReg ({x} ∪ {y}) q) (reindexUG (twoSites hxy q).symm g)) : H →L[ℂ] H)
          ∂haarι (Fin q × Fin q) ≤
      (1 / 10 : ℝ) ^ (-(1 / 512) : ℝ) • shiftRpow L (P.V (splitReg (R ∪ ({x} ∪ {y})) q)) (-(1 / 512)) := by
  have : Nonempty (SiteReg R q) := nonempty_region hq R
  have h := hb (P.restrict (blockSplit hR (twoSites hxy q)))
  simp only [R_restrict_blockSplit, V_restrict_twoSites, shiftRpow_card_smul_cas, zero_mul, neg_zero, one_mul] at h
  rwa [Rqc.shiftRpow_zero (LieAction.V_nonneg _ _), one_mul] at h

/-- **One gate at a region, for a projection that absorbs the gate.** -/
theorem proj_gate_shiftRpow_le (hq : 1 ≤ q) (hb : GateAverageBound q (1 / 10) L 0 1) (hR : Disjoint R ({x} ∪ {y}))
    (hxy : Disjoint ({x} : Finset (Fin n)) {y}) {E : H →L[ℂ] H} (hE : IsStarProjection E)
    (hRE : ∀ u, (P.R (embFstU (splitReg ({x} ∪ {y}) q) u) : H →L[ℂ] H) * E = E) :
    E * shiftRpow L (P.V (splitReg (R ∪ {x}) q)) (-(1 / 512)) * E ≤
      (1 / 10 : ℝ) ^ (-(1 / 512) : ℝ) •
        (E * shiftRpow L (P.V (splitReg (R ∪ ({x} ∪ {y})) q)) (-(1 / 512)) * E) := by
  have : Nonempty (SiteReg R q) := nonempty_region hq R
  have h := proj_mul_shiftRpow_mul_proj_le hb (P.restrict (blockSplit hR (twoSites hxy q))) hE fun g => by
    rw [R_restrict_blockSplit]
    exact hRE _
  rwa [V_restrict_twoSites, shiftRpow_card_smul_cas, zero_mul, neg_zero, one_mul,
    Rqc.shiftRpow_zero (LieAction.V_nonneg _ _), mul_one] at h

end Gate

/-! ## The distribution of a self-adjoint operator in a vector -/

section Weights

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {A : H →L[ℂ] H}

/-- **The distribution of a self-adjoint operator in a vector**: weights `p i` at the points `l i` with
`⟨Y, f(A) Y⟩ = ∑ p i f(l i)` for every function `f`. -/
theorem exists_spectral_weights (hA : 0 ≤ A) (Y : H) : ∃ (N : ℕ) (p l : Fin N → ℝ), (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ l i) ∧
    (∑ i, p i = ‖Y‖ ^ 2) ∧ (∀ f : ℝ → ℝ, (⟪Y, cfc f A Y⟫_ℂ).re = ∑ i, p i * f (l i)) ∧
    ∀ m : ℝ, ‖A Y - (m : ℂ) • Y‖ ^ 2 = ∑ i, p i * (l i - m) ^ 2 := by
  have hsa : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA
  have hs : (A : H →ₗ[ℂ] H).IsSymmetric := fun x y => hsa.isSymmetric x y
  let b := hs.eigenvectorBasis rfl
  let l := hs.eigenvalues rfl
  have hb : ∀ i, A (b i) = ((l i : ℝ) : ℂ) • b i := fun i => hs.apply_eigenvectorBasis rfl i
  refine ⟨Module.finrank ℂ H, fun i => ‖⟪b i, Y⟫_ℂ‖ ^ 2, l, fun i => by positivity, fun i => ?_,
    b.sum_sq_norm_inner_right Y, fun f => ?_, fun m => ?_⟩
  · have h1 : ⟪b i, A (b i)⟫_ℂ = ((l i : ℝ) : ℂ) := by
      rw [hb, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
      simp
    have h2 := (ContinuousLinearMap.nonneg_iff_isPositive.1 hA).re_inner_nonneg_right (b i)
    rw [h1] at h2
    exact h2
  · have hf : IsSelfAdjoint (cfc f A) := cfc_predicate f A
    rw [← b.sum_inner_mul_inner Y (cfc f A Y), Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ⟪b i, cfc f A Y⟫_ℂ = ((f (l i) : ℝ) : ℂ) * ⟪b i, Y⟫_ℂ := by
      have h2 : ⟪cfc f A (b i), Y⟫_ℂ = ⟪b i, cfc f A Y⟫_ℂ := hf.isSymmetric (b i) Y
      rw [← h2, Rqc.cfc_apply_of_eigenvector hsa (hb i), inner_smul_left, Complex.conj_ofReal]
    rw [h1, ← inner_conj_symm Y (b i), mul_left_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq, mul_comm]
  · rw [← b.sum_sq_norm_inner_right (A Y - (m : ℂ) • Y)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ⟪b i, A Y - (m : ℂ) • Y⟫_ℂ = ((l i - m : ℝ) : ℂ) * ⟪b i, Y⟫_ℂ := by
      have h2 : ⟪A (b i), Y⟫_ℂ = ⟪b i, A Y⟫_ℂ := hsa.isSymmetric (b i) Y
      rw [inner_sub_right, inner_smul_right, ← h2, hb, inner_smul_left, Complex.conj_ofReal, ← sub_mul,
        Complex.ofReal_sub]
    rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm]

/-- On the range of the spectral projection to the eigenvalues at most `τ`, the operator is at most `τ`. -/
theorem re_inner_le_of_specLow_eq_self (hA : 0 ≤ A) {τ : ℝ} {Y : H} (h : specLow A τ Y = Y) :
    (⟪Y, A Y⟫_ℂ).re ≤ τ * ‖Y‖ ^ 2 := by
  obtain ⟨N, p, l, hp, -, hsum, hf, -⟩ := exists_spectral_weights hA Y
  have h1 : (⟪Y, A Y⟫_ℂ).re = ∑ i, p i * l i := by
    have h2 := hf fun x => x
    rwa [cfc_id' ℝ A (IsSelfAdjoint.of_nonneg hA)] at h2
  have h3 : ∑ i, p i * (if l i ≤ τ then (1 : ℝ) else 0) = ∑ i, p i := by
    rw [← hf fun x => if x ≤ τ then (1 : ℝ) else 0, hsum]
    change (⟪Y, specLow A τ Y⟫_ℂ).re = _
    rw [h, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h4 : ∀ i, p i * l i ≤ τ * p i := by
    have h5 : ∑ i, (p i - p i * (if l i ≤ τ then (1 : ℝ) else 0)) = 0 := by rw [Finset.sum_sub_distrib, h3, sub_self]
    have h6 : ∀ i, 0 ≤ p i - p i * (if l i ≤ τ then (1 : ℝ) else 0) := fun i => by
      split_ifs
      · rw [mul_one, sub_self]
      · rw [mul_zero, sub_zero]
        exact hp i
    intro i
    have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h6 i).1 h5 i (Finset.mem_univ i)
    rcases le_or_gt (l i) τ with h8 | h8
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h8 (hp i)
    · rw [ite_eq_right (not_le.2 h8), mul_zero, sub_zero] at h7
      rw [h7, zero_mul, mul_zero]
  rw [h1, ← hsum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h4 i

/-- **From powers to spectral projections.** If the projection `E` turns `(L + A)^(-r)` into at most `C (L + B)^(-r)`,
then between the part `A ≤ a` and the part `B > b` it has norm at most a power of `(L + a) / (L + b)`. -/
theorem norm_specLow_mul_proj_mul_le {B E : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : IsStarProjection E)
    (hEB : Commute E B) {L C r a b : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C) (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : E * shiftRpow L A (-r) * E ≤ C • (E * shiftRpow L B (-r) * E)) :
    ‖specLow A a * E * (1 - specLow B b)‖ ^ 2 ≤ C * ((L + a) / (L + b)) ^ r := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hAsa := IsSelfAdjoint.of_nonneg hA
  have hBsa := IsSelfAdjoint.of_nonneg hB
  have hPA := Rqc.isStarProjection_specLow hAsa a
  have hPB := (Rqc.isStarProjection_specLow hBsa b).one_sub
  have hLa : 0 < L + a := by linarith only [hL0, ha]
  have hLb : 0 < L + b := by linarith only [hL0, hb]
  have hEsa : ∀ u v : H, ⟪E u, v⟫_ℂ = ⟪u, E v⟫_ℂ := fun u v => hE.isSelfAdjoint.isSymmetric u v
  have key : ∀ x : H, ‖(specLow A a * E * (1 - specLow B b)) x‖ ^ 2 ≤ C * ((L + a) / (L + b)) ^ r * ‖x‖ ^ 2 :=
    fun x => by
    obtain ⟨y, hy⟩ : ∃ y, y = (1 - specLow B b) x := ⟨_, rfl⟩
    have hyx : ‖y‖ ≤ ‖x‖ := by
      rw [hy]
      exact Rqc.norm_apply_le_of_isStarProjection hPB x
    have hyP : specLow B b y = 0 := by
      have h1 : specLow B b * (1 - specLow B b) = 0 := by
        rw [mul_sub, mul_one, (Rqc.isStarProjection_specLow hBsa b).isIdempotentElem.eq, sub_self]
      rw [hy, ← mul_apply_eq_comp, h1]
      rfl
    have hzP : specLow B b (E y) = 0 := by
      rw [← mul_apply_eq_comp, ← (Rqc.commute_specLow hEB b).eq, mul_apply_eq_comp, hyP, map_zero]
    have hz : ‖E y‖ ≤ ‖x‖ := (Rqc.norm_apply_le_of_isStarProjection hE y).trans hyx
    have e1 : (specLow A a * E * (1 - specLow B b)) x = specLow A a (E y) := by
      rw [hy]
      rfl
    -- the part of `A` below `a`
    have h1 : ‖specLow A a (E y)‖ ^ 2 ≤ (L + a) ^ r * (⟪E y, shiftRpow L A (-r) (E y)⟫_ℂ).re := by
      obtain ⟨N, p, l, hp, hl, -, hf, -⟩ := exists_spectral_weights hA (E y)
      have h2 : ‖specLow A a (E y)‖ ^ 2 = (⟪E y, specLow A a (E y)⟫_ℂ).re := by
        rw [Rqc.norm_sq_eq_re_inner_of_isStarProjection hPA]
        exact congrArg Complex.re (hPA.isSelfAdjoint.isSymmetric (E y) (E y))
      rw [h2]
      change (⟪E y, cfc (fun x : ℝ => if x ≤ a then (1 : ℝ) else 0) A (E y)⟫_ℂ).re ≤
        _ * (⟪E y, cfc (fun x : ℝ => (L + x) ^ (-r)) A (E y)⟫_ℂ).re
      rw [hf, hf, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hLl : 0 < L + l i := by linarith only [hL0, hl i]
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hp i)
      split_ifs with h3
      · rw [Real.rpow_neg hLl.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hLl r)]
        exact Real.rpow_le_rpow hLl.le (by linarith only [h3]) hr
      · positivity
    -- the part of `B` above `b`
    have h2 : (⟪E y, shiftRpow L B (-r) (E y)⟫_ℂ).re ≤ (L + b) ^ (-r) * ‖E y‖ ^ 2 := by
      obtain ⟨N, p, l, hp, hl, hsum, hf, -⟩ := exists_spectral_weights hB (E y)
      have h3 : ∑ i, p i * (if l i ≤ b then (1 : ℝ) else 0) = 0 := by
        rw [← hf fun x => if x ≤ b then (1 : ℝ) else 0]
        change (⟪E y, specLow B b (E y)⟫_ℂ).re = 0
        rw [hzP, inner_zero_right, Complex.zero_re]
      change (⟪E y, cfc (fun x : ℝ => (L + x) ^ (-r)) B (E y)⟫_ℂ).re ≤ _
      rw [hf, ← hsum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hp i) (by split_ifs <;> norm_num)).1 h3 i
        (Finset.mem_univ i)
      rw [mul_comm]
      rcases le_or_gt (l i) b with h5 | h5
      · rw [ite_eq_left h5, mul_one] at h4
        rw [h4, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hLb (by linarith only [h5])
          (neg_nonpos.2 hr)) (hp i)
    have hEE : E (E y) = E y := by rw [← mul_apply_eq_comp, hE.isIdempotentElem.eq]
    have h3 : (⟪E y, shiftRpow L A (-r) (E y)⟫_ℂ).re ≤ C * (⟪E y, shiftRpow L B (-r) (E y)⟫_ℂ).re := by
      have h4 := Rqc.re_inner_le_of_le h (E y)
      rw [Rqc.real_smul_clm_eq, _root_.smul_apply, inner_smul_right, Complex.re_ofReal_mul] at h4
      simp only [mul_apply_eq_comp, hEE] at h4
      rwa [← hEsa, ← hEsa, hEE] at h4
    rw [e1]
    calc ‖specLow A a (E y)‖ ^ 2 ≤ (L + a) ^ r * (C * ((L + b) ^ (-r) * ‖x‖ ^ 2)) := by
          refine h1.trans (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) hC))
            (Real.rpow_nonneg hLa.le _))
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) (Real.rpow_nonneg hLb.le _)
      _ = C * ((L + a) / (L + b)) ^ r * ‖x‖ ^ 2 := by
          rw [Real.div_rpow hLa.le hLb.le, Real.rpow_neg hLb.le]
          ring
  have hc0 : 0 ≤ C * ((L + a) / (L + b)) ^ r := by positivity
  have h1 : ‖specLow A a * E * (1 - specLow B b)‖ ≤ √(C * ((L + a) / (L + b)) ^ r) :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt hc0]
      exact key x
  calc _ ≤ √(C * ((L + a) / (L + b)) ^ r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = _ := Real.sq_sqrt hc0

omit [FiniteDimensional ℂ H] in
/-- An inequality between compressions to a projection, in a vector of its range. -/
theorem re_inner_le_of_conj_le {E X T : H →L[ℂ] H} (hE : IsStarProjection E) {c : ℝ} (h : E * X * E ≤ c • (E * T * E))
    {Y : H} (hY : E Y = Y) : (⟪Y, X Y⟫_ℂ).re ≤ c * (⟪Y, T Y⟫_ℂ).re := by
  have e : ∀ Z : H →L[ℂ] H, ⟪Y, (E * Z * E) Y⟫_ℂ = ⟪Y, Z Y⟫_ℂ := fun Z => by
    have h1 : ⟪E Y, Z Y⟫_ℂ = ⟪Y, E (Z Y)⟫_ℂ := hE.isSelfAdjoint.isSymmetric Y (Z Y)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hY, ← h1, hY]
  have h2 := Rqc.re_inner_le_of_le h Y
  rwa [Rqc.real_smul_clm_eq, _root_.smul_apply, inner_smul_right, Complex.re_ofReal_mul, e, e] at h2

omit [FiniteDimensional ℂ H] in
/-- A compression of a nonnegative operator to a projection is nonnegative. -/
theorem conj_nonneg_of_nonneg {E T : H →L[ℂ] H} (hE : IsStarProjection E) (hT : 0 ≤ T) : 0 ≤ E * T * E := by
  have h := hE.isSelfAdjoint.conjugate_le_conjugate hT
  rwa [mul_zero, zero_mul] at h

omit [FiniteDimensional ℂ H] in
/-- A bound after the projection `F` gives the same bound after a smaller projection `E`. -/
theorem conj_le_of_conj_le {E F X T : H →L[ℂ] H} (hE : IsStarProjection E) (h1 : E * F = E) (h2 : F * E = E) {c : ℝ}
    (h : F * X * F ≤ c • (T * F)) : E * X * E ≤ c • (E * T * E) := by
  have h3 := hE.isSelfAdjoint.conjugate_le_conjugate h
  have e1 : E * (F * X * F) * E = E * X * E := by
    calc E * (F * X * F) * E = E * F * X * (F * E) := by simp only [mul_assoc]
      _ = _ := by rw [h1, h2]
  have e2 : E * (c • (T * F)) * E = c • (E * T * E) := by
    rw [Rqc.real_smul_clm_eq, Rqc.real_smul_clm_eq, mul_smul_comm, smul_mul_assoc, ← mul_assoc, mul_assoc (E * T), h2]
  rwa [e1, e2] at h3

omit [FiniteDimensional ℂ H] in
theorem real_smul_le_smul {T : H →L[ℂ] H} (hT : 0 ≤ T) {a b : ℝ} (h : a ≤ b) : a • T ≤ b • T :=
  smul_le_smul_of_nonneg_right h hT

omit [FiniteDimensional ℂ H] in
/-- An inequality with the factor `b`, inserted into one with the factor `a`. -/
theorem le_smul_of_le_smul {X T T' : H →L[ℂ] H} {a b c : ℝ} (ha : 0 ≤ a) (h1 : X ≤ a • T) (h2 : T ≤ b • T')
    (hT' : 0 ≤ T') (hc : a * b ≤ c) : X ≤ c • T' := by
  refine h1.trans ((smul_le_smul_of_nonneg_left h2 ha).trans ?_)
  rw [smul_smul]
  exact smul_le_smul_of_nonneg_right hc hT'

omit [FiniteDimensional ℂ H] in
/-- **Two steps with a spectral projection between them.** -/
theorem norm_sq_two_steps_le {E P F Q T : H →L[ℂ] H} (hE : IsStarProjection E) (hP : IsStarProjection P)
    (hF : IsStarProjection F) (hQ : IsStarProjection Q) (hT : IsStarProjection T) (cQE : Commute Q E)
    (cQP : Commute Q P)
    {a b : ℝ} (hB : ‖Q * F * T‖ ^ 2 ≤ a) (hG : ‖P * E * (1 - Q)‖ ^ 2 ≤ b) : ‖E * P * F * T‖ ^ 2 ≤ a + b := by
  have hG' : ‖(1 - Q) * (E * P)‖ ^ 2 ≤ b := by
    refine le_of_eq_of_le ?_ hG
    rw [← norm_star ((1 - Q) * (E * P)), star_mul, star_mul, hE.isSelfAdjoint.star_eq, hP.isSelfAdjoint.star_eq,
      hQ.one_sub.isSelfAdjoint.star_eq]
  have hc0 : 0 ≤ a + b := add_nonneg ((sq_nonneg _).trans hB) ((sq_nonneg _).trans hG)
  have key : ∀ φ : H, ‖(E * P * F * T) φ‖ ^ 2 ≤ (a + b) * ‖φ‖ ^ 2 := fun φ => by
    obtain ⟨u, hu⟩ : ∃ u, u = F (T φ) := ⟨_, rfl⟩
    obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = E (P u) := ⟨_, rfl⟩
    have e4 : (E * P * F * T) φ = ζ := by
      rw [hζ, hu]
      rfl
    have hun : ‖u‖ ≤ ‖φ‖ := by
      rw [hu]
      exact (Rqc.norm_apply_le_of_isStarProjection hF _).trans (Rqc.norm_apply_le_of_isStarProjection hT _)
    -- Pythagoras
    have h1 : ‖ζ‖ ^ 2 = ‖Q ζ‖ ^ 2 + ‖(1 - Q) ζ‖ ^ 2 := by
      rw [Rqc.norm_sq_eq_re_inner_of_isStarProjection hQ, Rqc.norm_sq_eq_re_inner_of_isStarProjection hQ.one_sub,
        ← Complex.add_re, ← inner_add_left, ← _root_.add_apply, add_sub_cancel, one_apply_eq_self,
        inner_self_eq_norm_sq_to_K]
      norm_cast
    have h2 : ‖Q ζ‖ ^ 2 ≤ a * ‖φ‖ ^ 2 := by
      have h3 : Q ζ = E (P (Q u)) := by
        rw [hζ, ← mul_apply_eq_comp, cQE.eq, mul_apply_eq_comp, ← mul_apply_eq_comp Q, cQP.eq, mul_apply_eq_comp]
      have h4 : ‖Q ζ‖ ≤ ‖Q u‖ := by
        rw [h3]
        exact (Rqc.norm_apply_le_of_isStarProjection hE _).trans (Rqc.norm_apply_le_of_isStarProjection hP _)
      have h5 : Q u = (Q * F * T) φ := by
        rw [hu]
        rfl
      have h6 : ‖Q u‖ ≤ ‖Q * F * T‖ * ‖φ‖ := by
        rw [h5]
        exact ContinuousLinearMap.le_opNorm _ _
      calc ‖Q ζ‖ ^ 2 ≤ (‖Q * F * T‖ * ‖φ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h4.trans h6) 2
        _ ≤ _ := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right hB (sq_nonneg _)
    have h3 : ‖(1 - Q) ζ‖ ^ 2 ≤ b * ‖φ‖ ^ 2 := by
      have h4 : (1 - Q) ζ = ((1 - Q) * (E * P)) u := by
        rw [hζ]
        rfl
      have h5 : ‖(1 - Q) ζ‖ ≤ ‖(1 - Q) * (E * P)‖ * ‖φ‖ := by
        rw [h4]
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hun (norm_nonneg _))
      calc ‖(1 - Q) ζ‖ ^ 2 ≤ (‖(1 - Q) * (E * P)‖ * ‖φ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
        _ ≤ _ := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right hG' (sq_nonneg _)
    rw [e4, h1]
    linarith only [h2, h3]
  have h1 : ‖E * P * F * T‖ ≤ √(a + b) :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun φ => by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt hc0]
      exact key φ
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (Real.sq_sqrt hc0)

omit [FiniteDimensional ℂ H] in
/-- A product of four projections has norm at most `1`. -/
theorem norm_sq_four_proj_le_one {E P F T : H →L[ℂ] H} (hE : IsStarProjection E) (hP : IsStarProjection P)
    (hF : IsStarProjection F) (hT : IsStarProjection T) : ‖E * P * F * T‖ ^ 2 ≤ 1 := by
  refine pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_)
  rw [one_mul]
  exact (Rqc.norm_apply_le_of_isStarProjection hE _).trans ((Rqc.norm_apply_le_of_isStarProjection hP _).trans
    ((Rqc.norm_apply_le_of_isStarProjection hF _).trans (Rqc.norm_apply_le_of_isStarProjection hT z)))

end Weights

/-! ## Averages over regions -/

section Averages

variable {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α] {A S T : Finset (Fin n)}

theorem isStarProjection_regionCE (A : Finset (Fin n)) : IsStarProjection (hsCLM (regionCE (q := q) t 0 α A)) := by
  rw [hsCLM_regionCE_eq]
  exact Rqc.IsHSProjection.isStarProjection_hsCLM isHSProjection_regionLow

/-- The average over a block absorbs the average over a part of it. -/
theorem regionCE_mul_regionCE (h : S ⊆ T) :
    hsCLM (regionCE t 0 α S) * hsCLM (regionCE t 0 α T) = hsCLM (regionCE (q := q) t 0 α T) := by
  rw [← Rqc.hsCLM_comp]
  exact congrArg hsCLM (LinearMap.ext fun X => siteTw_regionCE_subset_fix α t 0 h X)

theorem regionCE_mul_regionCE' (h : S ⊆ T) :
    hsCLM (regionCE t 0 α T) * hsCLM (regionCE t 0 α S) = hsCLM (regionCE (q := q) t 0 α T) := by
  have h1 := congrArg star (regionCE_mul_regionCE (q := q) (t := t) (α := α) h)
  rwa [star_mul, (isStarProjection_regionCE S).isSelfAdjoint.star_eq,
    (isStarProjection_regionCE T).isSelfAdjoint.star_eq] at h1

/-- The unitaries on a part of a block fix the range of the average over the block. -/
theorem R_mul_regionCE (h : S ⊆ A) (u : UG (↥S → Fin q)) :
    ((refAction n q t α).R (embFstU (splitReg S q) u) : OpSpace n q t α →L[ℂ] OpSpace n q t α) *
      hsCLM (regionCE t 0 α A) = hsCLM (regionCE t 0 α A) := by
  rw [← regionCE_mul_regionCE h, ← mul_assoc]
  congr 1
  refine Rqc.clm_ext_vecE fun X => ?_
  have h1 := Rqc.inRepCommutant_groupTwirl (haar (↥S → Fin q)) ((parRepA t 0 α).comp (regionRep S)) X u
  have h2 : Rqc.groupTwirl (haar (↥S → Fin q)) ((parRepA t 0 α).comp (regionRep S)) X = regionCE t 0 α S X := rfl
  rw [h2] at h1
  rw [mul_apply_eq_comp, Rqc.hsCLM_vecE, refAction_R_vecE, h1, Matrix.mul_assoc,
    Rqc.mul_conjTranspose_self_of_mem_unitaryGroup ((parRepA t 0 α).comp (regionRep S) u).2, Matrix.mul_one]

/-- **The eigenvalues of `regionV` are zero or at least one**, and on the kernel everything inside vanishes. -/
theorem regionV_apply_eq_zero_of_lt_one (hq : 1 ≤ q) (h : S ⊆ T) {v : ℝ} (_hv0 : 0 ≤ v) (hv1 : v < 1)
    {Y : OpSpace n q t α} (hY : regionV q t α T Y = (v : ℂ) • Y) : regionV q t α S Y = 0 := by
  have h1 : hsCLM (regionCE t 0 α T) Y = Y := by
    have h2 := regionLow_mul_regionVLow (t := t) (α := α) hq T (s := 0) (τ := v) (by simpa using hv1)
    have h3 : regionVLow q t α T v Y = Y := Rqc.specLow_apply_of_le (isSelfAdjoint_regionV T) hY le_rfl
    rw [hsCLM_regionCE_eq]
    calc hsCLM (regionLow 0 t T α) Y =
        (hsCLM (regionLow 0 t T α) * regionVLow q t α T v : OpSpace n q t α →L[ℂ] OpSpace n q t α) Y := by
          rw [mul_apply_eq_comp, h3]
      _ = Y := by rw [h2, h3]
  have h4 : hsCLM (regionCE t 0 α S) Y = Y := by
    calc hsCLM (regionCE t 0 α S) Y =
        (hsCLM (regionCE t 0 α S) * hsCLM (regionCE t 0 α T) : OpSpace n q t α →L[ℂ] OpSpace n q t α) Y := by
          rw [mul_apply_eq_comp, h1]
      _ = Y := by rw [regionCE_mul_regionCE h, h1]
  obtain ⟨X, rfl⟩ := (vecE (ι := PReg n q t 0 × α)).surjective Y
  rw [Rqc.hsCLM_vecE] at h4
  exact regionV_vecE_eq_zero (vecE.injective h4)

end Averages

/-! ## The variance for regions -/

section Variance

variable {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α] {R M : Finset (Fin n)} {x y : Fin n}

/-- **Mean and variance of the Casimir operator of a part of an averaged block.** The block is `{x} ∪ M ∪ {y}`, the
region is `R ∪ {x} ∪ M`. -/
theorem exists_variance_regionV_le (hq : 2 ≤ q) (hM : Disjoint M {y}) (hx : Disjoint {x} (M ∪ {y}))
    (hR : Disjoint R ({x} ∪ (M ∪ {y}))) {Y : OpSpace n q t α} (hY1 : ‖Y‖ = 1)
    (hY : hsCLM (regionCE t 0 α ({x} ∪ (M ∪ {y}))) Y = Y) {v v₀ : ℝ} (hv1 : 1 ≤ v)
    (hv : regionV q t α (R ∪ ({x} ∪ (M ∪ {y}))) Y = (v : ℂ) • Y) (hv₀ : regionV q t α R Y = (v₀ : ℂ) • Y) :
    ∃ m : ℝ, (1 - 1 / ((q : ℝ) ^ (M.card + 1)) ^ 2) * v ≤ m ∧
      ‖regionV q t α (R ∪ ({x} ∪ M)) Y - (m : ℂ) • Y‖ ^ 2 ≤ 43 * (q : ℝ) ^ 6 * v ^ 2 /
        ((q : ℝ) ^ (M.card + 1)) ^ 2 := by
  have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hxM : Disjoint ({x} : Finset (Fin n)) M := (Finset.disjoint_union_right.1 hx).1
  have hRM : Disjoint R ({x} ∪ M) := by
    refine hR.mono_right (Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_left)
  have := nonempty_region hq1 R
  have := nonempty_region hq1 ({x} : Finset (Fin n))
  have := nonempty_region hq1 M
  have := nonempty_region hq1 ({y} : Finset (Fin n))
  -- the splitting
  let f : SiteReg ({x} ∪ (M ∪ {y})) q ≃ SiteReg {x} q × (SiteReg M q × SiteReg {y} q) :=
    (unionReg hx q).trans ((Equiv.refl _).prodCongr (unionReg hM q))
  let f₁ : SiteReg ({x} ∪ M) q ≃ SiteReg {x} q × SiteReg M q := unionReg hxM q
  let P := refAction n q t α
  let Q := P.restrict (blockSplit hR f)
  have hblock : ∀ K : Matrix (SiteReg {x} q × SiteReg M q) (SiteReg {x} q × SiteReg M q) ℂ,
      embFst (splitReg ({x} ∪ (M ∪ {y})) q) ((embFst (LieAction.blockFst (SiteReg {x} q) (SiteReg M q) (SiteReg {y} q))
        K).submatrix f f) = embFst (splitReg ({x} ∪ M) q) (K.submatrix f₁ f₁) := fun K => by
    have h1 : (embFst (splitReg ({x} ∪ (M ∪ {y})) q) ∘ₗ (Matrix.reindexLinearEquiv ℂ ℂ f.symm f.symm).toLinearMap) ∘ₗ
        embFst (LieAction.blockFst (SiteReg {x} q) (SiteReg M q) (SiteReg {y} q)) =
        embFst (splitReg ({x} ∪ M) q) ∘ₗ (Matrix.reindexLinearEquiv ℂ ℂ f₁.symm f₁.symm).toLinearMap :=
      linearMap_ext_single fun r s => by
        change embFst (splitReg ({x} ∪ (M ∪ {y})) q) ((embFst (LieAction.blockFst (SiteReg {x} q) (SiteReg M q)
          (SiteReg {y} q)) (Matrix.single r s 1)).submatrix f f) =
            embFst (splitReg ({x} ∪ M) q) ((Matrix.single r s 1).submatrix f₁ f₁)
        rw [single_prod_eq_kronecker, LieAction.embFst_blockFst]
        refine (embFst_splitReg_union hx (Matrix.single r.1 s.1 1)
          ((Matrix.single r.2 s.2 (1 : ℂ) ⊗ₖ (1 : Matrix (SiteReg {y} q) (SiteReg {y} q) ℂ)).submatrix (unionReg hM q)
            (unionReg hM q))).trans ?_
        refine Eq.trans ?_ (embFst_splitReg_union hxM (Matrix.single r.1 s.1 1) (Matrix.single r.2 s.2 1)).symm
        exact congrArg (embFst (splitReg {x} q) (Matrix.single r.1 s.1 1) * ·)
          (embFst_splitReg_embFst_unionReg hM (Matrix.single r.2 s.2 1))
    exact LinearMap.congr_fun h1 K
  -- the operators in the splitting
  have hVT : P.V (blockSplit hR f) = regionV q t α (R ∪ ({x} ∪ (M ∪ {y}))) := V_blockSplit P hR f
  have hVR : Q.V (Equiv.refl _) = regionV q t α R := V_restrict_blockSplit_refl P hR f
  have hVS : Q.V (LieAction.blockHat (SiteReg R q) (LieAction.blockFst (SiteReg {x} q) (SiteReg M q) (SiteReg {y} q))) =
      regionV q t α (R ∪ ({x} ∪ M)) := V_restrict_blockSplit_blockHat P hR f hRM f₁ _ hblock
  have hfix : ∀ w, (Q.R (embSndU (Equiv.refl (SiteReg R q × (SiteReg {x} q × (SiteReg M q × SiteReg {y} q)))) w) :
      OpSpace n q t α →L[ℂ] OpSpace n q t α) Y = Y := fun w => by
    have h1 := R_mul_regionCE (t := t) (α := α) (Finset.Subset.refl ({x} ∪ (M ∪ {y}))) (reindexUG f.symm w)
    have h2 : Q.R (embSndU (Equiv.refl _) w) = P.R (embFstU (splitReg ({x} ∪ (M ∪ {y})) q) (reindexUG f.symm w)) :=
      R_restrict_blockSplit P hR f w
    rw [h2]
    conv_lhs => rw [← hY]
    rw [← mul_apply_eq_comp]
    exact (DFunLike.congr_fun h1 Y).trans hY
  -- the dimensions
  set N₀ : ℝ := (q : ℝ) ^ R.card with hN₀
  set D' : ℝ := (q : ℝ) ^ M.card with hD'
  have hN₀pos : 0 < N₀ := pow_pos hq0 _
  have hD'pos : 0 < D' := pow_pos hq0 _
  have c1 : (Fintype.card (SiteReg R q) : ℝ) = N₀ := by rw [Rqc.card_SiteReg, Nat.cast_pow]
  have c2 : (Fintype.card (SiteReg ({x} : Finset (Fin n)) q) : ℝ) = q := by
    rw [Rqc.card_SiteReg, Finset.card_singleton, pow_one]
  have c3 : (Fintype.card (SiteReg M q) : ℝ) = D' := by rw [Rqc.card_SiteReg, Nat.cast_pow]
  have c4 : (Fintype.card (SiteReg ({y} : Finset (Fin n)) q) : ℝ) = q := by
    rw [Rqc.card_SiteReg, Finset.card_singleton, pow_one]
  have c5 : (Fintype.card (SiteReg {x} q × (SiteReg M q × SiteReg {y} q)) : ℝ) = q * (D' * q) := by
    rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, c2, c3, c4]
  have c6 : (Fintype.card (SiteReg R q × (SiteReg {x} q × (SiteReg M q × SiteReg {y} q))) : ℝ) =
      N₀ * (q * (D' * q)) := by
    rw [Fintype.card_prod, Nat.cast_mul, c1, c5]
  have c7 : (Fintype.card (SiteReg R q × (SiteReg {x} q × SiteReg M q)) : ℝ) = N₀ * (q * D') := by
    rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, c1, c2, c3]
  have hv0 : 0 < v := by linarith only [hv1]
  set c : ℝ := N₀ * (q * (D' * q)) * v with hc
  have hcpos : 0 < c := by positivity
  -- eigenvectors of the Casimir operator of everything
  have hcas : ∀ ψ, regionV q t α (R ∪ ({x} ∪ (M ∪ {y}))) ψ = (v : ℂ) • ψ → Q.cas ψ = (c : ℂ) • ψ := fun ψ hψ => by
    have h1 := casOn_eq_smul_V P (blockSplit hR f) ψ
    rw [hVT, hψ, c6, smul_smul, ← Complex.ofReal_mul] at h1
    exact h1
  have hcas' : ∀ ψ, Q.cas ψ = (c : ℂ) • ψ → regionV q t α (R ∪ ({x} ∪ (M ∪ {y}))) ψ = (v : ℂ) • ψ := fun ψ hψ => by
    have h1 : P.casOn (blockSplit hR f) ψ = (c : ℂ) • ψ := hψ
    have h2 := casOn_eq_smul_V P (blockSplit hR f) ψ
    rw [hVT, h1, c6, hc, Complex.ofReal_mul, mul_smul] at h2
    have h3 : ((N₀ * (q * (D' * q)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    exact (smul_right_injective _ h3 h2).symm
  have hv₀0 : 0 ≤ v₀ := by
    have h1 := (ContinuousLinearMap.nonneg_iff_isPositive.1
      (regionV_nonneg (q := q) (t := t) (α := α) R)).re_inner_nonneg_right Y
    rw [hv₀, inner_smul_right, inner_self_eq_norm_sq_to_K, hY1] at h1
    simpa using h1
  have hc₀ : Q.casOn (Equiv.refl _) Y = ((N₀ * v₀ : ℝ) : ℂ) • Y := by
    rw [casOn_eq_smul_V, hVR, hv₀, c1, smul_smul, ← Complex.ofReal_mul]
  -- the Casimir operator of `R` on the eigenspace
  have hlow : ∀ ψ, Q.cas ψ = (c : ℂ) • ψ → (⟪ψ, Q.casOn (Equiv.refl _) ψ⟫_ℂ).re ≤
      Fintype.card (SiteReg R q) * (3 / 2 * (1 + v)) ^ 2 * ‖ψ‖ ^ 2 := fun ψ hψ => by
    have h1 := regionVLow_of_subset (t := t) (α := α) hq1
      (Finset.subset_union_left : R ⊆ R ∪ ({x} ∪ (M ∪ {y}))) hv0.le
    have h2 : regionVLow q t α (R ∪ ({x} ∪ (M ∪ {y}))) v ψ = ψ :=
      Rqc.specLow_apply_of_le (isSelfAdjoint_regionV _) (hcas' ψ hψ) le_rfl
    have h3 : regionVLow q t α R (2 * (1 + v) ^ 2) ψ = ψ := by
      have h4 := DFunLike.congr_fun h1 ψ
      rwa [mul_apply_eq_comp, h2] at h4
    have h5 := re_inner_le_of_specLow_eq_self (regionV_nonneg (q := q) (t := t) (α := α) R) h3
    rw [casOn_eq_smul_V, hVR, inner_smul_right, Complex.re_ofReal_mul, c1, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h5.trans ?_) hN₀pos.le
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith only [sq_nonneg (1 + v)]
  have hsc : (Fintype.card (SiteReg {x} q × (SiteReg M q × SiteReg {y} q)) : ℝ) * Fintype.card (SiteReg R q) *
      (3 / 2 * (1 + v)) ≤ 3 * c := by
    rw [c5, c1, hc]
    have h1 : 0 ≤ N₀ * (q * (D' * q)) := by positivity
    have h2 := mul_le_mul_of_nonneg_left (by linarith only [hv1] : 3 / 2 * (1 + v) ≤ 3 * v) h1
    linarith only [h2]
  have hγ : 2 ≤ Fintype.card (SiteReg ({x} : Finset (Fin n)) q) := by
    rwa [Rqc.card_SiteReg, Finset.card_singleton, pow_one]
  have hν : 2 ≤ Fintype.card (SiteReg ({y} : Finset (Fin n)) q) := by
    rwa [Rqc.card_SiteReg, Finset.card_singleton, pow_one]
  obtain ⟨m, hm1, hm2⟩ := Q.exists_mean_variance_le hγ hν hY1 hfix hcpos (mul_nonneg hN₀pos.le hv₀0)
    (by positivity : (0 : ℝ) < 3 / 2 * (1 + v)) (hcas Y hv) hc₀ hlow hsc
  rw [c2, c3, c4] at hm1 hm2
  have hd : 0 < N₀ * (q * D') := by positivity
  have hD : (q : ℝ) ^ (M.card + 1) = q * D' := by rw [pow_succ, mul_comm]
  rw [hD]
  refine ⟨m / (N₀ * (q * D')), ?_, ?_⟩
  · rw [le_div_iff₀ hd]
    refine le_trans (le_of_eq ?_) hm1
    rw [hc]
    field_simp
  · rw [casOn_eq_smul_V, hVS, c7] at hm2
    have h1 : ((N₀ * (q * D') : ℝ) : ℂ) • regionV q t α (R ∪ ({x} ∪ M)) Y - (m : ℂ) • Y =
        ((N₀ * (q * D') : ℝ) : ℂ) • (regionV q t α (R ∪ ({x} ∪ M)) Y - ((m / (N₀ * (q * D')) : ℝ) : ℂ) • Y) := by
      rw [smul_sub, smul_smul, ← Complex.ofReal_mul, mul_div_cancel₀ _ hd.ne']
    rw [h1, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hm2
    have h2 : 0 < (N₀ * (q * D')) ^ 2 := by positivity
    refine le_of_mul_le_mul_left (hm2.trans_eq ?_) h2
    rw [hc]
    field_simp

end Variance

/-! ## The scalar inequality -/

/-- The inequality at one point of the spectrum: `w` is the value for the smaller region, `v` that for the larger one,
and `d²` is the dimension of the part of the block in the region. -/
theorem rpow_neg_le_of_mean {L r v w m d : ℝ} (hL : 1 ≤ L) (hr0 : 0 < r) (hr1 : r ≤ 1) (hv : 1 ≤ v) (hw : 0 ≤ w)
    (hd : 4 / 3 ≤ d) (hm : (1 - 1 / d ^ 4) * v ≤ m) :
    (L + w) ^ (-r) ≤ (1 + 4 / d) * (L + v) ^ (-r) + (L + v) ^ r / (2 * d) * (L + w) ^ (-(2 * r)) +
      2 * d ^ 3 / v ^ 2 * (L + v) ^ (-r) * (w - m) ^ 2 := by
  have hd0 : 0 < d := by linarith only [hd]
  have hv0 : 0 < v := by linarith only [hv]
  have hLv : 0 < L + v := by linarith only [hL, hv]
  have hLw : 0 < L + w := by linarith only [hL, hw]
  obtain ⟨a, ha⟩ : ∃ a, a = (L + v) ^ (-r) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (L + w) ^ (-r) := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact Real.rpow_pos_of_pos hLv _
  have hb0 : 0 < b := by
    rw [hb]
    exact Real.rpow_pos_of_pos hLw _
  have e1 : (L + v) ^ r = a⁻¹ := by rw [ha, Real.rpow_neg hLv.le, inv_inv]
  have e2 : (L + w) ^ (-(2 * r)) = b ^ 2 := by
    rw [hb, sq, ← Real.rpow_add hLw]
    congr 1
    ring
  rw [e1, e2, ← ha, ← hb]
  obtain ⟨s, hs⟩ : ∃ s, s = 1 / d := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    positivity
  have hs1 : s ≤ 3 / 4 := by
    rw [hs, div_le_iff₀ hd0]
    linarith only [hd]
  have hsd : s * d = 1 := by rw [hs, one_div_mul_cancel hd0.ne']
  have t2 : 0 ≤ a⁻¹ / (2 * d) * b ^ 2 := by positivity
  have t3 : 0 ≤ 2 * d ^ 3 / v ^ 2 * a * (w - m) ^ 2 := by positivity
  rcases le_or_gt ((1 - s) * v) w with h | h
  · -- the value is not much smaller than `v`
    have h1 : 0 < 1 - s := by linarith only [hs1]
    have h2 : (1 - s) * (L + v) ≤ L + w := by nlinarith only [h, mul_nonneg hs0.le (zero_le_one.trans hL)]
    have h3 : b ≤ (1 - s) ^ (-r) * a := by
      rw [ha, hb, ← Real.mul_rpow h1.le hLv.le]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos h1 hLv) h2 (by linarith only [hr0])
    have h4 : (1 - s) ^ (-r) ≤ (1 - s) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge h1 (by linarith only [hs0]) (by linarith only [hr1])
    have h5 : (1 - s) ^ (-1 : ℝ) ≤ 1 + 4 * s := by
      rw [Real.rpow_neg_one, inv_le_iff_one_le_mul₀ h1]
      nlinarith only [hs0, hs1, mul_nonneg hs0.le (by linarith only [hs1] : 0 ≤ 3 / 4 - s)]
    have h6 : b ≤ (1 + 4 / d) * a := by
      have h7 : 4 / d = 4 * s := by rw [hs, mul_one_div]
      rw [h7]
      exact h3.trans (mul_le_mul_of_nonneg_right (h4.trans h5) ha0.le)
    linarith only [h6, t2, t3]
  · -- the value is far from the mean
    have h1 : 1 / d ^ 4 = s ^ 4 := by rw [hs, _root_.one_div_pow]
    rw [h1] at hm
    have h2 : s ^ 4 ≤ s / 2 := by
      have h3 : s ^ 3 ≤ (3 / 4) ^ 3 := pow_le_pow_left₀ hs0.le hs1 3
      have h4 := mul_le_mul_of_nonneg_left (h3.trans (by norm_num : ((3 : ℝ) / 4) ^ 3 ≤ 1 / 2)) hs0.le
      calc s ^ 4 = s * s ^ 3 := by ring
        _ ≤ s * (1 / 2) := h4
        _ = s / 2 := by ring
    have h3 : s / 2 * v ≤ m - w := by nlinarith only [hm, h, mul_le_mul_of_nonneg_right h2 hv0.le]
    have h4 : (s / 2 * v) ^ 2 ≤ (w - m) ^ 2 := by
      have h5 := pow_le_pow_left₀ (by positivity) h3 2
      nlinarith only [h5]
    have h5 : d / 2 * a ≤ 2 * d ^ 3 / v ^ 2 * a * (w - m) ^ 2 := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h4 (by positivity))
      have h6 : d = d * (s * d) ^ 2 := by rw [hsd, one_pow, mul_one]
      calc d / 2 * a = d * (s * d) ^ 2 / 2 * a := by rw [← h6]
        _ = _ := by
          field_simp
    have h6 : b ≤ a⁻¹ / (2 * d) * b ^ 2 + d / 2 * a := by
      have h7 : a⁻¹ / (2 * d) * b ^ 2 + d / 2 * a - b = a⁻¹ / (2 * d) * (b - d * a) ^ 2 := by
        field_simp
        ring
      have h8 : 0 ≤ a⁻¹ / (2 * d) * (b - d * a) ^ 2 := by positivity
      linarith only [h7, h8]
    have h7 : 0 ≤ (1 + 4 / d) * a := by positivity
    linarith only [h5, h6, h7]

/-- The sum of the inequality `rpow_neg_le_of_mean` over a probability distribution. -/
theorem sum_rpow_neg_le {N : ℕ} {p l : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i) (hl : ∀ i, 0 ≤ l i) (hsum : ∑ i, p i = 1)
    {L v m d K : ℝ} (hL : 1 ≤ L) (hv : 1 ≤ v) (hd : 4 / 3 ≤ d) (hm : (1 - 1 / d ^ 4) * v ≤ m)
    (hvar : ∑ i, p i * (l i - m) ^ 2 ≤ K * v ^ 2 / d ^ 4)
    (hgate : ∑ i, p i * (L + l i) ^ (-(1 / 512) : ℝ) ≤ 10 * (L + v) ^ (-(1 / 512) : ℝ)) :
    ∑ i, p i * (L + l i) ^ (-(1 / 1024) : ℝ) ≤ (1 + (9 + 2 * K) / d) * (L + v) ^ (-(1 / 1024) : ℝ) := by
  have hd0 : 0 < d := by linarith only [hd]
  have hv0 : 0 < v := by linarith only [hv]
  have hLv : 0 < L + v := by linarith only [hL, hv]
  have hpoint : ∀ i, (L + l i) ^ (-(1 / 1024) : ℝ) ≤ (1 + 4 / d) * (L + v) ^ (-(1 / 1024) : ℝ) +
      (L + v) ^ (1 / 1024 : ℝ) / (2 * d) * (L + l i) ^ (-(1 / 512) : ℝ) +
      2 * d ^ 3 / v ^ 2 * (L + v) ^ (-(1 / 1024) : ℝ) * (l i - m) ^ 2 := fun i => by
    have h1 := rpow_neg_le_of_mean (r := 1 / 1024) hL (by norm_num) (by norm_num) hv (hl i) hd hm
    rwa [show (-(2 * (1 / 1024)) : ℝ) = -(1 / 512) by norm_num] at h1
  have e1 : (L + v) ^ (1 / 1024 : ℝ) * (L + v) ^ (-(1 / 512) : ℝ) = (L + v) ^ (-(1 / 1024) : ℝ) := by
    rw [← Real.rpow_add hLv]
    norm_num
  obtain ⟨a, ha⟩ : ∃ a, a = (L + v) ^ (-(1 / 1024) : ℝ) := ⟨_, rfl⟩
  rw [← ha] at e1 ⊢
  simp only [← ha] at hpoint
  have ha0 : 0 < a := by
    rw [ha]
    exact Real.rpow_pos_of_pos hLv _
  obtain ⟨b, hb⟩ : ∃ b, b = (L + v) ^ (1 / 1024 : ℝ) := ⟨_, rfl⟩
  have hb0 : 0 < b := by
    rw [hb]
    exact Real.rpow_pos_of_pos hLv _
  rw [← hb] at e1
  simp only [← hb] at hpoint
  have h2 : ∑ i, p i * (L + l i) ^ (-(1 / 1024) : ℝ) ≤ (1 + 4 / d) * a +
      b / (2 * d) * ∑ i, p i * (L + l i) ^ (-(1 / 512) : ℝ) + 2 * d ^ 3 / v ^ 2 * a * ∑ i, p i * (l i - m) ^ 2 := by
    calc _ ≤ ∑ i, p i * ((1 + 4 / d) * a + b / (2 * d) * (L + l i) ^ (-(1 / 512) : ℝ) +
          2 * d ^ 3 / v ^ 2 * a * (l i - m) ^ 2) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hp i)
      _ = (1 + 4 / d) * a * ∑ i, p i + b / (2 * d) * ∑ i, p i * (L + l i) ^ (-(1 / 512) : ℝ) +
          2 * d ^ 3 / v ^ 2 * a * ∑ i, p i * (l i - m) ^ 2 := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [hsum, mul_one]
  have h3 : b / (2 * d) * ∑ i, p i * (L + l i) ^ (-(1 / 512) : ℝ) ≤ 5 / d * a := by
    refine (mul_le_mul_of_nonneg_left hgate (by positivity)).trans_eq ?_
    rw [← e1]
    field_simp
    norm_num
  have h4 : 2 * d ^ 3 / v ^ 2 * a * ∑ i, p i * (l i - m) ^ 2 ≤ 2 * K / d * a := by
    refine (mul_le_mul_of_nonneg_left hvar (by positivity)).trans_eq ?_
    field_simp
  refine (h2.trans (add_le_add (add_le_add le_rfl h3) h4)).trans_eq ?_
  ring

/-! ## One more site of the block -/

section Step

variable {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α] {R M : Finset (Fin n)} {x y : Fin n} {L : ℝ}

/-- The bound for one gate, in an eigenvector that is invariant under the unitaries on the block. -/
theorem re_inner_shiftRpow_gate_le (hq : 2 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1)
    (hM : Disjoint M {y})
    (hx : Disjoint {x} (M ∪ {y})) (hR : Disjoint R ({x} ∪ (M ∪ {y}))) {Y : OpSpace n q t α} (hY1 : ‖Y‖ = 1)
    (hY : hsCLM (regionCE t 0 α ({x} ∪ (M ∪ {y}))) Y = Y) {v : ℝ} (hv0 : 0 ≤ v)
    (hv : regionV q t α (R ∪ ({x} ∪ (M ∪ {y}))) Y = (v : ℂ) • Y) :
    (⟪Y, shiftRpow L (regionV q t α (R ∪ ({x} ∪ M))) (-(1 / 512)) Y⟫_ℂ).re ≤ 10 * (L + v) ^ (-(1 / 512) : ℝ) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hxy : Disjoint ({x} : Finset (Fin n)) {y} := (Finset.disjoint_union_right.1 hx).2
  have hR' : Disjoint (R ∪ M) ({x} ∪ {y}) := by
    rw [Finset.disjoint_union_left]
    refine ⟨hR.mono_right (Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_right), ?_⟩
    exact Finset.disjoint_union_right.2 ⟨(Finset.disjoint_union_right.1 hx).1.symm, hM⟩
  have hsub : ({x} ∪ {y} : Finset (Fin n)) ⊆ {x} ∪ (M ∪ {y}) :=
    Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_right
  have h1 := proj_gate_shiftRpow_le (refAction n q t α) (by omega) hb hR' hxy
    (isStarProjection_regionCE (t := t) (α := α) ({x} ∪ (M ∪ {y}))) fun u => R_mul_regionCE hsub u
  have e1 : R ∪ M ∪ {x} = R ∪ ({x} ∪ M) := by rw [Finset.union_assoc, Finset.union_comm M]
  have e2 : R ∪ M ∪ ({x} ∪ {y}) = R ∪ ({x} ∪ (M ∪ {y})) := by
    rw [Finset.union_assoc, ← Finset.union_assoc M, Finset.union_comm M, Finset.union_assoc {x}]
  rw [e1, e2] at h1
  have h4 : (⟪Y, shiftRpow L (regionV q t α (R ∪ ({x} ∪ (M ∪ {y})))) (-(1 / 512)) Y⟫_ℂ).re =
      (L + v) ^ (-(1 / 512) : ℝ) := by
    rw [Rqc.shiftRpow_apply_of_eigenvector hL0 (regionV_nonneg _) hv, inner_smul_right, Complex.re_ofReal_mul,
      inner_self_eq_norm_sq_to_K, hY1]
    simp
  refine (re_inner_le_of_conj_le (isStarProjection_regionCE ({x} ∪ (M ∪ {y}))) h1 hY).trans ?_
  have h5 : 0 ≤ (L + v) ^ (-(1 / 512) : ℝ) := Real.rpow_nonneg (add_nonneg hL0.le hv0) _
  rw [← h4] at h5 ⊢
  exact mul_le_mul_of_nonneg_right tenth_rpow_le h5

/-- **One more site of an averaged block**, on a joint eigenvector. -/
theorem re_inner_shiftRpow_le (hq : 2 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) (hM : Disjoint M {y})
    (hx : Disjoint {x} (M ∪ {y})) (hR : Disjoint R ({x} ∪ (M ∪ {y}))) {Y : OpSpace n q t α} (hY1 : ‖Y‖ = 1)
    (hY : hsCLM (regionCE t 0 α ({x} ∪ (M ∪ {y}))) Y = Y) {v v₀ : ℝ}
    (hv : regionV q t α (R ∪ ({x} ∪ (M ∪ {y}))) Y = (v : ℂ) • Y) (hv₀ : regionV q t α R Y = (v₀ : ℂ) • Y) :
    (⟪Y, shiftRpow L (regionV q t α (R ∪ ({x} ∪ M))) (-(1 / 1024)) Y⟫_ℂ).re ≤
      (1 + (9 + 86 * (q : ℝ) ^ 6) / √((q : ℝ) ^ (M.card + 1))) * (L + v) ^ (-(1 / 1024) : ℝ) := by
  have hq1 : 1 ≤ q := by omega
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hST : R ∪ ({x} ∪ M) ⊆ R ∪ ({x} ∪ (M ∪ {y})) :=
    Finset.union_subset_union (Finset.Subset.refl _)
      (Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_left)
  set d : ℝ := √((q : ℝ) ^ (M.card + 1)) with hd
  have hD2 : (2 : ℝ) ≤ (q : ℝ) ^ (M.card + 1) :=
    hq2.trans (le_self_pow₀ (by linarith only [hq2]) (Nat.succ_ne_zero _))
  have hdD : d ^ 2 = (q : ℝ) ^ (M.card + 1) := Real.sq_sqrt (by linarith only [hD2])
  have hd1 : 4 / 3 ≤ d := Real.le_sqrt_of_sq_le (by linarith only [hD2])
  have hd0 : 0 < d := by linarith only [hd1]
  have hself : (⟪Y, Y⟫_ℂ).re = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hY1]
    simp
  have hvnn : 0 ≤ v := by
    have h1 := (ContinuousLinearMap.nonneg_iff_isPositive.1
      (regionV_nonneg (q := q) (t := t) (α := α) (R ∪ ({x} ∪ (M ∪ {y}))))).re_inner_nonneg_right Y
    rw [hv, inner_smul_right, inner_self_eq_norm_sq_to_K, hY1] at h1
    simpa using h1
  have hLv : 0 < L + v := by linarith only [hL0, hvnn]
  have hK0 : 0 ≤ (9 + 86 * (q : ℝ) ^ 6) / d := by positivity
  rcases lt_or_ge v 1 with hv1 | hv1
  · -- all operators vanish on `Y`
    have h1 := regionV_apply_eq_zero_of_lt_one hq1 hST hvnn hv1 hv
    have h2 := regionV_apply_eq_zero_of_lt_one hq1 (Finset.Subset.refl _) hvnn hv1 hv
    have h3 : v = 0 := by
      rw [h2] at hv
      have h4 : Y ≠ 0 := fun h => by
        rw [h, norm_zero] at hY1
        exact zero_ne_one hY1
      exact Complex.ofReal_eq_zero.1 ((smul_eq_zero.1 hv.symm).resolve_right h4)
    rw [Rqc.shiftRpow_apply_of_eigenvector hL0 (regionV_nonneg _) (v := 0)
      (h1.trans (by rw [Complex.ofReal_zero, zero_smul])), inner_smul_right, Complex.re_ofReal_mul, hself, h3, mul_one]
    exact le_mul_of_one_le_left (Real.rpow_nonneg (by linarith only [hL0]) _) (by linarith only [hK0])
  · obtain ⟨m, hm1, hm2⟩ := exists_variance_regionV_le hq hM hx hR hY1 hY hv1 hv hv₀
    obtain ⟨N, p, l, hp, hl, hsum, hf, hvar⟩ :=
      exists_spectral_weights (regionV_nonneg (q := q) (t := t) (α := α) (R ∪ ({x} ∪ M))) Y
    rw [hY1, one_pow] at hsum
    rw [hvar m] at hm2
    have hgate := re_inner_shiftRpow_gate_le hq hL hb hM hx hR hY1 hY hvnn hv
    have e1 : (⟪Y, shiftRpow L (regionV q t α (R ∪ ({x} ∪ M))) (-(1 / 512)) Y⟫_ℂ).re =
        ∑ i, p i * (L + l i) ^ (-(1 / 512) : ℝ) := hf _
    have e2 : (⟪Y, shiftRpow L (regionV q t α (R ∪ ({x} ∪ M))) (-(1 / 1024)) Y⟫_ℂ).re =
        ∑ i, p i * (L + l i) ^ (-(1 / 1024) : ℝ) := hf _
    rw [e1] at hgate
    rw [e2]
    have e3 : ((q : ℝ) ^ (M.card + 1)) ^ 2 = d ^ 4 := by rw [← hdD, ← pow_mul]
    rw [e3] at hm1 hm2
    refine (sum_rpow_neg_le hp hl hsum hL hv1 hd1 hm1 hm2 hgate).trans_eq ?_
    rw [show (2 : ℝ) * (43 * (q : ℝ) ^ 6) = 86 * (q : ℝ) ^ 6 by ring]

/-- **One more site of an averaged block.** -/
theorem averaged_site_le (hq : 2 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) (hM : Disjoint M {y})
    (hx : Disjoint {x} (M ∪ {y})) (hR : Disjoint R ({x} ∪ (M ∪ {y}))) :
    hsCLM (regionCE t 0 α ({x} ∪ (M ∪ {y}))) * shiftRpow L (regionV q t α (R ∪ ({x} ∪ M))) (-(1 / 1024)) *
        hsCLM (regionCE t 0 α ({x} ∪ (M ∪ {y}))) ≤
      (1 + (9 + 86 * (q : ℝ) ^ 6) / √((q : ℝ) ^ (M.card + 1))) •
        (shiftRpow L (regionV q t α (R ∪ ({x} ∪ (M ∪ {y})))) (-(1 / 1024)) *
          hsCLM (regionCE t 0 α ({x} ∪ (M ∪ {y})))) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  set E : OpSpace n q t α →L[ℂ] OpSpace n q t α := hsCLM (regionCE t 0 α ({x} ∪ (M ∪ {y}))) with hE
  set C : ℝ := 1 + (9 + 86 * (q : ℝ) ^ 6) / √((q : ℝ) ^ (M.card + 1)) with hC
  have hEp : IsStarProjection E := isStarProjection_regionCE _
  have hST : R ∪ ({x} ∪ M) ⊆ R ∪ ({x} ∪ (M ∪ {y})) :=
    Finset.union_subset_union (Finset.Subset.refl _)
      (Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_left)
  have cET : Commute E (regionV q t α (R ∪ ({x} ∪ (M ∪ {y})))) :=
    (commute_regionV_regionCE (Or.inl Finset.subset_union_right)).symm
  have cER : Commute E (regionV q t α R) := (commute_regionV_regionCE (Or.inr (Or.inr hR.symm))).symm
  have cST : Commute (shiftRpow L (regionV q t α (R ∪ ({x} ∪ M))) (-(1 / 1024)))
      (regionV q t α (R ∪ ({x} ∪ (M ∪ {y})))) := (Rqc.commute_shiftRpow (commute_regionV (Or.inr (Or.inl hST))) _).symm
  have cSR : Commute (shiftRpow L (regionV q t α (R ∪ ({x} ∪ M))) (-(1 / 1024))) (regionV q t α R) :=
    (Rqc.commute_shiftRpow (commute_regionV (Or.inl Finset.subset_union_left)) _).symm
  have cTT : Commute (shiftRpow L (regionV q t α (R ∪ ({x} ∪ (M ∪ {y})))) (-(1 / 1024)))
      (regionV q t α (R ∪ ({x} ∪ (M ∪ {y})))) := (Rqc.commute_shiftRpow (Commute.refl _) _).symm
  have cTR : Commute (shiftRpow L (regionV q t α (R ∪ ({x} ∪ (M ∪ {y})))) (-(1 / 1024))) (regionV q t α R) :=
    (Rqc.commute_shiftRpow (commute_regionV (Or.inl Finset.subset_union_left)) _).symm
  have hsym : ∀ u w : OpSpace n q t α, ⟪u, E w⟫_ℂ = ⟪E u, w⟫_ℂ := fun u w => (hEp.isSelfAdjoint.isSymmetric u w).symm
  refine Rqc.le_of_joint_eigenvectors (V := regionV q t α (R ∪ ({x} ∪ (M ∪ {y})))) (W := regionV q t α R) ?_ ?_
    (isSelfAdjoint_regionV _) (isSelfAdjoint_regionV _) (commute_regionV (Or.inr (Or.inl Finset.subset_union_left)))
    ((cET.mul_left cST).mul_left cET) ((cER.mul_left cSR).mul_left cER) ?_ ?_ fun v v₀ ψ _ hv hv₀ => ?_
  · have h := (Rqc.isSelfAdjoint_shiftRpow (L := L) (regionV q t α (R ∪ ({x} ∪ M))) (-(1 / 1024))).conjugate E
    rwa [hEp.isSelfAdjoint.star_eq] at h
  · exact Rqc.isSelfAdjoint_real_smul C (((Rqc.isSelfAdjoint_shiftRpow _ _).commute_iff hEp.isSelfAdjoint).1
      (Rqc.commute_shiftRpow cET _).symm)
  · rw [Rqc.real_smul_clm_eq]
    exact (cTT.mul_left cET).smul_left _
  · rw [Rqc.real_smul_clm_eq]
    exact (cTR.mul_left cER).smul_left _
  · obtain ⟨Z, hZ⟩ : ∃ Z, Z = E ψ := ⟨_, rfl⟩
    have hEZ : E Z = Z := by rw [hZ, ← mul_apply_eq_comp, hEp.isIdempotentElem.eq]
    have hvZ : regionV q t α (R ∪ ({x} ∪ (M ∪ {y}))) Z = (v : ℂ) • Z := by
      rw [hZ]
      exact Rqc.apply_eigenvector_of_commute cET hv
    have hvZ₀ : regionV q t α R Z = (v₀ : ℂ) • Z := by
      rw [hZ]
      exact Rqc.apply_eigenvector_of_commute cER hv₀
    have e1 : ⟪ψ, (E * shiftRpow L (regionV q t α (R ∪ ({x} ∪ M))) (-(1 / 1024)) * E) ψ⟫_ℂ =
        ⟪Z, shiftRpow L (regionV q t α (R ∪ ({x} ∪ M))) (-(1 / 1024)) Z⟫_ℂ := by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hsym, ← hZ]
    have e2 : ⟪ψ, Z⟫_ℂ = ((‖Z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hEZ, hsym, ← hZ, hEZ, inner_self_eq_norm_sq_to_K]
      norm_cast
    have e3 : (⟪ψ, (C • (shiftRpow L (regionV q t α (R ∪ ({x} ∪ (M ∪ {y})))) (-(1 / 1024)) * E)) ψ⟫_ℂ).re =
        C * (L + v) ^ (-(1 / 1024) : ℝ) * ‖Z‖ ^ 2 := by
      rw [Rqc.real_smul_clm_eq, _root_.smul_apply, mul_apply_eq_comp, ← hZ,
        Rqc.shiftRpow_apply_of_eigenvector hL0 (regionV_nonneg _) hvZ, inner_smul_right, inner_smul_right, e2,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, mul_assoc]
    rw [e1, e3]
    rcases eq_or_ne Z 0 with hZ0 | hZ0
    · rw [hZ0, map_zero, inner_zero_right, Complex.zero_re, norm_zero]
      simp
    · -- normalize
      have hn : 0 < ‖Z‖ := norm_pos_iff.2 hZ0
      have hnC : ((‖Z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
      obtain ⟨Y, hYZ⟩ : ∃ Y, Y = ((‖Z‖⁻¹ : ℝ) : ℂ) • Z := ⟨_, rfl⟩
      have hZY : Z = ((‖Z‖ : ℝ) : ℂ) • Y := by
        rw [hYZ, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne', Complex.ofReal_one, one_smul]
      have hY1 : ‖Y‖ = 1 := by
        rw [hYZ, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn), inv_mul_cancel₀ hn.ne']
      have h1 := re_inner_shiftRpow_le (t := t) (α := α) hq hL hb hM hx hR hY1
        (by rw [hYZ, map_smul]; exact congrArg _ hEZ) (v := v) (v₀ := v₀)
        (by rw [hYZ, map_smul, hvZ, smul_comm]) (by rw [hYZ, map_smul, hvZ₀, smul_comm])
      have h2 : (⟪Z, shiftRpow L (regionV q t α (R ∪ ({x} ∪ M))) (-(1 / 1024)) Z⟫_ℂ).re =
          ‖Z‖ ^ 2 * (⟪Y, shiftRpow L (regionV q t α (R ∪ ({x} ∪ M))) (-(1 / 1024)) Y⟫_ℂ).re := by
        conv_lhs => rw [hZY]
        rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
          Complex.re_ofReal_mul, sq]
      rw [h2, mul_comm (C * _)]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

end Step

/-! ## An averaged block of any size -/

section Block

variable {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α] {S A : Finset (Fin n)} {L : ℝ}

/-- The part of a block `A` that lies in a region, in the form that is needed to add one more site `y` of `A`. -/
theorem exists_block_part {U : Finset (Fin n)} {x y : Fin n} (hxA : x ∈ A) (hxS : x ∈ S) (hyA : y ∈ A) (hyS : y ∉ S)
    (hyU : y ∉ U) (hU : U ⊆ A \ S) : ∃ M : Finset (Fin n), Disjoint M {y} ∧ Disjoint {x} (M ∪ {y}) ∧
      {x} ∪ (M ∪ {y}) ⊆ A ∧ Disjoint (S \ A) ({x} ∪ (M ∪ {y})) ∧ S \ A ∪ ({x} ∪ M) = S ∪ U ∧
      S \ A ∪ ({x} ∪ (M ∪ {y})) = S ∪ insert y U ∧ U.card ≤ M.card := by
  have hUA : ∀ z ∈ U, z ∈ A ∧ z ∉ S := fun z hz => Finset.mem_sdiff.1 (hU hz)
  have hxU : x ∉ U := fun h => (hUA x h).2 hxS
  have hxy : x ≠ y := fun h => hyS (h ▸ hxS)
  obtain ⟨M, hMd⟩ : ∃ M : Finset (Fin n), M = ((A ∩ S) ∪ U).erase x := ⟨_, rfl⟩
  have hmM : ∀ z, z ∈ M ↔ z ≠ x ∧ (z ∈ A ∧ z ∈ S ∨ z ∈ U) := fun z => by
    rw [hMd, Finset.mem_erase, Finset.mem_union, Finset.mem_inter]
  have hblock : {x} ∪ (M ∪ {y}) ⊆ A := fun z hz => by
    rcases Finset.mem_union.1 hz with h1 | h1
    · rw [Finset.mem_singleton.1 h1]
      exact hxA
    · rcases Finset.mem_union.1 h1 with h2 | h2
      · rcases ((hmM z).1 h2).2 with h3 | h3
        · exact h3.1
        · exact (hUA z h3).1
      · rw [Finset.mem_singleton.1 h2]
        exact hyA
  have e1 : S \ A ∪ ({x} ∪ M) = S ∪ U := by
    ext z
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, hmM]
    constructor
    · rintro (h | h | ⟨-, h | h⟩)
      · exact Or.inl h.1
      · exact Or.inl (h ▸ hxS)
      · exact Or.inl h.2
      · exact Or.inr h
    · intro h
      by_cases hzx : z = x
      · exact Or.inr (Or.inl hzx)
      · rcases h with h | h
        · by_cases hzA : z ∈ A
          · exact Or.inr (Or.inr ⟨hzx, Or.inl ⟨hzA, h⟩⟩)
          · exact Or.inl ⟨h, hzA⟩
        · exact Or.inr (Or.inr ⟨hzx, Or.inr h⟩)
  refine ⟨M, Finset.disjoint_singleton_right.2 fun h => ?_, Finset.disjoint_singleton_left.2 fun h => ?_, hblock,
    Finset.disjoint_left.2 fun z hz hz' => (Finset.mem_sdiff.1 hz).2 (hblock hz'), e1, ?_,
    Finset.card_le_card fun z hz => (hmM z).2 ⟨fun h => hxU (h ▸ hz), Or.inr hz⟩⟩
  · rcases ((hmM y).1 h).2 with h1 | h1
    · exact hyS h1.2
    · exact hyU h1
  · rcases Finset.mem_union.1 h with h1 | h1
    · exact ((hmM x).1 h1).1 rfl
    · exact hxy (Finset.mem_singleton.1 h1)
  · rw [← Finset.union_assoc {x}, ← Finset.union_assoc, e1, Finset.union_assoc, Finset.union_comm U, ← Finset.insert_eq]

theorem shiftRpow_regionV_nonneg (hL : 1 ≤ L) (S : Finset (Fin n)) (r : ℝ) : 0 ≤ shiftRpow L (regionV q t α S) r :=
  cfc_nonneg fun _ hz => Real.rpow_nonneg
    (add_nonneg (zero_le_one.trans hL) (spectrum_nonneg_of_nonneg (regionV_nonneg S) hz)) _

/-- One more site of the block, for the average over the whole block. -/
theorem averaged_block_insert_le (hq : 2 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) {x y : Fin n}
    {U : Finset (Fin n)} (hxA : x ∈ A) (hxS : x ∈ S) (hyA : y ∈ A) (hyS : y ∉ S) (hyU : y ∉ U) (hU : U ⊆ A \ S) :
    hsCLM (regionCE t 0 α A) * shiftRpow L (regionV q t α (S ∪ U)) (-(1 / 1024)) * hsCLM (regionCE t 0 α A) ≤
      (1 + (9 + 86 * (q : ℝ) ^ 6) * (√q)⁻¹ ^ (U.card + 1)) •
        (hsCLM (regionCE t 0 α A) * shiftRpow L (regionV q t α (S ∪ insert y U)) (-(1 / 1024)) *
          hsCLM (regionCE t 0 α A)) := by
  obtain ⟨M, hM, hx, hblock, hR, e1, e2, hcard⟩ := exists_block_part hxA hxS hyA hyS hyU hU
  have h1 := averaged_site_le (t := t) (α := α) hq hL hb hM hx hR
  rw [e1, e2] at h1
  have hEp : IsStarProjection (hsCLM (regionCE (q := q) t 0 α A)) := isStarProjection_regionCE A
  -- the average over the whole block absorbs the average over the part
  refine (conj_le_of_conj_le hEp (regionCE_mul_regionCE' hblock) (regionCE_mul_regionCE hblock) h1).trans
    (real_smul_le_smul (conj_nonneg_of_nonneg hEp (shiftRpow_regionV_nonneg hL _ _)) (add_le_add le_rfl ?_))
  -- the numerical factor
  have hq1 : 1 ≤ √(q : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ q))
  have h7 : √((q : ℝ) ^ (M.card + 1)) = √(q : ℝ) ^ (M.card + 1) := by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg (q : ℝ)) (M.card + 1)), ← pow_mul, mul_comm (M.card + 1), pow_mul,
      Real.sq_sqrt (Nat.cast_nonneg q)]
  rw [h7, div_eq_mul_inv, ← inv_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (inv_nonneg.2 (Real.sqrt_nonneg _)) (inv_le_one_of_one_le₀ hq1)
    (Nat.succ_le_succ hcard)) (by positivity)

/-- A part `U` of the block is added to the region. The factor is at most `exp(4 K)`, whatever the size of `U`. -/
theorem averaged_block_aux (hq : 2 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) {x : Fin n} (hxA : x ∈ A)
    (hxS : x ∈ S) (U : Finset (Fin n)) : U ⊆ A \ S →
      hsCLM (regionCE t 0 α A) * shiftRpow L (regionV q t α S) (-(1 / 1024)) * hsCLM (regionCE t 0 α A) ≤
        Real.exp (4 * (9 + 86 * (q : ℝ) ^ 6) * (1 - (√q)⁻¹ ^ U.card)) •
          (hsCLM (regionCE t 0 α A) * shiftRpow L (regionV q t α (S ∪ U)) (-(1 / 1024)) *
            hsCLM (regionCE t 0 α A)) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hsq : 5 / 4 ≤ √(q : ℝ) := Real.le_sqrt_of_sq_le (by linarith only [hq2])
  have hθ0 : 0 < (√(q : ℝ))⁻¹ := inv_pos.2 (by linarith only [hsq])
  have hθ1 : (√(q : ℝ))⁻¹ ≤ 4 / 5 := by
    rw [inv_le_comm₀ (by linarith only [hsq]) (by norm_num)]
    linarith only [hsq]
  induction U using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.card_empty, pow_zero, sub_self, mul_zero, Real.exp_zero, one_smul, Finset.union_empty]
  | insert y U hyU ih =>
    intro hU
    have hU' : U ⊆ A \ S := (Finset.subset_insert y U).trans hU
    have hyA := Finset.mem_sdiff.1 (hU (Finset.mem_insert_self y U))
    refine le_smul_of_le_smul (Real.exp_nonneg _) (ih hU')
      (averaged_block_insert_le hq hL hb hxA hxS hyA.1 hyA.2 hyU hU')
      (conj_nonneg_of_nonneg (isStarProjection_regionCE A) (shiftRpow_regionV_nonneg hL _ _)) ?_
    rw [Finset.card_insert_of_notMem hyU]
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = (√(q : ℝ))⁻¹ := ⟨_, rfl⟩
    obtain ⟨K, hK⟩ : ∃ K, K = 9 + 86 * (q : ℝ) ^ 6 := ⟨_, rfl⟩
    have hK0 : 0 ≤ K := by
      rw [hK]
      positivity
    rw [← hθ] at hθ0 hθ1 ⊢
    rw [← hK]
    calc Real.exp (4 * K * (1 - θ ^ U.card)) * (1 + K * θ ^ (U.card + 1))
        ≤ Real.exp (4 * K * (1 - θ ^ U.card)) * Real.exp (K * θ ^ (U.card + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
          have h8 := Real.add_one_le_exp (K * θ ^ (U.card + 1))
          linarith only [h8]
      _ = Real.exp (4 * K * (1 - θ ^ U.card) + K * θ ^ (U.card + 1)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (4 * K * (1 - θ ^ (U.card + 1))) := by
          refine Real.exp_le_exp.2 ?_
          have h9 : 0 ≤ K * θ ^ U.card * (4 - 5 * θ) := by
            refine mul_nonneg (mul_nonneg hK0 (pow_nonneg hθ0.le _)) ?_
            linarith only [hθ1]
          have h10 : θ ^ (U.card + 1) = θ ^ U.card * θ := pow_succ _ _
          rw [h10]
          linarith only [h9]

/-- **An averaged block that meets a region**, with a given constant `L`. -/
theorem averaged_block_le (hq : 2 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) (hAS : (A ∩ S).Nonempty) :
    hsCLM (regionCE t 0 α A) * shiftRpow L (regionV q t α S) (-(1 / 1024)) * hsCLM (regionCE t 0 α A) ≤
      Real.exp (4 * (9 + 86 * (q : ℝ) ^ 6)) •
        (hsCLM (regionCE t 0 α A) * shiftRpow L (regionV q t α (S ∪ A)) (-(1 / 1024)) * hsCLM (regionCE t 0 α A)) := by
  obtain ⟨x, hx⟩ := hAS
  have h1 := averaged_block_aux (t := t) (α := α) hq hL hb (Finset.mem_inter.1 hx).1 (Finset.mem_inter.1 hx).2 (A \ S)
    (Finset.Subset.refl _)
  rw [Finset.union_sdiff_self_eq_union] at h1
  refine h1.trans (real_smul_le_smul (conj_nonneg_of_nonneg (isStarProjection_regionCE A)
    (shiftRpow_regionV_nonneg hL _ _)) (Real.exp_le_exp.2 ?_))
  have h2 : 0 ≤ (√(q : ℝ))⁻¹ ^ (A \ S).card := by positivity
  have h3 : 0 ≤ 4 * (9 + 86 * (q : ℝ) ^ 6) := by positivity
  linarith only [mul_nonneg h3 h2]

/-- The factor in `averaged_block_mul_le`. -/
def blockConst (q : ℕ) : ℝ := Real.exp (4 * (9 + 86 * (q : ℝ) ^ 6))

theorem one_le_blockConst (q : ℕ) : 1 ≤ blockConst q := Real.one_le_exp (by positivity)

/-- **An averaged block that meets a region.** The constants `L` and `blockConst q` depend on `q` only, not on the sizes
of the block and the region or on the number of copies. The exponent `1/1024` is absolute. -/
theorem averaged_block_mul_le (hq : 2 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1)
    (hAS : (A ∩ S).Nonempty) :
    hsCLM (regionCE t 0 α A) * shiftRpow L (regionV q t α S) (-(1 / 1024)) * hsCLM (regionCE t 0 α A) ≤
      blockConst q • (shiftRpow L (regionV q t α (S ∪ A)) (-(1 / 1024)) * hsCLM (regionCE t 0 α A)) := by
  refine (averaged_block_le hq hL hb hAS).trans_eq ?_
  have h1 : Commute (hsCLM (regionCE t 0 α A)) (regionV q t α (S ∪ A)) :=
    (commute_regionV_regionCE (Or.inl Finset.subset_union_right)).symm
  rw [(Rqc.commute_shiftRpow h1 _).eq, mul_assoc, (isStarProjection_regionCE A).isIdempotentElem.eq, blockConst]

end Block

/-! ## One gate between a region and an averaged block -/

/-- A threshold `w'` halfway between `τ` and `w`. -/
theorem exists_middle_threshold {τ w : ℝ} (hτ : 0 ≤ τ) (hw : 0 ≤ w) (h : (1 + τ) / (1 + w) < 1) :
    ∃ w' z : ℝ, 0 ≤ w' ∧ 0 < z ∧ z ≤ 1 ∧ z * z = (1 + τ) / (1 + w)
      ∧ (1 + τ) / (1 + w') = z ∧ (1 + w') / (1 + w) = z := by
  have h1τ : 0 < 1 + τ := by linarith only [hτ]
  have h1w : 0 < 1 + w := by linarith only [hw]
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (1 + τ) / (1 + w) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρ]
    exact div_pos h1τ h1w
  rw [← hρ] at h ⊢
  have hz0 : 0 < √ρ := Real.sqrt_pos.2 hρ0
  have hzz : √ρ * √ρ = ρ := Real.mul_self_sqrt hρ0.le
  have hz1 : √ρ ≤ 1 := Real.sqrt_le_one.2 h.le
  have hw1 : 1 + ((1 + τ) / √ρ - 1) = (1 + τ) / √ρ := by rw [add_sub_cancel]
  refine ⟨(1 + τ) / √ρ - 1, √ρ, ?_, hz0, hz1, hzz, ?_, ?_⟩
  · rw [sub_nonneg, le_div_iff₀ hz0, one_mul]
    linarith only [hz1, hτ]
  · rw [hw1, div_div_eq_mul_div, mul_div_cancel_left₀ _ h1τ.ne']
  · rw [hw1, div_div, mul_comm (√ρ), ← div_div, ← hρ, div_eq_iff hz0.ne', hzz]

/-- The factor of a spectral projection, in units of `(1 + a) / (1 + b)`. -/
theorem shift_ratio_rpow_le {L a b r z : ℝ} (hL : 1 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 / 1024 ≤ r) (hr1 : r ≤ 1)
    (hz0 : 0 < z) (hz1 : z ≤ 1) (hab : (1 + a) / (1 + b) = z) :
    ((L + a) / (L + b)) ^ r ≤ L * (z * z) ^ (1 / 2048 : ℝ) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have h1 : (L + a) / (L + b) ≤ L * z := by
    rw [← hab, ← mul_div_assoc]
    refine div_le_div₀ (by positivity) ?_ (by positivity) (by linarith only [hL])
    nlinarith only [mul_nonneg (sub_nonneg.2 hL) ha]
  have h2 : 0 ≤ (L + a) / (L + b) := by positivity
  calc ((L + a) / (L + b)) ^ r ≤ (L * z) ^ r := Real.rpow_le_rpow h2 h1 (by linarith only [hr])
    _ = L ^ r * z ^ r := Real.mul_rpow hL0.le hz0.le
    _ ≤ L ^ (1 : ℝ) * z ^ (1 / 1024 : ℝ) :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le hL hr1) (Real.rpow_le_rpow_of_exponent_ge hz0 hz1 hr)
          (Real.rpow_nonneg hz0.le _) (Real.rpow_nonneg hL0.le _)
    _ = L * (z * z) ^ (1 / 2048 : ℝ) := by
        rw [Real.rpow_one, Real.mul_rpow hz0.le hz0.le, ← Real.rpow_add hz0]
        norm_num

section GateBlock

variable {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α] {R S : Finset (Fin n)} {L : ℝ}

/-- One gate between a region and an averaged block; the gate is the pair of a site `x` of the region and a site `y` of
the block. -/
theorem norm_pair_averagedBlock_le (hq : 2 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) {x y : Fin n}
    (hRS : Disjoint R S) (hxR : x ∈ R) (hyS : y ∈ S) {τ w : ℝ} (hτ : 0 ≤ τ) (hw : 0 ≤ w) :
    ‖hsCLM (regionCE (q := q) t 0 α ({x} ∪ {y})) * regionVLow q t α R τ * hsCLM (regionCE t 0 α S) *
        (1 - regionVLow q t α (R ∪ S) w)‖ ^ 2 ≤
      (blockConst q + 10) * L * ((1 + τ) / (1 + w)) ^ (1 / 2048 : ℝ) := by
  have hC1 := one_le_blockConst q
  have hEp : IsStarProjection (hsCLM (regionCE (q := q) t 0 α ({x} ∪ {y}))) := isStarProjection_regionCE _
  have hFp : IsStarProjection (hsCLM (regionCE (q := q) t 0 α S)) := isStarProjection_regionCE _
  have hPR := isStarProjection_regionVLow (q := q) (t := t) (α := α) R τ
  have hPT := (isStarProjection_regionVLow (q := q) (t := t) (α := α) (R ∪ S) w).one_sub
  rcases le_or_gt 1 ((1 + τ) / (1 + w)) with hρ1 | hρ1
  · -- the bound is trivial
    exact (norm_sq_four_proj_le_one hEp hPR hFp hPT).trans (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith only [hC1]) hL) (Real.one_le_rpow hρ1 (by norm_num)))
  -- a threshold for the region with the end of the gate
  obtain ⟨w', z, hw'0, hz0, hz1, hzz, hr1, hr2⟩ := exists_middle_threshold hτ hw hρ1
  rw [← hzz]
  have hyR : y ∉ R := fun h => Finset.disjoint_left.1 hRS h hyS
  have hxy : Disjoint ({x} : Finset (Fin n)) {y} := Finset.disjoint_singleton.2 fun h => hyR (h ▸ hxR)
  have hR' : Disjoint (R.erase x) ({x} ∪ {y}) := by
    rw [Finset.disjoint_union_right, Finset.disjoint_singleton_right, Finset.disjoint_singleton_right]
    exact ⟨Finset.notMem_erase x R, fun h => hyR (Finset.mem_of_mem_erase h)⟩
  have e1 : R.erase x ∪ {x} = R := by rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hxR]
  have e2 : R.erase x ∪ ({x} ∪ {y}) = R ∪ {y} := by rw [← Finset.union_assoc, e1]
  have e3 : R ∪ {y} ∪ S = R ∪ S := by
    rw [Finset.union_assoc, Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 hyS)]
  have hsub : ({x} ∪ {y} : Finset (Fin n)) ⊆ R ∪ {y} :=
    Finset.union_subset_union (Finset.singleton_subset_iff.2 hxR) (Finset.Subset.refl _)
  -- the average over the block `S`, which meets `R ∪ {y}`
  have hB : ‖regionVLow q t α (R ∪ {y}) w' * hsCLM (regionCE t 0 α S) * (1 - regionVLow q t α (R ∪ S) w)‖ ^ 2 ≤
      blockConst q * (L * (z * z) ^ (1 / 2048 : ℝ)) := by
    have h1 := averaged_block_le (t := t) (α := α) hq hL hb (S := R ∪ {y}) (A := S)
      ⟨y, Finset.mem_inter.2 ⟨hyS, Finset.mem_union_right _ (Finset.mem_singleton_self y)⟩⟩
    rw [e3] at h1
    refine (norm_specLow_mul_proj_mul_le (regionV_nonneg _) (regionV_nonneg _) hFp
      (commute_regionV_regionCE (Or.inl Finset.subset_union_right)).symm hL (Real.exp_nonneg _) (by norm_num) hw'0 hw
      h1).trans ?_
    exact mul_le_mul_of_nonneg_left (shift_ratio_rpow_le hL hw'0 hw le_rfl (by norm_num) hz0 hz1 hr2)
      (Real.exp_nonneg _)
  -- one gate at `R`
  have hG : ‖regionVLow q t α R τ * hsCLM (regionCE t 0 α ({x} ∪ {y})) * (1 - regionVLow q t α (R ∪ {y}) w')‖ ^ 2 ≤
      10 * (L * (z * z) ^ (1 / 2048 : ℝ)) := by
    have h1 := proj_gate_shiftRpow_le (refAction n q t α) (by omega) hb hR' hxy hEp fun u =>
      R_mul_regionCE (Finset.Subset.refl _) u
    rw [e1, e2] at h1
    refine (norm_specLow_mul_proj_mul_le (regionV_nonneg _) (regionV_nonneg _) hEp
      (commute_regionV_regionCE (Or.inl hsub)).symm hL (Real.rpow_nonneg (by norm_num) _) (by norm_num)
        hτ hw'0 h1).trans ?_
    exact mul_le_mul tenth_rpow_le (shift_ratio_rpow_le hL hτ hw'0 (by norm_num) (by norm_num) hz0 hz1 hr1)
      (Real.rpow_nonneg (by positivity) _) (by norm_num)
  -- the two parts
  refine (norm_sq_two_steps_le hEp hPR hFp (isStarProjection_regionVLow _ _) hPT
    (commute_regionVLow_regionCE (Or.inl hsub) w')
    (commute_regionVLow (Or.inr (Or.inl Finset.subset_union_left)) w' τ) hB hG).trans_eq ?_
  ring

/-- **One gate between a region and an averaged block.** The exponent `1/2048` is absolute, and the constant depends on
`q` only. The proof uses one gate at the region `R` and the average over the block `S`, which meets `R ∪ {y}` in the end
`y` of the gate. -/
theorem norm_gate_averagedBlock_le (hq : 2 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) {e : Edge n}
    (hRS : Disjoint R S) (he : e.1.1 ∈ R ∧ e.1.2 ∈ S ∨ e.1.2 ∈ R ∧ e.1.1 ∈ S) {τ w : ℝ} (hτ : 0 ≤ τ) (hw : 0 ≤ w) :
    ‖hsCLM (gateCE (q := q) t 0 α e) * regionVLow q t α R τ * hsCLM (regionCE t 0 α S) *
        (1 - regionVLow q t α (R ∪ S) w)‖ ^ 2 ≤
      (blockConst q + 10) * L * ((1 + τ) / (1 + w)) ^ (1 / 2048 : ℝ) := by
  rw [gateCE_eq_regionCE_pair]
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Finset.insert_eq]
    exact norm_pair_averagedBlock_le hq hL hb hRS h1 h2 hτ hw
  · rw [Finset.pair_comm, Finset.insert_eq]
    exact norm_pair_averagedBlock_le hq hL hb hRS h1 h2 hτ hw

end GateBlock

end StrongKDesign

end
