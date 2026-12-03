import RqcLean.Haar.SlotTwirl
import RqcLean.Entropy.SectorDefect
import RqcLean.Haar.PauliTwirl

/-!
# The complete local entropy defect of the mixed twirl (Eisert's notes, Lemma 5.3)

On the register `(Idx d p × Idx d p') × α` (`p` forward and `p'` conjugate replicas of `ℂ^d`, a spectator or
reference `α`), compare the mixed twirl `E = mixedCE` (of `U^{⊗p} ⊗ Ū^{⊗p'}`) with the independent twirl
`F = indepCE` (of `U^{⊗p} ⊗ V̄^{⊗p'}`, `RqcLean/Haar/SlotTwirl.lean`). With `Q = pairKerProj d p p' ⊗ 1` (the
projector onto the common kernel of the pairing projectors `Ω_{ij}`, `RqcLean/Haar/MixedCommutant.lean`),
`α = pairAlpha d p p' = 1 − (p + p' − 2)/d` (Lemma 5.1, `RqcLean/Haar/MixedPairing.lean`) and
`ζ = p p' / (α d²)`:

  `D(E ρ‖F ρ) ≤ w · log d^{2(p+p')} − (1 − w) log(1 − ζ)`,   `w = re tr((1 − Q) ρ)`,

for every positive definite state `ρ`, if `p, p' ≥ 1`, `α > 0`, `ζ < 1` (`Drel_mixedCE_indepCE_le`). This is Eisert's
(5.8) with `h = d`, `r = p + p'`, `Tr(P_B ρ) = w`; for `0 ≤ ζ` the weaker form `≤ 2(p + p') log d · w − log(1 − ζ)`
is `Drel_mixedCE_indepCE_le'`.

The spectator is treated blockwise: a matrix `M` on `n × α` commutes with every `π(g) ⊗ 1` iff each block
`blk M a b = (M (i, a) (j, b))_{ij}` commutes with every `π(g)` (`inRepCommutant_kronRep_one_iff`), and
`(A ⊗ 1) M (B ⊗ 1)` has blocks `A (blk M a b) B`. So the compression (5.9) and the centrality of `Q` follow block by
block from the `Fin d` statements of `MixedCommutant`.

## Main results

* `blk_kron_one_mul` (blocks `blk` of `RqcLean/Haar/PauliTwirl.lean`), `blk_mul_kron_one`, `blk_ext`, `inRepCommutant_kronRep_one_iff`;
* `commute_pairKerProjA_of_mixedCE` (`Q` central in `Fix E`), `exists_indepCE_compress` (`Q Fix(E) Q = Q Fix(F) Q`);
* `posSemidef_indepCE_pairKerProjA_sub` (`F Q ⪰ (1 − ζ) 1`, from Lemma 5.1 and `F(Ω_{ij}) = I/d²`),
  `posDef_indepCE_pairKerComplA` (`F(1 − Q) ⪰ d⁻² 1 ≻ 0`);
* `sectorDefectData_mixedCE`: the bundled hypotheses (`SectorDefectData`, `RqcLean/Entropy/SectorDefect.lean`);
* **`Drel_mixedCE_indepCE_le`**, `Drel_mixedCE_indepCE_le'` (Lemma 5.3).
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace Rqc

open Weingarten

/-! ## Blocks of a matrix on `n × α` -/

section Blocks

variable {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α] [DecidableEq α]

theorem sub_kronecker' {m k : Type*} (A B : Matrix m m ℂ) (C : Matrix k k ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext x y
  simp only [kroneckerMap_apply, Matrix.sub_apply, sub_mul]

omit [DecidableEq n] in
theorem blk_kron_one_mul (A : Matrix n n ℂ) (M : Matrix (n × α) (n × α) ℂ) (a b : α) :
    blk ((A ⊗ₖ (1 : Matrix α α ℂ)) * M) a b = A * blk M a b := by
  ext i j
  simp only [blk, of_apply, mul_apply, kroneckerMap_apply, one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  simp

omit [DecidableEq n] in
theorem blk_mul_kron_one (A : Matrix n n ℂ) (M : Matrix (n × α) (n × α) ℂ) (a b : α) :
    blk (M * (A ⊗ₖ (1 : Matrix α α ℂ))) a b = blk M a b * A := by
  ext i j
  simp only [blk, of_apply, mul_apply, kroneckerMap_apply, one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
  simp

omit [Fintype n] [DecidableEq n] [Fintype α] [DecidableEq α] in
theorem blk_ext {M N : Matrix (n × α) (n × α) ℂ} (h : ∀ a b, blk M a b = blk N a b) : M = N := by
  ext ⟨i, a⟩ ⟨j, b⟩
  have := congrArg (fun X : Matrix n n ℂ => X i j) (h a b)
  simpa [blk] using this

/-- The matrix with blocks `f a b`. -/
def ofBlk (f : α → α → Matrix n n ℂ) : Matrix (n × α) (n × α) ℂ := Matrix.of fun x y => f x.2 y.2 x.1 y.1

omit [Fintype n] [DecidableEq n] [Fintype α] [DecidableEq α] in
theorem blk_ofBlk (f : α → α → Matrix n n ℂ) (a b : α) : blk (ofBlk f) a b = f a b := rfl

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **The commutant of `π ⊗ 1`, blockwise**: `M` commutes with every `π(g) ⊗ 1_α` iff every block of `M` commutes
with every `π(g)`. -/
theorem inRepCommutant_kronRep_one_iff (π : G →ₜ* unitaryGroup n ℂ) (M : Matrix (n × α) (n × α) ℂ) :
    InRepCommutant (kronRep π (1 : G →ₜ* unitaryGroup α ℂ)) M ↔ ∀ a b, InRepCommutant π (blk M a b) := by
  constructor
  · intro h a b g
    have := congrArg (fun X => blk X a b) (h g)
    simp only [coe_kronRep] at this
    rw [show ((1 : G →ₜ* unitaryGroup α ℂ) g : Matrix α α ℂ) = 1 from rfl, blk_kron_one_mul,
      blk_mul_kron_one] at this
    exact this
  · intro h g
    rw [coe_kronRep, show ((1 : G →ₜ* unitaryGroup α ℂ) g : Matrix α α ℂ) = 1 from rfl]
    refine blk_ext fun a b => ?_
    rw [blk_kron_one_mul, blk_mul_kron_one]
    exact h a b g

omit [DecidableEq n] in
theorem commute_kron_one_of_blk {A : Matrix n n ℂ} {M : Matrix (n × α) (n × α) ℂ}
    (h : ∀ a b, Commute A (blk M a b)) : Commute (A ⊗ₖ (1 : Matrix α α ℂ)) M :=
  blk_ext fun a b => by rw [blk_kron_one_mul, blk_mul_kron_one]; exact h a b

omit [DecidableEq n] in
theorem blk_kron_one_mul_mul (A B : Matrix n n ℂ) (M : Matrix (n × α) (n × α) ℂ) (a b : α) :
    blk ((A ⊗ₖ (1 : Matrix α α ℂ)) * M * (B ⊗ₖ (1 : Matrix α α ℂ))) a b = A * blk M a b * B := by
  rw [blk_mul_kron_one, blk_kron_one_mul]

end Blocks

/-! ## The mixed and the independent twirl on `Q` -/

section Defect

variable {d p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- `Q ⊗ 1_α` with `Q = pairKerProj d p p'`. -/
def pairKerProjA (d p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] : Matrix (MReg d p p' α) (MReg d p p' α) ℂ :=
  pairKerProj d p p' ⊗ₖ (1 : Matrix α α ℂ)

theorem conjTranspose_pairKerProjA : (pairKerProjA d p p' α)ᴴ = pairKerProjA d p p' α := by
  rw [pairKerProjA, conjTranspose_kronecker, conjTranspose_one, isHermitian_pairKerProj.eq]

theorem pairKerProjA_mul_self : pairKerProjA d p p' α * pairKerProjA d p p' α = pairKerProjA d p p' α := by
  rw [pairKerProjA, ← mul_kronecker_mul, pairKerProj_mul_self, Matrix.mul_one]

theorem one_sub_pairKerProjA :
    1 - pairKerProjA d p p' α = (1 - pairKerProj d p p') ⊗ₖ (1 : Matrix α α ℂ) := by
  rw [pairKerProjA, sub_kronecker', one_kronecker_one]

theorem inRepCommutant_mixedRepA_iff (M : Matrix (MReg d p p' α) (MReg d p p' α) ℂ) :
    InRepCommutant (mixedRepA d p p' α) M ↔ ∀ a b, InRepCommutant (mixedRep d p p') (blk M a b) :=
  inRepCommutant_kronRep_one_iff _ M

theorem mixedCE_pairKerProjA : mixedCE d p p' α (pairKerProjA d p p' α) = pairKerProjA d p p' α := by
  refine groupTwirl_of_inRepCommutant haarU ?_
  rw [inRepCommutant_mixedRepA_iff]
  intro a b
  have : blk (pairKerProjA d p p' α) a b = if a = b then pairKerProj d p p' else 0 := by
    ext i j
    simp only [blk, pairKerProjA, of_apply, kroneckerMap_apply, one_apply]
    split_ifs <;> simp
  rw [this]
  split_ifs
  · exact pairKerProj_inRepCommutant
  · intro g; simp

theorem inRepCommutant_of_mixedCE {Y : Matrix (MReg d p p' α) (MReg d p p' α) ℂ}
    (hY : mixedCE d p p' α Y = Y) : InRepCommutant (mixedRepA d p p' α) Y := by
  rw [← hY]; exact inRepCommutant_groupTwirl haarU _ _

/-- **`Q` is central in `Fix E`** (Eisert (5.9), first half, with the spectator). -/
theorem commute_pairKerProjA_of_mixedCE {Y : Matrix (MReg d p p' α) (MReg d p p' α) ℂ}
    (hY : mixedCE d p p' α Y = Y) : Commute (pairKerProjA d p p' α) Y := by
  have h := (inRepCommutant_mixedRepA_iff Y).1 (inRepCommutant_of_mixedCE hY)
  exact commute_kron_one_of_blk fun a b => commute_pairKerProj_of_inRepCommutant (h a b)

theorem tpow_map_conj (k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (tpow k A).map (starRingEnd ℂ) = tpow k (A.map (starRingEnd ℂ)) := by
  ext x y
  simp only [map_apply, tpow_apply, map_prod]

/-- Elements of the independent commutant commute with `U^{⊗p} ⊗ 1` and with `1 ⊗ V̄^{⊗p'}`. -/
theorem commute_of_mem_indepSpan {Y : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ}
    (hY : Y ∈ indepSpan d p p') (A B : Matrix (Fin d) (Fin d) ℂ) :
    Commute (tpow p A ⊗ₖ tpow p' B) Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨σ₁, σ₂⟩, rfl⟩ := hx
    show _ * _ = _ * _
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, permOp_mul_tpow, permOp_mul_tpow]
  | zero => exact Commute.zero_right _
  | add x y _ _ hx hy => exact hx.add_right hy
  | smul c x _ hx => exact hx.smul_right c

theorem indepCE_eq_of_blk_mem {Y : Matrix (MReg d p p' α) (MReg d p p' α) ℂ}
    (hY : ∀ a b, blk Y a b ∈ indepSpan d p p') : indepCE d p p' α Y = Y := by
  have hf : InRepCommutant (fwdRepA d p p' α) Y := by
    intro U
    rw [coe_fwdRepA]
    have h := commute_kron_one_of_blk (α := α)
      (A := tpow p (U : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (1 : Matrix (Idx d p') (Idx d p') ℂ)) (M := Y)
      fun a b => by
        have := commute_of_mem_indepSpan (hY a b) (U : Matrix (Fin d) (Fin d) ℂ) 1
        rwa [tpow_one] at this
    exact h.eq
  have hc : InRepCommutant (conjRepA d p p' α) Y := by
    intro U
    rw [coe_conjRepA, tpow_map_conj]
    have h := commute_kron_one_of_blk (α := α)
      (A := (1 : Matrix (Idx d p) (Idx d p) ℂ) ⊗ₖ tpow p' ((U : Matrix (Fin d) (Fin d) ℂ).map (starRingEnd ℂ)))
      (M := Y) fun a b => by
        have := commute_of_mem_indepSpan (hY a b) 1 ((U : Matrix (Fin d) (Fin d) ℂ).map (starRingEnd ℂ))
        rwa [tpow_one] at this
    exact h.eq
  rw [indepCE, LinearMap.comp_apply, fwdCE, groupTwirl_of_inRepCommutant haarU hf, conjCE,
    groupTwirl_of_inRepCommutant haarU hc]

/-- **Compression** (Eisert (5.9), second half, with the spectator): for every `E`-fixed `σ` there is an `F`-fixed
`Y` with `Q σ Q = Q Y Q`. -/
theorem exists_indepCE_compress {σ : Matrix (MReg d p p' α) (MReg d p p' α) ℂ} (hσ : mixedCE d p p' α σ = σ) :
    ∃ Y, indepCE d p p' α Y = Y ∧
      pairKerProjA d p p' α * σ * pairKerProjA d p p' α = pairKerProjA d p p' α * Y * pairKerProjA d p p' α := by
  have h := (inRepCommutant_mixedRepA_iff σ).1 (inRepCommutant_of_mixedCE hσ)
  choose Yf hYf hYq using fun a b => exists_pairKerProj_compress (h a b)
  refine ⟨ofBlk Yf, indepCE_eq_of_blk_mem fun a b => hYf a b, blk_ext fun a b => ?_⟩
  rw [pairKerProjA, blk_kron_one_mul_mul, blk_kron_one_mul_mul, blk_ofBlk, hYq]

/-- `ζ = p p' / (α d²)`. -/
def pairZeta (d p p' : ℕ) : ℝ := (p * p' : ℝ) / (pairAlpha d p p' * (d : ℝ) ^ 2)

theorem indepCE_pairSum_kron_one (hd : 0 < d) :
    indepCE d p p' α (pairSum d p p' ⊗ₖ (1 : Matrix α α ℂ))
      = ((p * p' : ℝ) / d) • (1 : Matrix (MReg d p p' α) (MReg d p p' α) ℂ) := by
  rw [pairSum, sum_kronecker_right, map_sum]
  simp_rw [sum_kronecker_right, map_sum, indepCE_pairOp_kron_one hd]
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
    ← smul_assoc, ← smul_assoc, ← Complex.coe_smul]
  congr 1
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- **`F Q ⪰ (1 − ζ) 1`** (Eisert (5.10)), from Lemma 5.1 and `F(Ω_{ij}) = I/d²`. -/
theorem posSemidef_indepCE_pairKerProjA_sub (hd : 0 < d) (hα : 0 < pairAlpha d p p') :
    (indepCE d p p' α (pairKerProjA d p p' α) - (1 - pairZeta d p p') • (1 : Matrix _ _ ℂ)).PosSemidef := by
  have h51 := pairKerCompl_le_pairSum_div (p := p) (p' := p') hd hα
  have hk := (h51.kronecker (PosSemidef.one (n := α) (R := ℂ)))
  have hF := (isCondExp_indepCE d p p' α).posSemidef _ hk
  rw [sub_kronecker', smul_kronecker, map_sub, LinearMap.map_smul_of_tower, indepCE_pairSum_kron_one hd,
    ← one_sub_pairKerProjA, map_sub, (isCondExp_indepCE d p p' α).map_one, smul_smul] at hF
  convert hF using 1
  rw [pairZeta, sub_smul, one_smul]
  have : (pairAlpha d p p' * d)⁻¹ * ((p * p' : ℝ) / d) = (p * p' : ℝ) / (pairAlpha d p p' * (d : ℝ) ^ 2) := by
    field_simp
  rw [this]
  abel

/-- **`F(1 − Q) ⪰ d⁻² 1 ≻ 0`** for `p, p' ≥ 1`, from `Ω_{ij} ⪯ P` and `F(Ω_{ij}) = I/d²`. -/
theorem posDef_indepCE_pairKerComplA [Nonempty α] (hd : 0 < d) (hp : 1 ≤ p) (hp' : 1 ≤ p') :
    (indepCE d p p' α (1 - pairKerProjA d p p' α)).PosDef := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have h := posSemidef_smul_pairKerCompl_sub_pairOp (p := p) (p' := p') hd ⟨0, hp⟩ ⟨0, hp'⟩
  have hk := (h.kronecker (PosSemidef.one (n := α) (R := ℂ)))
  have hF := (isCondExp_indepCE d p p' α).posSemidef _ hk
  rw [sub_kronecker', smul_kronecker, map_sub, LinearMap.map_smul_of_tower, indepCE_pairOp_kron_one hd,
    ← one_sub_pairKerProjA] at hF
  -- `F(1 − Q) = d⁻¹ (d F(1 − Q) − d⁻¹ 1) + d⁻² 1`
  have hpd : ((((d : ℝ) ^ 2)⁻¹ : ℝ) • (1 : Matrix (MReg d p p' α) (MReg d p p' α) ℂ)).PosDef :=
    PosDef.one.smul (by positivity)
  have h2 := hpd.add_posSemidef (hF.smul (inv_pos.2 hdR).le)
  convert h2 using 1
  have e : ((d : ℝ)⁻¹ : ℝ) • ((d : ℂ)⁻¹ • (1 : Matrix (MReg d p p' α) (MReg d p p' α) ℂ))
      = ((((d : ℝ) ^ 2)⁻¹ : ℝ) : ℝ) • (1 : Matrix (MReg d p p' α) (MReg d p p' α) ℂ) := by
    rw [← Complex.coe_smul ((d : ℝ)⁻¹), smul_smul, ← Complex.coe_smul]
    congr 1
    push_cast
    ring
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hdR.ne', one_smul, e]
  abel

/-- **The hypotheses of Lemma 5.3 hold for the mixed and the independent twirl** (bundled, for transport to other
registers with `SectorDefectData.pull`). -/
theorem sectorDefectData_mixedCE [Nonempty α] (hd : 0 < d) (hp : 1 ≤ p) (hp' : 1 ≤ p')
    (hα : 0 < pairAlpha d p p') (hζ : pairZeta d p p' < 1) :
    SectorDefectData (mixedCE d p p' α) (indepCE d p p' α) (pairKerProjA d p p' α) (pairZeta d p p')
      ((d : ℝ) ^ (2 * (p + p'))) where
  condExp_left := isCondExp_mixedCE d p p' α
  condExp_right := isCondExp_indepCE d p p' α
  right_comp_left := indepCE_mixedCE
  left_comp_right := mixedCE_indepCE
  proj_herm := conjTranspose_pairKerProjA
  proj_idem := pairKerProjA_mul_self
  left_proj := mixedCE_pairKerProjA
  central _ hY := commute_pairKerProjA_of_mixedCE hY
  compress _ hσ := exists_indepCE_compress hσ
  zeta_lt := hζ
  right_proj := posSemidef_indepCE_pairKerProjA_sub hd hα
  right_compl := posDef_indepCE_pairKerComplA hd hp hp'
  index_pos := by positivity
  index _ hX := posSemidef_smul_indepCE_sub hX

/-- **Eisert's Lemma 5.3** (complete local entropy defect). For `p, p' ≥ 1`, `α = pairAlpha d p p' > 0` and
`ζ = pairZeta d p p' = p p'/(α d²) < 1`, every positive definite state `ρ` on `(Idx d p × Idx d p') × α` satisfies
`D(E ρ‖F ρ) ≤ w · log d^{2(p+p')} − (1 − w) log(1 − ζ)` with `w = re tr((1 − Q) ρ)` the weight of the paired sector,
`E` the mixed and `F` the independent twirl. -/
theorem Drel_mixedCE_indepCE_le (hd : 0 < d) (hp : 1 ≤ p) (hp' : 1 ≤ p') (hα : 0 < pairAlpha d p p')
    (hζ : pairZeta d p p' < 1) {ρ : Matrix (MReg d p p' α) (MReg d p p' α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    Drel (mixedCE d p p' α ρ) (indepCE d p p' α ρ)
      ≤ ((1 - pairKerProjA d p p' α) * ρ).trace.re * Real.log ((d : ℝ) ^ (2 * (p + p')))
        - (1 - ((1 - pairKerProjA d p p' α) * ρ).trace.re) * Real.log (1 - pairZeta d p p') := by
  have : Nonempty (MReg d p p' α) := Fintype.card_pos_iff.1 (card_pos_of_re_trace htr)
  have : Nonempty α := ⟨this.some.2⟩
  exact Drel_condExp_sector_le (isCondExp_mixedCE d p p' α) (isCondExp_indepCE d p p' α) indepCE_mixedCE
    mixedCE_indepCE conjTranspose_pairKerProjA pairKerProjA_mul_self mixedCE_pairKerProjA
    (fun Y hY => commute_pairKerProjA_of_mixedCE hY) (fun σ hσ => exists_indepCE_compress hσ) hζ
    (posSemidef_indepCE_pairKerProjA_sub hd hα) (posDef_indepCE_pairKerComplA hd hp hp')
    (by positivity) (fun X hX => posSemidef_smul_indepCE_sub hX) hρ htr

/-- **Lemma 5.3, eq. (5.8) form**: `D(E ρ‖F ρ) ≤ 2(p + p') log d · w − log(1 − ζ)`. -/
theorem Drel_mixedCE_indepCE_le' (hd : 0 < d) (hp : 1 ≤ p) (hp' : 1 ≤ p') (hα : 0 < pairAlpha d p p')
    (hζ : pairZeta d p p' < 1) {ρ : Matrix (MReg d p p' α) (MReg d p p' α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    Drel (mixedCE d p p' α ρ) (indepCE d p p' α ρ)
      ≤ 2 * (p + p') * Real.log d * ((1 - pairKerProjA d p p' α) * ρ).trace.re - Real.log (1 - pairZeta d p p') := by
  have : Nonempty (MReg d p p' α) := Fintype.card_pos_iff.1 (card_pos_of_re_trace htr)
  have : Nonempty α := ⟨this.some.2⟩
  have hζ0 : 0 ≤ pairZeta d p p' := by unfold pairZeta; positivity
  have h := Drel_condExp_sector_le' (isCondExp_mixedCE d p p' α) (isCondExp_indepCE d p p' α) indepCE_mixedCE
    mixedCE_indepCE conjTranspose_pairKerProjA pairKerProjA_mul_self mixedCE_pairKerProjA
    (fun Y hY => commute_pairKerProjA_of_mixedCE hY) (fun σ hσ => exists_indepCE_compress hσ) hζ0 hζ
    (posSemidef_indepCE_pairKerProjA_sub hd hα) (posDef_indepCE_pairKerComplA hd hp hp')
    (by positivity) (fun X hX => posSemidef_smul_indepCE_sub hX) hρ htr
  rw [Real.log_pow] at h
  push_cast at h
  linarith

end Defect

end Rqc
