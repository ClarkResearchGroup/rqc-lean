import StrongKDesign.Tools.BellDefect.Crossing
import RqcLean.Entropy.Sector.MixedTwirl
import RqcLean.Haar.Weingarten.AllDegrees
import RqcLean.Haar.Weingarten.Polarization

/-!
# The Bell defect commutes with the range of the independent twirl

Sector `(r + 1, r' + 1)`, register `PReg n q (r + 1) (r' + 1) × α`, Bell defect `K_A = P⁻¹ Σ_{ij} Ω_{ij,A}`
(`bellK`, `StrongKDesign/Tools/BellDefect/Crossing.lean`), independent twirl `F_A = latIndepCE A`. **Every operator
fixed by `F_A` commutes with `K_A`** (`commute_bellK_of_latIndepCE`; fact 3).

Proof. Through the region relabelling `regionMixedEquiv A`, `Σ_{ij} Ω_{ij,A} = h⁻¹ (S ⊗ 1)` with
`S = pairSum h p p' = Σ_{ij} pairOp h i j` (`h = q^{|A|}`), and `F_A` is the independent twirl `indepCE` of
`(Idx h p × Idx h p') × β`. An `indepCE`-fixed `Y` commutes with `(U^{⊗p} ⊗ 1) ⊗ 1` and `(1 ⊗ V̄^{⊗p'}) ⊗ 1`
for all unitaries `U`, `V`, so each of its blocks lies in the commutant of `U^{⊗p}` (resp. `V^{⊗p'}`), which is
spanned by the permutation operators (first fundamental theorem, `Rqc.Weingarten.mem_span_permOp`). The symmetric
slot sums `G_M = Σ_m (M on slot m)` (`symSlot`) commute with every permutation operator, hence `(G_M ⊗ 1) ⊗ 1` and
`(1 ⊗ G_M) ⊗ 1` commute with `Y`. Finally `S = Σ_{c,c'} (G_{cc'} ⊗ 1)(1 ⊗ G_{cc'})` with `G_{cc'} = G_{e_{cc'}}`
(`pairSum_eq_sum_symSlot`, from `pairOp_eq_sum_kron_slotOp`).

## Main definitions

* `symSlot M = Σ_m slotOp m M`.

## Main results

* `permOp_mul_slotOp_mul`, `permOp_mul_symSlot`, `commute_symSlot_of_inCommutant`;
* `commute_symSlot_kron_of_fwd`, `commute_one_kron_symSlot_of_conj`;
* `pairSum_eq_sum_symSlot`, **`commute_pairSum_of_indepCE`**: `S ⊗ 1` commutes with every `indepCE`-fixed operator;
* **`commute_bellK_of_latIndepCE`**, `commute_bellW_of_latIndepCE`: `K_A` and `W_A` commute with every operator
  fixed by `F_A` (`1 ≤ q`).
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

/-! ## Symmetric slot sums -/

section Sym

variable {d k : ℕ}

/-- The symmetric slot sum `G_M = Σ_m (M on slot m)` on `(ℂ^d)^{⊗k}`. -/
def symSlot (M : Matrix (Fin d) (Fin d) ℂ) : Matrix (Idx d k) (Idx d k) ℂ := ∑ m, slotOp m M

theorem permOp_mul_slotOp_mul (σ : Equiv.Perm (Fin k)) (m : Fin k) (M : Matrix (Fin d) (Fin d) ℂ) :
    permOp d σ * slotOp m M * permOp d σ⁻¹ = slotOp (σ m) M := by
  rw [slotOp_eq_tensorProd, slotOp_eq_tensorProd, permOp_mul_tensorProd_mul_permOp]
  congr 1
  funext t
  by_cases ht : t = σ m
  · subst ht
    simp
  · rw [Function.update_of_ne ht, Function.update_of_ne]
    intro h
    exact ht (by rw [← h]; simp)

/-- `G_M` commutes with every permutation operator. -/
theorem permOp_mul_symSlot (σ : Equiv.Perm (Fin k)) (M : Matrix (Fin d) (Fin d) ℂ) :
    permOp d σ * symSlot (k := k) M = symSlot M * permOp d σ := by
  have h : permOp d σ * symSlot (k := k) M * permOp d σ⁻¹ = symSlot M := by
    simp only [symSlot, Finset.mul_sum, Finset.sum_mul, permOp_mul_slotOp_mul]
    exact Equiv.sum_comp σ (fun m => slotOp m M)
  have hinv : permOp d σ⁻¹ * permOp d σ = 1 := by
    rw [permOp_mul]
    simp [permOp_one]
  calc permOp d σ * symSlot (k := k) M = permOp d σ * symSlot M * (permOp d σ⁻¹ * permOp d σ) := by
        rw [hinv, Matrix.mul_one]
    _ = symSlot M * permOp d σ := by rw [← Matrix.mul_assoc, h]

/-- `G_M` commutes with the commutant of `U^{⊗k}` (first fundamental theorem). -/
theorem commute_symSlot_of_inCommutant {Z : Matrix (Idx d k) (Idx d k) ℂ} (hZ : InCommutant d k Z)
    (M : Matrix (Fin d) (Fin d) ℂ) : Commute (symSlot M) Z := by
  have hZ' := mem_span_permOp hZ
  clear hZ
  induction hZ' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, rfl⟩ := hx
    exact (permOp_mul_symSlot σ M).symm
  | zero => exact Commute.zero_right _
  | add x y _ _ hx hy => exact hx.add_right hy
  | smul c x _ hx => exact hx.smul_right c

end Sym

/-! ## Commutation with the fixed points of the independent twirl -/

section Fix

variable {d p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- An operator commuting with every `(U^{⊗p} ⊗ 1) ⊗ 1` commutes with `(G_M ⊗ 1) ⊗ 1`. -/
theorem commute_symSlot_kron_of_fwd {Y : Matrix (MReg d p p' α) (MReg d p p' α) ℂ}
    (hY : InRepCommutant (fwdRepA d p p' α) Y) (M : Matrix (Fin d) (Fin d) ℂ) :
    Commute ((symSlot M ⊗ₖ (1 : Matrix (Idx d p') (Idx d p') ℂ)) ⊗ₖ (1 : Matrix α α ℂ)) Y := by
  have h1 := (inRepCommutant_kronRep_one_iff (kronRep (tpowRep d p) 1) Y).1 hY
  refine commute_kron_one_of_blk fun a b => ?_
  have h2 := (inRepCommutant_kronRep_one_iff (tpowRep d p) (blk Y a b)).1 (h1 a b)
  refine commute_kron_one_of_blk fun a' b' => ?_
  exact commute_symSlot_of_inCommutant (fun U => h2 a' b' U) M

/-- `(1 ⊗ B).submatrix swap swap = B ⊗ 1`. -/
theorem one_kron_submatrix_prodComm {ι κ : Type*} [DecidableEq ι] (B : Matrix κ κ ℂ) :
    ((1 : Matrix ι ι ℂ) ⊗ₖ B).submatrix (Equiv.prodComm κ ι) (Equiv.prodComm κ ι) = B ⊗ₖ (1 : Matrix ι ι ℂ) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, kroneckerMap_apply]
  exact mul_comm _ _

/-- An operator on `ι × Idx d p'` commuting with every `1 ⊗ V̄^{⊗p'}` commutes with `1 ⊗ G_M`. -/
theorem commute_one_kron_symSlot_of_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix (ι × Idx d p') (ι × Idx d p') ℂ}
    (hW : InRepCommutant (kronRep (1 : Rqc.UG d →ₜ* unitaryGroup ι ℂ) (conjRep (tpowRep d p'))) W)
    (M : Matrix (Fin d) (Fin d) ℂ) : Commute ((1 : Matrix ι ι ℂ) ⊗ₖ symSlot M) W := by
  set e := Equiv.prodComm (Idx d p') ι
  set W' := W.submatrix e e with hW'
  have hWW : W = W'.submatrix e.symm e.symm := by
    rw [hW', submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  -- the blocks of `W'` lie in the commutant of `V^{⊗p'}`
  have hblk : ∀ a b, InCommutant d p' (blk W' a b) := by
    intro a b U
    have hU' : (U : Matrix (Fin d) (Fin d) ℂ).map (starRingEnd ℂ) ∈ unitaryGroup (Fin d) ℂ :=
      map_conj_mem_unitaryGroup U.2
    have h := hW ⟨_, hU'⟩
    rw [coe_kronRep, show ((1 : Rqc.UG d →ₜ* unitaryGroup ι ℂ) ⟨_, hU'⟩ : Matrix ι ι ℂ) = 1 from rfl,
      coe_conjRep] at h
    have hmap : ((tpowRep d p' ⟨_, hU'⟩ : Matrix (Idx d p') (Idx d p') ℂ)).map (starRingEnd ℂ) =
        tpow p' (U : Matrix (Fin d) (Fin d) ℂ) := by
      show (tpow p' ((U : Matrix (Fin d) (Fin d) ℂ).map (starRingEnd ℂ))).map (starRingEnd ℂ) = _
      rw [tpow_map_conj, Matrix.map_map]
      congr 1
      ext x y
      simp
    rw [hmap] at h
    have h' := congrArg (fun X => (X.submatrix e e)) h
    rw [← submatrix_mul_equiv _ _ _ e _, ← submatrix_mul_equiv _ _ _ e _, ← hW'] at h'
    have hk : ((1 : Matrix ι ι ℂ) ⊗ₖ tpow p' (U : Matrix (Fin d) (Fin d) ℂ)).submatrix e e =
        tpow p' (U : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (1 : Matrix ι ι ℂ) :=
      one_kron_submatrix_prodComm _
    rw [hk] at h'
    have := congrArg (fun X => blk X a b) h'
    simp only [blk_kron_one_mul, blk_mul_kron_one] at this
    exact this
  have hc : Commute (symSlot M ⊗ₖ (1 : Matrix ι ι ℂ)) W' :=
    commute_kron_one_of_blk fun a b => commute_symSlot_of_inCommutant (hblk a b) M
  have hk : (1 : Matrix ι ι ℂ) ⊗ₖ symSlot M = (symSlot M ⊗ₖ (1 : Matrix ι ι ℂ)).submatrix e.symm e.symm := by
    rw [← one_kron_submatrix_prodComm, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  rw [hk, hWW]
  show _ * _ = _ * _
  rw [submatrix_mul_equiv, submatrix_mul_equiv, hc.eq]

/-- An operator commuting with every `(1 ⊗ V̄^{⊗p'}) ⊗ 1` commutes with `(1 ⊗ G_M) ⊗ 1`. -/
theorem commute_one_kron_symSlot_kron_of_conj {Y : Matrix (MReg d p p' α) (MReg d p p' α) ℂ}
    (hY : InRepCommutant (conjRepA d p p' α) Y) (M : Matrix (Fin d) (Fin d) ℂ) :
    Commute (((1 : Matrix (Idx d p) (Idx d p) ℂ) ⊗ₖ symSlot M) ⊗ₖ (1 : Matrix α α ℂ)) Y := by
  have h1 := (inRepCommutant_kronRep_one_iff (kronRep 1 (conjRep (tpowRep d p'))) Y).1 hY
  exact commute_kron_one_of_blk fun a b => commute_one_kron_symSlot_of_conj (h1 a b) M

theorem kron_sum_sum {ι κ m m' : Type*} [Fintype ι] [Fintype κ] (A : ι → Matrix m m ℂ) (B : κ → Matrix m' m' ℂ) :
    (∑ i, A i) ⊗ₖ (∑ j, B j) = ∑ i, ∑ j, A i ⊗ₖ B j := by
  ext x y
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul_sum]

/-- `S = Σ_{c,c'} (G_{cc'} ⊗ 1)(1 ⊗ G_{cc'})`, `G_{cc'} = symSlot (single c c' 1)`. -/
theorem pairSum_eq_sum_symSlot :
    pairSum d p p' = ∑ c : Fin d, ∑ c' : Fin d,
      (symSlot (Matrix.single c c' (1 : ℂ)) ⊗ₖ (1 : Matrix (Idx d p') (Idx d p') ℂ)) *
        ((1 : Matrix (Idx d p) (Idx d p) ℂ) ⊗ₖ symSlot (Matrix.single c c' (1 : ℂ))) := by
  have hk : ∀ (A : Matrix (Idx d p) (Idx d p) ℂ) (B : Matrix (Idx d p') (Idx d p') ℂ),
      (A ⊗ₖ (1 : Matrix (Idx d p') (Idx d p') ℂ)) * ((1 : Matrix (Idx d p) (Idx d p) ℂ) ⊗ₖ B) = A ⊗ₖ B :=
    fun A B => by rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  simp only [hk, symSlot, kron_sum_sum, pairSum, pairOp_eq_sum_kron_slotOp]
  calc ∑ i : Fin p, ∑ j : Fin p', ∑ c : Fin d, ∑ c' : Fin d,
        slotOp i (Matrix.single c c' (1 : ℂ)) ⊗ₖ slotOp j (Matrix.single c c' (1 : ℂ))
      = ∑ i : Fin p, ∑ c : Fin d, ∑ c' : Fin d, ∑ j : Fin p',
        slotOp i (Matrix.single c c' (1 : ℂ)) ⊗ₖ slotOp j (Matrix.single c c' (1 : ℂ)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ => Finset.sum_comm)

/-- **`S ⊗ 1` commutes with every operator fixed by the independent twirl.** -/
theorem commute_pairSum_of_indepCE {Y : Matrix (MReg d p p' α) (MReg d p p' α) ℂ}
    (hY : indepCE d p p' α Y = Y) : Commute (pairSum d p p' ⊗ₖ (1 : Matrix α α ℂ)) Y := by
  have hf : InRepCommutant (fwdRepA d p p' α) Y := hY ▸ inRepCommutant_fwdRepA_indepCE Y
  have hc : InRepCommutant (conjRepA d p p' α) Y := hY ▸ inRepCommutant_conjRepA_indepCE Y
  rw [pairSum_eq_sum_symSlot]
  simp only [sum_kronecker_right, kron_one_mul]
  exact Commute.sum_left _ _ _ fun c _ => Commute.sum_left _ _ _ fun c' _ =>
    (commute_symSlot_kron_of_fwd hf _).mul_left (commute_one_kron_symSlot_kron_of_conj hc _)

end Fix

/-! ## The Bell defect -/

section Bell

variable {n q r r' : ℕ} (α : Type) [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- `Σ_{ij} Ω_{ij,A} = h⁻¹ (S ⊗ 1)` in the region relabelling, `h = q^{|A|}`. -/
theorem sum_latPair_eq_pairSum (hq : 1 ≤ q) (A : Finset (Fin n)) :
    ∑ i, ∑ j, latPair (q := q) (r := r) (r' := r') α A i j =
      ((q ^ A.card : ℕ) : ℂ)⁻¹ • (pairSum (q ^ A.card) (r + 1) (r' + 1) ⊗ₖ
        (1 : Matrix (RegionSpec q A (r + 1) (r' + 1) α) (RegionSpec q A (r + 1) (r' + 1) α) ℂ)).submatrix
        (regionMixedEquiv A (r + 1) (r' + 1) α) (regionMixedEquiv A (r + 1) (r' + 1) α) := by
  simp only [latPair_eq_locOp hq, ← Finset.smul_sum, ← locOp_sum]
  rfl

/-- **`K_A` commutes with every operator fixed by `F_A`** (fact 3). -/
theorem commute_bellK_of_latIndepCE (hq : 1 ≤ q) {A : Finset (Fin n)}
    {X : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hX : latIndepCE (r + 1) (r' + 1) α A X = X) : Commute (bellK α A) X := by
  set Ψ := regionMixedEquiv (q := q) A (r + 1) (r' + 1) α
  have hb : regionIndepCE Ψ = latIndepCE (r + 1) (r' + 1) α A := indepBridge_regionMixedEquiv A (r + 1) (r' + 1) α
  set Y := X.submatrix Ψ.symm Ψ.symm with hYdef
  have hXY : X = Y.submatrix Ψ Ψ := by
    rw [hYdef, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  have hY : indepCE (q ^ A.card) (r + 1) (r' + 1) (RegionSpec q A (r + 1) (r' + 1) α) Y = Y := by
    have h := hX
    rw [← hb, regionIndepCE, pullMap_apply, ← hYdef] at h
    have h' := congrArg (fun Z => Z.submatrix Ψ.symm Ψ.symm) h
    simp only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at h'
    rw [h', hYdef]
  have hc := commute_pairSum_of_indepCE hY
  rw [bellK, sum_latPair_eq_pairSum α hq A]
  refine Commute.smul_left (Commute.smul_left ?_ _) _
  rw [hXY]
  show _ * _ = _ * _
  rw [submatrix_mul_equiv, submatrix_mul_equiv, hc.eq]

/-- `W_A` commutes with every operator fixed by `F_A`. -/
theorem commute_bellW_of_latIndepCE (hq : 1 ≤ q) {A : Finset (Fin n)} (R : ℝ)
    {X : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hX : latIndepCE (r + 1) (r' + 1) α A X = X) : Commute (bellW α R A) X :=
  (commute_bellK_of_latIndepCE α hq hX).add_left ((Commute.one_left X).smul_left _)

end Bell

end StrongKDesign

end
