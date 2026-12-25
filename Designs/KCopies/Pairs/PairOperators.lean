import RqcLean.Entropy.Pinching.Binary
import RqcLean.Haar.Mixed.Twirl11
import RqcLean.Matrix.Projections.Atoms
import Designs.KCopies.Pairs.PairInsertion

/-!
# The projection onto a pair of copies on a region

Sector `(r + 1, r' + 1)`, register `PReg n q (r + 1) (r' + 1) × α`. For a forward copy `i`, a conjugate copy `j` and a
set `B` of sites, `Ω_{ij,B} = latPair α B i j` is the projection onto the maximally entangled state of the parts of
the copies `i` and `j` on `B`, with the identity on everything else. `Ω_{ij} = globalPair α i j` is the one for all
sites.

## Main definitions

* `pairSplit α i j`: splits off the copies `i` and `j`; `pairRegionSplit B`: splits one copy into the sites of `B` and
  the others.
* `regionEpr B`: `Ω_B ⊗ 1` on two copies; `latPair`, `globalPair`.
* `SweepColour.pairLift α i j M`: the operator `M` of two copies, placed on the copies `i` and `j`.

## Main results

* `parRep_kron_one_submatrix_pairSplit`: after `pairSplit`, the representation is `(U ⊗ Ū) ⊗ (R_{r,r'}(U) ⊗ 1)`;
  `trace_kron_conj_eq`: a unitary on the second factor does not change the weight of `M ⊗ 1`.
* `globalPair_eq`: `Ω_{ij} = V_{ij} V_{ij}† ⊗ 1`; `latPair_mul_self`, `posSemidef_latPair`,
  `posSemidef_one_sub_latPair`: `Ω_{ij,B}` is an orthogonal projection; `regionEpr_apply`: its entries on two copies.
* `SweepColour.latPair_eq_pairLift`, `SweepColour.pairLift_mul`, `SweepColour.pairLift_injective`: `pairLift` is an
  injective homomorphism.
* `SweepColour.trace_regionEpr`, `SweepColour.trace_regionEpr_mul_eprOp`, `SweepColour.latPair_univ`: traces, and the
  case of all sites.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc hiding Reg UG embedGate

/-! ## Splitting off one forward and one conjugate copy -/

section Split

variable {n q r r' : ℕ} (α : Type*) [Fintype α] [DecidableEq α]

/-- Split off the forward copy `i` and the conjugate copy `j`:
`x ↦ ((x_i, x̄_j), (rest, a))`. -/
def pairSplit (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    PReg n q (r + 1) (r' + 1) × α ≃ (Reg n q × Reg n q) × (PReg n q r r' × α) where
  toFun x := ((x.1.1 i, x.1.2 j), ((Fin.removeNth i x.1.1, Fin.removeNth j x.1.2), x.2))
  invFun y := ((Fin.insertNth i y.1.1 y.2.1.1, Fin.insertNth j y.1.2 y.2.1.2), y.2.2)
  left_inv x := by
    obtain ⟨⟨u, w⟩, a⟩ := x
    simp
  right_inv y := by
    obtain ⟨⟨a, b⟩, ⟨u, w⟩, c⟩ := y
    simp

omit [Fintype α] in
/-- Under `pairSplit`, `R_{r+1,r'+1}(U) ⊗ 1 = (U ⊗ Ū) ⊗ (R_{r,r'}(U) ⊗ 1)`. -/
theorem parRep_kron_one_submatrix_pairSplit (U : Matrix (Reg n q) (Reg n q) ℂ) (i : Fin (r + 1))
    (j : Fin (r' + 1)) :
    (parRep (r + 1) (r' + 1) U ⊗ₖ (1 : Matrix α α ℂ)).submatrix (pairSplit α i j).symm (pairSplit α i j).symm =
      (U ⊗ₖ U.map star) ⊗ₖ (parRep r r' U ⊗ₖ (1 : Matrix α α ℂ)) := by
  ext ⟨⟨a, b⟩, ⟨u, w⟩, c⟩ ⟨⟨a', b'⟩, ⟨u', w'⟩, c'⟩
  simp only [submatrix_apply, kroneckerMap_apply, pairSplit, Equiv.coe_fn_symm_mk, map_apply]
  rw [parRep_insertNth]
  simp only [Fin.insertNth_apply_same, Fin.removeNth_insertNth]
  ring

/-- The weight of `M ⊗ 1` does not see a unitary acting on the second factor:
`tr((M ⊗ 1)(V ⊗ R) ρ (V ⊗ R)†) = tr((M ⊗ 1)(V ⊗ 1) ρ (V ⊗ 1)†)` for `R† R = 1`. -/
theorem trace_kron_conj_eq {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]
    (M V : Matrix κ κ ℂ) {R : Matrix β β ℂ} (hR : Rᴴ * R = 1) (ρ : Matrix (κ × β) (κ × β) ℂ) :
    ((M ⊗ₖ (1 : Matrix β β ℂ)) * ((V ⊗ₖ R) * ρ * (V ⊗ₖ R)ᴴ)).trace =
      ((M ⊗ₖ (1 : Matrix β β ℂ)) * ((V ⊗ₖ (1 : Matrix β β ℂ)) * ρ * (V ⊗ₖ (1 : Matrix β β ℂ))ᴴ)).trace := by
  have key : ∀ R' : Matrix β β ℂ, R'ᴴ * R' = 1 →
      ((M ⊗ₖ (1 : Matrix β β ℂ)) * ((V ⊗ₖ R') * ρ * (V ⊗ₖ R')ᴴ)).trace =
        (((Vᴴ * M * V) ⊗ₖ (1 : Matrix β β ℂ)) * ρ).trace := fun R' hR' => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, conjTranspose_kronecker,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, hR', Matrix.mul_assoc]
  rw [key R hR, key 1 (by simp)]

end Split

/-! ## Projections and states -/

section Proj

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- For a Hermitian idempotent `P`, `1 − P` is positive semidefinite. -/
theorem posSemidef_one_sub_of_proj {P : Matrix κ κ ℂ} (hh : Pᴴ = P) (hP : P * P = P) : (1 - P).PosSemidef := by
  have : (1 - P) = (1 - P)ᴴ * (1 - P) := by
    rw [conjTranspose_sub, conjTranspose_one, hh, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul, hP]
    abel
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

end Proj

/-- A state has trace `1`. -/
theorem trace_eq_one_of_mem_stateSet {κ : Type*} [Fintype κ] {σ : Matrix κ κ ℂ} (hσ : σ ∈ Rqc.stateSet κ) :
    σ.trace = 1 := by
  have him := (Complex.nonneg_iff.1 hσ.1.trace_nonneg).2
  exact Complex.ext (by simpa using hσ.2) (by simpa using him.symm)

/-! ## The local and the global pair projections -/

section Obs

variable {n q r r' : ℕ}

/-- The split of the lattice register into the region `B` and its complement. -/
def pairRegionSplit (B : Finset (Fin n)) : Reg n q ≃ ({s // s ∈ B} → Fin q) × ({s // s ∉ B} → Fin q) :=
  Equiv.piEquivPiSubtypeProd (fun s => s ∈ B) (fun _ => Fin q)

/-- `Ω_B ⊗ 1` on two copies of the register: the projector onto the maximally entangled state of the two copies
of the region `B`, with the identity on the two copies of the complement. -/
def regionEpr (B : Finset (Fin n)) : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ :=
  (Fintype.card ({s // s ∈ B} → Fin q) : ℂ)⁻¹ • Rqc.splitEprOp (pairRegionSplit (q := q) B)

theorem card_region (B : Finset (Fin n)) : Fintype.card ({s // s ∈ B} → Fin q) = q ^ B.card := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

theorem card_region_pos (hq : 1 ≤ q) (B : Finset (Fin n)) : 0 < Fintype.card ({s // s ∈ B} → Fin q) := by
  rw [card_region]; positivity

theorem conjTranspose_regionEpr (B : Finset (Fin n)) : (regionEpr (q := q) B)ᴴ = regionEpr B := by
  rw [regionEpr, conjTranspose_smul, Rqc.conjTranspose_splitEprOp, star_inv₀, star_natCast]

theorem regionEpr_mul_self (hq : 1 ≤ q) (B : Finset (Fin n)) :
    regionEpr (q := q) B * regionEpr B = regionEpr B := by
  have h0 : (Fintype.card ({s // s ∈ B} → Fin q) : ℂ) ≠ 0 := by exact_mod_cast (card_region_pos hq B).ne'
  rw [regionEpr, Matrix.smul_mul, Matrix.mul_smul, Rqc.splitEprOp_mul_self, smul_smul, smul_smul]
  congr 1
  field_simp

variable (α : Type*) [Fintype α] [DecidableEq α]

/-- **The local pair projector `Ω_{ij,B}`** of the region `B`, forward copy `i`, conjugate copy `j`, on the register
`PReg n q (r + 1) (r' + 1) × α`. -/
def latPair (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ :=
  (regionEpr B ⊗ₖ (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)).submatrix (pairSplit α i j)
    (pairSplit α i j)

/-- **The global pair projector `Ω_{ij}`** of the copies `i`, `j` (normalized EPR projector of the whole register on
the two copies, identity elsewhere). -/
def globalPair (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ :=
  (((Fintype.card (Reg n q) : ℂ)⁻¹ • Rqc.eprOp (Reg n q)) ⊗ₖ
    (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)).submatrix (pairSplit α i j) (pairSplit α i j)

omit [Fintype α] in
/-- `Ω_{ij} = V_{ij} V_{ij}† ⊗ 1_α` (Eisert's EPR insertion `V_{ij}`, `Designs/KCopies/Pairs/PairInsertion.lean`). -/
theorem globalPair_eq (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    globalPair (n := n) (q := q) α i j =
      (eprIns (n := n) (q := q) i j * (eprIns (n := n) (q := q) i j)ᴴ :
        Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) ⊗ₖ (1 : Matrix α α ℂ) := by
  ext ⟨x, a⟩ ⟨x', a'⟩
  rw [kroneckerMap_apply, eprIns_mul_conjTranspose_apply]
  simp only [globalPair, submatrix_apply, kroneckerMap_apply, pairSplit, Equiv.coe_fn_mk, Matrix.smul_apply,
    Rqc.eprOp_apply, one_apply, smul_eq_mul, Prod.mk.injEq]
  simp only [@eq_comm _ (Fin.removeNth i x'.1), @eq_comm _ (Fin.removeNth j x'.2)]
  push_cast
  by_cases h1 : x.1 i = x.2 j <;> by_cases h2 : x'.1 i = x'.2 j <;>
    by_cases h3 : Fin.removeNth i x.1 = Fin.removeNth i x'.1 <;>
    by_cases h4 : Fin.removeNth j x.2 = Fin.removeNth j x'.2 <;> by_cases h5 : a = a' <;>
    simp [h1, h2, h3, h4, h5]

theorem latPair_mul_self (hq : 1 ≤ q) (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    latPair (q := q) α B i j * latPair α B i j = latPair α B i j := by
  rw [latPair, submatrix_mul_equiv, ← mul_kronecker_mul, regionEpr_mul_self hq, Matrix.one_mul]

omit [Fintype α] in
theorem conjTranspose_latPair (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    (latPair (q := q) α B i j)ᴴ = latPair α B i j := by
  rw [latPair, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_regionEpr, conjTranspose_one]

theorem posSemidef_latPair (hq : 1 ≤ q) (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    (latPair (q := q) α B i j).PosSemidef :=
  Rqc.posSemidef_of_proj (conjTranspose_latPair α B i j) (latPair_mul_self α hq B i j)

theorem posSemidef_one_sub_latPair (hq : 1 ≤ q) (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    (1 - latPair (q := q) α B i j).PosSemidef :=
  posSemidef_one_sub_of_proj (conjTranspose_latPair α B i j) (latPair_mul_self α hq B i j)

end Obs

section Entries

variable {n q : ℕ}

theorem regionEpr_apply (B : Finset (Fin n)) (a b c d : Reg n q) :
    regionEpr (q := q) B (a, b) (c, d) =
      if ((∀ t ∈ B, a t = b t) ∧ (∀ t ∈ B, c t = d t)) ∧ ((∀ t ∉ B, a t = c t) ∧ (∀ t ∉ B, b t = d t))
        then (Fintype.card ({t // t ∈ B} → Fin q) : ℂ)⁻¹ else 0 := by
  have hB : ∀ u v : Reg n q, ((pairRegionSplit (q := q) B u).1 = (pairRegionSplit B v).1) ↔ ∀ t ∈ B, u t = v t :=
    fun u v => by
      simp only [pairRegionSplit, Equiv.piEquivPiSubtypeProd_apply, funext_iff, Subtype.forall]
  have hC : ∀ u v : Reg n q, ((pairRegionSplit (q := q) B u).2 = (pairRegionSplit B v).2) ↔ ∀ t ∉ B, u t = v t :=
    fun u v => by
      simp only [pairRegionSplit, Equiv.piEquivPiSubtypeProd_apply, funext_iff, Subtype.forall]
  simp only [regionEpr, Matrix.smul_apply, Rqc.splitEprOp, Rqc.splitPair, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map, Equiv.prodProdProdComm_apply, submatrix_apply, kroneckerMap_apply,
    Rqc.eprOp_apply, one_apply, Prod.mk.injEq, smul_eq_mul]
  simp only [hB, hC]
  split_ifs <;> simp_all

end Entries

namespace SweepColour

variable {n q r r' : ℕ}

/-! ## The embedding of the copies `i`, `j` -/

section Lift

variable (α : Type) [Fintype α] [DecidableEq α]

/-- An operator on the forward copy `i` and the conjugate copy `j`, with the identity on everything else. -/
def pairLift (i : Fin (r + 1)) (j : Fin (r' + 1)) (M : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) :
    Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ :=
  (M ⊗ₖ (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)).submatrix (pairSplit α i j) (pairSplit α i j)

variable (i : Fin (r + 1)) (j : Fin (r' + 1))

omit [Fintype α] in
theorem latPair_eq_pairLift (B : Finset (Fin n)) :
    latPair (q := q) α B i j = pairLift α i j (regionEpr B) := rfl

omit [Fintype α] in
theorem globalPair_eq_pairLift :
    globalPair (n := n) (q := q) α i j =
      pairLift α i j ((Fintype.card (Reg n q) : ℂ)⁻¹ • Rqc.eprOp (Reg n q)) := rfl

theorem pairLift_mul (M N : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) :
    pairLift α i j (M * N) = pairLift α i j M * pairLift α i j N := by
  unfold pairLift
  rw [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

omit [Fintype α] in
theorem pairLift_one : pairLift α i j (1 : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) = 1 := by
  classical
  unfold pairLift
  rw [one_kronecker_one]
  convert submatrix_one_equiv (α := ℂ) (pairSplit (n := n) (q := q) (r := r) (r' := r') α i j)

omit [Fintype α] in
theorem pairLift_add (M N : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) :
    pairLift α i j (M + N) = pairLift α i j M + pairLift α i j N := by
  unfold pairLift
  rw [add_kronecker, submatrix_add]
  rfl

omit [Fintype α] in
theorem pairLift_sub (M N : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) :
    pairLift α i j (M - N) = pairLift α i j M - pairLift α i j N := by
  rw [eq_sub_iff_add_eq, ← pairLift_add, sub_add_cancel]

omit [Fintype α] in
theorem pairLift_zero : pairLift α i j (0 : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) = 0 := by
  unfold pairLift
  rw [zero_kronecker]
  rfl

omit [Fintype α] in
theorem pairLift_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) :
    pairLift α i j (∑ t ∈ s, M t) = ∑ t ∈ s, pairLift α i j (M t) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, pairLift_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pairLift_add, ih]

omit [Fintype α] in
theorem conjTranspose_pairLift (M : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) :
    (pairLift α i j M)ᴴ = pairLift α i j Mᴴ := by
  unfold pairLift
  rw [conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]

omit [Fintype α] in
theorem pairLift_injective [Nonempty (PReg n q r r' × α)] :
    Function.Injective (pairLift (n := n) (q := q) α i j) := by
  intro M N h
  obtain ⟨c⟩ := (inferInstance : Nonempty (PReg n q r r' × α))
  ext a b
  have h' := congrFun (congrFun h ((pairSplit α i j).symm (a, c))) ((pairSplit α i j).symm (b, c))
  simpa [pairLift, kroneckerMap_apply] using h'

/-- A projection upstairs comes from a projection on the two copies. -/
theorem isProj_of_pairLift [Nonempty (PReg n q r r' × α)] {M : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ}
    (h : IsProj (pairLift α i j M)) : IsProj M := by
  refine ⟨pairLift_injective α i j ?_, pairLift_injective α i j ?_⟩
  · rw [← conjTranspose_pairLift]; exact h.1
  · rw [pairLift_mul]; exact h.2

end Lift

/-! ## Traces of the region projectors -/

section Traces

theorem card_reg_compl (B : Finset (Fin n)) : Fintype.card ({s // s ∉ B} → Fin q) = q ^ (n - B.card) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

theorem trace_regionEpr (hq : 1 ≤ q) (B : Finset (Fin n)) :
    (regionEpr (q := q) B).trace = ((q : ℂ) ^ (n - B.card)) ^ 2 := by
  have h0 : (Fintype.card ({s // s ∈ B} → Fin q) : ℂ) ≠ 0 := by exact_mod_cast (card_region_pos hq B).ne'
  rw [regionEpr, trace_smul, Rqc.trace_splitEprOp, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h0, one_mul,
    card_reg_compl]
  push_cast
  rfl

theorem trace_regionEpr_mul_eprOp (hq : 1 ≤ q) (B : Finset (Fin n)) :
    (regionEpr (q := q) B * ((Fintype.card (Reg n q) : ℂ)⁻¹ • Rqc.eprOp (Reg n q))).trace = 1 := by
  have h0 : (Fintype.card ({s // s ∈ B} → Fin q) : ℂ) ≠ 0 := by exact_mod_cast (card_region_pos hq B).ne'
  have hD : (Fintype.card (Reg n q) : ℂ) ≠ 0 := by
    have : 0 < Fintype.card (Reg n q) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; positivity
    exact_mod_cast this.ne'
  have hcard : (Fintype.card (Reg n q) : ℂ) =
      (Fintype.card ({s // s ∈ B} → Fin q) : ℂ) * (Fintype.card ({s // s ∉ B} → Fin q) : ℂ) := by
    rw [Fintype.card_congr (pairRegionSplit (q := q) B), Fintype.card_prod]
    push_cast; rfl
  rw [regionEpr, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, Rqc.trace_splitEprOp_mul_eprOp,
    smul_eq_mul, smul_eq_mul, hcard]
  rw [hcard] at hD
  have h1 := left_ne_zero_of_mul hD
  have h2 := right_ne_zero_of_mul hD
  field_simp

theorem regionEpr_univ :
    regionEpr (n := n) (q := q) Finset.univ = (Fintype.card (Reg n q) : ℂ)⁻¹ • Rqc.eprOp (Reg n q) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [regionEpr_apply, Matrix.smul_apply, Rqc.eprOp_apply]
  simp [funext_iff, Reg]

theorem latPair_univ {α : Type} [DecidableEq α] (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    latPair (n := n) (q := q) α Finset.univ i j = globalPair α i j := by
  rw [latPair_eq_pairLift, globalPair_eq_pairLift, regionEpr_univ]

end Traces

end SweepColour

end StrongKDesign

end
