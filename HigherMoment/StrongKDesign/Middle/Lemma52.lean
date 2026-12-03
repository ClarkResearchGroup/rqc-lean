import RqcLean.Haar.MixedTwirl11
import StrongKDesign.Middle.QSector
import StrongKDesign.Middle.SectorInduction

/-!
# Eisert's Lemma 5.2: pairing weights after a two-design prefix

Notes `Notes/strong_designs_lattice_rewrite.pdf`, Lemma 5.2, eqs. (5.5)–(5.6). Sector `(p, p') = (r + 1, r' + 1)`,
register `PReg n q p p' × α` (reference `α`), `D = q^n`. For a region `B` of `h = q^{|B|}` dimensions and a forward
copy `i`, a conjugate copy `j`, the local pair projector is `Ω_{ij,B} = Ω_B ⊗ 1` (`latPair B i j α`): the projector
onto the maximally entangled state of the `B` parts of copies `i` and `j`, with the identity on everything else.

**Lemma 5.2 (`latPair_weight_le`).** If the prefix `S` has `(1,1)` parallel error at most `η`
(`ParErrLe (lawAvg S) 1 1 η`, the first half of `MErrLe S η`), then for every state `ρ`
`re tr(Ω_{ij,B} Φ_S ρ) ≤ h⁻² + η + re tr(Ω_{ij} ρ)`, where `Ω_{ij} = V_{ij} V_{ij}† ⊗ 1` is the global pair
projector of the copies `i, j` (Eisert's `Ω_{ij,Λ}`). For a state supported on the global `Q` the last term vanishes
(`latPair_weight_le_of_Q`), which is Eisert's (5.5) for one pair; the repo norm is half the trace norm, so Eisert's
`η₂/2` is `η` here.

Proof, as in the notes. Under the relabelling `pairSplit` that splits off the copies `i, j`, the representation is
`(U ⊗ Ū) ⊗ R_{r,r'}(U) ⊗ 1` and `Ω_{ij,B} = (Ω_B ⊗ 1) ⊗ 1`; since `R_{r,r'}(U)` is unitary it drops out of the weight
(`trace_kron_conj_eq`). The weight is therefore the outcome probability of a parallel test of the `(1,1)` sector with
reference `PReg n q r r' × α` (`pairTest`), so it differs from its Haar value by at most `η`. The Haar value is
`(c² − 1)/(D² − 1) · 1 + (D² − c²)/(D² − 1) · re tr(Ω_{ij} ρ) ≤ h⁻² + re tr(Ω_{ij} ρ)`, `c = D/h`
(`Rqc.integral_re_trace_splitEprOp_le`, the commutant of `U ⊗ Ū` through the partial transpose).

Summing over the `p p'` pairs and using Eisert's Lemma 5.1 (`P_B ≤ α_h⁻¹ Σ_{ij} Ω_{ij,B}`) gives (5.5):
`re tr(P_B Φ_S ρ) ≤ (p p'/α_h)(h⁻² + η)` for `Q`-supported states (`proj_weight_le_of_Q`). The Lemma 5.1 comparison
is taken as a hypothesis `PairDominated` of a precise form, because the local projectors used downstream
(`1 − regionPairKerProj e`, `QSector.lean`) live on the register of a region bridge; `pairDominated_of_compat` derives
it from Lemma 5.1 (`Rqc.Weingarten.pairKerCompl_le_pairSum_div`) for a bridge that carries `pairOp h i j ⊗ 1` to
`h • latPair B i j α` (`BridgePairCompat`).

## The trajectory and the constants

* Appending gates does not increase the `(1,1)` error (`mErrLe_cat_right`), so the bound holds for the state after
  the prefix `W` followed by any number of brickwork sweeps (`trajWeight_le`).
* `QSector.lean` needs `96 k n log q · w ≤ midTmin k θ` for the weight bound `w` (`hwt` of
  `Drel_brickState_le_qsector_explicit`). With the blocks of `QSector` (`|B_i| ≥ 2ℓ`, `α_h ≥ 1/2`, `p p' ≤ k²/4`)
  the weight is at most `w₂ = (k²/2)(q^{-4ℓ} + η)`. We take the two-design accuracy
  **`eta2 L D q k θ = midTmin k θ / (96 k³ n log q)`** and prove `etaMid L D q k θ ≤ eta2 L D q k θ`
  (`etaMid_le_eta2`, no change to `etaMid`) and `96 k n log q · w₂ ≤ midTmin k θ` for `η ≤ eta2`
  (`weight_const_le_midTmin`).

## Main results

* `pairSplit`, `parRep_kron_one_submatrix_pairSplit`, `trace_kron_conj_eq`; `pair11`, `pairTest`,
  `parProb_pairTest_true` (the `(1,1)` test of one pair);
* `pairRegionSplit`, `regionEpr` (`Ω_B ⊗ 1` on two copies), `latPair` (`Ω_{ij,B}`), `globalPair` (`Ω_{ij}`),
  `globalPair_eq` (`Ω_{ij} = V_{ij}V_{ij}† ⊗ 1`), `posSemidef_latPair`, `posSemidef_one_sub_latPair`;
* **`latPair_weight_le`** (Lemma 5.2 for one pair, any state), `globalPair_weight_eq_zero`,
  **`latPair_weight_le_of_Q`** (global-`Q` input);
* `PairDominated`, **`proj_weight_le`**, **`proj_weight_le_of_Q`** (eq. (5.5));
* `BridgePairCompat`, `pairDominated_of_compat` (Lemma 5.1 through a region bridge);
* `brickState_chanList_eq`, **`trajWeight_le_general`**, **`trajWeight_le`** (along `W ++ brickwork`);
* `eta2`, **`etaMid_le_eta2`**, **`weight_const_le_midTmin`**, **`coh_const_le`**, `two_mul_pairs_le`;
* **`qsector_weight_le`**: the hypothesis `hw` of `Drel_brickState_le_qsector_explicit` with
  `w = (k²/2)(q^{-4ℓ} + η)` for the input `chanList W ρ₀`;
* **`coh_weight_le`**, **`coh_weight_le_traj`**: Eisert (6.10), the hypothesis `hw` of `cohLe_of_localProj`, for a
  local projector `R` with `P R = P`, `F R = R`, `R ≤ c Σ Ω_{ij,B}`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick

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

/-! ## Projections -/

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

/-! ## The local and the global pair projectors -/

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
/-- `Ω_{ij} = V_{ij} V_{ij}† ⊗ 1_α` (Eisert's EPR insertion `V_{ij}`, `Iso.lean`). -/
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

/-! ## The `(1,1)` test of one pair -/

section Test

variable {n q : ℕ} {β : Type*} [Fintype β] [DecidableEq β]

variable (β) in
/-- The relabelling `PReg n q 1 1 × β ≃ (Reg n q × Reg n q) × β`. -/
def pair11 : PReg n q 1 1 × β ≃ (Reg n q × Reg n q) × β where
  toFun x := ((x.1.1 0, x.1.2 0), x.2)
  invFun y := ((fun _ => y.1.1, fun _ => y.1.2), y.2)
  left_inv x := by
    obtain ⟨⟨u, w⟩, b⟩ := x
    simp only [Prod.mk.injEq, and_true]
    constructor <;> funext k <;> rw [Subsingleton.elim k 0]
  right_inv _ := rfl

omit [Fintype β] in
theorem parRep11_kron_one_submatrix (U : Matrix (Reg n q) (Reg n q) ℂ) :
    (parRep 1 1 U ⊗ₖ (1 : Matrix β β ℂ)).submatrix (pair11 β).symm (pair11 β).symm =
      (U ⊗ₖ U.map star) ⊗ₖ (1 : Matrix β β ℂ) := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp [parRep, pair11]

/-- A state has trace `1`. -/
theorem trace_eq_one_of_mem_stateSet {κ : Type*} [Fintype κ] {σ : Matrix κ κ ℂ} (hσ : σ ∈ Rqc.stateSet κ) :
    σ.trace = 1 := by
  have him := (Complex.nonneg_iff.1 hσ.1.trace_nonneg).2
  exact Complex.ext (by simpa using hσ.2) (by simpa using him.symm)

/-- The parallel test of the `(1,1)` sector with reference `β`: input state `σ` (relabelled by `pair11`), POVM
`{M ⊗ 1, (1 − M) ⊗ 1}`. -/
def pairTest (M : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    (σ : Matrix ((Reg n q × Reg n q) × β) ((Reg n q × Reg n q) × β) ℂ)
    (hσ : σ ∈ Rqc.stateSet ((Reg n q × Reg n q) × β)) : ParTest n q 1 1 β Bool where
  ρ := σ.submatrix (pair11 β) (pair11 β)
  ρ_psd := hσ.1.submatrix _
  ρ_trace := by rw [Rqc.trace_submatrix_equiv, trace_eq_one_of_mem_stateSet hσ]
  M b := if b then (M ⊗ₖ (1 : Matrix β β ℂ)).submatrix (pair11 β) (pair11 β)
    else ((1 - M) ⊗ₖ (1 : Matrix β β ℂ)).submatrix (pair11 β) (pair11 β)
  M_psd b := by
    cases b
    · exact (hM1.kronecker PosSemidef.one).submatrix _
    · exact (hM.kronecker PosSemidef.one).submatrix _
  M_sum := by
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    change ((M ⊗ₖ (1 : Matrix β β ℂ)) + ((1 - M) ⊗ₖ (1 : Matrix β β ℂ))).submatrix (pair11 β) (pair11 β) = 1
    rw [← add_kronecker, add_sub_cancel, one_kronecker_one, submatrix_one_equiv]

theorem parProb_pairTest_true (M : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) (hM : M.PosSemidef)
    (hM1 : (1 - M).PosSemidef) (σ : Matrix ((Reg n q × Reg n q) × β) ((Reg n q × Reg n q) × β) ℂ)
    (hσ : σ ∈ Rqc.stateSet ((Reg n q × Reg n q) × β)) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    parProb (pairTest M hM hM1 σ hσ) U true =
      ((M ⊗ₖ (1 : Matrix β β ℂ)) * (((U ⊗ₖ U.map star) ⊗ₖ (1 : Matrix β β ℂ)) * σ *
        ((U ⊗ₖ U.map star) ⊗ₖ (1 : Matrix β β ℂ))ᴴ)).trace.re := by
  have hR : parRep 1 1 U ⊗ₖ (1 : Matrix β β ℂ) =
      ((U ⊗ₖ U.map star) ⊗ₖ (1 : Matrix β β ℂ)).submatrix (pair11 β) (pair11 β) := by
    rw [← parRep11_kron_one_submatrix, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  simp only [parProb, pairTest, ite_true]
  rw [hR, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv,
    Rqc.trace_submatrix_equiv]

end Test

/-! ## Lemma 5.2 for one pair -/

section Weight

variable {n q r r' : ℕ}

/-- **Eisert's Lemma 5.2 for one pair, any input state.** Let `q ≥ 2`, `n ≥ 1`, `B` a region of `h = q^{|B|}`
dimensions, `i` a forward and `j` a conjugate copy of the sector `(r + 1, r' + 1)`, and `S` a schedule whose law has
`(1,1)` parallel error at most `η` (half norm). For every state `ρ` (any finite reference `α`),
`re tr(Ω_{ij,B} Φ_S ρ) ≤ h⁻² + η + re tr(Ω_{ij} ρ)`, `Φ_S = chanList (List.ofFn S)`. -/
theorem latPair_weight_le (hq : 2 ≤ q) (hn : 1 ≤ n) (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1))
    {a : ℕ} (S : Fin a → Edge n) {η : ℝ} (hS : ParErrLe (lawAvg (q := q) S) 1 1 η)
    {α : Type} [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) :
    (latPair α B i j * chanList (r + 1) (r' + 1) α (List.ofFn S) ρ).trace.re ≤
      1 / ((q : ℝ) ^ B.card) ^ 2 + η + (globalPair α i j * ρ).trace.re := by
  have hq1 : 1 ≤ q := by omega
  set ps := pairSplit (n := n) (q := q) (r := r) (r' := r') α i j with hps
  set ρ' := ρ.submatrix ps.symm ps.symm with hρ'def
  have hρ' : ρ' ∈ Rqc.stateSet ((Reg n q × Reg n q) × (PReg n q r r' × α)) :=
    ⟨hρ.1.submatrix _, by rw [hρ'def, Rqc.trace_submatrix_equiv]; exact hρ.2⟩
  set M := regionEpr (q := q) B with hMdef
  have hM := Rqc.posSemidef_of_proj (conjTranspose_regionEpr (q := q) B) (regionEpr_mul_self hq1 B)
  have hM1 := posSemidef_one_sub_of_proj (conjTranspose_regionEpr (q := q) B) (regionEpr_mul_self hq1 B)
  set t := pairTest M hM hM1 ρ' hρ' with htdef
  -- the weight at a fixed unitary is the outcome probability of the `(1,1)` test
  have hpt : ∀ U : Matrix (Reg n q) (Reg n q) ℂ, U ∈ unitaryGroup (Reg n q) ℂ →
      (latPair α B i j * ((parRep (r + 1) (r' + 1) U ⊗ₖ (1 : Matrix α α ℂ)) * ρ *
        (parRep (r + 1) (r' + 1) U ⊗ₖ (1 : Matrix α α ℂ))ᴴ)).trace.re = parProb t U true := by
    intro U hU
    rw [htdef, parProb_pairTest_true]
    congr 1
    have hR : parRep (r + 1) (r' + 1) U ⊗ₖ (1 : Matrix α α ℂ) =
        ((U ⊗ₖ U.map star) ⊗ₖ (parRep r r' U ⊗ₖ (1 : Matrix α α ℂ))).submatrix ps ps := by
      rw [← parRep_kron_one_submatrix_pairSplit, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
    have hρs : ρ = ρ'.submatrix ps ps := by
      rw [hρ'def, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
    have hRu : (parRep r r' U ⊗ₖ (1 : Matrix α α ℂ))ᴴ * (parRep r r' U ⊗ₖ (1 : Matrix α α ℂ)) = 1 :=
      Rqc.mem_unitaryGroup_iff_conjTranspose_mul.1 (parRep_kron_one_mem r r' α hU)
    rw [latPair, hR, hρs, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
      submatrix_mul_equiv, Rqc.trace_submatrix_equiv]
    exact trace_kron_conj_eq M (U ⊗ₖ U.map star) hRu ρ'
  -- the circuit side
  have hcirc : (latPair α B i j * chanList (r + 1) (r' + 1) α (List.ofFn S) ρ).trace.re =
      lawAvg S (fun U => parProb t U true) := by
    rw [← circChan_eq_chanList, circChan, ← integral_re_trace_mul (gateMeasure q a) (latPair α B i j)
      (fun g => (parRep (r + 1) (r' + 1) (circuit S g) ⊗ₖ (1 : Matrix α α ℂ)) * ρ *
        (parRep (r + 1) (r' + 1) (circuit S g) ⊗ₖ (1 : Matrix α α ℂ))ᴴ)
      (fun i j => integrable_gate_of_continuous
        ((continuous_circConj (r + 1) (r' + 1) α S ρ).matrix_elem i j))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => hpt _ (circuit_mem_unitary S g))
  -- the test bound
  have htest : lawAvg S (fun U => parProb t U true) ≤ haarLaw (fun U => parProb t U true) + η := by
    let _ : DecidableEq (PReg n q 1 1 × (PReg n q r r' × α)) :=
      @instDecidableEqProd _ _ inferInstance inferInstance
    have h := hS _ Bool t
    unfold parErr tv at h
    rw [Fintype.sum_bool] at h
    have hsum : ∀ X, X.trace.re = 1 → (t.M true * X).trace.re + (t.M false * X).trace.re = 1 := fun X hX => by
      rw [← Complex.add_re, ← trace_add, ← Matrix.add_mul]
      have hs := t.M_sum
      rw [Fintype.sum_bool] at hs
      rw [hs, Matrix.one_mul, hX]
    have hl := hsum (circChan 1 1 _ S t.ρ) (by
      rw [circChan_eq_chanList, trace_chanList, t.ρ_trace, Complex.one_re])
    have hh := hsum (haarCE 1 1 _ t.ρ) (by
      rw [(isCondExp_haarCE 1 1 _).trace, t.ρ_trace, Complex.one_re])
    rw [← lawAvg_parProb, ← lawAvg_parProb] at hl
    rw [← haarLaw_parProb, ← haarLaw_parProb] at hh
    have e : |lawAvg S (fun U => parProb t U false) - haarLaw (fun U => parProb t U false)| =
        |lawAvg S (fun U => parProb t U true) - haarLaw (fun U => parProb t U true)| := by
      rw [← abs_neg]; congr 1; linarith
    rw [e] at h
    have := le_abs_self (lawAvg S (fun U => parProb t U true) - haarLaw (fun U => parProb t U true))
    linarith
  -- the Haar side
  have hd : 2 ≤ Fintype.card (Reg n q) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    calc 2 ≤ q := hq
      _ ≤ q ^ n := Nat.le_self_pow (by omega) q
  have hhaar : haarLaw (fun U => parProb t U true) ≤
      1 / ((q : ℝ) ^ B.card) ^ 2 + (globalPair α i j * ρ).trace.re := by
    have hpt' : ∀ U : StrongDesign.UG (Reg n q), parProb t (U : Matrix (Reg n q) (Reg n q) ℂ) true =
        (((((Fintype.card ({s // s ∈ B} → Fin q) : ℂ)⁻¹ • Rqc.splitEprOp (pairRegionSplit (q := q) B))) ⊗ₖ
          (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)) *
          ((((U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (U : Matrix (Reg n q) (Reg n q) ℂ).map star) ⊗ₖ
            (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)) * ρ' *
          (((U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (U : Matrix (Reg n q) (Reg n q) ℂ).map star) ⊗ₖ
            (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ))ᴴ)).trace.re := fun U => by
      rw [htdef, parProb_pairTest_true]
      rfl
    unfold haarLaw
    simp_rw [hpt']
    refine (Rqc.integral_re_trace_splitEprOp_le (ι := Reg n q) hd (pairRegionSplit (q := q) B) hρ'.1).trans
      (le_of_eq ?_)
    have hglob : (globalPair α i j * ρ).trace =
        ((((Fintype.card (Reg n q) : ℂ)⁻¹ • Rqc.eprOp (Reg n q)) ⊗ₖ
          (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)) * ρ').trace := by
      rw [← Rqc.trace_submatrix_equiv _ ps.symm, ← submatrix_mul_equiv _ _ _ ps.symm, globalPair, ← hps,
        submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
    rw [hglob, card_region, hρ'.2]
    push_cast
    ring
  rw [hcirc]
  linarith

end Weight

/-! ## Global `Q`-supported inputs -/

section GlobalQ

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- A state supported on the global `Q = 1 − pairProj` (Eisert (5.2)) has no weight on any global pair projector
`Ω_{ij}`. -/
theorem globalPair_weight_eq_zero
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hρ : ρ.PosSemidef)
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    (globalPair α i j * ρ).trace.re = 0 := by
  set P := pairProj (n := n) (q := q) r r' α with hPdef
  have hPρ : P * ρ = 0 := by
    have : ρ - P * ρ = ρ := by rw [Matrix.sub_mul, Matrix.one_mul] at hQ; exact hQ
    have h2 : P * ρ = ρ - (ρ - P * ρ) := by abel
    rw [h2, this, sub_self]
  have hρP : ρ * P = 0 := by
    have h := congrArg Matrix.conjTranspose hPρ
    rw [conjTranspose_mul, hρ.isHermitian.eq, conjTranspose_pairProj, conjTranspose_zero] at h
    exact h
  have hAA : (eprIso (n := n) (q := q) r r' α * (eprIso (n := n) (q := q) r r' α)ᴴ :
      Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) =
      (∑ i, ∑ j, (eprIns (n := n) (q := q) i j * (eprIns (n := n) (q := q) i j)ᴴ :
        Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ)) ⊗ₖ (1 : Matrix α α ℂ) :=
    eprIso_mul_conjTranspose r r' α
  have hPA : P * (eprIso (n := n) (q := q) r r' α * (eprIso (n := n) (q := q) r r' α)ᴴ :
      Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) =
      (eprIso (n := n) (q := q) r r' α * (eprIso (n := n) (q := q) r r' α)ᴴ :
      Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) := by
    rw [← Matrix.mul_assoc, hPdef, pairProj, Rqc.rangeProj_mul_self]
  -- `tr(A A† ρ) = 0`
  have htot : ((eprIso (n := n) (q := q) r r' α * (eprIso (n := n) (q := q) r r' α)ᴴ :
      Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) * ρ).trace = 0 := by
    rw [← hPA, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hρP, Matrix.mul_zero, trace_zero]
  rw [hAA, Rqc.sum_kronecker_right] at htot
  simp_rw [Rqc.sum_kronecker_right, Matrix.sum_mul, trace_sum] at htot
  have hnn : ∀ i' : Fin (r + 1), ∀ j' : Fin (r' + 1), 0 ≤ (globalPair α i' j' * ρ).trace.re := fun i' j' => by
    rw [globalPair_eq]
    exact re_trace_mul_nonneg ((posSemidef_self_mul_conjTranspose _).kronecker PosSemidef.one) hρ
  have hsum : ∑ i' : Fin (r + 1), ∑ j' : Fin (r' + 1), (globalPair α i' j' * ρ).trace.re = 0 := by
    simp_rw [globalPair_eq]
    have := congrArg Complex.re htot
    simpa [Complex.re_sum] using this
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ => Finset.sum_nonneg fun j' _ => hnn i' j').1 hsum i
    (Finset.mem_univ _)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => hnn i j').1 hi j (Finset.mem_univ _)

/-- **Eisert's Lemma 5.2 for one pair, `Q`-supported input:** `re tr(Ω_{ij,B} Φ_S ρ) ≤ h⁻² + η`. -/
theorem latPair_weight_le_of_Q (hq : 2 ≤ q) (hn : 1 ≤ n) (B : Finset (Fin n)) (i : Fin (r + 1))
    (j : Fin (r' + 1)) {a : ℕ} (S : Fin a → Edge n) {η : ℝ} (hS : ParErrLe (lawAvg (q := q) S) 1 1 η)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) :
    (latPair α B i j * chanList (r + 1) (r' + 1) α (List.ofFn S) ρ).trace.re ≤
      1 / ((q : ℝ) ^ B.card) ^ 2 + η := by
  have h := latPair_weight_le hq hn B i j S hS hρ
  rwa [globalPair_weight_eq_zero hρ.1 hQ, add_zero] at h

end GlobalQ

/-! ## Summing over the pairs: eq. (5.5) -/

section Sum

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

variable (α) in
/-- **Eisert's Lemma 5.1 in the form used here** (a hypothesis of precise form): the projector `P` (the local pairing
projector `P_B` of the region `B`) satisfies `P ≤ c Σ_{ij} Ω_{ij,B}` in Loewner order. Lemma 5.1 gives it with
`c = 1/α_h`, `α_h = 1 − (p + p' − 2)/h` (see `pairDominated_of_compat`). -/
def PairDominated (B : Finset (Fin n)) (c : ℝ)
    (P : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) : Prop :=
  ((c : ℂ) • (∑ i, ∑ j, latPair (q := q) α B i j) - P).PosSemidef

/-- **Eisert's (5.5), any input state.** If `P ≤ c Σ_{ij} Ω_{ij,B}` and the prefix `S` has `(1,1)` error at most
`η`, then `re tr(P Φ_S ρ) ≤ c ((r + 1)(r' + 1)(h⁻² + η) + Σ_{ij} re tr(Ω_{ij} ρ))`, `h = q^{|B|}`. -/
theorem proj_weight_le (hq : 2 ≤ q) (hn : 1 ≤ n) (B : Finset (Fin n)) {a : ℕ} (S : Fin a → Edge n) {η c : ℝ}
    (hS : ParErrLe (lawAvg (q := q) S) 1 1 η) (hc : 0 ≤ c)
    {P : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hP : PairDominated (r := r) (r' := r') α B c P)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) :
    (P * chanList (r + 1) (r' + 1) α (List.ofFn S) ρ).trace.re ≤
      c * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η) +
        ∑ i, ∑ j, (globalPair α i j * ρ).trace.re) := by
  set Y := chanList (r + 1) (r' + 1) α (List.ofFn S) ρ
  have hY : Y.PosSemidef := posSemidef_chanList _ _ α _ hρ.1
  have h1 := re_trace_mul_nonneg hP hY
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re, Matrix.smul_mul, trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, Matrix.sum_mul, trace_sum, Complex.re_sum] at h1
  simp_rw [Matrix.sum_mul, trace_sum, Complex.re_sum] at h1
  have h2 : ∑ i : Fin (r + 1), ∑ j : Fin (r' + 1), (latPair α B i j * Y).trace.re ≤
      ∑ i : Fin (r + 1), ∑ j : Fin (r' + 1),
        (1 / ((q : ℝ) ^ B.card) ^ 2 + η + (globalPair α i j * ρ).trace.re) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => latPair_weight_le hq hn B i j S hS hρ
  have h3 : ∑ i : Fin (r + 1), ∑ j : Fin (r' + 1),
      (1 / ((q : ℝ) ^ B.card) ^ 2 + η + (globalPair α i j * ρ).trace.re) =
      ((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η) +
        ∑ i, ∑ j, (globalPair α i j * ρ).trace.re := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3.le) hc
  linarith

/-- **Eisert's (5.5)**: for a `Q`-supported state, `re tr(P Φ_S ρ) ≤ c (r + 1)(r' + 1)(h⁻² + η)`. -/
theorem proj_weight_le_of_Q (hq : 2 ≤ q) (hn : 1 ≤ n) (B : Finset (Fin n)) {a : ℕ} (S : Fin a → Edge n)
    {η c : ℝ} (hS : ParErrLe (lawAvg (q := q) S) 1 1 η) (hc : 0 ≤ c)
    {P : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hP : PairDominated (r := r) (r' := r') α B c P)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) :
    (P * chanList (r + 1) (r' + 1) α (List.ofFn S) ρ).trace.re ≤
      c * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η)) := by
  have h := proj_weight_le hq hn B S hS hc hP hρ
  simp only [globalPair_weight_eq_zero hρ.1 hQ, Finset.sum_const_zero, add_zero] at h
  exact h

end Sum

/-! ## Along the trajectory `W ++ brickwork` -/

section Traj

variable {L D q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- The state after the prefix `W` and `s` brickwork sweeps is the image under the law of one schedule. -/
theorem brickState_chanList_eq (σ : ℕ → Fin D × Fin 2) {a : ℕ} (W : Fin a → Edge (L ^ D))
    (ρ₀ : Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ) (s : ℕ) :
    brickState (r + 1) (r' + 1) α σ (chanList (r + 1) (r' + 1) α (List.ofFn W) ρ₀) s =
      chanList (r + 1) (r' + 1) α (List.ofFn (cat W (brickwork L D (2 * D * s) σ).get)) ρ₀ := by
  rw [brickState, ← chanList_append, List.ofFn_fin_append, List.ofFn_get]

/-- **Lemma 5.2 along the trajectory, any input state.** If `m(ν_W) ≤ η` (`MErrLe W η`) and `P ≤ c Σ_{ij} Ω_{ij,B}`,
then after the prefix `W` and any number `s` of brickwork sweeps,
`re tr(P ρ_s) ≤ c ((r + 1)(r' + 1)(h⁻² + η) + Σ_{ij} re tr(Ω_{ij} ρ₀))`, `h = q^{|B|}`. -/
theorem trajWeight_le_general (hq : 2 ≤ q) (hn : 1 ≤ L ^ D) {a : ℕ} (W : Fin a → Edge (L ^ D)) {η c : ℝ}
    (hW : MErrLe (q := q) W η) (hc : 0 ≤ c) (σ : ℕ → Fin D × Fin 2) (s : ℕ) (B : Finset (Fin (L ^ D)))
    {P : Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ}
    (hP : PairDominated α B c P)
    {ρ₀ : Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ}
    (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg (L ^ D) q (r + 1) (r' + 1) × α)) :
    (P * brickState (r + 1) (r' + 1) α σ (chanList (r + 1) (r' + 1) α (List.ofFn W) ρ₀) s).trace.re ≤
      c * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η) +
        ∑ i, ∑ j, (globalPair α i j * ρ₀).trace.re) := by
  rw [brickState_chanList_eq]
  exact proj_weight_le hq hn B _ (mErrLe_cat_right W _ hW).1 hc hP hρ₀

/-- **Lemma 5.2 along the trajectory** (Eisert: "the bound remains valid after further independent gates"): for a
state `ρ₀` supported on the global `Q`, `re tr(P ρ_s) ≤ c (r + 1)(r' + 1)(h⁻² + η)` for every `s`. -/
theorem trajWeight_le (hq : 2 ≤ q) (hn : 1 ≤ L ^ D) {a : ℕ} (W : Fin a → Edge (L ^ D)) {η c : ℝ}
    (hW : MErrLe (q := q) W η) (hc : 0 ≤ c) (σ : ℕ → Fin D × Fin 2) (s : ℕ) (B : Finset (Fin (L ^ D)))
    {P : Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ}
    (hP : PairDominated α B c P)
    {ρ₀ : Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ}
    (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg (L ^ D) q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := L ^ D) (q := q) r r' α) * ρ₀ = ρ₀) :
    (P * brickState (r + 1) (r' + 1) α σ (chanList (r + 1) (r' + 1) α (List.ofFn W) ρ₀) s).trace.re ≤
      c * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η)) := by
  rw [brickState_chanList_eq]
  exact proj_weight_le_of_Q hq hn B _ (mErrLe_cat_right W _ hW).1 hc hP hρ₀ hQ

end Traj

/-! ## The two-design accuracy `eta2` and the constants of Prop 5.4 -/

section Const

variable {L D q k : ℕ} {θ : ℝ}

/-- **The two-design accuracy of the prefix needed by Lemma 5.2 in Prop 5.4**:
`eta2 = midTmin k θ / (96 k³ n log q)`, `n = L^D`. -/
def eta2 (L D q k : ℕ) (θ : ℝ) : ℝ := midTmin k θ / (96 * (k : ℝ) ^ 3 * (L : ℝ) ^ D * Real.log q)

/-- `etaMid ≤ eta2`: the prefix accuracy `etaMid` of `MiddleBrickwork` is enough for Lemma 5.2 (no change to
`etaMid` is needed). -/
theorem etaMid_le_eta2 (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    etaMid L D q k θ ≤ eta2 L D q k θ := by
  have hK : 0 < (k : ℝ) ^ 3 * (L : ℝ) ^ D * Real.log q := by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    exact mul_pos (mul_pos (pow_pos hk0 3) (pow_pos hL0 D)) (log_q_pos hq)
  set K := (k : ℝ) ^ 3 * (L : ℝ) ^ D * Real.log q
  have hj : (4 : ℝ) ^ midJ k ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) (Nat.div_le_self k 2)
  have hj0 : (0 : ℝ) < 4 ^ midJ k := by positivity
  have hθsq : θ ^ 2 ≤ 1 / 4 := by nlinarith
  have e1 : etaMid L D q k θ = θ ^ 4 / (64 * 4 ^ k * K) := by
    unfold etaMid; congr 1; simp only [K]; ring
  have e2 : eta2 L D q k θ = 2 * θ ^ 2 / (4 ^ midJ k * (96 * K)) := by
    unfold eta2 midTmin midT; rw [div_div]; congr 1; simp only [K]; ring
  rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : θ ^ 4 * (4 ^ midJ k * (96 * K)) ≤ θ ^ 2 * (1 / 4) * (4 ^ k * (96 * K)) := by
    have : θ ^ 4 = θ ^ 2 * θ ^ 2 := by ring
    rw [this]
    have hθ2' : 0 ≤ θ ^ 2 := by positivity
    have := mul_le_mul hθsq (mul_le_mul_of_nonneg_right hj (by positivity)) (by positivity) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left this hθ2']
  nlinarith [mul_pos (pow_pos hθ 2) (mul_pos (show (0 : ℝ) < 4 ^ k by positivity) hK)]

/-- **The weight constant of Prop 5.4.** For `η ≤ eta2 L D q k θ` and `ℓ = midEll L D q k θ`, the weight bound
`w₂ = (k²/2)(q^{-4ℓ} + η)` satisfies `96 k n log q · w₂ ≤ midTmin k θ` (`hwt` of
`Drel_brickState_le_qsector_explicit`). -/
theorem weight_const_le_midTmin (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) {η : ℝ} (hη : η ≤ eta2 L D q k θ) :
    96 * (k : ℝ) * (L : ℝ) ^ D * Real.log q *
      ((k : ℝ) ^ 2 / 2 * (1 / ((q : ℝ) ^ midEll L D q k θ) ^ 4 + η)) ≤ midTmin k θ := by
  set X := (q : ℝ) ^ midEll L D q k θ with hXdef
  set t := midTmin k θ
  have ht0 : 0 < t := midTmin_pos hθ
  have ht2 : t ≤ 1 / 2 := midTmin_le_half hθ hθ2
  have h64 : 64 * (k : ℝ) ^ 2 * (L : ℝ) ^ D ≤ t * X := mul_le_midTmin_mul_pow_midEll hq hk hL hθ
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn2 : (2 : ℝ) ≤ (L : ℝ) ^ D := two_le_pow_sites hL hD
  have hlog0 : 0 < Real.log q := log_q_pos hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hℓ := one_le_midEll hq hk hL hD hθ hθ2
  have hlogX : Real.log q ≤ X := by
    have h1 : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have h2 : (q : ℝ) ≤ X := by
      rw [hXdef]; exact le_self_pow₀ hq1 (by omega)
    linarith
  have hX0 : 0 < X := by positivity
  -- `X ≥ 128 k² n ≥ 2k`
  have hX2k : 2 * (k : ℝ) ≤ X := by
    have : 64 * (k : ℝ) ^ 2 * (L : ℝ) ^ D ≤ X / 2 := by
      calc 64 * (k : ℝ) ^ 2 * (L : ℝ) ^ D ≤ t * X := h64
        _ ≤ 1 / 2 * X := mul_le_mul_of_nonneg_right ht2 hX0.le
        _ = X / 2 := by ring
    nlinarith
  -- the Haar term: `48 k³ n log q / X⁴ ≤ t/2`
  have hA : 96 * (k : ℝ) * (L : ℝ) ^ D * Real.log q * ((k : ℝ) ^ 2 / 2 * (1 / X ^ 4)) ≤ t / 2 := by
    have e : 96 * (k : ℝ) * (L : ℝ) ^ D * Real.log q * ((k : ℝ) ^ 2 / 2 * (1 / X ^ 4)) =
        48 * (k : ℝ) ^ 3 * (L : ℝ) ^ D * Real.log q / X ^ 4 := by
      field_simp
      norm_num
    rw [e, div_le_iff₀ (by positivity)]
    have hn0 : (0 : ℝ) < (L : ℝ) ^ D := by linarith
    have hk0 : (0 : ℝ) < k := by linarith
    -- `48 k³ n log q ≤ 48 k³ n X ≤ 32 k² n X³ ≤ (t X) X³ / 2`
    have s1 : 48 * (k : ℝ) ^ 3 * (L : ℝ) ^ D * Real.log q ≤ 48 * (k : ℝ) ^ 3 * (L : ℝ) ^ D * X :=
      mul_le_mul_of_nonneg_left hlogX (by positivity)
    have hXX : 2 * (k : ℝ) ≤ X ^ 2 := by nlinarith
    have s2 : 48 * (k : ℝ) ^ 3 * (L : ℝ) ^ D * X ≤ 32 * (k : ℝ) ^ 2 * (L : ℝ) ^ D * X ^ 3 := by
      have : 48 * (k : ℝ) ^ 3 * (L : ℝ) ^ D * X = 24 * ((k : ℝ) ^ 2 * (L : ℝ) ^ D * X) * (2 * k) := by ring
      rw [this]
      have hpos : 0 ≤ (k : ℝ) ^ 2 * (L : ℝ) ^ D * X := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hXX hpos]
    have s3 : 32 * (k : ℝ) ^ 2 * (L : ℝ) ^ D * X ^ 3 ≤ t / 2 * X ^ 4 := by
      have := mul_le_mul_of_nonneg_right h64 (show (0 : ℝ) ≤ X ^ 3 by positivity)
      nlinarith
    linarith
  -- the prefix term: `48 k³ n log q η ≤ t/2`
  have hB : 96 * (k : ℝ) * (L : ℝ) ^ D * Real.log q * ((k : ℝ) ^ 2 / 2 * η) ≤ t / 2 := by
    have hK : 0 < 96 * (k : ℝ) ^ 3 * (L : ℝ) ^ D * Real.log q := by positivity
    have e : 96 * (k : ℝ) * (L : ℝ) ^ D * Real.log q * ((k : ℝ) ^ 2 / 2 * η) =
        (96 * (k : ℝ) ^ 3 * (L : ℝ) ^ D * Real.log q) * η / 2 := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hη hK.le
    rw [eta2, mul_div_cancel₀ _ hK.ne'] at this
    linarith
  have e : 96 * (k : ℝ) * (L : ℝ) ^ D * Real.log q * ((k : ℝ) ^ 2 / 2 * (1 / X ^ 4 + η)) =
      96 * (k : ℝ) * (L : ℝ) ^ D * Real.log q * ((k : ℝ) ^ 2 / 2 * (1 / X ^ 4)) +
        96 * (k : ℝ) * (L : ℝ) ^ D * Real.log q * ((k : ℝ) ^ 2 / 2 * η) := by ring
  rw [e]
  linarith

/-- `2 (r + 1)(r' + 1) ≤ k²/2` for `(r + 1) + (r' + 1) ≤ k`. -/
theorem two_mul_pairs_le {r r' : ℕ} (h : r + 1 + (r' + 1) ≤ k) :
    2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) ≤ (k : ℝ) ^ 2 / 2 := by
  have h' : (r : ℝ) + 1 + ((r' : ℝ) + 1) ≤ k := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ (r : ℝ) + 1 + ((r' : ℝ) + 1) := by positivity
  nlinarith [sq_nonneg (((r : ℝ) + 1) - ((r' : ℝ) + 1)), mul_le_mul h' h' h0 (by linarith)]

/-- **The coherence weight constant** (Eisert, Step 2 of Theorem 2.2): with `η = etaMid L D q k θ` the weight bound
`(k²/2)(q^{-4ℓ} + η)`, `ℓ = midEll L D q k θ`, is at most `midTmin k θ² / 4`, the `τ` of
`coherence_of_pairWeightLe` (`StrongKDesign/Middle/LocalProj.lean`, `h(τ) ≤ 2√τ = midTmin`). -/
theorem coh_const_le (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    (k : ℝ) ^ 2 / 2 * (1 / ((q : ℝ) ^ midEll L D q k θ) ^ 4 + etaMid L D q k θ) ≤ midTmin k θ ^ 2 / 4 := by
  set X := (q : ℝ) ^ midEll L D q k θ with hXdef
  set t := midTmin k θ with htdef
  have ht0 : 0 < t := midTmin_pos hθ
  have h64 : 64 * (k : ℝ) ^ 2 * (L : ℝ) ^ D ≤ t * X := mul_le_midTmin_mul_pow_midEll hq hk hL hθ
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn2 : (2 : ℝ) ≤ (L : ℝ) ^ D := two_le_pow_sites hL hD
  have hlog : 1 / 2 ≤ Real.log q := half_le_log_q hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hX1 : 1 ≤ X := one_le_pow₀ hq1
  have hX0 : 0 < X := by linarith
  -- `t² / 4 ≥ θ⁴ / 4^k`
  have hj : (4 : ℝ) ^ midJ k * 4 ^ midJ k ≤ 4 ^ k := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by unfold midJ; omega)
  have hj0 : (0 : ℝ) < 4 ^ midJ k := by positivity
  have ht2 : θ ^ 4 / 4 ^ k ≤ t ^ 2 / 4 := by
    have e : t ^ 2 / 4 = θ ^ 4 / (4 ^ midJ k * 4 ^ midJ k) := by
      rw [htdef, midTmin, midT]; field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hj
  -- the Haar part: `(k²/2)/X⁴ ≤ t²/8`
  have hA : (k : ℝ) ^ 2 / 2 * (1 / X ^ 4) ≤ t ^ 2 / 8 := by
    have h1 : 128 * (k : ℝ) ^ 2 ≤ t * X := by nlinarith
    have h1' : 2 * (k : ℝ) ≤ t * X := by nlinarith
    have h2 : 4 * (k : ℝ) ^ 2 ≤ (t * X) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h1' 2
      nlinarith
    have h3 : (t * X) ^ 2 ≤ t ^ 2 * X ^ 4 := by
      have : X ^ 2 ≤ X ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg t)]
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- the prefix part: `(k²/2) etaMid ≤ θ⁴/(2 · 4^k) ≤ t²/8`
  have hB : (k : ℝ) ^ 2 / 2 * etaMid L D q k θ ≤ t ^ 2 / 8 := by
    have hkn : 2 ≤ (k : ℝ) * (L : ℝ) ^ D := by nlinarith
    have hknl : 1 ≤ (k : ℝ) * (L : ℝ) ^ D * Real.log q := by nlinarith
    have hK : 1 ≤ 64 * (k : ℝ) * (L : ℝ) ^ D * Real.log q := by nlinarith
    have e : (k : ℝ) ^ 2 / 2 * etaMid L D q k θ =
        θ ^ 4 / 4 ^ k / (2 * (64 * (k : ℝ) * (L : ℝ) ^ D * Real.log q)) := by
      unfold etaMid
      have : (0 : ℝ) < k := by linarith
      field_simp
    rw [e]
    have hθ4 : 0 ≤ θ ^ 4 / 4 ^ k := by positivity
    calc θ ^ 4 / 4 ^ k / (2 * (64 * (k : ℝ) * (L : ℝ) ^ D * Real.log q)) ≤ θ ^ 4 / 4 ^ k / 2 :=
          div_le_div_of_nonneg_left hθ4 (by norm_num) (by linarith)
      _ ≤ t ^ 2 / 8 := by linarith
  have e : (k : ℝ) ^ 2 / 2 * (1 / X ^ 4 + etaMid L D q k θ) =
      (k : ℝ) ^ 2 / 2 * (1 / X ^ 4) + (k : ℝ) ^ 2 / 2 * etaMid L D q k θ := by ring
  rw [e]
  linarith

end Const

/-! ## The weight hypothesis of Prop 5.4 -/

section QSectorHw

variable {L D q k r r' : ℕ} {θ : ℝ} {α : Type} [Fintype α] [DecidableEq α]

/-- **The trajectory weight hypothesis `hw` of `Drel_brickState_le_qsector_explicit` from Lemma 5.2.** Let the
block projectors `P i` (in `QSector.lean`: `1 − regionPairKerProj (e i)`) satisfy Lemma 5.1 with constant `2`
(`α_h ≥ 1/2`), `PairDominated α (blockSites L D ℓ i) 2 (P i)`, `ℓ = midEll L D q k θ`. If `m(ν_W) ≤ η`,
`η ≥ 0`, `(r + 1) + (r' + 1) ≤ k` and `ρ₀` is a state supported on the global `Q`, then for every number `s` of
sweeps and every block `i`, `re tr(P_i ρ_s) ≤ (k²/2)(q^{-4ℓ} + η)`, where `ρ_s` is the state after `W` and `s`
sweeps (`brickState … (chanList W ρ₀) s`). With `η ≤ eta2 L D q k θ` (for instance `η = etaMid`,
`etaMid_le_eta2`) the bound satisfies `hwt` (`weight_const_le_midTmin`). -/
theorem qsector_weight_le (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hpk : r + 1 + (r' + 1) ≤ k) {a : ℕ} (W : Fin a → Edge (L ^ D)) {η : ℝ} (hη0 : 0 ≤ η)
    (hW : MErrLe (q := q) W η) (σ : ℕ → Fin D × Fin 2)
    {P : Fin (L ^ D / midEll L D q k θ - 1) →
      Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ}
    (hP : ∀ i : Fin (L ^ D / midEll L D q k θ - 1), PairDominated α (blockSites L D (midEll L D q k θ) i) 2 (P i))
    {ρ₀ : Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ}
    (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg (L ^ D) q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := L ^ D) (q := q) r r' α) * ρ₀ = ρ₀) (s : ℕ)
    (i : Fin (L ^ D / midEll L D q k θ - 1)) :
    (P i * brickState (r + 1) (r' + 1) α σ (chanList (r + 1) (r' + 1) α (List.ofFn W) ρ₀) s).trace.re ≤
      (k : ℝ) ^ 2 / 2 * (1 / ((q : ℝ) ^ midEll L D q k θ) ^ 4 + η) := by
  have hn : 1 ≤ L ^ D := Nat.one_le_pow _ _ (by omega)
  have h := trajWeight_le hq hn W hW (by norm_num) σ s _ (hP i) hρ₀ hQ
  refine h.trans ?_
  have hℓ : 1 ≤ (midEll L D q k θ) := one_le_midEll hq hk hL hD hθ hθ2
  have hi : (i : ℕ) + 1 < L ^ D / (midEll L D q k θ) := by have := i.2; omega
  have hcard := (card_blockSites (L := L) (D := D) hℓ hi).1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hpow : ((q : ℝ) ^ (midEll L D q k θ)) ^ 4 ≤ ((q : ℝ) ^ (blockSites L D (midEll L D q k θ) i).card) ^ 2 := by
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ hq1 (by omega)
  have hinv : 1 / ((q : ℝ) ^ (blockSites L D (midEll L D q k θ) i).card) ^ 2 ≤ 1 / ((q : ℝ) ^ (midEll L D q k θ)) ^ 4 :=
    one_div_le_one_div_of_le (by positivity) hpow
  have hpairs := two_mul_pairs_le (k := k) hpk
  have hnn : 0 ≤ 1 / ((q : ℝ) ^ (midEll L D q k θ)) ^ 4 + η := by positivity
  calc 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ (blockSites L D (midEll L D q k θ) i).card) ^ 2 + η))
      ≤ 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ (midEll L D q k θ)) ^ 4 + η)) := by
        have : (0 : ℝ) ≤ ((r : ℝ) + 1) * ((r' : ℝ) + 1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add_right hinv η) this]
    _ = 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * (1 / ((q : ℝ) ^ (midEll L D q k θ)) ^ 4 + η) := by ring
    _ ≤ (k : ℝ) ^ 2 / 2 * (1 / ((q : ℝ) ^ (midEll L D q k θ)) ^ 4 + η) := mul_le_mul_of_nonneg_right hpairs hnn

end QSectorHw

/-! ## Lemma 5.1 through a region bridge -/

section Compat

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α] {h : ℕ} {β : Type*} [Fintype β] [DecidableEq β]

omit [Fintype α] [Fintype β] in
theorem submatrix_sum_equiv {ι κ : Type*} [Fintype ι] (e : κ ≃ ι) {γ : Type*} (s : Finset γ)
    (f : γ → Matrix ι ι ℂ) : (∑ c ∈ s, f c).submatrix e e = ∑ c ∈ s, (f c).submatrix e e := by
  ext x y
  simp [Matrix.sum_apply]

/-- **Compatibility of a region bridge with the pair projectors** (a hypothesis of precise form): the relabelling
`e` of the lattice register onto the mixed register `(Idx h p × Idx h p') × β` of the region `B` carries
`pairOp h i j ⊗ 1_β = h Ω_{ij} ⊗ 1` to `h · Ω_{ij,B}`. A bridge built from `(↥B → Fin q) ≃ Fin h` on every copy
(with the complement in `β`) has this property. -/
def BridgePairCompat (B : Finset (Fin n))
    (e : PReg n q (r + 1) (r' + 1) × α ≃ Rqc.MReg h (r + 1) (r' + 1) β) : Prop :=
  ∀ i j, ((Rqc.Weingarten.pairOp h i j) ⊗ₖ (1 : Matrix β β ℂ)).submatrix e e = (h : ℂ) • latPair α B i j

omit [Fintype α] in
/-- **Eisert's Lemma 5.1 on a region, through a compatible bridge**: `1 − Q_B ≤ α_h⁻¹ Σ_{ij} Ω_{ij,B}`, i.e.
`PairDominated α B α_h⁻¹ (1 − regionPairKerProj e)`. -/
theorem pairDominated_of_compat (hh : 0 < h) (hα : 0 < Rqc.Weingarten.pairAlpha h (r + 1) (r' + 1))
    {B : Finset (Fin n)} {e : PReg n q (r + 1) (r' + 1) × α ≃ Rqc.MReg h (r + 1) (r' + 1) β}
    (hc : BridgePairCompat B e) :
    PairDominated α B (Rqc.Weingarten.pairAlpha h (r + 1) (r' + 1))⁻¹ (1 - regionPairKerProj e) := by
  have h51 := ((Rqc.Weingarten.pairKerCompl_le_pairSum_div (p := r + 1) (p' := r' + 1) hh hα).kronecker
    (PosSemidef.one (n := β) (R := ℂ))).submatrix e
  unfold PairDominated
  convert h51 using 1
  set a := Rqc.Weingarten.pairAlpha h (r + 1) (r' + 1)
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hsum : (((a * h)⁻¹ • Rqc.Weingarten.pairSum h (r + 1) (r' + 1)) ⊗ₖ (1 : Matrix β β ℂ)).submatrix e e =
      ((a⁻¹ : ℝ) : ℂ) • ∑ i, ∑ j, latPair (q := q) α B i j := by
    rw [smul_kronecker, Rqc.Weingarten.pairSum, Rqc.sum_kronecker_right]
    simp_rw [Rqc.sum_kronecker_right]
    have hsplit : (((a * h)⁻¹ : ℝ) • ∑ i, ∑ j,
        Rqc.Weingarten.pairOp h i j ⊗ₖ (1 : Matrix β β ℂ)).submatrix e e =
        ((a * h)⁻¹ : ℝ) • ∑ i : Fin (r + 1), ∑ j : Fin (r' + 1),
          (Rqc.Weingarten.pairOp h i j ⊗ₖ (1 : Matrix β β ℂ)).submatrix e e := by
      ext x y
      simp [Matrix.sum_apply]
    rw [hsplit]
    unfold BridgePairCompat at hc
    simp_rw [hc, ← Finset.smul_sum]
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    field_simp
  have hone : ((1 - Rqc.Weingarten.pairKerProj h (r + 1) (r' + 1)) ⊗ₖ (1 : Matrix β β ℂ)).submatrix e e =
      1 - regionPairKerProj e := by
    rw [← Rqc.one_sub_pairKerProjA]
    change (1 : Matrix (Rqc.MReg h (r + 1) (r' + 1) β) _ ℂ).submatrix e e -
      (Rqc.pairKerProjA h (r + 1) (r' + 1) β).submatrix e e = _
    rw [submatrix_one_equiv]
    rfl
  rw [Rqc.sub_kronecker']
  change _ = (((a * h)⁻¹ • Rqc.Weingarten.pairSum h (r + 1) (r' + 1)) ⊗ₖ (1 : Matrix β β ℂ)).submatrix e e -
    ((1 - Rqc.Weingarten.pairKerProj h (r + 1) (r' + 1)) ⊗ₖ (1 : Matrix β β ℂ)).submatrix e e
  rw [hsum, hone]

end Compat

/-! ## The coherence weight of Eisert (6.10) -/

section Coh

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- **Eisert (6.10) from Lemma 5.2.** Let `F = regionCE B` be the twirl of the region `B`, `P = pairProj` the global
paired projector, and `R` a Hermitian projector-like operator with `P R = P` (Eisert (6.8)), `F R = R` and
`R ≤ c Σ_{ij} Ω_{ij,B}` (Lemma 5.1; `R = P_B`). If the prefix `S` has `(1,1)` error at most `η ≥ 0`, then for
every state `ρ`, `re tr(F(Φ_S ρ)(R − P)) ≤ c (r + 1)(r' + 1)(h⁻² + η)`, `h = q^{|B|}`. This is the hypothesis `hw` of
`cohLe_of_localProj` with `τ = c (r + 1)(r' + 1)(h⁻² + η)`.

Proof: `R − P = Q R Q` (`Q = 1 − P`), `F(Q X Q) = Q F(X) Q` (`P` is fixed by `F`, bimodularity), `F` is
trace-self-adjoint with `F R = R`, and `Q Φ(ρ) Q = Φ(Q ρ Q)`; so the weight is `re tr(R Φ(QρQ))`, and `QρQ` is
`Q`-supported with trace at most `1` (`proj_weight_le_of_Q`). -/
theorem coh_weight_le (hq : 2 ≤ q) (hn : 1 ≤ n) (B : Finset (Fin n)) {a : ℕ} (S : Fin a → Edge n) {η c : ℝ}
    (hS : ParErrLe (lawAvg (q := q) S) 1 1 η) (hη : 0 ≤ η) (hc : 0 ≤ c)
    {R : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hRh : Rᴴ = R)
    (hPR : pairProj (n := n) (q := q) r r' α * R = pairProj r r' α)
    (hFR : regionCE (r + 1) (r' + 1) α B R = R) (hdom : PairDominated α B c R)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) :
    (regionCE (r + 1) (r' + 1) α B (chanList (r + 1) (r' + 1) α (List.ofFn S) ρ) *
      (R - pairProj r r' α)).trace.re ≤
      c * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η)) := by
  set P := pairProj (n := n) (q := q) r r' α with hPdef
  set F := regionCE (q := q) (r + 1) (r' + 1) α B with hFdef
  set Φ := chanList (q := q) (r + 1) (r' + 1) α (List.ofFn S) with hΦdef
  set bound := c * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η)) with hbound
  have hb0 : 0 ≤ bound := by positivity
  have hP2 : P * P = P := pairProj_mul_self α
  have hPh : Pᴴ = P := conjTranspose_pairProj α
  have hRP : R * P = P := by
    have h := congrArg Matrix.conjTranspose hPR
    rwa [conjTranspose_mul, hRh, hPh] at h
  have hE := isCondExp_regionCE (q := q) (r + 1) (r' + 1) α B
  have hFP : F P = P := regionCE_pairProj α B
  have hFl : ∀ X, F (P * X) = P * F X := fun X => by
    have h := hE.mul_left P X; rwa [hFP] at h
  have hFr : ∀ X, F (X * P) = F X * P := fun X => by
    have h := hE.mul_right X P; rwa [hFP] at h
  have hQXQ : ∀ X : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ,
      (1 - P) * X * (1 - P) = X - P * X - X * P + P * X * P := fun X => by
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
  have hFQ : ∀ X, F ((1 - P) * X * (1 - P)) = (1 - P) * F X * (1 - P) := fun X => by
    rw [hQXQ, hQXQ, map_add, map_sub, map_sub, hFl, hFr, Matrix.mul_assoc, hFl, hFr, ← Matrix.mul_assoc]
  have hRmP : R - P = (1 - P) * R * (1 - P) := by
    rw [hQXQ, hPR, hRP, hP2]; abel
  -- `Q Φ(X) Q = Φ(Q X Q)`
  have hA := isSectorIntertwiner_eprIso (n := n) (q := q) r r' α
  have hΦl : ∀ X, P * Φ X = Φ (P * X) := fun X => rangeProj_mul_chanList hA _ X
  have hΦr : ∀ X, Φ X * P = Φ (X * P) := fun X => chanList_mul_rangeProj hA _ X
  have hΦQ : ∀ X, (1 - P) * Φ X * (1 - P) = Φ ((1 - P) * X * (1 - P)) := fun X => by
    rw [hQXQ, hQXQ, map_add, map_sub, map_sub, hΦl, hΦr, hΦr]
  -- the weight is `re tr(R Φ(QρQ))`
  set σ' := (1 - P) * ρ * (1 - P) with hσ'def
  have hweight : (F (Φ ρ) * (R - P)).trace = (R * Φ σ').trace := by
    rw [hRmP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← hFQ, hE.trace_mul, hFR, hΦQ, Matrix.trace_mul_comm]
  rw [hweight]
  -- `σ' = QρQ` is positive semidefinite, `Q`-supported, with trace `t ∈ [0, 1]`
  have hQh : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hPh]
  have hQ2 : (1 - P) * (1 - P) = 1 - P := by
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hP2, sub_self, sub_zero]
  have hσ'ps : σ'.PosSemidef := by
    have h := hρ.1.mul_mul_conjTranspose_same (1 - P)
    rwa [hQh] at h
  set t := σ'.trace.re with htdef
  have ht0 : 0 ≤ t := by simpa using re_trace_mul_nonneg PosSemidef.one hσ'ps
  have ht1 : t ≤ 1 := by
    have e : σ'.trace = ρ.trace - (P * ρ).trace := by
      rw [hσ'def, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ2, sub_mul, Matrix.one_mul, trace_sub]
    have hPρ := re_trace_mul_nonneg (Rqc.posSemidef_of_proj hPh hP2) hρ.1
    rw [htdef, e, Complex.sub_re, hρ.2]
    linarith
  rcases ht0.lt_or_eq with htpos | htz
  · -- normalize
    set σ := ((t⁻¹ : ℝ) : ℂ) • σ' with hσdef
    have hσ : σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) := by
      refine ⟨hσ'ps.smul (Complex.zero_le_real.2 (by positivity)), ?_⟩
      rw [hσdef, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, ← htdef, inv_mul_cancel₀ htpos.ne']
    have hσQ : (1 - P) * σ = σ := by
      rw [hσdef, Matrix.mul_smul, hσ'def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ2]
    have h := proj_weight_le_of_Q hq hn B S hS hc hdom hσ hσQ
    have hlin : Φ σ' = (t : ℂ) • Φ σ := by
      rw [hσdef, map_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ htpos.ne',
        Complex.ofReal_one, one_smul]
    rw [hlin, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    calc t * (R * Φ σ).trace.re ≤ t * bound := mul_le_mul_of_nonneg_left h ht0
      _ ≤ 1 * bound := mul_le_mul_of_nonneg_right ht1 hb0
      _ = bound := one_mul _
  · -- `σ' = 0`
    have htr : σ'.trace = 0 := by
      have him := (Complex.nonneg_iff.1 hσ'ps.trace_nonneg).2
      exact Complex.ext (by rw [← htdef, ← htz]; rfl) (by simpa using him.symm)
    rw [hσ'ps.trace_eq_zero_iff.1 htr, map_zero, Matrix.mul_zero, trace_zero, Complex.zero_re]
    exact hb0

/-- **Eisert (6.10) along the trajectory**, in the form of the hypothesis `hw` of `cohLe_of_localProj`: for the
edge list `List.ofFn W ++ brickwork L D (2 D s) σ` of `MixedInputs.coherence`, with `m(ν_W) ≤ η`. -/
theorem coh_weight_le_traj {L D : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ L ^ D) (B : Finset (Fin (L ^ D))) {a : ℕ}
    (W : Fin a → Edge (L ^ D)) {η c : ℝ} (hW : MErrLe (q := q) W η) (hη : 0 ≤ η) (hc : 0 ≤ c)
    (σ : ℕ → Fin D × Fin 2) (s : ℕ)
    {R : Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ} (hRh : Rᴴ = R)
    (hPR : pairProj (n := L ^ D) (q := q) r r' α * R = pairProj r r' α)
    (hFR : regionCE (r + 1) (r' + 1) α B R = R) (hdom : PairDominated α B c R)
    {ρ : Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg (L ^ D) q (r + 1) (r' + 1) × α)) :
    (regionCE (r + 1) (r' + 1) α B
        (chanList (r + 1) (r' + 1) α (List.ofFn W ++ brickwork L D (2 * D * s) σ) ρ) *
      (R - pairProj r r' α)).trace.re ≤
      c * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η)) := by
  have e : List.ofFn W ++ brickwork L D (2 * D * s) σ =
      List.ofFn (cat W (brickwork L D (2 * D * s) σ).get) := by
    rw [List.ofFn_fin_append, List.ofFn_get]
  rw [e]
  exact coh_weight_le hq hn B _ (mErrLe_cat_right W _ hW).1 hη hc hRh hPR hFR hdom hρ

end Coh

end StrongKDesign

end
