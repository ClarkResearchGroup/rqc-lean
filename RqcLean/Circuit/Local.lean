import RqcLean.Haar.Index
import RqcLean.Matrix.PartialTrace
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.Pi

/-!
# Local gates on an `n`-site register

An `n`-site register with local dimension `q` has the basis `Reg n q = Fin n → Fin q`.  For a set of sites
`S : Finset (Fin n)` a basis vector splits into its values on `S` (`SiteReg S q = S → Fin q`) and on the
complement (`CompReg S q = {i // i ∉ S} → Fin q`): `splitReg S q : Reg n q ≃ SiteReg S q × CompReg S q`.
A gate `G` on the sites `S` is embedded as the operator `G ⊗ 1` on `SiteReg S q × CompReg S q`, pulled back along
the splitting.

* `embedGate S G`, `embedCompl S N` (`1 ⊗ N`, an operator on the complement), with the entry formula
  `embedGate_apply'`: `embedGate S G x y = G (x|_S) (y|_S) · [x = y off S]`;
* `embedGate_mul`, `embedGate_one`, `star_embedGate`, `embedGate_add`, `embedGate_smul`; unitarity
  (`embedGate_mem_unitary`) and the group homomorphism `embedUG S : UGι (SiteReg S q) →* UGι (Reg n q)`;
* gates on disjoint supports commute: `embedGate_mul_embedGate_of_disjoint` (entry formula of the product) and
  `embedGate_comm_of_disjoint`;
* partial traces of a register operator: `ptraceCompl S M` (trace over the complement of `S`, an operator on
  `SiteReg S q`) and `ptraceSites S M` (trace over the sites `S`, an operator on `CompReg S q`), their traces
  (`trace_ptraceCompl`, `trace_ptraceSites`), and of embedded gates (`ptraceCompl_embedGate`,
  `ptraceSites_embedGate`, `ptraceCompl_embedGate_mul_mul`, `trace_embedGate_mul`); the partial trace over `S`
  ignores conjugation by a unitary on `S` (`ptraceSites_embedGate_conj`);
* the Haar twirl of one tensor factor, for any bipartite index: `integral_kronecker_one_conj`
  (`∫ (U ⊗ 1) N (U ⊗ 1)† d haarι = (card ι)⁻¹ • (1 ⊗ ptraceLeft N)`), and the local Haar twirl of a register
  operator: `twirlSites_eq : twirlSites S M = (q ^ |S|)⁻¹ • embedCompl S (ptraceSites S M)` where
  `twirlSites S M = ∫ G M G† d haarι (SiteReg S q)` (entrywise, `G` embedded on the sites `S`); the twirl
  keeps the partial trace over `S` (`ptraceSites_twirlSites`, for `0 < q`).
-/

open MeasureTheory Matrix Kronecker

noncomputable section

namespace Rqc

/-! ## Registers and the splitting along a set of sites -/

/-- the basis of an `n`-site register with local dimension `q` -/
abbrev Reg (n q : ℕ) := Fin n → Fin q

/-! ## The Haar twirl of one tensor factor -/

section Bipartite

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Entries of the Haar twirl of the left factor of an operator on `ι × κ`:
`∫ ((U ⊗ 1) N (U ⊗ 1)†)_{(a,k),(a',l)} d haarι = (card ι)⁻¹ · δ_{a a'} · (ptraceLeft N)_{k l}`. -/
theorem integral_kronecker_one_conj_apply (N : Matrix (ι × κ) (ι × κ) ℂ) (p r : ι × κ) :
    ∫ U : UGι ι, (((U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) * N *
        star ((U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix κ κ ℂ))) p r ∂haarι ι =
      (Fintype.card ι : ℂ)⁻¹ * ((1 : Matrix ι ι ℂ) p.1 r.1 * ptraceLeft N p.2 r.2) := by
  obtain ⟨a, k⟩ := p
  obtain ⟨a', l⟩ := r
  have hstar : ∀ U : UGι ι, star ((U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) =
      star (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix κ κ ℂ) := by
    intro U
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]
  have hint : ∀ U : UGι ι, (((U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) * N *
        star ((U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix κ κ ℂ))) (a, k) (a', l) =
      cjι U (Matrix.of fun i j => N (i, k) (j, l)) a a' := by
    intro U
    rw [hstar, kronecker_one_mul_mul_apply]
  simp only [hint]
  have h := congrFun (congrFun (twirlι_eq (Matrix.of fun i j => N (i, k) (j, l))) a) a'
  simp only [twirlι, Matrix.of_apply] at h
  rw [h]
  have htr : (Matrix.of fun i j => N (i, k) (j, l)).trace = ptraceLeft N k l := by
    simp [Matrix.trace]
  rw [htr, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul, mul_assoc, mul_comm (ptraceLeft N k l)]

/-- The Haar twirl of the left factor: `∫ (U ⊗ 1) N (U ⊗ 1)† d haarι = (card ι)⁻¹ · (1 ⊗ ptraceLeft N)`
(entrywise integral). -/
theorem integral_kronecker_one_conj (N : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix.of (fun p r => ∫ U : UGι ι, (((U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) * N *
        star ((U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix κ κ ℂ))) p r ∂haarι ι) =
      (Fintype.card ι : ℂ)⁻¹ • ((1 : Matrix ι ι ℂ) ⊗ₖ ptraceLeft N) := by
  ext p r
  rw [Matrix.of_apply, integral_kronecker_one_conj_apply, Matrix.smul_apply, kroneckerMap_apply,
    smul_eq_mul]

end Bipartite

section Embed

variable {n : ℕ}

/-- configurations of the sites in `S` -/
abbrev SiteReg (S : Finset (Fin n)) (q : ℕ) := S → Fin q

/-- configurations of the sites outside `S` -/
abbrev CompReg (S : Finset (Fin n)) (q : ℕ) := {i : Fin n // i ∉ S} → Fin q

/-- a register configuration is a pair (its values on `S`, its values off `S`) -/
def splitReg (S : Finset (Fin n)) (q : ℕ) : Reg n q ≃ SiteReg S q × CompReg S q :=
  Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin q)

theorem splitReg_fst (S : Finset (Fin n)) (q : ℕ) (x : Reg n q) (i : S) :
    (splitReg S q x).1 i = x i := rfl

theorem splitReg_snd (S : Finset (Fin n)) (q : ℕ) (x : Reg n q) (i : {i : Fin n // i ∉ S}) :
    (splitReg S q x).2 i = x i := rfl

theorem splitReg_snd_eq_iff (S : Finset (Fin n)) (q : ℕ) (x y : Reg n q) :
    (splitReg S q x).2 = (splitReg S q y).2 ↔ ∀ i, i ∉ S → x i = y i := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i, hi⟩
  · intro h
    funext i
    exact h i i.2

theorem card_SiteReg (S : Finset (Fin n)) (q : ℕ) : Fintype.card (SiteReg S q) = q ^ S.card := by
  simp

theorem card_CompReg (S : Finset (Fin n)) (q : ℕ) :
    Fintype.card (CompReg S q) = q ^ (n - S.card) := by
  simp [Fintype.card_subtype_compl]

variable (S : Finset (Fin n)) {q : ℕ}

/-- the gate `G` on the sites `S`, acting as the identity elsewhere: `G ⊗ 1` along `splitReg S q` -/
def embedGate (G : Matrix (SiteReg S q) (SiteReg S q) ℂ) : Matrix (Reg n q) (Reg n q) ℂ :=
  Matrix.reindex (splitReg S q).symm (splitReg S q).symm
    (G ⊗ₖ (1 : Matrix (CompReg S q) (CompReg S q) ℂ))

/-- the operator `N` on the complement of `S`, acting as the identity on `S`: `1 ⊗ N` along `splitReg S q` -/
def embedCompl (N : Matrix (CompReg S q) (CompReg S q) ℂ) : Matrix (Reg n q) (Reg n q) ℂ :=
  Matrix.reindex (splitReg S q).symm (splitReg S q).symm
    ((1 : Matrix (SiteReg S q) (SiteReg S q) ℂ) ⊗ₖ N)

theorem embedGate_apply (G : Matrix (SiteReg S q) (SiteReg S q) ℂ) (x y : Reg n q) :
    embedGate S G x y = G (splitReg S q x).1 (splitReg S q y).1 *
      (1 : Matrix (CompReg S q) (CompReg S q) ℂ) (splitReg S q x).2 (splitReg S q y).2 := by
  simp [embedGate, Matrix.reindex_apply, kroneckerMap_apply]

/-- entries of an embedded gate: `G (x|_S) (y|_S)` if `x` and `y` agree off `S`, and `0` otherwise -/
theorem embedGate_apply' (G : Matrix (SiteReg S q) (SiteReg S q) ℂ) (x y : Reg n q) :
    embedGate S G x y = G (fun i => x i) (fun i => y i) *
      if (∀ i, i ∉ S → x i = y i) then 1 else 0 := by
  rw [embedGate_apply, Matrix.one_apply]
  by_cases h : ∀ i, i ∉ S → x i = y i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
      ite_eq_left_of_eq_true _ _ (eq_true ((splitReg_snd_eq_iff S q x y).2 h))]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h ((splitReg_snd_eq_iff S q x y).1 h')))]
    simp

theorem embedCompl_apply (N : Matrix (CompReg S q) (CompReg S q) ℂ) (x y : Reg n q) :
    embedCompl S N x y =
      (1 : Matrix (SiteReg S q) (SiteReg S q) ℂ) (splitReg S q x).1 (splitReg S q y).1 *
        N (splitReg S q x).2 (splitReg S q y).2 := by
  simp [embedCompl, Matrix.reindex_apply, kroneckerMap_apply]

/-! ## Algebra of embedded gates -/

theorem embedGate_mul (G H : Matrix (SiteReg S q) (SiteReg S q) ℂ) :
    embedGate S G * embedGate S H = embedGate S (G * H) := by
  simp only [embedGate, ← reindex_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

theorem embedGate_one : embedGate S (1 : Matrix (SiteReg S q) (SiteReg S q) ℂ) = 1 := by
  simp [embedGate, Matrix.reindex_apply]

theorem star_embedGate (G : Matrix (SiteReg S q) (SiteReg S q) ℂ) :
    star (embedGate S G) = embedGate S (star G) := by
  unfold embedGate
  rw [← reindex_star_equiv]
  congr 1
  simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]

theorem embedGate_add (G H : Matrix (SiteReg S q) (SiteReg S q) ℂ) :
    embedGate S (G + H) = embedGate S G + embedGate S H := by
  ext x y
  simp [embedGate_apply, add_mul]

theorem embedGate_smul (c : ℂ) (G : Matrix (SiteReg S q) (SiteReg S q) ℂ) :
    embedGate S (c • G) = c • embedGate S G := by
  ext x y
  simp [embedGate_apply, mul_assoc]

/-- an embedded unitary is unitary -/
theorem embedGate_mem_unitary {U : Matrix (SiteReg S q) (SiteReg S q) ℂ}
    (hU : U ∈ unitary (Matrix (SiteReg S q) (SiteReg S q) ℂ)) :
    embedGate S U ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ) := by
  rw [Unitary.mem_iff] at hU ⊢
  obtain ⟨h1, h2⟩ := hU
  refine ⟨?_, ?_⟩
  · rw [star_embedGate, embedGate_mul, h1, embedGate_one]
  · rw [star_embedGate, embedGate_mul, h2, embedGate_one]

/-- embedding the unitary group of the sites `S` into that of the register -/
def embedUG : UGι (SiteReg S q) →* UGι (Reg n q) where
  toFun U := ⟨embedGate S (U : Matrix (SiteReg S q) (SiteReg S q) ℂ), embedGate_mem_unitary S U.2⟩
  map_one' := Subtype.ext (embedGate_one S)
  map_mul' _ _ := Subtype.ext (embedGate_mul S _ _).symm

theorem coe_embedUG (U : UGι (SiteReg S q)) :
    ((embedUG S U : UGι (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ) =
      embedGate S (U : Matrix (SiteReg S q) (SiteReg S q) ℂ) := rfl

/-! ## Gates on disjoint supports commute -/

/-- the entries of a product of gates on disjoint supports `S`, `T` -/
theorem embedGate_mul_embedGate_of_disjoint {S T : Finset (Fin n)} (hST : Disjoint S T)
    (G : Matrix (SiteReg S q) (SiteReg S q) ℂ) (H : Matrix (SiteReg T q) (SiteReg T q) ℂ)
    (x y : Reg n q) :
    (embedGate S G * embedGate T H) x y =
      G (fun i => x i) (fun i => y i) * H (fun i => x i) (fun i => y i) *
        if (∀ i, i ∉ S → i ∉ T → x i = y i) then 1 else 0 := by
  rw [Matrix.mul_apply]
  let z₀ : Reg n q := fun i => if i ∈ S then y i else x i
  rw [Finset.sum_eq_single z₀]
  · rw [embedGate_apply', embedGate_apply']
    have e1 : (fun i : S => z₀ i) = fun i : S => y i := by
      funext i; simp [z₀, i.2]
    have e2 : (fun i : T => z₀ i) = fun i : T => x i := by
      funext i
      have : (i : Fin n) ∉ S := Finset.disjoint_right.mp hST i.2
      simp [z₀, this]
    have c1 : ∀ i, i ∉ S → x i = z₀ i := by
      intro i hi; simp [z₀, hi]
    have c2 : (∀ i, i ∉ T → z₀ i = y i) ↔ (∀ i, i ∉ S → i ∉ T → x i = y i) := by
      constructor
      · intro h i hS hT
        simpa [z₀, hS] using h i hT
      · intro h i hT
        by_cases hS : i ∈ S
        · simp [z₀, hS]
        · simp [z₀, hS, h i hS hT]
    rw [e1, e2, ite_eq_left_of_eq_true _ _ (eq_true c1)]
    by_cases hc : ∀ i, i ∉ S → i ∉ T → x i = y i
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true (c2.2 hc))]; ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc),
        ite_eq_right_of_eq_false _ _ (eq_false (fun h => hc (c2.1 h)))]; ring
  · intro z _ hz
    rw [embedGate_apply', embedGate_apply']
    by_cases h1 : ∀ i, i ∉ S → x i = z i
    · by_cases h2 : ∀ i, i ∉ T → z i = y i
      · exfalso
        apply hz
        funext i
        by_cases hS : i ∈ S
        · have hT : i ∉ T := Finset.disjoint_left.mp hST hS
          simp [z₀, hS, h2 i hT]
        · simp [z₀, hS, h1 i hS]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]; ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]; ring
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- gates on disjoint supports commute -/
theorem embedGate_comm_of_disjoint {S T : Finset (Fin n)} (hST : Disjoint S T)
    (G : Matrix (SiteReg S q) (SiteReg S q) ℂ) (H : Matrix (SiteReg T q) (SiteReg T q) ℂ) :
    embedGate S G * embedGate T H = embedGate T H * embedGate S G := by
  ext x y
  rw [embedGate_mul_embedGate_of_disjoint hST, embedGate_mul_embedGate_of_disjoint hST.symm]
  have hc : (∀ i, i ∉ S → i ∉ T → x i = y i) ↔ (∀ i, i ∉ T → i ∉ S → x i = y i) :=
    ⟨fun h i h1 h2 => h i h2 h1, fun h i h1 h2 => h i h2 h1⟩
  by_cases h : ∀ i, i ∉ S → i ∉ T → x i = y i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hc.1 h))]; ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (hc.2 h')))]; ring

/-! ## Partial traces of a register operator -/

/-- The partial trace over the complement of `S` of a register operator: an operator on the sites `S`. -/
def ptraceCompl (M : Matrix (Reg n q) (Reg n q) ℂ) : Matrix (SiteReg S q) (SiteReg S q) ℂ :=
  ptraceRight (Matrix.reindex (splitReg S q) (splitReg S q) M)

/-- The partial trace over the sites `S` of a register operator: an operator on the complement of `S`. -/
def ptraceSites (M : Matrix (Reg n q) (Reg n q) ℂ) : Matrix (CompReg S q) (CompReg S q) ℂ :=
  ptraceLeft (Matrix.reindex (splitReg S q) (splitReg S q) M)

theorem apply_eq_reindex_split (A : Matrix (Reg n q) (Reg n q) ℂ) (x y : Reg n q) :
    A x y = Matrix.reindex (splitReg S q) (splitReg S q) A (splitReg S q x) (splitReg S q y) := by
  simp [Matrix.reindex_apply]

theorem reindex_embedGate (G : Matrix (SiteReg S q) (SiteReg S q) ℂ) :
    Matrix.reindex (splitReg S q) (splitReg S q) (embedGate S G) =
      G ⊗ₖ (1 : Matrix (CompReg S q) (CompReg S q) ℂ) := by
  ext a b
  simp [embedGate, Matrix.reindex_apply]

theorem reindex_embedCompl (N : Matrix (CompReg S q) (CompReg S q) ℂ) :
    Matrix.reindex (splitReg S q) (splitReg S q) (embedCompl S N) =
      (1 : Matrix (SiteReg S q) (SiteReg S q) ℂ) ⊗ₖ N := by
  ext a b
  simp [embedCompl, Matrix.reindex_apply]

theorem trace_ptraceCompl (M : Matrix (Reg n q) (Reg n q) ℂ) : (ptraceCompl S M).trace = M.trace := by
  rw [ptraceCompl, trace_ptraceRight, trace_reindex_equiv]

theorem trace_ptraceSites (M : Matrix (Reg n q) (Reg n q) ℂ) : (ptraceSites S M).trace = M.trace := by
  rw [ptraceSites, trace_ptraceLeft, trace_reindex_equiv]

/-- a gate on `S` acts on the partial trace over the complement of `S` by conjugation -/
theorem ptraceCompl_embedGate_mul_mul (G G' : Matrix (SiteReg S q) (SiteReg S q) ℂ)
    (M : Matrix (Reg n q) (Reg n q) ℂ) :
    ptraceCompl S (embedGate S G * M * embedGate S G') = G * ptraceCompl S M * G' := by
  rw [ptraceCompl, reindex_mul_equiv, reindex_mul_equiv, reindex_embedGate, reindex_embedGate,
    ptraceRight_kronecker_one_mul_mul]
  rfl

/-- `tr (G M) = tr (G · ptraceCompl M)` for a gate `G` on `S` -/
theorem trace_embedGate_mul (G : Matrix (SiteReg S q) (SiteReg S q) ℂ)
    (M : Matrix (Reg n q) (Reg n q) ℂ) :
    (embedGate S G * M).trace = (G * ptraceCompl S M).trace := by
  rw [← trace_reindex_equiv (splitReg S q), reindex_mul_equiv, reindex_embedGate,
    trace_kronecker_one_mul]
  rfl

/-- the partial trace over the complement of `S` of a gate on `S` -/
theorem ptraceCompl_embedGate (G : Matrix (SiteReg S q) (SiteReg S q) ℂ) :
    ptraceCompl S (embedGate S G) = ((q : ℂ) ^ (n - S.card)) • G := by
  rw [ptraceCompl, reindex_embedGate, ptraceRight_kronecker, Matrix.trace_one, card_CompReg]
  simp

/-- the partial trace over the sites `S` of a gate on `S` is its trace times the identity -/
theorem ptraceSites_embedGate (G : Matrix (SiteReg S q) (SiteReg S q) ℂ) :
    ptraceSites S (embedGate S G) = G.trace • (1 : Matrix (CompReg S q) (CompReg S q) ℂ) := by
  rw [ptraceSites, reindex_embedGate, ptraceLeft_kronecker]

/-- the partial trace over the sites `S` of an operator on the complement -/
theorem ptraceSites_embedCompl (N : Matrix (CompReg S q) (CompReg S q) ℂ) :
    ptraceSites S (embedCompl S N) = ((q : ℂ) ^ S.card) • N := by
  rw [ptraceSites, reindex_embedCompl, ptraceLeft_kronecker, Matrix.trace_one, card_SiteReg]
  simp

theorem ptraceSites_smul (c : ℂ) (M : Matrix (Reg n q) (Reg n q) ℂ) :
    ptraceSites S (c • M) = c • ptraceSites S M := by
  rw [ptraceSites, ptraceSites, ← ptraceLeft_smul]
  rfl

/-- conjugating by a unitary on `S` does not change the partial trace over `S` -/
theorem ptraceSites_embedGate_conj {U : Matrix (SiteReg S q) (SiteReg S q) ℂ}
    (hU : U ∈ unitary (Matrix (SiteReg S q) (SiteReg S q) ℂ)) (M : Matrix (Reg n q) (Reg n q) ℂ) :
    ptraceSites S (embedGate S U * M * star (embedGate S U)) = ptraceSites S M := by
  rw [ptraceSites, ptraceSites, reindex_mul_equiv, reindex_mul_equiv, reindex_embedGate,
    reindex_star_equiv, reindex_embedGate, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.star_eq_conjTranspose]
  exact ptraceLeft_kronecker_one_conj (Unitary.mem_iff.1 hU).1 _

/-! ## The local Haar twirl -/

/-- The Haar twirl of the sites `S` of a register operator `M`:
`∫ G M G† d haarι (SiteReg S q)`, where `G` is embedded on the sites `S` (entrywise integral). -/
def twirlSites (M : Matrix (Reg n q) (Reg n q) ℂ) : Matrix (Reg n q) (Reg n q) ℂ :=
  Matrix.of fun x y => ∫ U : UGι (SiteReg S q),
    (embedGate S (U : Matrix (SiteReg S q) (SiteReg S q) ℂ) * M *
      star (embedGate S (U : Matrix (SiteReg S q) (SiteReg S q) ℂ))) x y ∂haarι (SiteReg S q)

/-- **Local Haar twirl.**  Averaging a register operator over Haar-random unitaries on the sites `S` replaces it
by the maximally mixed operator on `S` tensored with the partial trace over `S`:
`∫ G M G† d haarι = (q ^ |S|)⁻¹ · (1_S ⊗ tr_S M)`. -/
theorem twirlSites_eq (M : Matrix (Reg n q) (Reg n q) ℂ) :
    twirlSites S M = ((q : ℂ) ^ S.card)⁻¹ • embedCompl S (ptraceSites S M) := by
  ext x y
  have hint : ∀ U : UGι (SiteReg S q),
      (embedGate S (U : Matrix (SiteReg S q) (SiteReg S q) ℂ) * M *
        star (embedGate S (U : Matrix (SiteReg S q) (SiteReg S q) ℂ))) x y =
      (((U : Matrix (SiteReg S q) (SiteReg S q) ℂ) ⊗ₖ (1 : Matrix (CompReg S q) (CompReg S q) ℂ)) *
        Matrix.reindex (splitReg S q) (splitReg S q) M *
        star ((U : Matrix (SiteReg S q) (SiteReg S q) ℂ) ⊗ₖ
          (1 : Matrix (CompReg S q) (CompReg S q) ℂ))) (splitReg S q x) (splitReg S q y) := by
    intro U
    refine (apply_eq_reindex_split S _ x y).trans ?_
    rw [reindex_mul_equiv, reindex_mul_equiv, reindex_embedGate, reindex_star_equiv,
      reindex_embedGate]
  rw [twirlSites, Matrix.of_apply]
  simp only [hint]
  rw [integral_kronecker_one_conj_apply, Matrix.smul_apply, embedCompl_apply, card_SiteReg,
    smul_eq_mul, ptraceSites, Nat.cast_pow]

/-- The partial trace over `S` of the local twirl is the partial trace of the operator: the twirl of the sites `S`
does not touch the complement. -/
theorem ptraceSites_twirlSites (hq : 0 < q) (M : Matrix (Reg n q) (Reg n q) ℂ) :
    ptraceSites S (twirlSites S M) = ptraceSites S M := by
  have hne : ((q : ℂ) ^ S.card) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne')
  rw [twirlSites_eq, ptraceSites_smul, ptraceSites_embedCompl, smul_smul, inv_mul_cancel₀ hne,
    one_smul]

end Embed

end Rqc
