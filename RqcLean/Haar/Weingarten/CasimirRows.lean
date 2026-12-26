import RqcLean.Haar.Weingarten.LieActionCopies
import RqcLean.Haar.GroupTwirl
import RqcLean.Matrix.Projections.AlmostOrthogonal

/-!
# Contractions of a region between a row copy and a column copy, and the Casimir operator of the region

Operators on `t` copies of `ℂ^ι` are matrices `X` indexed by `Fin t → ι`. A region is a splitting `e : ι ≃ κ × σ`: `κ`
is the index type of the region, `σ` that of the other sites, and `N = |κ|`. For a row copy `r` and a column copy `s`,
`regionPairProj e r s` traces out the region between row copy `r` and column copy `s` and puts back the normalised
identity. `rowProj e r` is the projection onto the sum over `s` of the ranges of `regionPairProj e r s`. This file
compares the projections `rowProj e r` with the Casimir operator `regionCas e` of the unitary group of the region.

All proofs use the matrix units `regionUnit e r a b` of the region acting on one copy `r`:
`regionPairProj e r s X = N⁻¹ ∑_{a, b} e_ab^(r) X e_ba^(s)`.

## Main definitions

* `copyOp r M`: the matrix `M` acting on copy `r`; `regionUnit e r a b`, `regionSwap e r r'` (exchange of the region
  between two copies);
* `regionPairProj e r s`, `rowProj e r`;
* `regionCas e`: the Casimir operator of the region, `X ↦ ∑_{a, b} [e_ab, [e_ba, X]]`;
* `regionCopiesTwirl e`: the Haar average over the unitary group of the region, acting by `u ↦ (u ⊗ 1)^{⊗t}`
  (`embTpowRep t e`).

## Main results

* `isHSProjection_regionPairProj`; `regionPairProj_union` (the contraction of a union of two disjoint regions is the
  composition); `regionPairProj_comm_of_commute` (disjoint regions); `regionPairProj_conj_embFst`,
  `regionPairProj_conj_embSnd` (it commutes with conjugation by `g^{⊗t}` for unitaries `g` of the region or of its
  complement); `regionPairProj_triple`, `hsRe_regionPairProj_comp_le` (`‖Ω_{rs} Ω_{rs'}‖ ≤ 1 / N` for `s ≠ s'`);
* `regionCas_eq`: the Casimir operator in terms of the `regionPairProj` and `regionSwap`;
  `sum_regionUnit_mul_lieCommL`: the corresponding identity for one row copy;
* `rowProj_of_twirl_eq`: `rowProj e r` fixes the operators invariant under the unitary group of the region, if `t ≤ N`;
* **`sum_hsRe_sub_rowProj_le`**:
  `∑_r ⟨X, X − rowProj e r X⟩ ≤ ⟨X, regionCas e X⟩ / (2 N) + (2 t (t − 1) / N) ⟨X, X − E X⟩` for `t ≤ N`, where
  `E = regionCopiesTwirl e`;
* `hsRe_regionCas_le`: `⟨X, regionCas e X⟩ ≤ (2 t N + 2 t (t − 1)) ⟨X, X⟩`; `regionCas_conj`,
  `regionCas_regionCopiesTwirl_comm`: `regionCas e` commutes with conjugation by unitaries that normalise the matrices
  of the region, and with the Haar average over the region; `IsTraceless.regionCas`: it preserves tracelessness;
* `copiesAction_casOn_vecE_eq_regionCas`, `copiesAction_V_vecE_eq_smul_iff`: `regionCas e` is the operator `casOn e` of
  the action `copiesAction` on `t` copies, and the eigenvectors of `V e`;
* `rowProj_eq_zero_of_isTraceless`: for the region of all sites, `rowProj` vanishes on traceless operators;
* **`hsRe_rowProj_threeBlock_sub_le`**, **`exists_rowProj_threeBlock`**: for three disjoint regions `A, B, C` with
  `N_B ≥ 32`, `N_A N_B ≥ 32 t`, `N_B N_C ≥ 32 t`, the product of the projections for `AB` and `BC` is within `1 / 4` of
  the projection for `ABC`.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace Rqc.Weingarten

/-! ## Matrices acting on one copy -/

section Copies

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}

/-- The tensor product `⊗_m A_m` of `t` matrices over any index type. -/
def copyProd (A : Fin t → Matrix ι ι ℂ) : Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  Matrix.of fun i j => ∏ m, A m (i m) (j m)

omit [DecidableEq ι] in
theorem copyProd_mul (A B : Fin t → Matrix ι ι ℂ) : copyProd A * copyProd B = copyProd fun m => A m * B m := by
  ext i j
  simp only [copyProd, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun f _ => Finset.prod_mul_distrib.symm

/-- The matrix `M` acting on copy `r`, and the identity on the other copies. -/
def copyOp (r : Fin t) : Matrix ι ι ℂ →ₗ[ℂ] Matrix (Fin t → ι) (Fin t → ι) ℂ where
  toFun M := Matrix.of fun i j => (∏ m ∈ Finset.univ.erase r, (1 : Matrix ι ι ℂ) (i m) (j m)) * M (i r) (j r)
  map_add' M N := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, mul_add]
  map_smul' c M := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

omit [Fintype ι] in
theorem copyOp_apply (r : Fin t) (M : Matrix ι ι ℂ) (i j : Fin t → ι) :
    copyOp r M i j = (∏ m ∈ Finset.univ.erase r, (1 : Matrix ι ι ℂ) (i m) (j m)) * M (i r) (j r) := rfl

omit [Fintype ι] in
theorem copyOp_eq_copyProd (r : Fin t) (M : Matrix ι ι ℂ) :
    copyOp r M = copyProd (Function.update (fun _ => (1 : Matrix ι ι ℂ)) r M) := by
  ext i j
  rw [copyOp_apply, copyProd, Matrix.of_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ r), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun m hm => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]

theorem copyOp_mul (r : Fin t) (M N : Matrix ι ι ℂ) : copyOp r (M * N) = copyOp r M * copyOp r N := by
  rw [copyOp_eq_copyProd, copyOp_eq_copyProd, copyOp_eq_copyProd, copyProd_mul]
  congr 1
  funext n
  by_cases hn : n = r
  · subst hn; simp
  · simp [Function.update_of_ne hn]

/-- Matrices acting on different copies commute. -/
theorem copyOp_comm_of_ne {r s : Fin t} (hrs : r ≠ s) (M N : Matrix ι ι ℂ) :
    copyOp r M * copyOp s N = copyOp s N * copyOp r M := by
  rw [copyOp_eq_copyProd, copyOp_eq_copyProd, copyProd_mul, copyProd_mul]
  congr 1
  funext n
  by_cases hn : n = r
  · subst hn; simp [Function.update_of_ne hrs]
  · simp [Function.update_of_ne hn]

/-- Commuting matrices commute after they are put on any two copies. -/
theorem copyOp_comm_of_comm {M N : Matrix ι ι ℂ} (h : M * N = N * M) (r s : Fin t) :
    copyOp r M * copyOp s N = copyOp s N * copyOp r M := by
  by_cases hrs : r = s
  · subst hrs
    rw [← copyOp_mul, h, copyOp_mul]
  · exact copyOp_comm_of_ne hrs M N

omit [Fintype ι] in
theorem copyOp_one (r : Fin t) : copyOp r (1 : Matrix ι ι ℂ) = 1 := by
  rw [copyOp_eq_copyProd, Function.update_eq_self]
  exact tpowι_one t

omit [Fintype ι] in
theorem conjTranspose_copyOp (r : Fin t) (M : Matrix ι ι ℂ) : (copyOp r M)ᴴ = copyOp r Mᴴ := by
  ext i j
  simp only [copyOp_apply, Matrix.conjTranspose_apply, star_mul', star_prod, Matrix.one_apply, apply_ite star, star_one,
    star_zero, eq_comm (a := j _)]

omit [Fintype ι] in
/-- The infinitesimal action is the sum over the copies. -/
theorem lieActι_eq_sum_copyOp (M : Matrix ι ι ℂ) : lieActι t M = ∑ r, copyOp r M := by
  ext i j
  rw [lieActι_apply, Matrix.sum_apply]
  rfl

/-- Conjugation by `g^{⊗t}` on one copy. -/
theorem conj_copyOp {g : Matrix ι ι ℂ} (hg : g ∈ Matrix.unitaryGroup ι ℂ) (r : Fin t) (M : Matrix ι ι ℂ) :
    tpowι t g * copyOp r M * (tpowι t g)ᴴ = copyOp r (g * M * gᴴ) := by
  rw [conjTranspose_tpowι]
  change copyProd (fun _ => g) * _ * copyProd (fun _ => gᴴ) = _
  rw [copyOp_eq_copyProd, copyOp_eq_copyProd, copyProd_mul, copyProd_mul]
  congr 1
  funext n
  by_cases hn : n = r
  · subst hn; simp
  · simp [Function.update_of_ne hn, mul_conjTranspose_self_of_mem_unitaryGroup hg]

end Copies

/-! ## Matrix units of a region on one copy -/

section Units

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {t : ℕ}

/-- The matrix unit `e_ab` of the region, acting on copy `r`. -/
def regionUnit (e : ι ≃ κ × σ) (r : Fin t) (a b : κ) : Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  copyOp r (embFst e (Matrix.single a b 1))

/-- The multi-index `J` with the region part of `J r` replaced by `c`. -/
def setRegion (e : ι ≃ κ × σ) (J : Fin t → ι) (r : Fin t) (c : κ) : Fin t → ι :=
  Function.update J r (e.symm (c, (e (J r)).2))

omit [Fintype κ] [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem setRegion_self (e : ι ≃ κ × σ) (J : Fin t → ι) (r : Fin t) (c : κ) :
    setRegion e J r c r = e.symm (c, (e (J r)).2) := Function.update_self _ _ _

omit [Fintype κ] [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem setRegion_of_ne (e : ι ≃ κ × σ) (J : Fin t → ι) {r m : Fin t} (h : m ≠ r) (c : κ) :
    setRegion e J r c m = J m := Function.update_of_ne h _ _

theorem regionUnit_mul (e : ι ≃ κ × σ) (r : Fin t) (a b c d : κ) :
    regionUnit e r a b * regionUnit e r c d = if b = c then regionUnit e r a d else 0 := by
  rw [regionUnit, regionUnit, ← copyOp_mul, ← embFst_mul]
  by_cases h : b = c
  · subst h
    rw [Matrix.single_mul_single_same, one_mul, ite_eq_left rfl, regionUnit]
  · rw [Matrix.single_mul_single_of_ne (1 : ℂ) a b c h (1 : ℂ), map_zero, map_zero, ite_eq_right h]

omit [Fintype ι] [Fintype σ] in
theorem sum_regionUnit_self (e : ι ≃ κ × σ) (r : Fin t) : ∑ a, regionUnit e r a a = 1 := by
  simp only [regionUnit]
  rw [← map_sum, ← map_sum, Matrix.sum_single_one, embFst_one, copyOp_one]

omit [Fintype ι] [Fintype κ] [Fintype σ] in
theorem conjTranspose_regionUnit (e : ι ≃ κ × σ) (r : Fin t) (a b : κ) :
    (regionUnit e r a b)ᴴ = regionUnit e r b a := by
  rw [regionUnit, conjTranspose_copyOp, ← embFst_conjTranspose, Matrix.conjTranspose_single, star_one, regionUnit]

omit [Fintype κ] [Fintype σ] in
theorem regionUnit_comm_of_ne (e : ι ≃ κ × σ) {r s : Fin t} (hrs : r ≠ s) (a b c d : κ) :
    regionUnit e r a b * regionUnit e s c d = regionUnit e s c d * regionUnit e r a b :=
  copyOp_comm_of_ne hrs _ _

omit [Fintype ι] [Fintype κ] [Fintype σ] in
/-- the entries of a matrix unit of the region, acting on copy `r` -/
theorem regionUnit_apply (e : ι ≃ κ × σ) (r : Fin t) (a b : κ) (J L : Fin t → ι) :
    regionUnit e r a b J L = if (e (J r)).1 = a ∧ L = setRegion e J r b then 1 else 0 := by
  by_cases hL : L = setRegion e J r b
  · subst hL
    have h1 : ∏ m ∈ Finset.univ.erase r, (1 : Matrix ι ι ℂ) (J m) (setRegion e J r b m) = 1 :=
      Finset.prod_eq_one fun m hm => by
        rw [setRegion_of_ne e J (Finset.ne_of_mem_erase hm), Matrix.one_apply_eq]
    rw [regionUnit, copyOp_apply, h1, one_mul, setRegion_self, embFst_apply]
    simp [Matrix.single_apply, eq_comm]
  · rw [ite_eq_right fun h => hL h.2, regionUnit, copyOp_apply]
    by_cases hr : ∀ m ∈ Finset.univ.erase r, J m = L m
    · rw [embFst_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply]
      by_cases h2 : (e (J r)).2 = (e (L r)).2
      · have h1 : b ≠ (e (L r)).1 := by
          intro h1
          refine hL (funext fun m => ?_)
          by_cases hm : m = r
          · subst hm
            rw [setRegion_self, h1, h2, Prod.mk.eta, Equiv.symm_apply_apply]
          · rw [setRegion_of_ne e J hm, hr m (Finset.mem_erase.2 ⟨hm, Finset.mem_univ m⟩)]
        simp [h1]
      · simp [h2]
    · obtain ⟨m, hm⟩ := not_forall.1 hr
      obtain ⟨hm, hne⟩ := Classical.not_imp.1 hm
      have h0 : (1 : Matrix ι ι ℂ) (J m) (L m) = 0 := Matrix.one_apply_ne hne
      exact mul_eq_zero_of_left (Finset.prod_eq_zero hm h0) _

omit [Fintype κ] [Fintype σ] in
/-- left multiplication by a matrix unit of the region on copy `r` -/
theorem regionUnit_mul_apply (e : ι ≃ κ × σ) (r : Fin t) (a b : κ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ)
    (J K : Fin t → ι) :
    (regionUnit e r a b * X) J K = if (e (J r)).1 = a then X (setRegion e J r b) K else 0 := by
  simp only [Matrix.mul_apply, regionUnit_apply]
  by_cases h : (e (J r)).1 = a <;> simp [h]

omit [Fintype κ] [Fintype σ] in
/-- right multiplication by a matrix unit of the region on copy `s` -/
theorem mul_regionUnit_apply (e : ι ≃ κ × σ) (s : Fin t) (a b : κ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ)
    (J K : Fin t → ι) :
    (X * regionUnit e s b a) J K = if (e (K s)).1 = a then X J (setRegion e K s b) else 0 := by
  have h : X * regionUnit e s b a = (regionUnit e s a b * Xᴴ)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, conjTranspose_regionUnit]
  rw [h, Matrix.conjTranspose_apply, regionUnit_mul_apply]
  split_ifs <;> simp

omit [Fintype κ] [Fintype σ] in
/-- Matrix units of two regions commute, on any copies, if the matrices on the two regions commute. -/
theorem regionUnit_comm_of_commute {κ' σ' : Type*} [DecidableEq κ'] [DecidableEq σ']
    {e : ι ≃ κ × σ} {e' : ι ≃ κ' × σ'} (h : ∀ M N, Commute (embFst e M) (embFst e' N)) (r s : Fin t) (a b : κ)
    (c d : κ') : regionUnit e r a b * regionUnit e' s c d = regionUnit e' s c d * regionUnit e r a b :=
  copyOp_comm_of_comm (h _ _).eq r s

omit [Fintype ι] [Fintype κ] [Fintype σ] in
/-- the infinitesimal action of a matrix unit of the region -/
theorem lieActι_embFst_single (e : ι ≃ κ × σ) (a b : κ) :
    lieActι t (embFst e (Matrix.single a b 1)) = ∑ r, regionUnit e r a b := lieActι_eq_sum_copyOp _

/-- The exchange of the region between copies `r` and `r'` (for `r ≠ r'`): `∑_{a, b} e_ab^(r) e_ba^(r')`. -/
def regionSwap (e : ι ≃ κ × σ) (r r' : Fin t) : Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  ∑ p : κ × κ, regionUnit e r p.1 p.2 * regionUnit e r' p.2 p.1

theorem sum_regionUnit_mul_self (e : ι ≃ κ × σ) (r : Fin t) :
    ∑ p : κ × κ, regionUnit e r p.1 p.2 * regionUnit e r p.2 p.1 = (Fintype.card κ : ℂ) • 1 := by
  simp only [regionUnit_mul, ite_true, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ]
  rw [← Finset.smul_sum, sum_regionUnit_self, Nat.cast_smul_eq_nsmul]

omit [Fintype σ] in
theorem conjTranspose_regionSwap (e : ι ≃ κ × σ) {r r' : Fin t} (h : r ≠ r') :
    (regionSwap e r r')ᴴ = regionSwap e r r' := by
  rw [regionSwap, Matrix.conjTranspose_sum, ← (Equiv.prodComm κ κ).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.conjTranspose_mul, conjTranspose_regionUnit, conjTranspose_regionUnit]
  exact (regionUnit_comm_of_ne e h _ _ _ _).symm

theorem regionSwap_mul_self (e : ι ≃ κ × σ) {r r' : Fin t} (h : r ≠ r') :
    regionSwap e r r' * regionSwap e r r' = 1 := by
  have hterm : ∀ p q : κ × κ, regionUnit e r p.1 p.2 * regionUnit e r' p.2 p.1 *
      (regionUnit e r q.1 q.2 * regionUnit e r' q.2 q.1) =
      if p.2 = q.1 then if p.1 = q.2 then regionUnit e r p.1 q.2 * regionUnit e r' p.2 q.1 else 0 else 0 := by
    intro p q
    calc _ = regionUnit e r p.1 p.2 * (regionUnit e r' p.2 p.1 * regionUnit e r q.1 q.2) * regionUnit e r' q.2 q.1 := by
          simp only [Matrix.mul_assoc]
      _ = (regionUnit e r p.1 p.2 * regionUnit e r q.1 q.2) * (regionUnit e r' p.2 p.1 * regionUnit e r' q.2 q.1) := by
          rw [← regionUnit_comm_of_ne e h]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [regionUnit_mul, regionUnit_mul]
          split_ifs <;> simp
  rw [regionSwap, Finset.sum_mul_sum]
  simp only [hterm, Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [← Finset.sum_mul_sum, sum_regionUnit_self, sum_regionUnit_self, Matrix.mul_one]

theorem regionSwap_mem_unitaryGroup (e : ι ≃ κ × σ) {r r' : Fin t} (h : r ≠ r') :
    regionSwap e r r' ∈ Matrix.unitaryGroup (Fin t → ι) ℂ := by
  rw [mem_unitaryGroup_iff_mul_conjTranspose, conjTranspose_regionSwap e h, regionSwap_mul_self e h]

end Units

/-! ## The contraction of the region between a row copy and a column copy -/

section PairProj

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {t : ℕ}

/-- **Trace out the region between row copy `r` and column copy `s`, and put back the normalised identity**:
`(J, K) ↦ N⁻¹ [J_r = K_s on the region] ∑_c X(J with c in the region of J_r, K with c in the region of K_s)`. -/
def regionPairProj (e : ι ≃ κ × σ) (r s : Fin t) :
    Matrix (Fin t → ι) (Fin t → ι) ℂ →ₗ[ℂ] Matrix (Fin t → ι) (Fin t → ι) ℂ where
  toFun X := Matrix.of fun J K => if (e (J r)).1 = (e (K s)).1 then
    (Fintype.card κ : ℂ)⁻¹ * ∑ c, X (setRegion e J r c) (setRegion e K s c) else 0
  map_add' X Y := by
    ext J K
    simp only [Matrix.of_apply, Matrix.add_apply, Finset.sum_add_distrib, mul_add]
    split_ifs <;> simp
  map_smul' z X := by
    ext J K
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
    split_ifs <;> ring

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
theorem regionPairProj_apply (e : ι ≃ κ × σ) (r s : Fin t) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) (J K : Fin t → ι) :
    regionPairProj e r s X J K = if (e (J r)).1 = (e (K s)).1 then
      (Fintype.card κ : ℂ)⁻¹ * ∑ c, X (setRegion e J r c) (setRegion e K s c) else 0 := rfl

omit [Fintype σ] in
/-- The contraction in terms of matrix units: `N⁻¹ ∑_{a, b} e_ab^(r) X e_ba^(s)`. -/
theorem regionPairProj_eq_sum (e : ι ≃ κ × σ) (r s : Fin t) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    regionPairProj e r s X =
      (Fintype.card κ : ℂ)⁻¹ • ∑ p : κ × κ, regionUnit e r p.1 p.2 * X * regionUnit e s p.2 p.1 := by
  ext J K
  rw [regionPairProj_apply, Matrix.smul_apply, Matrix.sum_apply]
  simp only [mul_regionUnit_apply, regionUnit_mul_apply, Fintype.sum_prod_type, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_eq_mul, mul_ite, mul_zero]

omit [Fintype σ] in
theorem sum_regionUnit_mul_mul (e : ι ≃ κ × σ) (r s : Fin t) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    ∑ p : κ × κ, regionUnit e r p.1 p.2 * X * regionUnit e s p.2 p.1 =
      (Fintype.card κ : ℂ) • regionPairProj e r s X := by
  rw [regionPairProj_eq_sum, smul_smul]
  rcases isEmpty_or_nonempty κ with h | h
  · simp
  · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

/-- **The contraction is an orthogonal projection.** -/
theorem isHSProjection_regionPairProj (e : ι ≃ κ × σ) (r s : Fin t) : IsHSProjection (regionPairProj e r s) where
  idem X := by
    have hterm : ∀ a b c d : κ, regionUnit e r a b * (regionUnit e r c d * X * regionUnit e s d c) *
        regionUnit e s b a = if b = c then regionUnit e r a d * X * regionUnit e s d a else 0 := by
      intro a b c d
      calc _ = (regionUnit e r a b * regionUnit e r c d) * X * (regionUnit e s d c * regionUnit e s b a) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [regionUnit_mul, regionUnit_mul]
            by_cases h : b = c
            · simp [h]
            · simp [h]
    have hsum : ∑ p : κ × κ, regionUnit e r p.1 p.2 *
        (∑ q : κ × κ, regionUnit e r q.1 q.2 * X * regionUnit e s q.2 q.1) * regionUnit e s p.2 p.1 =
        (Fintype.card κ : ℂ) • ∑ p : κ × κ, regionUnit e r p.1 p.2 * X * regionUnit e s p.2 p.1 := by
      simp only [Finset.mul_sum, Finset.sum_mul, hterm, Fintype.sum_prod_type, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ]
      rw [← Finset.smul_sum, Nat.cast_smul_eq_nsmul]
    have h1 := regionPairProj_eq_sum e r s (regionPairProj e r s X)
    rw [regionPairProj_eq_sum e r s X] at h1 ⊢
    rw [h1]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [← Finset.smul_sum, hsum]
    rcases isEmpty_or_nonempty κ with h | h
    · simp
    · rw [inv_smul_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  trace_symm X Y := by
    rw [regionPairProj_eq_sum, regionPairProj_eq_sum, Matrix.conjTranspose_smul, star_inv₀, star_natCast,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
    congr 1
    rw [Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.trace_sum,
      ← (Equiv.prodComm κ κ).sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Matrix.conjTranspose_mul, conjTranspose_regionUnit, Equiv.prodComm_apply, Prod.fst_swap,
      Prod.snd_swap]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]

omit [Fintype σ] in
/-- The contraction depends only on the embedding of matrices on the region, up to relabelling the region. -/
theorem regionPairProj_congr {κ' σ' : Type*} [Fintype κ'] [DecidableEq κ'] [DecidableEq σ']
    {e : ι ≃ κ × σ} {e' : ι ≃ κ' × σ'} (f : κ ≃ κ')
    (h : ∀ M : Matrix κ' κ' ℂ, embFst e (M.submatrix f f) = embFst e' M) (r s : Fin t) :
    regionPairProj e r s = regionPairProj e' r s := by
  have hu : ∀ (r : Fin t) (a b : κ), regionUnit e r a b = regionUnit e' r (f a) (f b) := fun r a b => by
    rw [regionUnit, regionUnit, ← h]
    congr 2
    ext i j
    simp [Matrix.single_apply]
  refine LinearMap.ext fun X => ?_
  rw [regionPairProj_eq_sum, regionPairProj_eq_sum, Fintype.card_congr f, ← (f.prodCongr f).sum_comp]
  simp only [hu, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]

omit [Fintype σ] in
/-- **The contractions of two disjoint regions commute**, for all copies. Disjointness is expressed by the hypothesis
that matrices on the two regions commute. -/
theorem regionPairProj_comm_of_commute {κ' σ' : Type*} [Fintype κ'] [DecidableEq κ'] [DecidableEq σ']
    {e : ι ≃ κ × σ} {e' : ι ≃ κ' × σ'} (h : ∀ M N, Commute (embFst e M) (embFst e' N)) (r s r' s' : Fin t)
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    regionPairProj e r s (regionPairProj e' r' s' X) = regionPairProj e' r' s' (regionPairProj e r s X) := by
  have hterm : ∀ (p : κ × κ) (q : κ' × κ'),
      regionUnit e r p.1 p.2 * (regionUnit e' r' q.1 q.2 * X * regionUnit e' s' q.2 q.1) * regionUnit e s p.2 p.1 =
        regionUnit e' r' q.1 q.2 * (regionUnit e r p.1 p.2 * X * regionUnit e s p.2 p.1) *
          regionUnit e' s' q.2 q.1 := by
    intro p q
    calc _ = (regionUnit e r p.1 p.2 * regionUnit e' r' q.1 q.2) * X *
          (regionUnit e' s' q.2 q.1 * regionUnit e s p.2 p.1) := by simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [regionUnit_comm_of_commute h r r', ← regionUnit_comm_of_commute h s s']
          simp only [Matrix.mul_assoc]
  simp only [regionPairProj_eq_sum, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.smul_sum,
    hterm]
  rw [smul_comm, Finset.sum_comm]

section Union

variable {κ₁ σ₁ κ₂ σ₂ τ : Type*} [Fintype κ₁] [DecidableEq κ₁] [DecidableEq σ₁] [Fintype κ₂] [DecidableEq κ₂]
  [DecidableEq σ₂] [DecidableEq τ] {e₁ : ι ≃ κ₁ × σ₁} {e₂ : ι ≃ κ₂ × σ₂} {e₁₂ : ι ≃ (κ₁ × κ₂) × τ}

omit [DecidableEq ι] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂] in
/-- Matrices on two parts of a region commute. -/
theorem commute_embFst_of_union (h : ∀ M N, embFst e₁₂ (M ⊗ₖ N) = embFst e₁ M * embFst e₂ N) (M : Matrix κ₁ κ₁ ℂ)
    (N : Matrix κ₂ κ₂ ℂ) : Commute (embFst e₁ M) (embFst e₂ N) := by
  have h1 := congrArg Matrix.conjTranspose (h Mᴴ Nᴴ)
  rw [← embFst_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, h, Matrix.conjTranspose_mul, ← embFst_conjTranspose, ← embFst_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose] at h1
  exact h1

omit [Fintype κ₁] [Fintype κ₂] in
theorem regionUnit_union (h : ∀ M N, embFst e₁₂ (M ⊗ₖ N) = embFst e₁ M * embFst e₂ N) (r : Fin t) (a b : κ₁)
    (c d : κ₂) : regionUnit e₁₂ r (a, c) (b, d) = regionUnit e₁ r a b * regionUnit e₂ r c d := by
  rw [regionUnit, regionUnit, regionUnit, ← copyOp_mul, ← h, Matrix.single_kronecker_single, mul_one]

/-- **The contraction of a union of two disjoint regions is the composition of the two contractions.** The hypothesis
says that `e₁₂` is the region made of the regions `e₁` and `e₂`; see `embFst_kronecker_nestEquiv` for the
standard case. -/
theorem regionPairProj_union (h : ∀ M N, embFst e₁₂ (M ⊗ₖ N) = embFst e₁ M * embFst e₂ N) (r s : Fin t)
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    regionPairProj e₁₂ r s X = regionPairProj e₁ r s (regionPairProj e₂ r s X) := by
  have hterm : ∀ (p : κ₁ × κ₁) (q : κ₂ × κ₂), regionUnit e₁₂ r (p.1, q.1) (p.2, q.2) * X *
      regionUnit e₁₂ s (p.2, q.2) (p.1, q.1) =
      regionUnit e₁ r p.1 p.2 * (regionUnit e₂ r q.1 q.2 * X * regionUnit e₂ s q.2 q.1) * regionUnit e₁ s p.2 p.1 := by
    intro p q
    rw [regionUnit_union h, regionUnit_union h, regionUnit_comm_of_commute (commute_embFst_of_union h) s s]
    simp only [Matrix.mul_assoc]
  simp only [regionPairProj_eq_sum, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.smul_sum]
  rw [sum_prod_prod_comm, smul_smul, Fintype.card_prod, Nat.cast_mul, mul_inv]
  simp only [hterm]

end Union

omit [DecidableEq ι] in
/-- The standard way to split a region `κ₁ × κ₂` into two: matrices on `κ₁` and on `κ₂` multiply to `M ⊗ N`. -/
theorem embFst_kronecker_nestEquiv {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (e : ι ≃ (κ₁ × κ₂) × σ) (M : Matrix κ₁ κ₁ ℂ) (N : Matrix κ₂ κ₂ ℂ) :
    embFst e (M ⊗ₖ N) = embFst (nestEquiv e (Equiv.refl _)) M * embFst (nestEquiv e (Equiv.prodComm κ₁ κ₂)) N := by
  have h2 : embFst (Equiv.prodComm κ₁ κ₂) N = (1 : Matrix κ₁ κ₁ ℂ) ⊗ₖ N :=
    embFst_prodComm (Equiv.refl (κ₁ × κ₂)) N
  rw [← embFst_embFst, ← embFst_embFst, embFst_refl, h2, ← embFst_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul]

/-! ### Conjugation by tensor powers -/

/-- The bilinear map `(M, N) ↦ M^(r) Y N^(s)`, where `M` and `N` are matrices on the region. -/
def copySandwich (e : ι ≃ κ × σ) (r s : Fin t) (Y : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ →ₗ[ℂ] Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  LinearMap.mk₂ ℂ (fun M N => copyOp r (embFst e M) * Y * copyOp s (embFst e N))
    (fun M M' N => by simp only [map_add, Matrix.add_mul])
    (fun c M N => by simp only [map_smul, Matrix.smul_mul])
    (fun M N N' => by simp only [map_add, Matrix.mul_add])
    (fun c M N => by simp only [map_smul, Matrix.mul_smul])

omit [Fintype κ] [DecidableEq κ] [Fintype σ] in
theorem copySandwich_apply (e : ι ≃ κ × σ) (r s : Fin t) (Y : Matrix (Fin t → ι) (Fin t → ι) ℂ) (M N : Matrix κ κ ℂ) :
    copySandwich e r s Y M N = copyOp r (embFst e M) * Y * copyOp s (embFst e N) := rfl

omit [Fintype σ] in
theorem regionPairProj_eq_copySandwich (e : ι ≃ κ × σ) (r s : Fin t) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    regionPairProj e r s X = (Fintype.card κ : ℂ)⁻¹ •
      ∑ a, ∑ b, copySandwich e r s X (Matrix.single a b 1) (Matrix.single b a 1) := by
  rw [regionPairProj_eq_sum, Fintype.sum_prod_type]
  rfl

omit [Fintype σ] in
/-- Let `g` be a unitary that acts on the matrices of the region as conjugation by a unitary `u` of the region. Then the
contraction commutes with conjugation by `g^{⊗t}`. -/
theorem regionPairProj_conj {e : ι ≃ κ × σ} {g : Matrix ι ι ℂ} (hg : g ∈ Matrix.unitaryGroup ι ℂ) {u : Matrix κ κ ℂ}
    (hu : u ∈ Matrix.unitaryGroup κ ℂ) (h : ∀ M, g * embFst e M * gᴴ = embFst e (u * M * uᴴ)) (r s : Fin t)
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    regionPairProj e r s (tpowι t g * X * (tpowι t g)ᴴ) = tpowι t g * regionPairProj e r s X * (tpowι t g)ᴴ := by
  have hTT : (tpowι t g)ᴴ * tpowι t g = 1 :=
    conjTranspose_mul_self_of_mem_unitaryGroup (tpowι_mem_unitaryGroup t ⟨g, hg⟩)
  have hterm : ∀ M N : Matrix κ κ ℂ, tpowι t g * copySandwich e r s X M N * (tpowι t g)ᴴ =
      copySandwich e r s (tpowι t g * X * (tpowι t g)ᴴ) (u * M * uᴴ) (u * N * uᴴ) := by
    intro M N
    rw [copySandwich_apply, copySandwich_apply, ← h, ← h, ← conj_copyOp hg, ← conj_copyOp hg]
    generalize tpowι t g = T at hTT ⊢
    calc _ = T * copyOp r (embFst e M) * 1 * X * 1 * copyOp s (embFst e N) * Tᴴ := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [← hTT]; simp only [Matrix.mul_assoc]
  rw [regionPairProj_eq_copySandwich, regionPairProj_eq_copySandwich, Matrix.mul_smul, Matrix.smul_mul,
    ← sum_bilin_conj_single _ hu]
  simp only [Finset.mul_sum, Finset.sum_mul, hterm]

/-- The contraction commutes with conjugation by `(u ⊗ 1)^{⊗t}` for unitaries `u` of the region. -/
theorem regionPairProj_conj_embFst (e : ι ≃ κ × σ) (u : UGι κ) (r s : Fin t)
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    regionPairProj e r s (tpowι t (embFst e (u : Matrix κ κ ℂ)) * X * (tpowι t (embFst e (u : Matrix κ κ ℂ)))ᴴ) =
      tpowι t (embFst e (u : Matrix κ κ ℂ)) * regionPairProj e r s X * (tpowι t (embFst e (u : Matrix κ κ ℂ)))ᴴ :=
  regionPairProj_conj (embFstU e u).2 u.2
    (fun M => by rw [coe_embFstU, ← embFst_conjTranspose, ← embFst_mul, ← embFst_mul]) r s X

omit [Fintype σ] in
/-- The contraction commutes with conjugation by `g^{⊗t}` if the unitary `g` commutes with all matrices on the
region. -/
theorem regionPairProj_conj_of_commute {e : ι ≃ κ × σ} {g : Matrix ι ι ℂ} (hg : g ∈ Matrix.unitaryGroup ι ℂ)
    (h : ∀ M, Commute g (embFst e M)) (r s : Fin t) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    regionPairProj e r s (tpowι t g * X * (tpowι t g)ᴴ) = tpowι t g * regionPairProj e r s X * (tpowι t g)ᴴ :=
  regionPairProj_conj hg (one_mem _) (fun M => by
    rw [(h M).eq, Matrix.mul_assoc, mul_conjTranspose_self_of_mem_unitaryGroup hg, Matrix.conjTranspose_one,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]) r s X

/-- The contraction commutes with conjugation by `(1 ⊗ w)^{⊗t}` for unitaries `w` of the complement of the region. -/
theorem regionPairProj_conj_embSnd (e : ι ≃ κ × σ) (w : UGι σ) (r s : Fin t)
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    regionPairProj e r s (tpowι t (embSnd e (w : Matrix σ σ ℂ)) * X * (tpowι t (embSnd e (w : Matrix σ σ ℂ)))ᴴ) =
      tpowι t (embSnd e (w : Matrix σ σ ℂ)) * regionPairProj e r s X * (tpowι t (embSnd e (w : Matrix σ σ ℂ)))ᴴ :=
  regionPairProj_conj_of_commute (embSndU e w).2 (fun M => (commute_embFst_embSnd e M _).symm) r s X

/-! ### Two contractions with the same row copy -/

/-- `Ω_{rs'} Ω_{rs} Ω_{rs'} = N⁻² Ω_{rs'}` for two different column copies `s ≠ s'`. -/
theorem regionPairProj_triple (e : ι ≃ κ × σ) (r : Fin t) {s s' : Fin t} (hs : s ≠ s')
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    regionPairProj e r s' (regionPairProj e r s (regionPairProj e r s' X)) =
      ((Fintype.card κ : ℂ)⁻¹ ^ 2) • regionPairProj e r s' X := by
  have hterm : ∀ a b c d f g : κ, regionUnit e r a b * (regionUnit e r c d *
      (regionUnit e r f g * X * regionUnit e s' g f) * regionUnit e s d c) * regionUnit e s' b a =
      if b = c then if d = f then if f = b then
        regionUnit e r a g * X * regionUnit e s' g a * regionUnit e s d c else 0 else 0 else 0 := by
    intro a b c d f g
    calc _ = (regionUnit e r a b * regionUnit e r c d * regionUnit e r f g) * X *
          (regionUnit e s' g f * (regionUnit e s d c * regionUnit e s' b a)) := by simp only [Matrix.mul_assoc]
      _ = (regionUnit e r a b * regionUnit e r c d * regionUnit e r f g) * X *
          ((regionUnit e s' g f * regionUnit e s' b a) * regionUnit e s d c) := by
          rw [regionUnit_comm_of_ne e hs]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [regionUnit_mul, regionUnit_mul e s']
          by_cases h1 : b = c
          · rw [ite_eq_left h1, ite_eq_left h1, regionUnit_mul]
            by_cases h2 : d = f
            · rw [ite_eq_left h2, ite_eq_left h2]
              by_cases h3 : f = b
              · rw [ite_eq_left h3, ite_eq_left h3]
                simp only [Matrix.mul_assoc]
              · rw [ite_eq_right h3, ite_eq_right h3, Matrix.zero_mul, Matrix.mul_zero]
            · rw [ite_eq_right h2, ite_eq_right h2, Matrix.zero_mul, Matrix.zero_mul]
          · rw [ite_eq_right h1, ite_eq_right h1, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  have hsum : ∑ a, ∑ b, ∑ c, ∑ d, ∑ f, ∑ g, regionUnit e r a b * (regionUnit e r c d *
      (regionUnit e r f g * X * regionUnit e s' g f) * regionUnit e s d c) * regionUnit e s' b a =
      ∑ p : κ × κ, regionUnit e r p.1 p.2 * X * regionUnit e s' p.2 p.1 := by
    simp only [hterm, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.mul_sum, sum_regionUnit_self, Matrix.mul_one]
  simp only [regionPairProj_eq_sum, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.smul_sum,
    smul_smul]
  congr 1
  · ring
  · simp only [Fintype.sum_prod_type] at hsum ⊢
    exact hsum

/-- An orthogonal projection does not increase `⟨X, X⟩`. -/
theorem hsRe_proj_le {n : Type*} [Fintype n] {F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hF : IsHSProjection F)
    (X : Matrix n n ℂ) : hsRe X (F X) ≤ hsRe X X := by
  have h := hsRe_sub_proj hF X
  have h1 := hsRe_self_nonneg (X - F X)
  have h2 : hsRe X (X - F X) = hsRe X X - hsRe X (F X) := by simp [hsRe, Matrix.mul_sub, Matrix.trace_sub]
  linarith only [h, h1, h2]

/-- `⟨X, F X⟩ ≥ 0` for an orthogonal projection `F`. -/
theorem hsRe_proj_nonneg {n : Type*} [Fintype n] {F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hF : IsHSProjection F)
    (X : Matrix n n ℂ) : 0 ≤ hsRe X (F X) := by
  have h : hsRe (F X) (F X) = hsRe X (F X) := by rw [hsRe, hsRe, hF.trace_symm, hF.idem]
  rw [← h]
  exact hsRe_self_nonneg _

/-- **The ranges for two different column copies are almost orthogonal**: `‖Ω_{rs} Ω_{rs'}‖ ≤ 1 / N`. -/
theorem hsRe_regionPairProj_comp_le (e : ι ≃ κ × σ) (r : Fin t) {s s' : Fin t} (hs : s ≠ s')
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    hsRe (regionPairProj e r s (regionPairProj e r s' X)) (regionPairProj e r s (regionPairProj e r s' X)) ≤
      (1 / (Fintype.card κ : ℝ)) ^ 2 * hsRe X X := by
  have hs1 := isHSProjection_regionPairProj e r s
  have hs2 := isHSProjection_regionPairProj e r s'
  have hc : ((Fintype.card κ : ℂ)⁻¹ ^ 2) = (((1 / (Fintype.card κ : ℝ)) ^ 2 : ℝ) : ℂ) := by push_cast; rw [one_div]
  have h : hsRe (regionPairProj e r s (regionPairProj e r s' X)) (regionPairProj e r s (regionPairProj e r s' X)) =
      (1 / (Fintype.card κ : ℝ)) ^ 2 * hsRe X (regionPairProj e r s' X) := by
    rw [hsRe, hs1.trace_symm, hs1.idem, hs2.trace_symm, regionPairProj_triple e r hs, hc, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hsRe]
  rw [h]
  exact mul_le_mul_of_nonneg_left (hsRe_proj_le hs2 X) (by positivity)

end PairProj

/-! ## The projection for one row copy -/

section RowProj

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {t : ℕ}

/-- The orthogonal projection onto the sum over the column copies `s` of the ranges of `regionPairProj e r s`. -/
def rowProj (e : ι ≃ κ × σ) (r : Fin t) :
    Matrix (Fin t → ι) (Fin t → ι) ℂ →ₗ[ℂ] Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  hsRangeSupProj fun s => regionPairProj e r s

omit [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
theorem isHSProjection_rowProj (e : ι ≃ κ × σ) (r : Fin t) : IsHSProjection (rowProj e r) :=
  isHSProjection_hsRangeSupProj _

theorem rowProj_eq_zero_iff (e : ι ≃ κ × σ) (r : Fin t) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    rowProj e r X = 0 ↔ ∀ s, regionPairProj e r s X = 0 :=
  hsRangeSupProj_eq_zero_iff (fun s => isHSProjection_regionPairProj e r s) X

omit [Fintype σ] in
/-- `rowProj` depends only on the embedding of matrices on the region, up to relabelling the region. -/
theorem rowProj_congr {κ' σ' : Type*} [Fintype κ'] [DecidableEq κ'] [DecidableEq σ']
    {e : ι ≃ κ × σ} {e' : ι ≃ κ' × σ'} (f : κ ≃ κ')
    (h : ∀ M : Matrix κ' κ' ℂ, embFst e (M.submatrix f f) = embFst e' M) (r : Fin t) :
    rowProj e r = rowProj e' r := by
  rw [rowProj, rowProj]
  simp only [regionPairProj_congr f h]

/-- `rowProj` for two disjoint regions commute. -/
theorem rowProj_comm_of_commute {κ' σ' : Type*} [Fintype κ'] [DecidableEq κ'] [Fintype σ'] [DecidableEq σ']
    {e : ι ≃ κ × σ} {e' : ι ≃ κ' × σ'} (h : ∀ M N, Commute (embFst e M) (embFst e' N)) (r r' : Fin t)
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) : rowProj e r (rowProj e' r' X) = rowProj e' r' (rowProj e r X) :=
  hsProj_comm_of_ker (fun s => isHSProjection_regionPairProj e r s) (isHSProjection_rowProj e r)
    (isHSProjection_rowProj e' r') (rowProj_eq_zero_iff e r) (rowProj_eq_zero_iff e' r')
    (fun s s' X => regionPairProj_comm_of_commute h r s r' s' X) X

/-- The region of all sites. -/
def wholeRegion (ι : Type*) : ι ≃ ι × Unit := (Equiv.prodPUnit ι).symm

omit [Fintype ι] [DecidableEq ι] in
theorem embFst_wholeRegion (M : Matrix ι ι ℂ) : embFst (wholeRegion ι) M = M := by
  ext i j
  simp [embFst_apply, wholeRegion]

/-- **For the region of all sites, `rowProj` vanishes on traceless operators.** The region is the whole index type if
the index type `σ` of the other sites has at most one element, for example for `e = wholeRegion ι`. -/
theorem rowProj_eq_zero_of_isTraceless [Subsingleton σ] (e : ι ≃ κ × σ) (r : Fin t)
    {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} (hX : IsTraceless X) : rowProj e r X = 0 := by
  rw [rowProj_eq_zero_iff]
  intro s
  ext J K
  rw [regionPairProj_apply]
  have hz : (e (K s)).2 = (e (J r)).2 := Subsingleton.elim _ _
  have hb : Function.Bijective fun c : κ => e.symm (c, (e (J r)).2) :=
    ⟨fun c c' h => (Prod.ext_iff.1 (e.symm.injective h)).1, fun x => ⟨(e x).1, by
      rw [Equiv.symm_apply_eq]
      exact Prod.ext rfl (Subsingleton.elim _ _)⟩⟩
  have h : ∑ c, X (setRegion e J r c) (setRegion e K s c) = 0 := by
    rw [← hX r s J K]
    refine Fintype.sum_bijective _ hb _ _ fun c => ?_
    simp only [setRegion, hz]
  rw [h, mul_zero, ite_self, Matrix.zero_apply]

section Union

variable {κ₁ σ₁ κ₂ σ₂ τ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype σ₁] [DecidableEq σ₁] [Fintype κ₂]
  [DecidableEq κ₂] [Fintype σ₂] [DecidableEq σ₂] [Fintype τ] [DecidableEq τ] {e₁ : ι ≃ κ₁ × σ₁} {e₂ : ι ≃ κ₂ × σ₂}
  {e₁₂ : ι ≃ (κ₁ × κ₂) × τ}

omit [Fintype σ₂] in
/-- The projection for a part of a region fixes the range of the projection for the region (first part). -/
theorem rowProj_comp_union_left (h : ∀ M N, embFst e₁₂ (M ⊗ₖ N) = embFst e₁ M * embFst e₂ N) (r : Fin t)
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) : rowProj e₁ r (rowProj e₁₂ r X) = rowProj e₁₂ r X :=
  hsProj_comp_eq_of_ker_le (isHSProjection_rowProj e₁ r) (isHSProjection_rowProj e₁₂ r) (fun Y hY => by
    rw [rowProj_eq_zero_iff] at hY ⊢
    intro s
    rw [regionPairProj_union h, regionPairProj_comm_of_commute (commute_embFst_of_union h), hY s, map_zero]) X

omit [Fintype σ₁] in
/-- The projection for a part of a region fixes the range of the projection for the region (second part). -/
theorem rowProj_comp_union_right (h : ∀ M N, embFst e₁₂ (M ⊗ₖ N) = embFst e₁ M * embFst e₂ N) (r : Fin t)
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) : rowProj e₂ r (rowProj e₁₂ r X) = rowProj e₁₂ r X :=
  hsProj_comp_eq_of_ker_le (isHSProjection_rowProj e₂ r) (isHSProjection_rowProj e₁₂ r) (fun Y hY => by
    rw [rowProj_eq_zero_iff] at hY ⊢
    intro s
    rw [regionPairProj_union h, hY s, map_zero]) X

end Union

end RowProj

/-! ## The Casimir operator of the region -/

section Casimir

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {t : ℕ}

/-- **The Casimir operator of the unitary group of the region**, acting on operators on `t` copies by commutators:
`X ↦ ∑_{a, b} [e_ab, [e_ba, X]]`. -/
def regionCas (e : ι ≃ κ × σ) : Matrix (Fin t → ι) (Fin t → ι) ℂ →ₗ[ℂ] Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  ∑ a : κ, ∑ b : κ, lieCommL t (embFst e (Matrix.single a b 1)) ∘ₗ lieCommL t (embFst e (Matrix.single b a 1))

omit [Fintype σ] in
theorem regionCas_apply (e : ι ≃ κ × σ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    regionCas e X = ∑ a : κ, ∑ b : κ,
      lieCommL t (embFst e (Matrix.single a b 1)) (lieCommL t (embFst e (Matrix.single b a 1)) X) := by
  simp only [regionCas, LinearMap.sum_apply, LinearMap.comp_apply]

/-- For the region of all sites, `regionCas` is the Casimir operator of `RqcLean/Haar/Weingarten/Casimir.lean`. -/
theorem regionCas_wholeRegion (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) : regionCas (wholeRegion ι) X = casimir X := by
  simp only [regionCas_apply, lieCommL_apply, embFst_wholeRegion, casimir, genAct_eq_commutator]

omit [Fintype σ] in
/-- The Casimir operator of the region is self-adjoint. -/
theorem trace_regionCas (e : ι ≃ κ × σ) (X Y : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    ((regionCas e X)ᴴ * Y).trace = (Xᴴ * regionCas e Y).trace := by
  simp only [regionCas_apply, Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum,
    trace_lieCommL, ← embFst_conjTranspose, Matrix.conjTranspose_single, star_one]

omit [Fintype σ] in
/-- The Casimir operator of the region is nonnegative. -/
theorem hsRe_regionCas_nonneg (e : ι ≃ κ × σ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    0 ≤ hsRe X (regionCas e X) := by
  have h : hsRe X (regionCas e X) = ∑ a : κ, ∑ b : κ,
      hsRe (lieCommL t (embFst e (Matrix.single b a 1)) X) (lieCommL t (embFst e (Matrix.single b a 1)) X) := by
    simp only [hsRe, regionCas_apply, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, trace_lieCommL,
      ← embFst_conjTranspose, Matrix.conjTranspose_single, star_one]
  rw [h]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hsRe_self_nonneg _

/-- the sum of the products of the matrix units on copy `r` with the infinitesimal action of the opposite ones -/
theorem sum_regionUnit_mul_lieActι (e : ι ≃ κ × σ) (r : Fin t) :
    ∑ p : κ × κ, regionUnit e r p.1 p.2 * lieActι t (embFst e (Matrix.single p.2 p.1 1)) =
      (Fintype.card κ : ℂ) • 1 + ∑ r' ∈ Finset.univ.erase r, regionSwap e r r' := by
  simp only [lieActι_embFst_single, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ r), sum_regionUnit_mul_self]
  rfl

omit [Fintype σ] in
/-- the same sum with `X` in the middle -/
theorem sum_regionUnit_mul_mul_lieActι (e : ι ≃ κ × σ) (r : Fin t) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    ∑ p : κ × κ, regionUnit e r p.1 p.2 * X * lieActι t (embFst e (Matrix.single p.2 p.1 1)) =
      (Fintype.card κ : ℂ) • ∑ s, regionPairProj e r s X := by
  simp only [lieActι_embFst_single, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => sum_regionUnit_mul_mul e r s X

/-- **The identity for one row copy**: `∑_{a, b} e_ab^(r) [e_ba, X] = N X + ∑_{r' ≠ r} F_{rr'} X − N ∑_s Ω_{rs} X`,
where `[e_ba, X]` is the commutator with the infinitesimal action on all copies. -/
theorem sum_regionUnit_mul_lieCommL (e : ι ≃ κ × σ) (r : Fin t) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    ∑ p : κ × κ, regionUnit e r p.1 p.2 * lieCommL t (embFst e (Matrix.single p.2 p.1 1)) X =
      (Fintype.card κ : ℂ) • X + ∑ r' ∈ Finset.univ.erase r, regionSwap e r r' * X -
        (Fintype.card κ : ℂ) • ∑ s, regionPairProj e r s X := by
  rw [← sum_regionUnit_mul_mul_lieActι]
  simp only [lieCommL_apply, Matrix.mul_sub, Finset.sum_sub_distrib, ← Matrix.mul_assoc]
  rw [← Finset.sum_mul, sum_regionUnit_mul_lieActι, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Finset.sum_mul]

/-- **The Casimir operator of the region**: with `F_{rr'}` the exchange of the region between two copies,
`regionCas X = 2 t N X + ∑_{r ≠ r'} (F_{rr'} X + X F_{rr'}) − 2 N ∑_{r, s} Ω_{rs} X`. -/
theorem regionCas_eq (e : ι ≃ κ × σ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    regionCas e X = (2 * t * Fintype.card κ : ℂ) • X +
      ∑ r, ∑ r' ∈ Finset.univ.erase r, (regionSwap e r r' * X + X * regionSwap e r r') -
        (2 * Fintype.card κ : ℂ) • ∑ r, ∑ s, regionPairProj e r s X := by
  set A : κ → κ → Matrix (Fin t → ι) (Fin t → ι) ℂ := fun a b => lieActι t (embFst e (Matrix.single a b 1)) with hA
  have hQ : ∑ p : κ × κ, A p.1 p.2 * A p.2 p.1 =
      (t * Fintype.card κ : ℂ) • 1 + ∑ r, ∑ r' ∈ Finset.univ.erase r, regionSwap e r r' := by
    have h : ∀ p : κ × κ, A p.1 p.2 * A p.2 p.1 = ∑ r, regionUnit e r p.1 p.2 * A p.2 p.1 := fun p => by
      rw [← Finset.sum_mul, ← lieActι_embFst_single]
    simp only [h]
    rw [Finset.sum_comm]
    simp only [hA, sum_regionUnit_mul_lieActι, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hW : ∑ p : κ × κ, A p.1 p.2 * X * A p.2 p.1 = (Fintype.card κ : ℂ) • ∑ r, ∑ s, regionPairProj e r s X := by
    have h : ∀ p : κ × κ, A p.1 p.2 * X * A p.2 p.1 = ∑ r, regionUnit e r p.1 p.2 * X * A p.2 p.1 := fun p => by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← lieActι_embFst_single]
    simp only [h]
    rw [Finset.sum_comm, Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ => sum_regionUnit_mul_mul_lieActι e r X
  have hQ' : ∑ p : κ × κ, A p.2 p.1 * A p.1 p.2 = ∑ p : κ × κ, A p.1 p.2 * A p.2 p.1 :=
    (Equiv.prodComm κ κ).sum_comp fun p : κ × κ => A p.1 p.2 * A p.2 p.1
  have hW' : ∑ p : κ × κ, A p.2 p.1 * X * A p.1 p.2 = ∑ p : κ × κ, A p.1 p.2 * X * A p.2 p.1 :=
    (Equiv.prodComm κ κ).sum_comp fun p : κ × κ => A p.1 p.2 * X * A p.2 p.1
  have hC : regionCas e X = (∑ p : κ × κ, A p.1 p.2 * A p.2 p.1) * X - ∑ p : κ × κ, A p.1 p.2 * X * A p.2 p.1 -
      (∑ p : κ × κ, A p.2 p.1 * X * A p.1 p.2 - X * ∑ p : κ × κ, A p.2 p.1 * A p.1 p.2) := by
    rw [regionCas_apply, ← Fintype.sum_prod_type' (f := fun a b : κ =>
      lieCommL t (embFst e (Matrix.single a b 1)) (lieCommL t (embFst e (Matrix.single b a 1)) X)),
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [lieCommL_apply, hA, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hC, hQ', hW', hQ, hW]
  simp only [Finset.sum_add_distrib, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Finset.sum_mul, Finset.mul_sum]
  module

end Casimir

/-! ## Invariant operators -/

section Twirl

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {t : ℕ}

/-- **The Haar average over the unitary group of the region**, acting on all `t` copies:
`X ↦ ∫ (u ⊗ 1)^{⊗t} X ((u ⊗ 1)^{⊗t})ᴴ du`. It is the `groupTwirl` of `embTpowRep t e`. -/
def regionCopiesTwirl (e : ι ≃ κ × σ) :
    Matrix (Fin t → ι) (Fin t → ι) ℂ →ₗ[ℂ] Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  groupTwirl (haarι κ) (embTpowRep t e)

theorem isHSProjection_regionCopiesTwirl (e : ι ≃ κ × σ) : IsHSProjection (regionCopiesTwirl (t := t) e) :=
  isHSProjection_groupTwirl _ _

/-- The contraction commutes with the Haar average over the region. -/
theorem regionPairProj_regionCopiesTwirl (e : ι ≃ κ × σ) (r s : Fin t) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    regionPairProj e r s (regionCopiesTwirl e X) = regionCopiesTwirl e (regionPairProj e r s X) :=
  map_groupTwirl (haarι κ) (π := embTpowRep t e) (σ := embTpowRep t e) (regionPairProj e r s)
    (fun u X => by
      rw [coe_embTpowRep]
      exact regionPairProj_conj_embFst e u r s X) X

/-- `rowProj` commutes with the Haar average over the region. -/
theorem rowProj_regionCopiesTwirl_comm (e : ι ≃ κ × σ) (r : Fin t) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    rowProj e r (regionCopiesTwirl e X) = regionCopiesTwirl e (rowProj e r X) :=
  hsProj_comm_of_ker (Ω' := fun _ : Unit => regionCopiesTwirl e) (fun s => isHSProjection_regionPairProj e r s)
    (isHSProjection_rowProj e r) (isHSProjection_regionCopiesTwirl e) (rowProj_eq_zero_iff e r)
    (fun _ => ⟨fun h _ => h, fun h => h ()⟩) (fun s _ X => regionPairProj_regionCopiesTwirl e r s X) X

/-- An operator that is invariant under the unitary group of the region commutes with its infinitesimal action. -/
theorem lieCommL_of_twirl_eq {e : ι ≃ κ × σ} {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} (hX : regionCopiesTwirl e X = X)
    (M : Matrix κ κ ℂ) : lieCommL t (embFst e M) X = 0 := by
  have h : InRepCommutant (embTpowRep t e) X := (groupTwirl_eq_self_iff _).1 hX
  rw [lieCommL_apply, sub_eq_zero]
  exact lieActι_comm_of_unitary (AlgHom.ofLinearMap (embFst e) (embFst_one e) (embFst_mul e)) (fun U => h U) M

/-- The Casimir operator of the region vanishes on the operators invariant under the unitary group of the region. -/
theorem regionCas_of_twirl_eq {e : ι ≃ κ × σ} {X : Matrix (Fin t → ι) (Fin t → ι) ℂ}
    (hX : regionCopiesTwirl e X = X) : regionCas e X = 0 := by
  simp only [regionCas_apply, lieCommL_of_twirl_eq hX, map_zero, Finset.sum_const_zero]

/-- Left multiplication by a unitary preserves the Hilbert–Schmidt norm. -/
theorem hsRe_unitary_mul {n : Type*} [Fintype n] [DecidableEq n] {V : Matrix n n ℂ} (hV : V ∈ Matrix.unitaryGroup n ℂ)
    (X : Matrix n n ℂ) : hsRe (V * X) (V * X) = hsRe X X := by
  rw [hsRe, hsRe, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ,
    conjTranspose_mul_self_of_mem_unitaryGroup hV, Matrix.one_mul]

/-- Right multiplication by a unitary preserves the Hilbert–Schmidt norm. -/
theorem hsRe_mul_unitary {n : Type*} [Fintype n] [DecidableEq n] {V : Matrix n n ℂ} (hV : V ∈ Matrix.unitaryGroup n ℂ)
    (X : Matrix n n ℂ) : hsRe (X * V) (X * V) = hsRe X X := by
  rw [hsRe, hsRe, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
    mul_conjTranspose_self_of_mem_unitaryGroup hV, Matrix.mul_one]

/-- `|⟨X, Z⟩| ≤ ⟨X, X⟩` if `Z` has the same Hilbert–Schmidt norm as `X`. -/
theorem abs_hsRe_le_self {n : Type*} [Fintype n] {X Z : Matrix n n ℂ} (h : hsRe Z Z = hsRe X X) :
    |hsRe X Z| ≤ hsRe X X := by
  have h1 : ‖vecE Z‖ = ‖vecE X‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vecE, norm_sq_vecE, h]
  have h2 := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (vecE X) (vecE Z))
  rwa [re_inner_vecE, h1, ← sq, norm_sq_vecE] at h2

/-- **`rowProj` fixes the operators that are invariant under the unitary group of the region**, if there are at most `N`
copies. -/
theorem rowProj_of_twirl_eq {e : ι ≃ κ × σ} (ht : t ≤ Fintype.card κ) (r : Fin t)
    {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} (hX : regionCopiesTwirl e X = X) : rowProj e r X = X := by
  set Y := X - rowProj e r X with hY
  have hTY : regionCopiesTwirl e Y = Y := by rw [hY, map_sub, ← rowProj_regionCopiesTwirl_comm, hX]
  have hLY : rowProj e r Y = 0 := by rw [hY, map_sub, (isHSProjection_rowProj e r).idem, sub_self]
  have hΩ := (rowProj_eq_zero_iff e r Y).1 hLY
  have hrow := sum_regionUnit_mul_lieCommL e r Y
  simp only [lieCommL_of_twirl_eq hTY, hΩ, Matrix.mul_zero, Finset.sum_const_zero, smul_zero, sub_zero] at hrow
  have h1 : (Fintype.card κ : ℂ) • vecE Y = -∑ r' ∈ Finset.univ.erase r, vecE (regionSwap e r r' * Y) := by
    rw [← map_sum, ← map_smul, ← map_neg]
    exact congrArg vecE (eq_neg_of_add_eq_zero_left hrow.symm)
  have h2 : ∀ r' ∈ Finset.univ.erase r, ‖vecE (regionSwap e r r' * Y)‖ = ‖vecE Y‖ := fun r' hr' => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vecE, norm_sq_vecE,
      hsRe_unitary_mul (regionSwap_mem_unitaryGroup e (Finset.ne_of_mem_erase hr').symm)]
  have hcard : (((Finset.univ.erase r).card : ℕ) : ℝ) = t - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin, Nat.cast_pred r.pos]
  have h3 : (Fintype.card κ : ℝ) * ‖vecE Y‖ ≤ (t - 1) * ‖vecE Y‖ := by
    calc _ = ‖(Fintype.card κ : ℂ) • vecE Y‖ := by rw [norm_smul, Complex.norm_natCast]
      _ ≤ ∑ r' ∈ Finset.univ.erase r, ‖vecE (regionSwap e r r' * Y)‖ := by
          rw [h1, norm_neg]
          exact norm_sum_le _ _
      _ = _ := by rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, hcard]
  have ht' : (t : ℝ) ≤ Fintype.card κ := Nat.cast_le.2 ht
  have h4 : ‖vecE Y‖ = 0 := by
    have h0 := norm_nonneg (vecE Y)
    nlinarith only [h3, ht', h0, mul_nonneg (sub_nonneg.2 ht') h0]
  exact (sub_eq_zero.1 (vecE.map_eq_zero_iff.1 (norm_eq_zero.1 h4))).symm

theorem rowProj_regionCopiesTwirl (e : ι ≃ κ × σ) (ht : t ≤ Fintype.card κ) (r : Fin t)
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) : rowProj e r (regionCopiesTwirl e X) = regionCopiesTwirl e X :=
  rowProj_of_twirl_eq ht r ((isHSProjection_regionCopiesTwirl e).idem X)

/-! ## The final inequality -/

/-- `Y ↦ hsRe X Y` as a real linear map. -/
def hsReHom {n : Type*} [Fintype n] (X : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℝ] ℝ where
  toFun Y := hsRe X Y
  map_add' Y Z := by simp [hsRe, Matrix.mul_add, Matrix.trace_add]
  map_smul' c Y := by simp [hsRe, Matrix.mul_smul, Matrix.trace_smul]

theorem hsReHom_apply {n : Type*} [Fintype n] (X Y : Matrix n n ℂ) : hsReHom X Y = hsRe X Y := rfl

theorem hsReHom_ofReal_smul {n : Type*} [Fintype n] (X Y : Matrix n n ℂ) (c : ℝ) :
    hsReHom X ((c : ℂ) • Y) = c * hsRe X Y := by
  simp [hsReHom_apply, hsRe]

/-- The quadratic form of the Casimir operator of the region, see `regionCas_eq`. -/
theorem hsRe_regionCas_eq (e : ι ≃ κ × σ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    hsRe X (regionCas e X) = 2 * t * Fintype.card κ * hsRe X X +
      ∑ r : Fin t, ∑ r' ∈ Finset.univ.erase r, (hsRe X (regionSwap e r r' * X) + hsRe X (X * regionSwap e r r')) -
        2 * Fintype.card κ * ∑ r : Fin t, ∑ s : Fin t, hsRe X (regionPairProj e r s X) := by
  have h1 : (2 * t * Fintype.card κ : ℂ) = ((2 * t * Fintype.card κ : ℝ) : ℂ) := by push_cast; ring
  have h2 : (2 * Fintype.card κ : ℂ) = ((2 * Fintype.card κ : ℝ) : ℂ) := by push_cast; ring
  rw [regionCas_eq, ← hsReHom_apply, map_sub, map_add, h1, h2, hsReHom_ofReal_smul, hsReHom_ofReal_smul,
    ← hsReHom_apply X (∑ r, ∑ s, _)]
  simp only [map_sum, map_add, hsReHom_apply]

/-- The part of `hsRe_regionCas_eq` with the exchanges of the region between two copies is at most
`2 t (t - 1) ⟨X, X⟩` in absolute value. -/
theorem abs_sum_hsRe_regionSwap_le (e : ι ≃ κ × σ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    |∑ r : Fin t, ∑ r' ∈ Finset.univ.erase r, (hsRe X (regionSwap e r r' * X) + hsRe X (X * regionSwap e r r'))| ≤
      2 * t * (t - 1) * hsRe X X := by
  have h1 : ∀ r : Fin t, |∑ r' ∈ Finset.univ.erase r, (hsRe X (regionSwap e r r' * X) +
      hsRe X (X * regionSwap e r r'))| ≤ 2 * (t - 1) * hsRe X X := fun r => by
    have hcard : (((Finset.univ.erase r).card : ℕ) : ℝ) = t - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin, Nat.cast_pred r.pos]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 * hsRe X X) fun r' hr' => ?_).trans
      (le_of_eq ?_))
    · have hF := regionSwap_mem_unitaryGroup e (Finset.ne_of_mem_erase hr').symm
      exact (abs_add_le _ _).trans ((add_le_add (abs_hsRe_le_self (hsRe_unitary_mul hF X))
        (abs_hsRe_le_self (hsRe_mul_unitary hF X))).trans (two_mul _).ge)
    · rw [nsmul_eq_mul, hcard]
      ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun r _ => h1 r).trans (le_of_eq ?_))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The final inequality without the restriction to operators orthogonal to the invariant ones:
`∑_r ⟨X, X − rowProj e r X⟩ ≤ ⟨X, regionCas e X⟩ / (2 N) + (2 t (t − 1) / N) ⟨X, X⟩`. -/
theorem sum_hsRe_sub_rowProj_le_add (e : ι ≃ κ × σ) (hN : 0 < Fintype.card κ)
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    ∑ r : Fin t, hsRe X (X - rowProj e r X) ≤ 1 / (2 * (Fintype.card κ : ℝ)) * hsRe X (regionCas e X) +
      2 * t * (t - 1) / Fintype.card κ * hsRe X X := by
  set N : ℝ := (Fintype.card κ : ℝ) with hNdef
  have hN0 : 0 < N := Nat.cast_pos.2 hN
  set h := hsRe X X with hh
  set P := ∑ r : Fin t, ∑ s : Fin t, hsRe X (regionPairProj e r s X) with hPdef
  set S := ∑ r : Fin t, ∑ r' ∈ Finset.univ.erase r, (hsRe X (regionSwap e r r' * X) + hsRe X (X * regionSwap e r r'))
    with hSdef
  have hC : hsRe X (regionCas e X) = 2 * t * N * h + S - 2 * N * P := hsRe_regionCas_eq e X
  have hS : -(2 * t * (t - 1) * h) ≤ S := (abs_le.1 (abs_sum_hsRe_regionSwap_le e X)).1
  have hP : P ≤ ∑ r : Fin t, hsRe X (rowProj e r X) + t * ((t - 1) / N * h) := by
    have h1 : ∀ r : Fin t, ∑ s, hsRe X (regionPairProj e r s X) ≤
        hsRe X (rowProj e r X) + (t - 1) / N * h := fun r => by
      have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.2 r.pos
      refine hsRe_sum_proj_le (δ := 1 / N) (fun s => isHSProjection_regionPairProj e r s) (isHSProjection_rowProj e r)
        (rowProj_eq_zero_iff e r) (by positivity) (fun s s' hs X => hsRe_regionPairProj_comp_le e r hs X)
        (div_nonneg (sub_nonneg.2 ht1) hN0.le) ?_ X
      rw [Fintype.card_fin, mul_one_div]
    have h2 := Finset.sum_le_sum fun (r : Fin t) (_ : r ∈ Finset.univ) => h1 r
    rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have hL : ∑ r : Fin t, hsRe X (X - rowProj e r X) = t * h - ∑ r : Fin t, hsRe X (rowProj e r X) := by
    simp only [← hsReHom_apply X, map_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rfl
  have h1 : 1 / (2 * N) * (2 * t * N * h + S - 2 * N * P) = t * h + 1 / (2 * N) * S - P := by
    field_simp
  have h2 : 1 / (2 * N) * -(2 * t * (t - 1) * h) ≤ 1 / (2 * N) * S := mul_le_mul_of_nonneg_left hS (by positivity)
  have h3 : 1 / (2 * N) * -(2 * t * (t - 1) * h) = -(t * ((t - 1) / N * h)) := by field_simp
  have h4 : 2 * t * (t - 1) / N * h = 2 * (t * ((t - 1) / N * h)) := by ring
  rw [hL, hC, h1, h4]
  rw [h3] at h2
  linarith only [h2, hP]

/-- **Main inequality.** For a region of dimension `N ≥ t` and every operator `X` on `t` copies,
`∑_r ⟨X, X − rowProj e r X⟩ ≤ ⟨X, regionCas e X⟩ / (2 N) + (2 t (t − 1) / N) ⟨X, X − E X⟩`,
where `E` is the Haar average over the unitary group of the region. -/
theorem sum_hsRe_sub_rowProj_le (e : ι ≃ κ × σ) (ht : t ≤ Fintype.card κ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    ∑ r : Fin t, hsRe X (X - rowProj e r X) ≤ 1 / (2 * (Fintype.card κ : ℝ)) * hsRe X (regionCas e X) +
      2 * t * (t - 1) / Fintype.card κ * hsRe X (X - regionCopiesTwirl e X) := by
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with hN | hN
  · obtain rfl : t = 0 := Nat.le_zero.1 (hN ▸ ht)
    simp [hN]
  set E := regionCopiesTwirl (t := t) e with hEdef
  have hE : IsHSProjection E := isHSProjection_regionCopiesTwirl e
  have hsub : ∀ Y : Matrix (Fin t → ι) (Fin t → ι) ℂ, hsRe (X - E X) Y = hsRe X Y - hsRe X (E Y) := fun Y => by
    rw [hsRe_sub_left, hsRe, hsRe, hsRe, hE.trace_symm]
  have hC0 : regionCas e (E X) = 0 := regionCas_of_twirl_eq (hE.idem X)
  have hC : hsRe (X - E X) (regionCas e (X - E X)) = hsRe X (regionCas e X) := by
    have h0 : hsRe (E X) (regionCas e X) = 0 := by
      rw [hsRe, ← trace_regionCas, hC0, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
    rw [map_sub, hC0, sub_zero, hsRe_sub_left, h0, sub_zero]
  have hL : ∀ r, hsRe (X - E X) (X - E X - rowProj e r (X - E X)) = hsRe X (X - rowProj e r X) := fun r => by
    have h1 : X - E X - rowProj e r (X - E X) = X - rowProj e r X := by
      rw [map_sub, rowProj_regionCopiesTwirl e ht]
      abel
    have h2 : E (X - rowProj e r X) = 0 := by
      rw [map_sub, ← rowProj_regionCopiesTwirl_comm, rowProj_regionCopiesTwirl e ht, sub_self]
    rw [h1, hsub, h2]
    simp [hsRe]
  have h := sum_hsRe_sub_rowProj_le_add e hN (X - E X)
  simp only [hL] at h
  rwa [hC, ← hsRe_sub_proj hE] at h

end Twirl

/-! ## Three disjoint regions -/

section ThreeBlock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
  {α β γ σa σb σc σab σbc τ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  [Fintype σa] [DecidableEq σa] [Fintype σb] [DecidableEq σb] [Fintype σc] [DecidableEq σc]
  [Fintype σab] [DecidableEq σab] [Fintype σbc] [DecidableEq σbc] [Fintype τ] [DecidableEq τ]
  {eA : ι ≃ α × σa} {eB : ι ≃ β × σb} {eC : ι ≃ γ × σc} {eAB : ι ≃ (α × β) × σab} {eBC : ι ≃ (β × γ) × σbc}
  {eABC : ι ≃ (α × (β × γ)) × τ}

/-- **Three disjoint regions `A`, `B`, `C`.** Let `N_B ≥ 32`, `N_A N_B ≥ 32 t` and `N_B N_C ≥ 32 t`. Then, for every row
copy `r`, the product of the projections `rowProj` for `BC` and `AB` is within `1 / 4` of the projection for `ABC`, in
operator norm. The hypotheses `hAB`, `hBC`, `hABC` say that `eAB`, `eBC`, `eABC` are the unions of the regions; see
`hsRe_rowProj_threeBlock_sub_le_nestEquiv` for the standard case. -/
theorem hsRe_rowProj_threeBlock_sub_le (hAB : ∀ M N, embFst eAB (M ⊗ₖ N) = embFst eA M * embFst eB N)
    (hBC : ∀ M N, embFst eBC (M ⊗ₖ N) = embFst eB M * embFst eC N)
    (hABC : ∀ M N, embFst eABC (M ⊗ₖ N) = embFst eA M * embFst eBC N)
    (hNb : 32 ≤ Fintype.card β) (hNab : 32 * t ≤ Fintype.card α * Fintype.card β)
    (hNbc : 32 * t ≤ Fintype.card β * Fintype.card γ) (r : Fin t) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    hsRe (rowProj eBC r (rowProj eAB r X) - rowProj eABC r X) (rowProj eBC r (rowProj eAB r X) - rowProj eABC r X) ≤
      (1 / 4) ^ 2 * hsRe X X := by
  have hcAC : ∀ M N, Commute (embFst eA M) (embFst eC N) := fun M N => by
    have h1 : embFst eC N = embFst eBC ((1 : Matrix β β ℂ) ⊗ₖ N) := by rw [hBC, embFst_one, Matrix.one_mul]
    rw [h1]
    exact commute_embFst_of_union hABC M _
  have h := hsRe_threeBlock_sub_le (K := 32) (Na := Fintype.card α) (Nb := Fintype.card β) (Nc := Fintype.card γ)
    (fun s => isHSProjection_regionPairProj eA r s) (fun s => isHSProjection_regionPairProj eB r s)
    (fun s => isHSProjection_regionPairProj eC r s)
    (fun s s' => regionPairProj_comm_of_commute (commute_embFst_of_union hAB) r s r s')
    (fun s s' => regionPairProj_comm_of_commute hcAC r s r s')
    (fun s s' => regionPairProj_comm_of_commute (commute_embFst_of_union hBC) r s r s') (by norm_num)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hNb) (by rw [Fintype.card_fin]; exact_mod_cast hNab)
    (by rw [Fintype.card_fin]; exact_mod_cast hNbc) (fun s s' hs => hsRe_regionPairProj_comp_le eA r hs)
    (fun s s' hs => hsRe_regionPairProj_comp_le eB r hs) (fun s s' hs => hsRe_regionPairProj_comp_le eC r hs)
    (isHSProjection_rowProj eAB r) (isHSProjection_rowProj eBC r) (isHSProjection_rowProj eABC r)
    (fun X => by simp only [rowProj_eq_zero_iff, regionPairProj_union hAB])
    (fun X => by simp only [rowProj_eq_zero_iff, regionPairProj_union hBC])
    (fun X => by simp only [rowProj_eq_zero_iff, regionPairProj_union hABC, regionPairProj_union hBC]) X
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (hsRe_self_nonneg X))
  exact pow_le_pow_left₀ (by positivity) (five_div_add_three_div_sq_le le_rfl) 2

/-- **The bound for neighbouring regions `AB` and `BC`, in the form of the hypothesis of `hsRe_even_odd_sub_le` with
`η = 1 / 4`.** The projection `G` is `rowProj` of the union `ABC`. -/
theorem exists_rowProj_threeBlock (hAB : ∀ M N, embFst eAB (M ⊗ₖ N) = embFst eA M * embFst eB N)
    (hBC : ∀ M N, embFst eBC (M ⊗ₖ N) = embFst eB M * embFst eC N)
    (hABC : ∀ M N, embFst eABC (M ⊗ₖ N) = embFst eA M * embFst eBC N)
    (hNb : 32 ≤ Fintype.card β) (hNab : 32 * t ≤ Fintype.card α * Fintype.card β)
    (hNbc : 32 * t ≤ Fintype.card β * Fintype.card γ) (r : Fin t) :
    ∃ G : Matrix (Fin t → ι) (Fin t → ι) ℂ →ₗ[ℂ] Matrix (Fin t → ι) (Fin t → ι) ℂ, IsHSProjection G ∧
      (∀ X, rowProj eAB r (G X) = G X) ∧ (∀ X, rowProj eBC r (G X) = G X) ∧
      ∀ X, hsRe (rowProj eBC r (rowProj eAB r X) - G X) (rowProj eBC r (rowProj eAB r X) - G X) ≤
        (1 / 4) ^ 2 * hsRe X X := by
  refine ⟨rowProj eABC r, isHSProjection_rowProj eABC r, fun X => ?_, rowProj_comp_union_right hABC r,
    hsRe_rowProj_threeBlock_sub_le hAB hBC hABC hNb hNab hNbc r⟩
  refine hsProj_comp_eq_of_ker_le (isHSProjection_rowProj eAB r) (isHSProjection_rowProj eABC r) (fun Y hY => ?_) X
  rw [rowProj_eq_zero_iff] at hY ⊢
  have hcAC : ∀ M N, Commute (embFst eA M) (embFst eC N) := fun M N => by
    have h1 : embFst eC N = embFst eBC ((1 : Matrix β β ℂ) ⊗ₖ N) := by rw [hBC, embFst_one, Matrix.one_mul]
    rw [h1]
    exact commute_embFst_of_union hABC M _
  intro s
  have h1 := hY s
  rw [regionPairProj_union hAB] at h1
  rw [regionPairProj_union hABC, regionPairProj_union hBC,
    regionPairProj_comm_of_commute (commute_embFst_of_union hBC), regionPairProj_comm_of_commute hcAC, h1, map_zero]

omit [DecidableEq ι] in
/-- The union of the first two of three regions, in terms of `nestEquiv`. -/
theorem embFst_kronecker_nestEquiv_prodAssoc (e : ι ≃ (α × (β × γ)) × τ) (M : Matrix α α ℂ) (N : Matrix β β ℂ) :
    embFst (nestEquiv e (Equiv.prodAssoc α β γ).symm) (M ⊗ₖ N) = embFst (nestEquiv e (Equiv.refl _)) M *
      embFst (nestEquiv (nestEquiv e (Equiv.prodComm α (β × γ))) (Equiv.refl _)) N := by
  have h1 : embFst (Equiv.prodAssoc α β γ).symm (M ⊗ₖ N) = M ⊗ₖ (N ⊗ₖ (1 : Matrix γ γ ℂ)) := by
    ext i j
    simp [embFst_apply, Matrix.kroneckerMap_apply, mul_assoc]
  rw [← embFst_embFst, h1, embFst_kronecker_nestEquiv, ← embFst_embFst (nestEquiv e (Equiv.prodComm α (β × γ))),
    embFst_refl]

/-- **Three disjoint regions, standard case.** For a splitting `e : ι ≃ (α × (β × γ)) × τ` with `N_B ≥ 32`,
`N_A N_B ≥ 32 t` and `N_B N_C ≥ 32 t`, the product of `rowProj` for `β × γ` and for `α × β` is within
`1 / 4` of `rowProj e r`. -/
theorem hsRe_rowProj_threeBlock_sub_le_nestEquiv (e : ι ≃ (α × (β × γ)) × τ) (hNb : 32 ≤ Fintype.card β)
    (hNab : 32 * t ≤ Fintype.card α * Fintype.card β) (hNbc : 32 * t ≤ Fintype.card β * Fintype.card γ) (r : Fin t)
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    hsRe (rowProj (nestEquiv e (Equiv.prodComm α (β × γ))) r (rowProj (nestEquiv e (Equiv.prodAssoc α β γ).symm) r X) -
        rowProj e r X)
      (rowProj (nestEquiv e (Equiv.prodComm α (β × γ))) r (rowProj (nestEquiv e (Equiv.prodAssoc α β γ).symm) r X) -
        rowProj e r X) ≤ (1 / 4) ^ 2 * hsRe X X :=
  hsRe_rowProj_threeBlock_sub_le (embFst_kronecker_nestEquiv_prodAssoc e) (embFst_kronecker_nestEquiv _)
    (embFst_kronecker_nestEquiv e) hNb hNab hNbc r X

end ThreeBlock

/-! ## Upper bound, conjugation and relabelling for the Casimir operator of a region -/

section RegionCasimir

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {t : ℕ}

/-- The Casimir operator of a region is at most `2 t N + 2 t (t - 1)`. -/
theorem hsRe_regionCas_le (e : ι ≃ κ × σ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    hsRe X (regionCas e X) ≤ (2 * t * Fintype.card κ + 2 * t * ((t : ℝ) - 1)) * hsRe X X := by
  have h1 := (abs_le.1 (abs_sum_hsRe_regionSwap_le e X)).2
  have h2 : 0 ≤ 2 * (Fintype.card κ : ℝ) * ∑ r : Fin t, ∑ s : Fin t, hsRe X (regionPairProj e r s X) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ =>
      hsRe_proj_nonneg (isHSProjection_regionPairProj e r s) X)
  rw [hsRe_regionCas_eq]
  linarith only [h1, h2]

/-- The matrix form of the operator `casOn` of the action on `t` copies. -/
theorem copiesAction_casOn_vecE_eq_regionCas (e : ι ≃ κ × σ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    (copiesAction ι t).casOn e (vecE X) = vecE (regionCas e X) := by
  rw [copiesAction_casOn_vecE, regionCas_apply]

/-- The Casimir operator of a region commutes with conjugation by a unitary that maps the matrices on the region to
themselves by conjugation with a unitary of the region. -/
theorem regionCas_conj (e : ι ≃ κ × σ) {g : Matrix ι ι ℂ} (hg : g ∈ Matrix.unitaryGroup ι ℂ) {u : Matrix κ κ ℂ}
    (hu : u ∈ Matrix.unitaryGroup κ ℂ) (h : ∀ M, g * embFst e M * gᴴ = embFst e (u * M * uᴴ))
    (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    regionCas e (tpowι t g * X * (tpowι t g)ᴴ) = tpowι t g * regionCas e X * (tpowι t g)ᴴ := by
  have h1 := congrArg (fun T => T (vecE X)) ((copiesAction ι t).commute_R_casOn_of_conj e ⟨g, hg⟩ hu h).eq
  simp only [mul_apply_eq_comp, copiesAction_casOn_vecE_eq_regionCas, copiesAction_R_vecE] at h1
  exact (vecE.injective h1).symm

/-- The Casimir operator of a region commutes with the Haar average over the region. -/
theorem regionCas_regionCopiesTwirl_comm (e : ι ≃ κ × σ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    regionCas e (regionCopiesTwirl e X) = regionCopiesTwirl e (regionCas e X) :=
  map_groupTwirl (haarι κ) (π := embTpowRep t e) (σ := embTpowRep t e) (regionCas e)
    (fun u X => by
      rw [coe_embTpowRep]
      exact regionCas_conj e (embFstU e u).2 u.2
        (fun M => by rw [coe_embFstU, ← embFst_conjTranspose, ← embFst_mul, ← embFst_mul]) X) X

/-- Eigenvectors of the normalised Casimir operator of a region, for operators on Hilbert space and for matrices. -/
theorem copiesAction_V_vecE_eq_smul_iff [Nonempty κ] (e : ι ≃ κ × σ) (X : Matrix (Fin t → ι) (Fin t → ι) ℂ) (v : ℝ) :
    (copiesAction ι t).V e (vecE X) = (v : ℂ) • vecE X ↔
      regionCas e X = ((Fintype.card κ * v : ℝ) : ℂ) • X := by
  have hd : ((Fintype.card κ : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_natCast]
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [LieAction.V, _root_.smul_apply, copiesAction_casOn_vecE_eq_regionCas, Complex.ofReal_inv, inv_smul_eq_iff₀ hd,
    smul_smul, ← map_smul, vecE.injective.eq_iff, Complex.ofReal_mul]

omit [Fintype σ] in
/-- The Casimir operator of a region maps traceless operators to traceless operators. -/
theorem IsTraceless.regionCas {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} (hX : IsTraceless X) (e : ι ≃ κ × σ) :
    IsTraceless (Weingarten.regionCas e X) := by
  rw [← mem_tracelessE, regionCas_apply]
  simp only [map_sum]
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    mem_tracelessE.2 (isTraceless_lieCommL (isTraceless_lieCommL hX _) _)

end RegionCasimir

end Rqc.Weingarten

end
