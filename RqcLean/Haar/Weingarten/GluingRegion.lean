import RqcLean.Haar.Weingarten.GluingForms
import RqcLean.Haar.Weingarten.Formula
import RqcLean.Channel.Index

/-!
# Region twirls on a tensor product and their CP comparison with the approximate twirl

Let `I` be the index set of a `k`-copy system that splits as `e : I ≃ (Fin k → κ) × S`: the `k` copies of a region
with basis `κ`, and a spectator `S`.  The **region twirl** is the Haar twirl over `U(κ)` of `U^{⊗k} ⊗ 1_S`,

  `regionTwirl κ k e X = ∫ (U^{⊗k} ⊗ 1) X (U^{⊗k} ⊗ 1)† dU`  (`groupTwirl` of `regionRep κ k e`),

and the **approximate region map** `approxMap κ k e` is `Φ_a ⊗ id_S` with `Φ_a(X) = D^{-k} Σ_σ tr (P_σ† X) P_σ`,
`D = card κ`, given by its Choi matrix.  With the Gershgorin constant `γ = γ(D, k)` of `Weingarten/CycleSum`:

* `regionTwirl_cpLe_approxMap` (`k ≤ D`, `γ < 1`): `regionTwirl ≤_CP (1 - γ)⁻¹ approxMap`;
* `approxMap_cpLe_regionTwirl` (`k ≤ D`, `γ ≤ 1`): `approxMap ≤_CP (1 + γ) regionTwirl`;
* `isCP_approxMap` (`k ≤ D`): `approxMap` is completely positive.

These are SHH Lemma 1 (arXiv 2407.07754, Eq. (B.22)) for qudits of any dimension, on an arbitrary tensor factor.

## Main results

* `tpowι` (the `k`-fold Kronecker power for any index type), `tpowι_mul`, `tpowι_one`, `conjTranspose_tpowι`,
  `tpowι_mem_unitaryGroup`, `continuous_tpowι`;
* `integral_tpowι_moment`: the Weingarten moment formula for `haarι κ` (transfer of `integral_prod_mul_prod_star`);
* `regionMat`, `regionRep`, `regionTwirl`, `isCP_regionTwirl`;
* `liftChoi` (the Choi matrix of `Φ ⊗ id_S` from that of `Φ`), `choi_regionTwirl`
  (`choi (regionTwirl κ k e) = liftChoi e (haarChoiW κ k)`), `reduceVec`, `qform_liftChoi`
  (`⟨x, liftChoi e M x⟩ = ⟨x', M x'⟩` for the partial trace `x'` of `x` over `S`);
* `ofChoi`, `choi_ofChoi`, `choi_comp` (the Choi matrix of a composition, link product);
* `approxMap`, `choi_approxMap`, `isHermitian_approxChoi`, `isHermitian_liftChoi`;
* `cpLe_of_re_qform_le` (CP order from quadratic forms); the three comparisons above.
-/

open MeasureTheory Equiv Equiv.Perm Finset
open scoped Matrix Kronecker ComplexOrder

namespace Rqc.Weingarten

/-! ## Tensor powers for any index type -/

section TensorPower

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the `k`-fold Kronecker power `(tpowι k A) i j = ∏ m, A (i m) (j m)` on `(ℂ^ι)^{⊗k}` -/
def tpowι (k : ℕ) (A : Matrix ι ι ℂ) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  Matrix.of fun i j => ∏ m, A (i m) (j m)

omit [Fintype ι] [DecidableEq ι] in
theorem tpowι_apply (k : ℕ) (A : Matrix ι ι ℂ) (i j : Fin k → ι) : tpowι k A i j = ∏ m, A (i m) (j m) := rfl

omit [DecidableEq ι] in
theorem tpowι_mul (k : ℕ) (A B : Matrix ι ι ℂ) : tpowι k (A * B) = tpowι k A * tpowι k B := by
  ext i j
  simp only [tpowι, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun f _ => ?_
  exact Finset.prod_mul_distrib

omit [Fintype ι] in
theorem tpowι_one (k : ℕ) : tpowι k (1 : Matrix ι ι ℂ) = 1 := by
  ext i j
  simp only [tpowι, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · obtain ⟨m, hm⟩ := Function.ne_iff.mp h
    rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
    exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])

omit [Fintype ι] [DecidableEq ι] in
theorem conjTranspose_tpowι (k : ℕ) (A : Matrix ι ι ℂ) : (tpowι k A)ᴴ = tpowι k Aᴴ := by
  ext i j
  simp only [tpowι, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

theorem tpowι_mem_unitaryGroup (k : ℕ) (U : UGι ι) :
    tpowι k (U : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup (Fin k → ι) ℂ := by
  rw [mem_unitaryGroup_iff_conjTranspose_mul, conjTranspose_tpowι, ← tpowι_mul,
    conjTranspose_mul_self_of_mem_unitaryGroup U.2, tpowι_one]

theorem continuous_tpowι (k : ℕ) : Continuous fun U : UGι ι => tpowι k (U : Matrix ι ι ℂ) :=
  continuous_matrix fun i j =>
    continuous_finsetProd (s := Finset.univ) (f := fun m (U : UGι ι) => (U : Matrix ι ι ℂ) (i m) (j m))
      fun m _ => continuous_subtype_val.matrix_elem (i m) (j m)

end TensorPower

/-! ## The Weingarten moment formula for `U(κ)` -/

section Moment

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {k : ℕ}

/-- the moment formula for the Haar measure on `U(κ)`, `k ≤ card κ` -/
theorem integral_tpowι_moment (hk : k ≤ Fintype.card κ) (i j i' j' : Fin k → κ) :
    ∫ U : UGι κ, (∏ m, (U : Matrix κ κ ℂ) (i m) (j m)) * ∏ m, star ((U : Matrix κ κ ℂ) (i' m) (j' m)) ∂haarι κ
      = ∑ σ : Perm (Fin k), ∑ τ : Perm (Fin k),
          (if i' = i ∘ ⇑τ then 1 else 0) * (if j' = j ∘ ⇑σ then 1 else 0) * Wg (Fintype.card κ) k τ σ := by
  set e := Fintype.equivFin κ
  have h := integral_reindexUG e (fun V : UGι (Fin (Fintype.card κ)) =>
    (∏ m, (V : Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card κ)) ℂ) (e (i m)) (e (j m))) *
      ∏ m, star ((V : Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card κ)) ℂ) (e (i' m)) (e (j' m))))
  simp only [coe_reindexUG, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] at h
  rw [h]
  have h2 := integral_prod_mul_prod_star hk (e ∘ i) (e ∘ j) (e ∘ i') (e ∘ j')
  simp only [Function.comp_apply] at h2
  change ∫ V : UG (Fintype.card κ), _ ∂haarU = _
  rw [h2]
  have hinj : ∀ (f g : Fin k → κ) (τ : Perm (Fin k)), (e ∘ f = (e ∘ g) ∘ ⇑τ) ↔ f = g ∘ ⇑τ := by
    intro f g τ
    constructor
    · intro hfg; funext m; exact e.injective (congrFun hfg m)
    · rintro rfl; rfl
  simp only [hinj]

end Moment

/-! ## Region representations and region twirls -/

section Region

variable (κ : Type*) [Fintype κ] [DecidableEq κ] (k : ℕ) {S : Type*} [Fintype S] [DecidableEq S]
  {I : Type*} [Fintype I] [DecidableEq I]

/-- the matrix of `U^{⊗k} ⊗ 1_S` on `I ≃ (Fin k → κ) × S` -/
def regionMat (e : I ≃ (Fin k → κ) × S) (U : Matrix κ κ ℂ) : Matrix I I ℂ :=
  Matrix.of fun x y => tpowι k U (e x).1 (e y).1 * (if (e x).2 = (e y).2 then 1 else 0)

variable {κ k}

omit [Fintype κ] [DecidableEq κ] [Fintype S] [Fintype I] [DecidableEq I] in
theorem regionMat_eq_reindex (e : I ≃ (Fin k → κ) × S) (U : Matrix κ κ ℂ) :
    regionMat κ k e U = Matrix.reindex e.symm e.symm (tpowι k U ⊗ₖ (1 : Matrix S S ℂ)) := by
  ext x y
  simp [regionMat, Matrix.kroneckerMap_apply, Matrix.one_apply]

omit [DecidableEq κ] [DecidableEq I] in
theorem regionMat_mul (e : I ≃ (Fin k → κ) × S) (U V : Matrix κ κ ℂ) :
    regionMat κ k e (U * V) = regionMat κ k e U * regionMat κ k e V := by
  rw [regionMat_eq_reindex, regionMat_eq_reindex, regionMat_eq_reindex, tpowι_mul, ← reindex_mul_equiv,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]

omit [Fintype κ] [Fintype S] [Fintype I] in
theorem regionMat_one (e : I ≃ (Fin k → κ) × S) : regionMat κ k e (1 : Matrix κ κ ℂ) = 1 := by
  rw [regionMat_eq_reindex, tpowι_one, Matrix.one_kronecker_one]
  ext x y
  simp [Matrix.one_apply]

theorem regionMat_mem_unitaryGroup (e : I ≃ (Fin k → κ) × S) (U : UGι κ) :
    regionMat κ k e (U : Matrix κ κ ℂ) ∈ Matrix.unitaryGroup I ℂ := by
  rw [regionMat_eq_reindex]
  exact reindex_mem_unitary e.symm
    (Matrix.kronecker_mem_unitary (tpowι_mem_unitaryGroup k U) (one_mem _))

omit [Fintype S] [Fintype I] [DecidableEq I] in
theorem continuous_regionMat (e : I ≃ (Fin k → κ) × S) :
    Continuous fun U : UGι κ => regionMat κ k e (U : Matrix κ κ ℂ) :=
  continuous_matrix fun x y =>
    ((continuous_tpowι k).matrix_elem (e x).1 (e y).1).mul continuous_const

variable (κ k)

/-- the representation `U ↦ U^{⊗k} ⊗ 1_S` of `U(κ)` on `I ≃ (Fin k → κ) × S` -/
def regionRep (e : I ≃ (Fin k → κ) × S) : UGι κ →ₜ* Matrix.unitaryGroup I ℂ where
  toFun U := ⟨regionMat κ k e (U : Matrix κ κ ℂ), regionMat_mem_unitaryGroup e U⟩
  map_one' := Subtype.ext (by simp [regionMat_one])
  map_mul' U V := Subtype.ext (by simp [regionMat_mul])
  continuous_toFun := (continuous_regionMat e).subtype_mk _

/-- the **region twirl** `X ↦ ∫ (U^{⊗k} ⊗ 1) X (U^{⊗k} ⊗ 1)† dU` over the Haar measure of `U(κ)` -/
noncomputable def regionTwirl (e : I ≃ (Fin k → κ) × S) : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ :=
  groupTwirl (haarι κ) (regionRep κ k e)

variable {κ k}

@[simp] theorem coe_regionRep (e : I ≃ (Fin k → κ) × S) (U : UGι κ) :
    (regionRep κ k e U : Matrix I I ℂ) = regionMat κ k e (U : Matrix κ κ ℂ) := rfl

theorem isCP_regionTwirl (e : I ≃ (Fin k → κ) × S) : IsCP (regionTwirl κ k e) :=
  isCP_groupTwirl _ _

/-- the Choi matrix of `Φ ⊗ id_S` from the Choi matrix `M` of `Φ`:
`((i, a), (j, b)) ↦ [a_S = i_S] [b_S = j_S] M ((i_κ, a_κ), (j_κ, b_κ))` -/
def liftChoi (e : I ≃ (Fin k → κ) × S) (M : Matrix ((Fin k → κ) × (Fin k → κ)) ((Fin k → κ) × (Fin k → κ)) ℂ) :
    Matrix (I × I) (I × I) ℂ :=
  Matrix.of fun u v => (if (e u.2).2 = (e u.1).2 then 1 else 0) * (if (e v.2).2 = (e v.1).2 then 1 else 0) *
    M ((e u.1).1, (e u.2).1) ((e v.1).1, (e v.2).1)

/-- **The Choi matrix of a region twirl** is the lift of `haarChoiW` (`k ≤ card κ`). -/
theorem choi_regionTwirl (hk : k ≤ Fintype.card κ) (e : I ≃ (Fin k → κ) × S) :
    choi (regionTwirl κ k e) = liftChoi e (haarChoiW κ k) := by
  rw [regionTwirl, choi_groupTwirl]
  ext u v
  simp only [mint, Matrix.of_apply, Matrix.vecMulVec_apply, repVec, vecK, Pi.star_apply, coe_regionRep,
    regionMat, liftChoi, haarChoiW]
  rw [← integral_tpowι_moment hk]
  by_cases h1 : (e u.2).2 = (e u.1).2
  · by_cases h2 : (e v.2).2 = (e v.1).2
    · simp only [h1, h2, ite_true, mul_one, one_mul, tpowι_apply, star_prod]
    · simp [h1, h2]
  · simp [h1]

/-- the partial trace over the spectator of a vector on `I × I`: `x'(i', a') = Σ_c x((i', c), (a', c))` -/
def reduceVec (e : I ≃ (Fin k → κ) × S) (x : I × I → ℂ) : (Fin k → κ) × (Fin k → κ) → ℂ :=
  fun w => ∑ c : S, x (e.symm (w.1, c), e.symm (w.2, c))

omit [DecidableEq κ] [DecidableEq S] [DecidableEq I] in
/-- a sum over a finite type equals the sum over an injection whose range contains the support -/
theorem sum_eq_sum_comp_of_injective {X Y : Type*} [Fintype X] [Fintype Y] (g : Y → X)
    (hg : Function.Injective g) (f : X → ℂ) (hf : ∀ x, x ∉ Set.range g → f x = 0) :
    ∑ x, f x = ∑ y, f (g y) := by
  classical
  rw [← Finset.sum_image (fun a _ b _ h => hg h)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hf x ?_).symm
  rintro ⟨y, rfl⟩
  exact hx (Finset.mem_image_of_mem g (Finset.mem_univ y))

omit [DecidableEq κ] [DecidableEq I] in
/-- **Quadratic form of a lifted Choi matrix**: `⟨x, liftChoi e M x⟩ = ⟨x', M x'⟩`, `x' = reduceVec e x`. -/
theorem qform_liftChoi (e : I ≃ (Fin k → κ) × S)
    (M : Matrix ((Fin k → κ) × (Fin k → κ)) ((Fin k → κ) × (Fin k → κ)) ℂ) (x : I × I → ℂ) :
    qform (liftChoi e M) x = qform M (reduceVec e x) := by
  set g : ((Fin k → κ) × (Fin k → κ)) × S → I × I := fun p => (e.symm (p.1.1, p.2), e.symm (p.1.2, p.2))
  have hg : Function.Injective g := by
    rintro ⟨⟨i, a⟩, c⟩ ⟨⟨i', a'⟩, c'⟩ h
    simp only [g, Prod.mk.injEq] at h
    have h1 := congrArg e h.1
    have h2 := congrArg e h.2
    simp only [Equiv.apply_symm_apply, Prod.mk.injEq] at h1 h2
    rw [h1.1, h2.1, h1.2]
  have hrange : ∀ v : I × I, v ∉ Set.range g → (e v.2).2 ≠ (e v.1).2 := by
    intro v hv hcon
    refine hv ⟨(((e v.1).1, (e v.2).1), (e v.1).2), ?_⟩
    simp only [g]
    ext
    · simp
    · rw [← hcon]; simp
  have hL : ∀ u v, v ∉ Set.range g → liftChoi e M u v = 0 := by
    intro u v hv
    simp [liftChoi, hrange v hv]
  have hR : ∀ u v, u ∉ Set.range g → liftChoi e M u v = 0 := by
    intro u v hu
    simp [liftChoi, hrange u hu]
  have hgval : ∀ p q, liftChoi e M (g p) (g q) = M p.1 q.1 := by
    intro p q
    simp [liftChoi, g]
  rw [qform, bform]
  rw [sum_eq_sum_comp_of_injective g hg _ (fun u hu => Finset.sum_eq_zero fun v _ => by rw [hR u v hu]; ring)]
  have hinner : ∀ p, ∑ v, star (x (g p)) * liftChoi e M (g p) v * x v
      = ∑ q, star (x (g p)) * liftChoi e M (g p) (g q) * x (g q) := fun p =>
    sum_eq_sum_comp_of_injective g hg _ (fun v hv => by rw [hL _ v hv]; ring)
  simp only [hinner, hgval]
  rw [qform, bform, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [reduceVec, star_sum, Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]

omit [Fintype κ] [DecidableEq κ] [Fintype S] [Fintype I] [DecidableEq I] in
/-- the conjugate transpose of a lifted Choi matrix -/
theorem conjTranspose_liftChoi (e : I ≃ (Fin k → κ) × S)
    (M : Matrix ((Fin k → κ) × (Fin k → κ)) ((Fin k → κ) × (Fin k → κ)) ℂ) :
    (liftChoi e M)ᴴ = liftChoi e Mᴴ := by
  ext u v
  simp only [liftChoi, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul']
  split_ifs <;> simp

omit [Fintype κ] [DecidableEq κ] [Fintype S] [Fintype I] [DecidableEq I] in
theorem isHermitian_liftChoi (e : I ≃ (Fin k → κ) × S)
    {M : Matrix ((Fin k → κ) × (Fin k → κ)) ((Fin k → κ) × (Fin k → κ)) ℂ} (hM : M.IsHermitian) :
    (liftChoi e M).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_liftChoi, hM.eq]

end Region

/-! ## Linear maps from Choi matrices; the Choi matrix of a composition -/

section OfChoi

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]

/-- the linear map with Choi matrix `J`: `X ↦ (Σ_{i, j} X_{ij} J_{(i, a), (j, b)})_{a b}` -/
def ofChoi (J : Matrix (n × m) (n × m) ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun X := Matrix.of fun a b => ∑ i, ∑ j, X i j * J (i, a) (j, b)
  map_add' X Y := by
    ext a b
    simp only [Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

omit [Fintype m] [DecidableEq m] in
theorem choi_ofChoi (J : Matrix (n × m) (n × m) ℂ) : choi (ofChoi J) = J := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [choi_apply, ofChoi, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj; simp [Ne.symm hj]
  · simp
  · intro i' _ hi; simp [Ne.symm hi]
  · simp

omit [Fintype n] [Fintype p] [DecidableEq p] in
/-- **The Choi matrix of a composition** (link product):
`choi (Φ ∘ Ψ) ((i, a), (j, b)) = Σ_{c, d} choi Ψ ((i, c), (j, d)) choi Φ ((c, a), (d, b))` -/
theorem choi_comp (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix p p ℂ) (Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (i j : n) (a b : p) :
    choi (Φ ∘ₗ Ψ) (i, a) (j, b) = ∑ c, ∑ d, choi Ψ (i, c) (j, d) * choi Φ (c, a) (d, b) := by
  simp only [choi_apply, LinearMap.comp_apply]
  rw [apply_eq_sum_single Φ (Ψ (Matrix.single i j 1))]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

end OfChoi

/-! ## The approximate region map and the CP comparisons -/

section Compare

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {I : Type*} [Fintype I] [DecidableEq I]

variable (κ k) in
/-- the **approximate region map** `Φ_a ⊗ id_S`, `Φ_a(X) = D^{-k} Σ_σ tr (P_σ† X) P_σ` on the region -/
noncomputable def approxMap (e : I ≃ (Fin k → κ) × S) : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ :=
  ofChoi (liftChoi e (approxChoi κ k))

omit [Fintype S] in
theorem choi_approxMap (e : I ≃ (Fin k → κ) × S) : choi (approxMap κ k e) = liftChoi e (approxChoi κ k) :=
  choi_ofChoi _

omit [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I] in
theorem isHermitian_approxChoi : (approxChoi κ k).IsHermitian := by
  ext u v
  simp only [approxChoi, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_sum,
    star_inv₀, star_pow, Complex.star_def, Complex.conj_natCast]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
  simp only [Equiv.inv_apply]
  have hiff : u = pairAct κ σ v ↔ v = pairAct κ σ⁻¹ u := by
    constructor
    · rintro rfl
      rw [pairAct_pairAct, mul_inv_cancel]
      rfl
    · intro h
      rw [h, pairAct_pairAct, inv_mul_cancel]
      rfl
  by_cases h : u = pairAct κ σ v
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h), map_one]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h), map_zero]

/-- the CP order from an inequality of quadratic forms of Choi matrices (with a Hermitian difference) -/
theorem cpLe_of_re_qform_le {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hH : (choi Ψ - choi Φ).IsHermitian)
    (h : ∀ x, (qform (choi Φ) x).re ≤ (qform (choi Ψ) x).re) : CPLe Φ Ψ := by
  rw [cpLe_iff_posSemidef_choi]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  rw [← qform_eq_dotProduct]
  have hsub : qform (choi Ψ - choi Φ) x = qform (choi Ψ) x - qform (choi Φ) x := by
    simp only [qform, bform, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  have him := hH.im_star_dotProduct_mulVec_self x
  rw [← qform_eq_dotProduct] at him
  rw [Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · rw [hsub, Complex.sub_re]
    linarith [h x]
  · exact him.symm

theorem qform_smul {X : Type*} [Fintype X] (c : ℂ) (M : Matrix X X ℂ) (x : X → ℂ) :
    qform (c • M) x = c * qform M x := by
  simp only [qform, bform, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

theorem isHermitian_real_smul {X : Type*} {M : Matrix X X ℂ} (hM : M.IsHermitian) (r : ℝ) :
    ((r : ℂ) • M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hM.eq, Complex.star_def, Complex.conj_ofReal]

theorem isHermitian_choi_regionTwirl (e : I ≃ (Fin k → κ) × S) : (choi (regionTwirl κ k e)).IsHermitian :=
  (isCP_regionTwirl e).posSemidef_choi.isHermitian

variable [Nonempty κ]

/-- the approximate twirl is completely positive -/
theorem isCP_approxMap (hk : k ≤ Fintype.card κ) (e : I ≃ (Fin k → κ) × S) : IsCP (approxMap κ k e) := by
  rw [isCP_iff_zero_cpLe]
  refine cpLe_of_re_qform_le ?_ fun x => ?_
  · rw [choi_approxMap, choi_zero, sub_zero]
    exact isHermitian_liftChoi e isHermitian_approxChoi
  · rw [choi_zero, choi_approxMap, qform_liftChoi]
    have h0 : qform (0 : Matrix (I × I) (I × I) ℂ) x = 0 := by simp [qform, bform]
    rw [h0, Complex.zero_re]
    obtain ⟨h1, -⟩ := re_qform_identities hk (reduceVec e x)
    have hf : (0 : ℝ) < (Nat.factorial k : ℝ) ^ 2 := by have := Nat.factorial_pos k; positivity
    have hr : 0 ≤ (Nat.factorial k : ℝ) * (Fintype.card κ : ℝ) ^ k *
        ‖(WithLp.toLp 2 (wgVec κ (symmVec (pairAct κ) (reduceVec e x))) +
          WithLp.toLp 2 (offVec κ (wgVec κ (symmVec (pairAct κ) (reduceVec e x)))) :
            EuclideanSpace ℂ ((Fin k → κ) × (Fin k → κ)))‖ ^ 2 := by positivity
    rw [← h1] at hr
    refine le_of_not_gt fun hneg => ?_
    have := mul_neg_of_pos_of_neg hf hneg
    linarith

/-- **SHH Lemma 1, upper half, on a region**: `regionTwirl ≤_CP (1 - γ)⁻¹ approxMap` for `k ≤ D`, `γ(D, k) < 1`. -/
theorem regionTwirl_cpLe_approxMap (hk : k ≤ Fintype.card κ) (hγ : glueGamma (Fintype.card κ) k < 1)
    (e : I ≃ (Fin k → κ) × S) :
    CPLe (regionTwirl κ k e) ((((1 - glueGamma (Fintype.card κ) k)⁻¹ : ℝ) : ℂ) • approxMap κ k e) := by
  refine cpLe_of_re_qform_le ?_ fun x => ?_
  · rw [choi_smul, choi_approxMap]
    exact (isHermitian_real_smul (isHermitian_liftChoi e isHermitian_approxChoi) _).sub
      (isHermitian_choi_regionTwirl e)
  · rw [choi_smul, qform_smul, choi_approxMap, choi_regionTwirl hk, qform_liftChoi, qform_liftChoi,
      Complex.re_ofReal_mul]
    have h := re_qform_haarChoiW_le hk hγ.le (reduceVec e x)
    have hpos : 0 < 1 - glueGamma (Fintype.card κ) k := by linarith
    rw [le_inv_mul_iff₀ hpos]
    exact h

/-- **SHH Lemma 1, lower half, on a region**: `approxMap ≤_CP (1 + γ) regionTwirl` for `k ≤ D`, `γ(D, k) ≤ 1`. -/
theorem approxMap_cpLe_regionTwirl (hk : k ≤ Fintype.card κ) (hγ : glueGamma (Fintype.card κ) k ≤ 1)
    (e : I ≃ (Fin k → κ) × S) :
    CPLe (approxMap κ k e) ((((1 + glueGamma (Fintype.card κ) k) : ℝ) : ℂ) • regionTwirl κ k e) := by
  refine cpLe_of_re_qform_le ?_ fun x => ?_
  · rw [choi_smul, choi_approxMap]
    exact (isHermitian_real_smul (isHermitian_choi_regionTwirl e) _).sub
      (isHermitian_liftChoi e isHermitian_approxChoi)
  · rw [choi_smul, qform_smul, choi_approxMap, choi_regionTwirl hk, qform_liftChoi, qform_liftChoi,
      Complex.re_ofReal_mul]
    exact re_qform_approxChoi_le hk hγ (reduceVec e x)

end Compare

end Rqc.Weingarten
