import RqcLean.Haar.Index
import RqcLean.Haar.Weingarten.Newton
import RqcLean.Haar.Weingarten.GluingRegion

/-!
# The infinitesimal action on tensor powers for any index type

`lieActι r M = Σ_m 1 ⊗ ⋯ ⊗ M ⊗ ⋯ ⊗ 1` (`M` in slot `m`) for a matrix `M` over an arbitrary finite index type `ι`; for
`ι = Fin d` this is `lieAct r M` (`Weingarten/Lie`). The facts about `lieAct` and `tpow` are transferred along
`Fintype.equivFin ι`, and step L is extended to the unitaries `φ U`, `U ∈ U(κ)`, for an algebra homomorphism `φ`
(for example `U ↦ U ⊗ 1`).

## Main results

* `lieActι`, `lieActι_add`, `lieActι_smul`, `lieActι_submatrix`: definition, linearity, reindexing;
* `lieActι_commutator`: `M ↦ lieActι r M` is a homomorphism of Lie algebras;
* `lieCommutant r Z`: the subspace of all `M` such that `lieActι r M` commutes with `Z`; it is closed under
  commutators (`lieCommutant_commutator`);
* `commute_tpowι_of_commute_lieActι_pow`: if `Z` commutes with `lieActι r (A ^ j)` for all `j ≥ 1`, then it commutes
  with `tpowι r A`; `commute_tpowι_of_commute_lieActι` is the version with all matrices in the hypothesis;
* `mem_of_unitary_curves`: a complex subspace of `Matrix (Fin d) (Fin d) ℂ` that contains the velocity at `1` of every
  curve of unitaries through `1` is the whole space;
* **`lieActι_comm_of_unitary`**: if `Z` commutes with `tpowι r (φ U)` for all unitaries `U`, then it commutes with
  `lieActι r (φ M)` for all matrices `M`.
-/

open Matrix

noncomputable section

namespace Rqc.Weingarten

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Definition and linearity -/

omit [Fintype ι] in
/-- `Σ_m 1 ⊗ ⋯ ⊗ M ⊗ ⋯ ⊗ 1` (`M` in slot `m`) for any index type -/
def lieActι (r : ℕ) (M : Matrix ι ι ℂ) : Matrix (Fin r → ι) (Fin r → ι) ℂ :=
  Matrix.of fun i j => ∑ m, (∏ m' ∈ Finset.univ.erase m, (1 : Matrix ι ι ℂ) (i m') (j m')) * M (i m) (j m)

omit [Fintype ι] in
theorem lieActι_apply (r : ℕ) (M : Matrix ι ι ℂ) (i j : Fin r → ι) :
    lieActι r M i j =
      ∑ m, (∏ m' ∈ Finset.univ.erase m, (1 : Matrix ι ι ℂ) (i m') (j m')) * M (i m) (j m) := rfl

omit [Fintype ι] in
theorem lieActι_add (r : ℕ) (M N : Matrix ι ι ℂ) : lieActι r (M + N) = lieActι r M + lieActι r N := by
  ext i j
  simp only [lieActι_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

omit [Fintype ι] in
theorem lieActι_smul (r : ℕ) (c : ℂ) (M : Matrix ι ι ℂ) : lieActι r (c • M) = c • lieActι r M := by
  ext i j
  simp only [lieActι_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

/-! ## Reindexing to `Fin d` -/

omit [Fintype ι] in
/-- reindexing the matrix reindexes every slot -/
theorem lieActι_submatrix {κ : Type*} [DecidableEq κ] (r : ℕ) (e : ι ≃ κ) (M : Matrix κ κ ℂ) :
    lieActι r (M.submatrix e e) =
      (lieActι r M).submatrix ((Equiv.refl (Fin r)).arrowCongr e) ((Equiv.refl (Fin r)).arrowCongr e) := by
  ext i j
  simp [lieActι_apply, Matrix.one_apply]

omit [Fintype ι] [DecidableEq ι] in
/-- reindexing the matrix reindexes every factor of the tensor power -/
theorem tpowι_submatrix {κ : Type*} (r : ℕ) (e : ι ≃ κ) (M : Matrix κ κ ℂ) :
    tpowι r (M.submatrix e e) =
      (tpowι r M).submatrix ((Equiv.refl (Fin r)).arrowCongr e) ((Equiv.refl (Fin r)).arrowCongr e) := by
  ext i j
  simp [tpowι_apply]

theorem lieActι_eq_lieAct {d : ℕ} (r : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) : lieActι r M = lieAct r M := rfl

/-- a commutation relation can be checked after reindexing -/
theorem comm_submatrix_iff {n m : Type*} [Fintype n] [Fintype m] (e : n ≃ m) (A : Matrix m m ℂ) (Z : Matrix n n ℂ) :
    A.submatrix e e * Z = Z * A.submatrix e e ↔
      A * Z.submatrix e.symm e.symm = Z.submatrix e.symm e.symm * A := by
  have hZ : Z = (Z.submatrix e.symm e.symm).submatrix e e := by simp
  constructor
  · intro h
    have h' := congrArg (fun W : Matrix n n ℂ => W.submatrix e.symm e.symm) h
    simpa [← Matrix.submatrix_mul_equiv _ _ _ e.symm _] using h'
  · intro h
    conv_lhs => rw [hZ]
    conv_rhs => rw [hZ]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]

/-! ## The commutator -/

/-- the action of matrices over `Fin d` is a homomorphism of Lie algebras -/
theorem lieAct_commutator {d : ℕ} (r : ℕ) (M N : Matrix (Fin d) (Fin d) ℂ) :
    lieAct r (M * N - N * M) = lieAct r M * lieAct r N - lieAct r N * lieAct r M := by
  have hsub : ∀ m : Fin r, slotOp m (M * N - N * M) =
      slotOp m M * slotOp m N - slotOp m N * slotOp m M := by
    intro m
    have hmul : ∀ A B : Matrix (Fin d) (Fin d) ℂ, slotOp m A * slotOp m B = slotOp m (A * B) := by
      intro A B
      rw [slotOp_eq_tensorProd, slotOp_eq_tensorProd, slotOp_eq_tensorProd, tensorProd_mul]
      congr 1
      funext n
      by_cases hn : n = m
      · subst hn; simp
      · simp [Function.update_of_ne hn]
    rw [hmul, hmul]
    ext i j
    simp [slotOp, mul_sub]
  rw [lieAct_eq_sum_slotOp, lieAct_eq_sum_slotOp, lieAct_eq_sum_slotOp, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [hsub]
  rw [Finset.sum_comm (f := fun i j => slotOp i N * slotOp j M), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_eq_single m (fun m' _ h => ?_) fun h => absurd (Finset.mem_univ m) h
  rw [slotOp_comm m m' M N h.symm, sub_self]

/-- `M ↦ lieActι r M` is a homomorphism of Lie algebras -/
theorem lieActι_commutator (r : ℕ) (M N : Matrix ι ι ℂ) :
    lieActι r (M * N - N * M) = lieActι r M * lieActι r N - lieActι r N * lieActι r M := by
  set e := Fintype.equivFin ι
  have h : ∀ A : Matrix ι ι ℂ, A = (A.submatrix e.symm e.symm).submatrix e e := fun A => by simp
  have h1 : M * N - N * M = (M.submatrix e.symm e.symm * N.submatrix e.symm e.symm -
      N.submatrix e.symm e.symm * M.submatrix e.symm e.symm).submatrix e e := by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    ext i j
    simp
  have hM : lieActι r M = _ := (congrArg (lieActι r) (h M)).trans (lieActι_submatrix r e _)
  have hN : lieActι r N = _ := (congrArg (lieActι r) (h N)).trans (lieActι_submatrix r e _)
  rw [h1, lieActι_submatrix, lieActι_eq_lieAct, lieAct_commutator, hM, hN, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]
  rfl

/-- the matrices `M` such that `lieActι r M` commutes with `Z` -/
def lieCommutant (r : ℕ) (Z : Matrix (Fin r → ι) (Fin r → ι) ℂ) : Submodule ℂ (Matrix ι ι ℂ) where
  carrier := {M | lieActι r M * Z = Z * lieActι r M}
  add_mem' {M N} hM hN := by
    simp only [Set.mem_ofPred_eq] at hM hN ⊢
    rw [lieActι_add, Matrix.add_mul, Matrix.mul_add, hM, hN]
  zero_mem' := by
    have h0 : lieActι r (0 : Matrix ι ι ℂ) = 0 := by
      ext i j
      simp [lieActι_apply]
    simp [h0]
  smul_mem' c M hM := by
    simp only [Set.mem_ofPred_eq] at hM ⊢
    rw [lieActι_smul, Matrix.smul_mul, Matrix.mul_smul, hM]

theorem mem_lieCommutant {r : ℕ} {Z : Matrix (Fin r → ι) (Fin r → ι) ℂ} {M : Matrix ι ι ℂ} :
    M ∈ lieCommutant r Z ↔ lieActι r M * Z = Z * lieActι r M := Iff.rfl

/-- `lieCommutant r Z` is closed under commutators -/
theorem lieCommutant_commutator {r : ℕ} {Z : Matrix (Fin r → ι) (Fin r → ι) ℂ} {M N : Matrix ι ι ℂ}
    (hM : M ∈ lieCommutant r Z) (hN : N ∈ lieCommutant r Z) : M * N - N * M ∈ lieCommutant r Z := by
  rw [mem_lieCommutant] at hM hN ⊢
  rw [lieActι_commutator, sub_mul, mul_sub, Matrix.mul_assoc, hN, ← Matrix.mul_assoc, hM, Matrix.mul_assoc,
    Matrix.mul_assoc _ _ Z, hM, ← Matrix.mul_assoc _ Z, hN, Matrix.mul_assoc]

/-! ## From the infinitesimal action to tensor powers -/

open scoped IsMulCommutative in
/-- commuting with `lieAct k (A ^ j)` for all `j ≥ 1` implies commuting with `tpow k A`. Same proof as
`commute_tpow_of_commute_lieAct` (Newton's identities), which assumes commutation with `lieAct k E` for every `E`. -/
theorem commute_tpow_of_commute_lieAct_pow {d k : ℕ} {Z : Matrix (Idx d k) (Idx d k) ℂ}
    (A : Matrix (Fin d) (Fin d) ℂ) (hZ : ∀ j, 0 < j → lieAct k (A ^ j) * Z = Z * lieAct k (A ^ j)) :
    tpow k A * Z = Z * tpow k A := by
  classical
  let x : Fin k → Matrix (Idx d k) (Idx d k) ℂ := fun m => slotOp m A
  have hcomm : (Set.range x).Pairwise Commute := by
    rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩ h
    exact slotOp_comm m m' A A (fun hmm => h (by rw [hmm]))
  have : IsMulCommutative (Algebra.adjoin ℂ (Set.range x)) := Algebra.isMulCommutative_adjoin ℂ hcomm
  let T := Algebra.adjoin ℂ (Set.range x)
  let y : Fin k → T := fun m => ⟨x m, Algebra.subset_adjoin ⟨m, rfl⟩⟩
  let φ : MvPolynomial (Fin k) ℂ →ₐ[ℂ] Matrix (Idx d k) (Idx d k) ℂ :=
    T.val.comp (MvPolynomial.aeval y)
  let S : Subalgebra ℂ (MvPolynomial (Fin k) ℂ) :=
    (Subalgebra.centralizer ℂ ({Z} : Set (Matrix (Idx d k) (Idx d k) ℂ))).comap φ
  have hS : ∀ p, p ∈ S ↔ Z * φ p = φ p * Z := fun p => by
    simp [S, Subalgebra.mem_centralizer_iff]
  -- the power sums are the infinitesimal actions `lieAct k (A ^ j)`
  have hpsum : ∀ j, 0 < j → MvPolynomial.psum (Fin k) ℂ j ∈ S := by
    intro j hj
    have h1 : φ (MvPolynomial.psum (Fin k) ℂ j) = lieAct k (A ^ j) := by
      simp only [MvPolynomial.psum, map_sum, map_pow, lieAct_eq_sum_slotOp]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← slotOp_pow m A hj]
      simp [φ, y, x]
    rw [hS, h1]
    exact (hZ j hj).symm
  -- Newton's identities: all elementary symmetric polynomials lie in `S`
  have hesymm : ∀ n, MvPolynomial.esymm (Fin k) ℂ n ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [MvPolynomial.esymm_zero]
        exact S.one_mem
      · have hN := MvPolynomial.mul_esymm_eq_sum (Fin k) ℂ n
        have hmem : ((n : MvPolynomial (Fin k) ℂ) * MvPolynomial.esymm (Fin k) ℂ n) ∈ S := by
          rw [hN]
          refine S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _) (S.sum_mem fun a ha => ?_)
          have ha' := Finset.mem_filter.mp ha
          have ha1 := Finset.mem_antidiagonal.mp ha'.1
          refine S.mul_mem (S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _) (ih a.1 ha'.2))
            (hpsum a.2 (by omega))
        have hinv : (algebraMap ℂ (MvPolynomial (Fin k) ℂ) (n : ℂ)⁻¹)
            * (n : MvPolynomial (Fin k) ℂ) = 1 := by
          rw [← map_natCast (algebraMap ℂ (MvPolynomial (Fin k) ℂ)) n, ← map_mul,
            inv_mul_cancel₀ (by exact_mod_cast hn.ne'), map_one]
        have := S.mul_mem (S.algebraMap_mem (n : ℂ)⁻¹) hmem
        rwa [← mul_assoc, hinv, one_mul] at this
  have hk : φ (MvPolynomial.esymm (Fin k) ℂ k) = tpow k A := by
    rw [esymm_fin_self, tpow_eq_prod_slotOp]
    show T.val (MvPolynomial.aeval y (∏ i, MvPolynomial.X i)) = _
    rw [map_prod]
    simp only [MvPolynomial.aeval_X]
    rw [← Finset.noncommProd_eq_prod]
    exact Finset.map_noncommProd Finset.univ y (fun a _ b _ _ => Commute.all (y a) (y b)) T.val
  have := (hS _).mp (hesymm k)
  rw [hk] at this
  exact this.symm

/-- commuting with `lieActι r (A ^ j)` for all `j ≥ 1` implies commuting with `tpowι r A` -/
theorem commute_tpowι_of_commute_lieActι_pow {r : ℕ} {Z : Matrix (Fin r → ι) (Fin r → ι) ℂ} (A : Matrix ι ι ℂ)
    (hZ : ∀ j, 0 < j → lieActι r (A ^ j) * Z = Z * lieActι r (A ^ j)) : tpowι r A * Z = Z * tpowι r A := by
  set e := Fintype.equivFin ι
  have h : ∀ B : Matrix ι ι ℂ, B = (B.submatrix e.symm e.symm).submatrix e e := fun B => by simp
  have hpow : ∀ j, (A ^ j).submatrix e.symm e.symm = (A.submatrix e.symm e.symm) ^ j := fun j =>
    map_pow (Matrix.reindexAlgEquiv ℂ ℂ e) A j
  rw [h A, tpowι_submatrix, comm_submatrix_iff]
  refine commute_tpow_of_commute_lieAct_pow _ fun j hj => ?_
  have hj' := hZ j hj
  rw [h (A ^ j), lieActι_submatrix, comm_submatrix_iff, hpow] at hj'
  exact hj'

/-- commuting with every `lieActι r M` implies commuting with every tensor power `tpowι r A` -/
theorem commute_tpowι_of_commute_lieActι {r : ℕ} {Z : Matrix (Fin r → ι) (Fin r → ι) ℂ}
    (hZ : ∀ M : Matrix ι ι ℂ, lieActι r M * Z = Z * lieActι r M) (A : Matrix ι ι ℂ) :
    tpowι r A * Z = Z * tpowι r A :=
  commute_tpowι_of_commute_lieActι_pow A fun j _ => hZ (A ^ j)

/-! ## Step L for the image of an algebra homomorphism -/

/-- **Curves of unitaries through `1` span.** A complex subspace that contains the velocity at `1` of every curve of
unitaries through `1` is the whole matrix space (the curves of `Weingarten/Lie`). -/
theorem mem_of_unitary_curves {d : ℕ} (L : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hL : ∀ (γ : ℝ → UG d) (G : Matrix (Fin d) (Fin d) ℂ), γ 0 = 1 →
      (∀ a b, HasDerivAt (fun t => (γ t : Matrix (Fin d) (Fin d) ℂ) a b) (G a b) 0) → G ∈ L)
    (M : Matrix (Fin d) (Fin d) ℂ) : M ∈ L := by
  have hdiag : ∀ a, Matrix.single a a (1 : ℂ) ∈ L := by
    intro a
    refine (L.smul_mem_iff Complex.I_ne_zero).1 ?_
    refine hL (fun t => diagU (fun x => if x = a then t else 0)) _ ?_ fun p q => ?_
    · apply Subtype.ext
      simp [diagU_coe]
    · simpa using hasDerivAt_diagU_apply a p q
  have hoff : ∀ a b, a ≠ b → Matrix.single a b (1 : ℂ) ∈ L := by
    intro a b hab
    have hba : b ≠ a := hab.symm
    set P : Matrix (Fin d) (Fin d) ℂ := Matrix.single a a 1 + Matrix.single b b 1 with hPdef
    set J : Matrix (Fin d) (Fin d) ℂ := Matrix.single b a 1 - Matrix.single a b 1 with hJdef
    set K : Matrix (Fin d) (Fin d) ℂ := Matrix.single a b 1 + Matrix.single b a 1 with hKdef
    have hP : Pᴴ = P := by
      simp [hPdef]
    have hPP : P * P = P := by
      simp [hPdef, add_mul, mul_add, hab, hba]
    have hJ : Jᴴ = -J := by
      simp [hJdef]
    have hPJ : P * J = J := by
      simp [hPdef, hJdef, add_mul, mul_sub, hab, hba]
    have hJP : J * P = J := by
      simp [hPdef, hJdef, mul_add, sub_mul, hab, hba]
      abel
    have hJJ : J * J = -P := by
      simp [hJdef, hPdef, sub_mul, mul_sub, hab, hba]
      abel
    have hK : (Complex.I • K)ᴴ = -(Complex.I • K) := by
      have hKs : Kᴴ = K := by
        simp [hKdef, add_comm]
      rw [Matrix.conjTranspose_smul, hKs]
      simp
    have hPK : P * (Complex.I • K) = Complex.I • K := by
      simp [hPdef, hKdef, add_mul, mul_add, hab, hba]
    have hKP : (Complex.I • K) * P = Complex.I • K := by
      simp [hPdef, hKdef, add_mul, mul_add, hab, hba]
      abel
    have hKK : (Complex.I • K) * (Complex.I • K) = -P := by
      simp [hKdef, hPdef, add_mul, mul_add, hab, hba, Matrix.single_neg]
    obtain ⟨γ₁, h₁0, h₁⟩ := exists_unitary_curve_rot P J hP hPP hJ hPJ hJP hJJ
    obtain ⟨γ₂, h₂0, h₂⟩ := exists_unitary_curve_rot P (Complex.I • K) hP hPP hK hPK hKP hKK
    have hcJ := hL γ₁ J h₁0 h₁
    have hcK := (L.smul_mem_iff Complex.I_ne_zero).1 (hL γ₂ _ h₂0 h₂)
    have hsplit : (Matrix.single a b (1 : ℂ)) = (1 / 2 : ℂ) • (K + (-1 : ℂ) • J) := by
      ext p q
      simp [hKdef, hJdef, Matrix.add_apply]
      ring
    rw [hsplit]
    exact L.smul_mem _ (L.add_mem hcK (L.smul_mem _ hcJ))
  have hM : M = ∑ a, ∑ b, M a b • Matrix.single a b (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp [Matrix.smul_single]
  rw [hM]
  refine L.sum_mem fun a _ => L.sum_mem fun b _ => L.smul_mem _ ?_
  by_cases hab : a = b
  · subst hab
    exact hdiag a
  · exact hoff a b hab

omit [Fintype ι] [DecidableEq ι] in
/-- the entries of `φ (γ t)` for a linear map `φ` are differentiable with derivative `φ G`, if `G` is the velocity
of `γ` -/
theorem hasDerivAt_linearMap_apply {d : ℕ} (φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    {γ : ℝ → Matrix (Fin d) (Fin d) ℂ} {G : Matrix (Fin d) (Fin d) ℂ}
    (hγ : ∀ a b, HasDerivAt (fun t => γ t a b) (G a b) 0) (i j : ι) :
    HasDerivAt (fun t => φ (γ t) i j) (φ G i j) 0 := by
  have hφ : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      φ M i j = ∑ a, ∑ b, M a b * φ (Matrix.single a b (1 : ℂ)) i j := by
    intro M
    have hM : M = ∑ a, ∑ b, M a b • Matrix.single a b (1 : ℂ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single M]
      simp [Matrix.smul_single]
    conv_lhs => rw [hM]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hφ G, funext fun t => hφ (γ t)]
  exact HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => (hγ a b).mul_const _

/-- step L for `φ U`, `U ∈ U(d)` -/
theorem lieActι_comm_of_unitary_fin {d : ℕ} (φ : Matrix (Fin d) (Fin d) ℂ →ₐ[ℂ] Matrix ι ι ℂ)
    {r : ℕ} {Z : Matrix (Fin r → ι) (Fin r → ι) ℂ}
    (hZ : ∀ U : UG d, tpowι r (φ (U : Matrix (Fin d) (Fin d) ℂ)) * Z = Z * tpowι r (φ (U : Matrix (Fin d) (Fin d) ℂ)))
    (M : Matrix (Fin d) (Fin d) ℂ) : lieActι r (φ M) * Z = Z * lieActι r (φ M) := by
  refine mem_of_unitary_curves ((lieCommutant r Z).comap φ.toLinearMap) (fun γ G h0 hγ => ?_) M
  change lieActι r (φ G) * Z = Z * lieActι r (φ G)
  have hφ := hasDerivAt_linearMap_apply φ.toLinearMap hγ
  have h1 : φ ((γ 0 : UG d) : Matrix (Fin d) (Fin d) ℂ) = 1 := by
    rw [h0]
    exact map_one φ
  have hT : ∀ i j : Fin r → ι, HasDerivAt (fun t => tpowι r (φ (γ t : Matrix (Fin d) (Fin d) ℂ)) i j)
      (lieActι r (φ G) i j) 0 := by
    intro i j
    have h := HasDerivAt.fun_finsetProd (u := Finset.univ) (x := (0 : ℝ))
      (f := fun m t => φ (γ t : Matrix (Fin d) (Fin d) ℂ) (i m) (j m)) (f' := fun m => φ G (i m) (j m))
      fun m _ => hφ (i m) (j m)
    have hG : lieActι r (φ G) i j = ∑ m, (∏ m' ∈ Finset.univ.erase m,
        φ ((γ 0 : UG d) : Matrix (Fin d) (Fin d) ℂ) (i m') (j m')) • φ G (i m) (j m) := by
      rw [h1]
      rfl
    rw [hG]
    exact h
  ext i j
  have h2 : HasDerivAt (fun t => ∑ l, tpowι r (φ (γ t : Matrix (Fin d) (Fin d) ℂ)) i l * Z l j)
      (∑ l, lieActι r (φ G) i l * Z l j) 0 :=
    HasDerivAt.fun_sum fun l _ => (hT i l).mul_const (Z l j)
  have h3 : HasDerivAt (fun t => ∑ l, Z i l * tpowι r (φ (γ t : Matrix (Fin d) (Fin d) ℂ)) l j)
      (∑ l, Z i l * lieActι r (φ G) l j) 0 :=
    HasDerivAt.fun_sum fun l _ => (hT l j).const_mul (Z i l)
  have h4 : (fun t => ∑ l, tpowι r (φ (γ t : Matrix (Fin d) (Fin d) ℂ)) i l * Z l j)
      = fun t => ∑ l, Z i l * tpowι r (φ (γ t : Matrix (Fin d) (Fin d) ℂ)) l j := by
    funext t
    simpa only [Matrix.mul_apply] using congrFun (congrFun (hZ (γ t)) i) j
  rw [h4] at h2
  simpa only [Matrix.mul_apply] using h2.unique h3

/-- **Step L for the image of an algebra homomorphism.** If `Z` commutes with `(φ U)^{⊗r}` for every unitary `U`, then
it commutes with `Σ_m 1 ⊗ ⋯ ⊗ φ M ⊗ ⋯ ⊗ 1` for every matrix `M`. -/
theorem lieActι_comm_of_unitary {κ : Type*} [Fintype κ] [DecidableEq κ] (φ : Matrix κ κ ℂ →ₐ[ℂ] Matrix ι ι ℂ)
    {r : ℕ} {Z : Matrix (Fin r → ι) (Fin r → ι) ℂ}
    (hZ : ∀ U : UGι κ, tpowι r (φ (U : Matrix κ κ ℂ)) * Z = Z * tpowι r (φ (U : Matrix κ κ ℂ)))
    (M : Matrix κ κ ℂ) : lieActι r (φ M) * Z = Z * lieActι r (φ M) := by
  set e := Fintype.equivFin κ
  have h := lieActι_comm_of_unitary_fin (φ.comp (Matrix.reindexAlgEquiv ℂ ℂ e.symm).toAlgHom) (Z := Z)
    (fun U => hZ (reindexUG e.symm U)) (Matrix.reindexAlgEquiv ℂ ℂ e M)
  have hM : (φ.comp (Matrix.reindexAlgEquiv ℂ ℂ e.symm).toAlgHom) (Matrix.reindexAlgEquiv ℂ ℂ e M) = φ M := by
    change φ (Matrix.reindexAlgEquiv ℂ ℂ e.symm (Matrix.reindexAlgEquiv ℂ ℂ e M)) = φ M
    congr 1
    ext i j
    simp
  rwa [hM] at h

end Rqc.Weingarten
