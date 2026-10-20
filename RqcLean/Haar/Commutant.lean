import RqcLean.Haar.Basic

/-!
# The commutant of `U ⊗ U`

* special unitaries: `reflectU k` (sign flip), `permU σ` (permutation matrix), `phaseU k` (phase `i`),
  `rotU i j` (the rational rotation `(3/5, 4/5)`);
* `eq_smul_one_of_comm_unitary`: a matrix commuting with every unitary is scalar;
* `swapOp`, the swap operator on `ℂ^d ⊗ ℂ^d`; `integral_conj_invariant`, the left-translation principle
  for entrywise Haar integrals;
* `support_of_invariant`, `eq_of_invariant`: a matrix commuting with every `V ⊗ V` is `x·1 + y·swapOp`.
-/

open MeasureTheory Matrix Set
open scoped Kronecker

noncomputable section

namespace Rqc

variable {d : ℕ}

/-! ## Special unitaries -/

/-- the reflection `diag(1, …, −1, …, 1)` (sign flip at `k`) is unitary -/
def reflectU (k : Fin d) : UG d :=
  ⟨Matrix.diagonal fun i => if i = k then (-1 : ℂ) else 1, by
    rw [Matrix.mem_unitaryGroup_iff]
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k <;> simp [hik]
    · simp [hij]⟩

/-- a permutation matrix is unitary -/
def permU (σ : Equiv.Perm (Fin d)) : UG d :=
  ⟨σ.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩

/-- the phase `diag(1, …, i, …, 1)` at position `k` -/
def phaseU (k : Fin d) : UG d :=
  ⟨Matrix.diagonal fun i => if i = k then Complex.I else 1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k <;> simp [hik, Complex.mul_conj, Complex.normSq_I]
    · simp [hij]⟩

/-- the rational rotation `[[3/5, 4/5], [-4/5, 3/5]]` in coordinates `i, j` -/
def rotM (i j : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b =>
    if a = i then (if b = i then ((3/5 : ℝ) : ℂ) else if b = j then ((4/5 : ℝ) : ℂ) else 0)
    else if a = j then (if b = i then ((-4/5 : ℝ) : ℂ) else if b = j then ((3/5 : ℝ) : ℂ) else 0)
    else if a = b then 1 else 0

theorem rotM_row_i (i j : Fin d) (hij : i ≠ j) (b : Fin d) :
    rotM i j i b = (if b = i then ((3/5 : ℝ) : ℂ) else 0) + (if b = j then ((4/5 : ℝ) : ℂ) else 0) := by
  simp only [rotM, Matrix.of_apply, if_true]
  by_cases hbi : b = i
  · subst hbi; simp [hij]
  · by_cases hbj : b = j <;> simp [hbi, hbj, hij.symm]

theorem rotM_row_j (i j : Fin d) (hij : i ≠ j) (b : Fin d) :
    rotM i j j b = (if b = i then ((-4/5 : ℝ) : ℂ) else 0) + (if b = j then ((3/5 : ℝ) : ℂ) else 0) := by
  simp only [rotM, Matrix.of_apply, hij.symm, if_false, if_true]
  by_cases hbi : b = i
  · subst hbi; simp [hij, hij.symm]
  · by_cases hbj : b = j <;> simp [hbi, hbj, hij.symm]

theorem rotM_row_other (i j : Fin d) (a : Fin d) (hai : a ≠ i) (haj : a ≠ j) (b : Fin d) :
    rotM i j a b = if a = b then 1 else 0 := by
  simp [rotM, hai, haj]

theorem rotM_unitary (i j : Fin d) (hij : i ≠ j) : rotM i j ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.star_apply]
  -- evaluate the sum over `k` using the three row descriptions
  by_cases hai : a = i
  · subst hai
    simp only [rotM_row_i _ _ hij, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hbi : b = a
    · subst hbi
      simp [rotM_row_i _ _ hij, hij, Ne.symm hij, Complex.star_def]; push_cast; norm_num
    · by_cases hbj : b = j
      · subst hbj
        simp [rotM_row_j _ _ hij, hij, Ne.symm hij, Complex.star_def]; push_cast; norm_num
      · simp [rotM_row_other _ _ b hbi hbj, Ne.symm hbi, Ne.symm hbj, hbi, hbj]
  · by_cases haj : a = j
    · subst haj
      simp only [rotM_row_j _ _ hij, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      by_cases hbi : b = i
      · subst hbi
        simp [rotM_row_i _ _ hij, hij, Ne.symm hij, Complex.star_def]; push_cast; norm_num
      · by_cases hbj : b = a
        · subst hbj
          simp [rotM_row_j _ _ hij, hij, Ne.symm hij, Complex.star_def]; push_cast; norm_num
        · simp [rotM_row_other _ _ b hbi hbj, Ne.symm hbj, Ne.symm hbi, hbi, hbj]
    · simp only [rotM_row_other _ _ a hai haj, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      by_cases hbi : b = i
      · subst hbi; simp [rotM_row_i _ _ hij, hai, haj, Ne.symm hai, Ne.symm haj]
      · by_cases hbj : b = j
        · subst hbj; simp [rotM_row_j _ _ hij, hai, haj, Ne.symm haj, Ne.symm hai]
        · simp [rotM_row_other _ _ b hbi hbj, Matrix.one_apply, eq_comm]

def rotU (i j : Fin d) (hij : i ≠ j) : UG d := ⟨rotM i j, rotM_unitary i j hij⟩

/-! ## A matrix commuting with all unitaries is scalar -/

theorem eq_smul_one_of_comm_unitary (M : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ V : UG d, (V : Matrix (Fin d) (Fin d) ℂ) * M * star (V : Matrix (Fin d) (Fin d) ℂ) = M)
    (hd : 0 < d) :
    M = (M.trace / d) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  -- off-diagonal entries vanish (reflections)
  have hoff : ∀ i j, i ≠ j → M i j = 0 := by
    intro i j hij
    have hk := congrFun (congrFun (h (reflectU j)) i) j
    simp only [reflectU, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.mul_diagonal, Matrix.diagonal_mul] at hk
    simp only [star_trivial, hij, if_false, if_true, mul_one, neg_mul, one_mul] at hk
    -- hk : -(M i j) = M i j  (up to `star`)
    have : (M i j) * (-1) = M i j := by simpa using hk
    linear_combination (-1/2 : ℂ) * this
  -- diagonal entries agree (transpositions)
  have hdiag : ∀ i j, M i i = M j j := by
    intro i j
    have hk := congrFun (congrFun (h (permU (Equiv.swap i j))) i) i
    simp only [permU, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul,
      Matrix.submatrix_apply, id, Equiv.swap_inv, Equiv.symm_swap, Equiv.swap_apply_left] at hk
    exact hk.symm
  -- assemble
  have htrace : M.trace = d * M ⟨0, hd⟩ ⟨0, hd⟩ := by
    simp only [Matrix.trace, Matrix.diag]
    rw [Finset.sum_congr rfl fun i _ => hdiag i ⟨0, hd⟩]
    simp
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, htrace, hdiag i ⟨0, hd⟩]
    have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  · rw [hoff i j hij, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]

/-! ## Invariance of entrywise Haar integrals, and the swap operator -/

/-- A general invariance principle: if `F(V U) = R F(U) R†` then the entrywise integral of `F`
is fixed by conjugation with `R`. -/
theorem integral_conj_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : UG d → Matrix ι ι ℂ) (hF : Continuous F) (R : Matrix ι ι ℂ) (V : UG d)
    (hcov : ∀ U, R * F U * star R = F (V * U)) :
    R * (Matrix.of fun p q => ∫ U : UG d, F U p q ∂haarU) * star R
      = Matrix.of fun p q => ∫ U : UG d, F U p q ∂haarU := by
  ext p q
  have hint : ∀ a b, Integrable (fun U : UG d => F U a b) haarU :=
    fun a b => integrable_entry _ hF a b
  calc (R * (Matrix.of fun p q => ∫ U : UG d, F U p q ∂haarU) * star R) p q
      = ∑ b, (∑ a, R p a * ∫ U : UG d, F U a b ∂haarU) * star (R q b) := by
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.star_apply]
    _ = ∫ U : UG d, ∑ b, (∑ a, R p a * F U a b) * star (R q b) ∂haarU := by
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [integral_mul_const, integral_finsetSum]
          · refine congrArg (· * _) (Finset.sum_congr rfl fun a _ => ?_)
            rw [integral_const_mul]
          · intro a _; exact (hint a b).const_mul _
        · intro b _
          exact (integrable_finsetSum _ fun a _ => (hint a b).const_mul _).mul_const _
    _ = ∫ U : UG d, F (V * U) p q ∂haarU := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
        beta_reduce
        rw [← hcov U]
        simp only [Matrix.mul_apply, Matrix.star_apply]
    _ = (Matrix.of fun p q => ∫ U : UG d, F U p q ∂haarU) p q := by
        rw [integral_mul_left_eq_self (fun U : UG d => F U p q) V]
        rfl

/-- the swap operator on `ℂ^d ⊗ ℂ^d` -/
def swapOp : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-! ### The commutant of `U ⊗ U` -/

/-- entry formula for conjugation by a diagonal `D ⊗ D` -/
theorem conj_diag_apply (φ : Fin d → ℂ) (T : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (i j k l : Fin d) :
    ((Matrix.diagonal φ ⊗ₖ Matrix.diagonal φ) * T * star (Matrix.diagonal φ ⊗ₖ Matrix.diagonal φ))
      (i, j) (k, l) = φ i * φ j * T (i, j) (k, l) * (star (φ k) * star (φ l)) := by
  rw [Matrix.diagonal_kronecker_diagonal, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp [Function.comp, star_mul', mul_comm, mul_left_comm, mul_assoc]

/-- `P_σ ⊗ P_σ` is the permutation matrix of `σ × σ` -/
theorem permMatrix_kronecker (σ : Equiv.Perm (Fin d)) :
    (σ.permMatrix ℂ) ⊗ₖ (σ.permMatrix ℂ) = Equiv.Perm.permMatrix ℂ (Equiv.prodCongr σ σ) := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [Matrix.kronecker_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Equiv.prodCongr_apply, Prod.map,
    Prod.mk.injEq]
  by_cases h1 : σ a = c <;> by_cases h2 : σ b = e <;> simp [h1, h2]

/-- entry formula for conjugation by a permutation `P_σ ⊗ P_σ` -/
theorem conj_perm_apply (σ : Equiv.Perm (Fin d)) (T : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (p q : Fin d × Fin d) :
    ((σ.permMatrix ℂ ⊗ₖ σ.permMatrix ℂ) * T * star (σ.permMatrix ℂ ⊗ₖ σ.permMatrix ℂ)) p q
      = T (Equiv.prodCongr σ σ p) (Equiv.prodCongr σ σ q) := by
  rw [permMatrix_kronecker, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix]
  simp only [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul,
    Matrix.submatrix_apply, id, Equiv.Perm.inv_def, Equiv.symm_symm]

/-- the count of `m` among `(i, j)` -/
def cnt (m i j : Fin d) : ℕ := (if i = m then 1 else 0) + (if j = m then 1 else 0)

/-- if two pairs are not the same up to order, some index has different multiplicities -/
theorem exists_cnt_ne {i j k l : Fin d} (h1 : (k, l) ≠ (i, j)) (h2 : (k, l) ≠ (j, i)) :
    ∃ m, cnt m i j ≠ cnt m k l := by
  by_contra hcon
  push_neg at hcon
  have hi := hcon i
  have hj := hcon j
  simp only [cnt] at hi hj
  simp only [ne_eq, Prod.mk.injEq, not_and] at h1 h2
  split_ifs at hi hj
  all_goals omega

/-- the phase factor `i^a (−i)^b` is `1` only if `a = b` (for `a, b ≤ 2`) -/
theorem phase_ne_one {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) (hab : a ≠ b) :
    Complex.I ^ a * (star Complex.I) ^ b ≠ 1 := by
  rw [Complex.star_def, Complex.conj_I]
  interval_cases a <;> interval_cases b <;> first
    | exact absurd rfl hab
    | norm_num [pow_succ, Complex.ext_iff]

/-- support lemma: an entry of a `U ⊗ U`-invariant matrix vanishes unless the column pair is the row
pair up to order -/
theorem support_of_invariant (T : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (h : ∀ V : UG d, ((V : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (V : Matrix (Fin d) (Fin d) ℂ)) * T *
      star ((V : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (V : Matrix (Fin d) (Fin d) ℂ)) = T)
    {i j k l : Fin d} (h1 : (k, l) ≠ (i, j)) (h2 : (k, l) ≠ (j, i)) : T (i, j) (k, l) = 0 := by
  obtain ⟨m, hm⟩ := exists_cnt_ne h1 h2
  have hV := congrFun (congrFun (h (phaseU m)) (i, j)) (k, l)
  simp only [phaseU] at hV
  rw [conj_diag_apply] at hV
  -- the phase factor is `I ^ cnt m i j * (star I) ^ cnt m k l`
  have hfac : (if i = m then Complex.I else 1) * (if j = m then Complex.I else 1) *
      T (i, j) (k, l) * (star (if k = m then Complex.I else 1) * star (if l = m then Complex.I else 1))
      = (Complex.I ^ cnt m i j * (star Complex.I) ^ cnt m k l) * T (i, j) (k, l) := by
    simp only [cnt]
    split_ifs <;> simp only [Complex.star_def, Complex.conj_I, map_one] <;> ring
  rw [hfac] at hV
  have hne : Complex.I ^ cnt m i j * (star Complex.I) ^ cnt m k l ≠ 1 :=
    phase_ne_one (by unfold cnt; split_ifs <;> omega) (by unfold cnt; split_ifs <;> omega) hm
  by_contra hT
  apply hne
  have := sub_eq_zero.mpr hV
  rw [← sub_one_mul] at this
  rcases mul_eq_zero.mp this with h0 | h0
  · exact sub_eq_zero.mp h0
  · exact absurd h0 hT

/-- a permutation sending a given pair of distinct indices to another -/
theorem exists_perm_pair {i j i' j' : Fin d} (hij : i ≠ j) (hij' : i' ≠ j') :
    ∃ σ : Equiv.Perm (Fin d), σ i = i' ∧ σ j = j' := by
  refine ⟨Equiv.swap (Equiv.swap i i' j) j' * Equiv.swap i i', ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    rw [Equiv.swap_apply_of_ne_of_ne]
    · intro h
      rw [Equiv.swap_apply_def] at h
      split_ifs at h <;> simp_all
    · exact hij'
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- the structure theorem: a matrix commuting with all `V ⊗ V` is `x·1 + y·SWAP` -/
theorem eq_of_invariant (T : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (h : ∀ V : UG d, ((V : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (V : Matrix (Fin d) (Fin d) ℂ)) * T *
      star ((V : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (V : Matrix (Fin d) (Fin d) ℂ)) = T)
    (hd : 2 ≤ d) :
    ∃ x y : ℂ, T = x • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + y • swapOp := by
  -- permutation symmetry
  have hperm : ∀ (σ : Equiv.Perm (Fin d)) p q, T (Equiv.prodCongr σ σ p) (Equiv.prodCongr σ σ q) = T p q := by
    intro σ p q
    have := congrFun (congrFun (h (permU σ)) p) q
    simp only [permU] at this
    rwa [conj_perm_apply] at this
  set i₀ : Fin d := ⟨0, by omega⟩
  set j₀ : Fin d := ⟨1, by omega⟩
  have hij₀ : i₀ ≠ j₀ := by simp [i₀, j₀, Fin.ext_iff]
  set x := T (i₀, j₀) (i₀, j₀)
  set y := T (i₀, j₀) (j₀, i₀)
  set z := T (i₀, i₀) (i₀, i₀)
  have hx : ∀ i j, i ≠ j → T (i, j) (i, j) = x := by
    intro i j hij
    obtain ⟨σ, hσi, hσj⟩ := exists_perm_pair hij₀ hij
    have := hperm σ (i₀, j₀) (i₀, j₀)
    simp only [Equiv.prodCongr_apply, Prod.map, hσi, hσj] at this
    exact this
  have hy : ∀ i j, i ≠ j → T (i, j) (j, i) = y := by
    intro i j hij
    obtain ⟨σ, hσi, hσj⟩ := exists_perm_pair hij₀ hij
    have := hperm σ (i₀, j₀) (j₀, i₀)
    simp only [Equiv.prodCongr_apply, Prod.map, hσi, hσj] at this
    exact this
  have hz : ∀ i, T (i, i) (i, i) = z := by
    intro i
    obtain ⟨σ, hσi, _⟩ := exists_perm_pair hij₀ (show i ≠ (if i = i₀ then j₀ else i₀) by
      split_ifs with hi <;> simp [hi, hij₀, Ne.symm hij₀])
    have := hperm σ (i₀, i₀) (i₀, i₀)
    simp only [Equiv.prodCongr_apply, Prod.map, hσi] at this
    exact this
  -- the rotation gives `z = x + y`
  have hzxy : z = x + y := by
    have hV := congrFun (congrFun (h (rotU i₀ j₀ hij₀)) (i₀, i₀)) (i₀, i₀)
    simp only [rotU] at hV
    -- expand the entry of the conjugation
    have hexp : ((rotM i₀ j₀ ⊗ₖ rotM i₀ j₀) * T * star (rotM i₀ j₀ ⊗ₖ rotM i₀ j₀)) (i₀, i₀) (i₀, i₀)
        = ∑ c, ∑ e, (∑ a, ∑ b, rotM i₀ j₀ i₀ a * rotM i₀ j₀ i₀ b * T (a, b) (c, e)) *
            (star (rotM i₀ j₀ i₀ c) * star (rotM i₀ j₀ i₀ e)) := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.star_apply,
        star_mul']
    rw [hexp] at hV
    have hstar : ∀ b, star (rotM i₀ j₀ i₀ b) = rotM i₀ j₀ i₀ b := by
      intro b; rw [rotM_row_i _ _ hij₀]; split_ifs <;> simp [Complex.star_def]
    simp only [hstar] at hV
    simp only [rotM_row_i _ _ hij₀, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite,
      zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const_zero, add_zero, zero_add] at hV
    push_cast at hV
    -- now hV is a linear relation among the 16 entries T (a,b) (c,e), a,b,c,e ∈ {i₀, j₀}
    have h0 : ∀ a b c e : Fin d, (c, e) ≠ (a, b) → (c, e) ≠ (b, a) → T (a, b) (c, e) = 0 :=
      fun a b c e h1 h2 => support_of_invariant T h h1 h2
    have hji₀ := hij₀.symm
    have e1 := h0 i₀ i₀ i₀ j₀ (by simp [hij₀, hji₀]) (by simp [hij₀, hji₀])
    have e2 := h0 i₀ i₀ j₀ i₀ (by simp [hij₀, hji₀]) (by simp [hij₀, hji₀])
    have e3 := h0 i₀ i₀ j₀ j₀ (by simp [hij₀, hji₀]) (by simp [hij₀, hji₀])
    have e4 := h0 i₀ j₀ i₀ i₀ (by simp [hij₀, hji₀]) (by simp [hij₀, hji₀])
    have e5 := h0 i₀ j₀ j₀ j₀ (by simp [hij₀, hji₀]) (by simp [hij₀, hji₀])
    have e6 := h0 j₀ i₀ i₀ i₀ (by simp [hij₀, hji₀]) (by simp [hij₀, hji₀])
    have e7 := h0 j₀ i₀ j₀ j₀ (by simp [hij₀, hji₀]) (by simp [hij₀, hji₀])
    have e8 := h0 j₀ j₀ i₀ i₀ (by simp [hij₀, hji₀]) (by simp [hij₀, hji₀])
    have e9 := h0 j₀ j₀ i₀ j₀ (by simp [hij₀, hji₀]) (by simp [hij₀, hji₀])
    have e10 := h0 j₀ j₀ j₀ i₀ (by simp [hij₀, hji₀]) (by simp [hij₀, hji₀])
    have f1 := hx i₀ j₀ hij₀
    have f2 := hx j₀ i₀ hji₀
    have f3 := hy i₀ j₀ hij₀
    have f4 := hy j₀ i₀ hji₀
    have f5 := hz i₀
    have f6 := hz j₀
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, f1, f2, f3, f4, f5, f6] at hV
    linear_combination (-625/288 : ℂ) * hV
  refine ⟨x, y, ?_⟩
  ext ⟨i, j⟩ ⟨k, l⟩
  have hsw : swapOp (i, j) (k, l) = if i = l ∧ j = k then 1 else 0 := rfl
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hsw, Matrix.one_apply, smul_eq_mul,
    smul_eq_mul]
  by_cases hA : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := hA
    by_cases hij : i = j
    · subst hij; simp [hz, hzxy]
    · simp [hij, hx i j hij]
  · by_cases hB : i = l ∧ j = k
    · obtain ⟨rfl, rfl⟩ := hB
      have hij : i ≠ j := fun e => hA ⟨e, e.symm⟩
      simp [hij, hy i j hij, Ne.symm hij]
    · rw [support_of_invariant T h (fun e => hA ⟨(Prod.mk.inj e).1.symm, (Prod.mk.inj e).2.symm⟩)
        (fun e => hB ⟨(Prod.mk.inj e).2.symm, (Prod.mk.inj e).1.symm⟩)]
      simp [hA, hB, Prod.mk.injEq]

end Rqc
