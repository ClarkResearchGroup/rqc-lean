import RqcLean.Haar.Basic
import RqcLean.Haar.Conj

/-!
# The commutant of `U ⊗ U`

All objects are stated for an arbitrary finite index type `ι` (`ι = Fin d` for `U(d)`, `ι × ι` for `ℂ^ι ⊗ ℂ^ι`);
the `Fin d` statements `eq_smul_one_of_comm_unitary` and `eq_of_invariant` (with `0 < d`, `2 ≤ d`) are in the last
section.

* special unitaries: `reflectU k` (sign flip), `permU σ` (permutation matrix), `phaseU k` (phase `i`),
  `rotU i j` (the rational rotation `(3/5, 4/5)`);
* `eq_smul_one_of_comm_unitaryι`: a matrix commuting with every unitary is scalar, `M = (tr M / card ι) • 1`;
* `swapOp`, the swap operator on `ℂ^ι ⊗ ℂ^ι` (the left-translation principle `integral_conj_invariant`
  for entrywise Haar integrals is in `RqcLean.Haar.MatrixIntegral`);
* `support_of_invariant`, `eq_of_invariantι`: a matrix commuting with every `V ⊗ V` is `x·1 + y·swapOp`
  (`2 ≤ card ι`).
-/

open MeasureTheory Matrix Set
open scoped Kronecker

noncomputable section

namespace Rqc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Special unitaries -/

/-- the reflection `diag(1, …, −1, …, 1)` (sign flip at `k`) is unitary -/
def reflectU (k : ι) : UGι ι :=
  ⟨Matrix.diagonal fun i => if i = k then (-1 : ℂ) else 1, by
    rw [mem_unitaryGroup_iff_mul_conjTranspose]
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k <;> simp [hik]
    · simp [hij]⟩

/-- a permutation matrix is unitary -/
def permU (σ : Equiv.Perm ι) : UGι ι :=
  ⟨σ.permMatrix ℂ, by
    rw [mem_unitaryGroup_iff_mul_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩

/-- the phase `diag(1, …, i, …, 1)` at position `k` -/
def phaseU (k : ι) : UGι ι :=
  ⟨Matrix.diagonal fun i => if i = k then Complex.I else 1, by
    rw [mem_unitaryGroup_iff_mul_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k <;> simp [hik]
    · simp [hij]⟩

/-- the rational rotation `[[3/5, 4/5], [-4/5, 3/5]]` in coordinates `i, j` -/
def rotM (i j : ι) : Matrix ι ι ℂ :=
  Matrix.of fun a b =>
    if a = i then (if b = i then ((3/5 : ℝ) : ℂ) else if b = j then ((4/5 : ℝ) : ℂ) else 0)
    else if a = j then (if b = i then ((-4/5 : ℝ) : ℂ) else if b = j then ((3/5 : ℝ) : ℂ) else 0)
    else if a = b then 1 else 0

omit [Fintype ι] in
theorem rotM_row_i (i j : ι) (hij : i ≠ j) (b : ι) :
    rotM i j i b = (if b = i then ((3/5 : ℝ) : ℂ) else 0) + (if b = j then ((4/5 : ℝ) : ℂ) else 0) := by
  simp only [rotM, Matrix.of_apply, ite_true]
  by_cases hbi : b = i
  · subst hbi; simp [hij]
  · by_cases hbj : b = j <;> simp [hbi, hbj, hij.symm]

omit [Fintype ι] in
theorem rotM_row_j (i j : ι) (hij : i ≠ j) (b : ι) :
    rotM i j j b = (if b = i then ((-4/5 : ℝ) : ℂ) else 0) + (if b = j then ((3/5 : ℝ) : ℂ) else 0) := by
  simp only [rotM, Matrix.of_apply, hij.symm, ite_false, ite_true]
  by_cases hbi : b = i
  · subst hbi; simp [hij]
  · by_cases hbj : b = j <;> simp [hbi, hbj, hij.symm]

omit [Fintype ι] in
theorem rotM_row_other (i j : ι) (a : ι) (hai : a ≠ i) (haj : a ≠ j) (b : ι) :
    rotM i j a b = if a = b then 1 else 0 := by
  simp [rotM, hai, haj]

theorem rotM_unitary (i j : ι) (hij : i ≠ j) : rotM i j ∈ Matrix.unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff_mul_conjTranspose]
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]
  -- evaluate the sum over `k` using the three row descriptions
  by_cases hai : a = i
  · subst hai
    simp only [rotM_row_i _ _ hij, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hbi : b = a
    · subst hbi
      simp [rotM_row_i _ _ hij, hij, Ne.symm hij]; norm_num
    · by_cases hbj : b = j
      · subst hbj
        simp [rotM_row_j _ _ hij, hij, Ne.symm hij]; norm_num
      · simp [rotM_row_other _ _ b hbi hbj, Ne.symm hbi, hbi, hbj]
  · by_cases haj : a = j
    · subst haj
      simp only [rotM_row_j _ _ hij, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      by_cases hbi : b = i
      · subst hbi
        simp [rotM_row_i _ _ hij, hij, Ne.symm hij]; norm_num
      · by_cases hbj : b = a
        · subst hbj
          simp [rotM_row_j _ _ hij, hij, Ne.symm hij]; norm_num
        · simp [rotM_row_other _ _ b hbi hbj, Ne.symm hbj, hbi, hbj]
    · simp only [rotM_row_other _ _ a hai haj, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      by_cases hbi : b = i
      · subst hbi; simp [rotM_row_i _ _ hij, hai, haj]
      · by_cases hbj : b = j
        · subst hbj; simp [rotM_row_j _ _ hij, hai, haj]
        · simp [rotM_row_other _ _ b hbi hbj, Matrix.one_apply, eq_comm]

def rotU (i j : ι) (hij : i ≠ j) : UGι ι := ⟨rotM i j, rotM_unitary i j hij⟩

/-! ## A matrix commuting with all unitaries is scalar -/

/-- **A matrix commuting with every unitary is scalar**: `M = (tr M / card ι) • 1` (`ι = Fin d`:
`eq_smul_one_of_comm_unitary`). -/
theorem eq_smul_one_of_comm_unitaryι (M : Matrix ι ι ℂ) (h : ∀ V : UGι ι, cjι V M = M) :
    M = (M.trace / (Fintype.card ι : ℂ)) • (1 : Matrix ι ι ℂ) := by
  -- off-diagonal entries vanish (reflections)
  have hoff : ∀ i j, i ≠ j → M i j = 0 := by
    intro i j hij
    have hk := congrFun (congrFun (h (reflectU j)) i) j
    simp only [cjι, reflectU, Matrix.diagonal_conjTranspose,
      Matrix.mul_diagonal, Matrix.diagonal_mul] at hk
    simp only [hij, ite_false, one_mul] at hk
    -- hk : -(M i j) = M i j  (up to `star`)
    have : (M i j) * (-1) = M i j := by simpa using hk
    linear_combination (-1/2 : ℂ) * this
  -- diagonal entries agree (transpositions)
  have hdiag : ∀ i j, M i i = M j j := by
    intro i j
    have hk := congrFun (congrFun (h (permU (Equiv.swap i j))) i) i
    simp only [cjι, permU, Matrix.conjTranspose_permMatrix,
      Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul,
      Matrix.submatrix_apply, id, Equiv.swap_inv, Equiv.symm_swap, Equiv.swap_apply_left] at hk
    exact hk.symm
  -- assemble
  ext i j
  by_cases hij : i = j
  · subst hij
    have hcard : (Fintype.card ι : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
    have htrace : M.trace = Fintype.card ι * M i i := by
      simp only [Matrix.trace, Matrix.diag]
      rw [Finset.sum_congr rfl fun k _ => hdiag k i]
      simp
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, htrace]
    field_simp
  · rw [hoff i j hij, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]

/-! ## The swap operator -/

/-- the swap operator on `ℂ^ι ⊗ ℂ^ι` -/
def swapOp : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-! ### The commutant of `U ⊗ U` -/

/-- entry formula for conjugation by a diagonal `D ⊗ D` -/
theorem conj_diag_apply (φ : ι → ℂ) (T : Matrix (ι × ι) (ι × ι) ℂ)
    (i j k l : ι) :
    ((Matrix.diagonal φ ⊗ₖ Matrix.diagonal φ) * T * (Matrix.diagonal φ ⊗ₖ Matrix.diagonal φ)ᴴ)
      (i, j) (k, l) = φ i * φ j * T (i, j) (k, l) * (star (φ k) * star (φ l)) := by
  rw [Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_conjTranspose,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp [star_mul', mul_assoc]

omit [Fintype ι] in
/-- `P_σ ⊗ P_σ` is the permutation matrix of `σ × σ` -/
theorem permMatrix_kronecker (σ : Equiv.Perm ι) :
    (σ.permMatrix ℂ) ⊗ₖ (σ.permMatrix ℂ) = Equiv.Perm.permMatrix ℂ (Equiv.prodCongr σ σ) := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [Matrix.kronecker_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Equiv.prodCongr_apply, Prod.map,
    Prod.mk.injEq]
  by_cases h1 : σ a = c <;> by_cases h2 : σ b = e <;> simp [h1, h2]

/-- entry formula for conjugation by a permutation `P_σ ⊗ P_σ` -/
theorem conj_perm_apply (σ : Equiv.Perm ι) (T : Matrix (ι × ι) (ι × ι) ℂ)
    (p q : ι × ι) :
    ((σ.permMatrix ℂ ⊗ₖ σ.permMatrix ℂ) * T * (σ.permMatrix ℂ ⊗ₖ σ.permMatrix ℂ)ᴴ) p q
      = T (Equiv.prodCongr σ σ p) (Equiv.prodCongr σ σ q) := by
  rw [permMatrix_kronecker, Matrix.conjTranspose_permMatrix]
  simp only [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul,
    Matrix.submatrix_apply, id, Equiv.Perm.inv_def, Equiv.symm_symm]

/-- the count of `m` among `(i, j)` -/
def cnt (m i j : ι) : ℕ := (if i = m then 1 else 0) + (if j = m then 1 else 0)

/-- if two pairs are not the same up to order, some index has different multiplicities -/
theorem exists_cnt_ne {i j k l : ι} (h1 : (k, l) ≠ (i, j)) (h2 : (k, l) ≠ (j, i)) :
    ∃ m, cnt m i j ≠ cnt m k l := by
  by_contra hcon
  push Not at hcon
  have hi := hcon i
  have hj := hcon j
  simp only [cnt] at hi hj
  simp only [ne_eq, Prod.mk.injEq, not_and] at h1 h2
  split_ifs at hi hj
  all_goals first | omega | (subst_vars; simp_all)

/-- the phase factor `i^a (−i)^b` is `1` only if `a = b` (for `a, b ≤ 3`) -/
theorem phase_ne_one {a b : ℕ} (ha : a ≤ 3) (hb : b ≤ 3) (hab : a ≠ b) :
    Complex.I ^ a * (star Complex.I) ^ b ≠ 1 := by
  rw [Complex.star_def, Complex.conj_I]
  interval_cases a <;> interval_cases b <;> first
    | exact absurd rfl hab
    | norm_num [pow_succ, Complex.ext_iff]

/-- support lemma: an entry of a `U ⊗ U`-invariant matrix vanishes unless the column pair is the row
pair up to order -/
theorem support_of_invariant (T : Matrix (ι × ι) (ι × ι) ℂ)
    (h : ∀ V : UGι ι, ((V : Matrix ι ι ℂ) ⊗ₖ (V : Matrix ι ι ℂ)) * T *
      ((V : Matrix ι ι ℂ) ⊗ₖ (V : Matrix ι ι ℂ))ᴴ = T)
    {i j k l : ι} (h1 : (k, l) ≠ (i, j)) (h2 : (k, l) ≠ (j, i)) : T (i, j) (k, l) = 0 := by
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

omit [Fintype ι] [DecidableEq ι] in
/-- a permutation sending a given pair of distinct indices to another
(Mathlib's `Equiv.Perm.exists_extending_pair`) -/
theorem exists_perm_pair [Finite ι] {i j i' j' : ι} (hij : i ≠ j) (hij' : i' ≠ j') :
    ∃ σ : Equiv.Perm ι, σ i = i' ∧ σ j = j' := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair ![i, j] ![i', j']
    (by intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all [eq_comm])
    (by intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all [eq_comm])
  exact ⟨σ, hσ 0, hσ 1⟩

/-- the structure theorem: a matrix commuting with all `V ⊗ V` is `x·1 + y·SWAP` (`2 ≤ card ι`; `ι = Fin d`:
`eq_of_invariant`) -/
theorem eq_of_invariantι (T : Matrix (ι × ι) (ι × ι) ℂ)
    (h : ∀ V : UGι ι, ((V : Matrix ι ι ℂ) ⊗ₖ (V : Matrix ι ι ℂ)) * T *
      ((V : Matrix ι ι ℂ) ⊗ₖ (V : Matrix ι ι ℂ))ᴴ = T)
    (hd : 2 ≤ Fintype.card ι) :
    ∃ x y : ℂ, T = x • (1 : Matrix (ι × ι) (ι × ι) ℂ) + y • swapOp := by
  -- permutation symmetry
  have hperm : ∀ (σ : Equiv.Perm ι) p q, T (Equiv.prodCongr σ σ p) (Equiv.prodCongr σ σ q) = T p q := by
    intro σ p q
    have := congrFun (congrFun (h (permU σ)) p) q
    simp only [permU] at this
    rwa [conj_perm_apply] at this
  obtain ⟨i₀, j₀, hij₀⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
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
      split_ifs with hi <;> simp [hi, hij₀])
    have := hperm σ (i₀, i₀) (i₀, i₀)
    simp only [Equiv.prodCongr_apply, Prod.map, hσi] at this
    exact this
  -- the rotation gives `z = x + y`
  have hzxy : z = x + y := by
    have hV := congrFun (congrFun (h (rotU i₀ j₀ hij₀)) (i₀, i₀)) (i₀, i₀)
    simp only [rotU] at hV
    -- expand the entry of the conjugation
    have hexp : ((rotM i₀ j₀ ⊗ₖ rotM i₀ j₀) * T * (rotM i₀ j₀ ⊗ₖ rotM i₀ j₀)ᴴ) (i₀, i₀) (i₀, i₀)
        = ∑ c, ∑ e, (∑ a, ∑ b, rotM i₀ j₀ i₀ a * rotM i₀ j₀ i₀ b * T (a, b) (c, e)) *
            (star (rotM i₀ j₀ i₀ c) * star (rotM i₀ j₀ i₀ e)) := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.conjTranspose_apply,
        star_mul']
    rw [hexp] at hV
    have hstar : ∀ b, star (rotM i₀ j₀ i₀ b) = rotM i₀ j₀ i₀ b := by
      intro b; rw [rotM_row_i _ _ hij₀]; split_ifs <;> simp
    simp only [hstar] at hV
    simp only [rotM_row_i _ _ hij₀, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite,
      zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hV
    push_cast at hV
    -- now hV is a linear relation among the 16 entries T (a,b) (c,e), a,b,c,e ∈ {i₀, j₀}
    have h0 : ∀ a b c e : ι, (c, e) ≠ (a, b) → (c, e) ≠ (b, a) → T (a, b) (c, e) = 0 :=
      fun a b c e h1 h2 => support_of_invariant T h h1 h2
    have hji₀ := hij₀.symm
    have e1 := h0 i₀ i₀ i₀ j₀ (by simp [hji₀]) (by simp [hji₀])
    have e2 := h0 i₀ i₀ j₀ i₀ (by simp [hji₀]) (by simp [hji₀])
    have e3 := h0 i₀ i₀ j₀ j₀ (by simp [hji₀]) (by simp [hji₀])
    have e4 := h0 i₀ j₀ i₀ i₀ (by simp [hij₀]) (by simp [hij₀])
    have e5 := h0 i₀ j₀ j₀ j₀ (by simp [hji₀]) (by simp [hji₀])
    have e6 := h0 j₀ i₀ i₀ i₀ (by simp [hij₀]) (by simp [hij₀])
    have e7 := h0 j₀ i₀ j₀ j₀ (by simp [hji₀]) (by simp [hji₀])
    have e8 := h0 j₀ j₀ i₀ i₀ (by simp [hij₀]) (by simp [hij₀])
    have e9 := h0 j₀ j₀ i₀ j₀ (by simp [hij₀]) (by simp [hij₀])
    have e10 := h0 j₀ j₀ j₀ i₀ (by simp [hij₀]) (by simp [hij₀])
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

/-! ## The `Fin d` forms -/

section FinForms

variable {d : ℕ}

/-- **A matrix commuting with every unitary of `U(d)` is scalar**: `M = (tr M / d) • 1`
(`eq_smul_one_of_comm_unitaryι` at `ι = Fin d`; the hypothesis `0 < d` is not needed). -/
theorem eq_smul_one_of_comm_unitary (M : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ V : UG d, cj V M = M) (_hd : 0 < d) :
    M = (M.trace / d) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have := eq_smul_one_of_comm_unitaryι M h
  rwa [Fintype.card_fin] at this

/-- a matrix commuting with all `V ⊗ V`, `V ∈ U(d)`, is `x·1 + y·swapOp` (`eq_of_invariantι` at `ι = Fin d`) -/
theorem eq_of_invariant (T : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (h : ∀ V : UG d, ((V : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (V : Matrix (Fin d) (Fin d) ℂ)) * T *
      ((V : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (V : Matrix (Fin d) (Fin d) ℂ))ᴴ = T)
    (hd : 2 ≤ d) :
    ∃ x y : ℂ, T = x • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + y • swapOp :=
  eq_of_invariantι T h (by rwa [Fintype.card_fin])

end FinForms

end Rqc
