import PathGap.Qubit.FourScalar
import PathGap.Qubit.OpSystem
import PathGap.Qubit.PairRelations
import PathGap.Qubit.SiteTriangle
import RqcLean.Haar.Weingarten.CasimirSpread
import RqcLean.Matrix.PauliLabelWitt

/-!
# Four qubits: the bound on the pair defect

Let `v` be a vector of `Op 4 2 t` that is fixed by the Clifford layers and satisfies `casimir v = 4 C v`, `C ≠ 0`. The
file proves a lower bound for the pair defect `∑ F p F q`, over the ordered pairs of distinct commuting labels, at `v`.
It replaces Lemma 6.6 of Z. Dong and X. Fan, arXiv:2609.40164, with the Casimir eigenvalue in place of the irreducible
representation.

* `sum_adE_sq`: the sum of the squares of the commutators with all Pauli strings is `2 ^ n` times the Casimir operator;
* `sum_invariant`: the sum over all pairs of labels of an invariant function, in terms of the sums over the 16 strings
  `Z ^ b` and over the three strings of one site;
* `exists_joint_decomposition`: the joint spectral decomposition of a vector for two commuting symmetric operators;
* `localPair_of_eigen`: the joint eigenvalues of the operators of the site triangle on a component of `v`;
* `entry_sums`, `site_sums`, `label_sums`: the sums of `re ⟨X p v, Y q v⟩`, for `X`, `Y` the defects and the squared
  commutators, over the strings `Z ^ b`, over the strings of one site and over all strings;
* `moments`: the identities of `Moments` for a unit vector `v`;
* **`pairDefect_ge`**: either the pair defect is at least `252 ‖v‖ ^ 2` on the whole eigenspace, or it is at least
  `234 ‖v‖ ^ 2` and the products of three independent commuting defects vanish.
-/

open Matrix Rqc Rqc.PauliLabel Finset

noncomputable section

namespace PathGap.Qubit

/-! ## Sums of invariant functions of two labels -/

/-- The label of the string `Z ^ b`. -/
def zLab (b : Bits) : PauliLabel 4 := fun k => (0, b k)

/-- The labels of the strings `X`, `Y`, `Z` on the first site. -/
def siteLab (a : Fin 3) : PauliLabel 4 := Pi.single 0 (![(1, 0), (1, 1), (0, 1)] a)

theorem zLab_eq_zero_iff {b : Bits} : zLab b = 0 ↔ b = 0 := by
  constructor
  · intro h; funext k; exact congrArg Prod.snd (congrFun h k)
  · rintro rfl; rfl

theorem zLab_injective : Function.Injective zLab := fun _ _ h => funext fun k => congrArg Prod.snd (congrFun h k)

theorem sympl_zLab (b b' : Bits) : sympl (zLab b) (zLab b') = 0 := by simp [sympl, zLab]

theorem siteLab_ne_zero (a : Fin 3) : siteLab a ≠ 0 := by
  rw [siteLab, Ne, Pi.single_eq_zero_iff]; revert a; decide

theorem sympl_siteLab (a a' : Fin 3) : sympl (siteLab a) (siteLab a') = if a = a' then 0 else 1 := by
  rw [siteLab, siteLab, sympl_single_right, Pi.single_eq_same]; revert a a'; decide

theorem siteLab_two : siteLab 2 = zLab (Pi.single 0 1) := by
  funext k
  rcases eq_or_ne k 0 with rfl | hk
  · simp [siteLab, zLab]
  · simp [siteLab, zLab, hk, ← Prod.mk_zero_zero]

/-- The sum over all pairs of labels of a function that depends only on whether the labels vanish, are equal, or
anticommute. The three double sums run over all labels, the strings `Z ^ b`, and the strings of one site. -/
theorem sum_invariant {f : PauliLabel 4 → PauliLabel 4 → ℝ} (h1 : ∀ q, f 0 q = 0) (h2 : ∀ p, f p 0 = 0)
    (hf : ∀ v, IsLocal v → ∀ p q, f (transvection v p) (transvection v q) = f p q) :
    ∑ p, f p p = 17 * ∑ b, f (zLab b) (zLab b) ∧ ∑ p, f p p = 85 * ∑ a, f (siteLab a) (siteLab a) ∧
      ∑ p, ∑ q, f p q = 153 * ∑ b, ∑ b', f (zLab b) (zLab b') + 5440 * ∑ a, ∑ a', f (siteLab a) (siteLab a') -
        72 * ∑ p, f p p ∧
      (∑ p, ∑ q, if p ≠ q ∧ sympl p q = 0 then f p q else 0) =
        153 * (∑ b, ∑ b', f (zLab b) (zLab b') - ∑ b, f (zLab b) (zLab b)) := by
  classical
  obtain ⟨α, β, γ, hM⟩ := eq_combination_of_invariant (n := 4) (by norm_num) (Matrix.of fun p q => f p.1 q.1)
    fun v hv p q => hf v hv p.1 q.1
  have key : ∀ p q : PauliLabel 4, p ≠ 0 → q ≠ 0 →
      f p q = α * (if q = p then 1 else 0) + β * (if sympl p q = 1 then 1 else 0) + γ := fun p q hp hq => by
    have := congrFun (congrFun hM ⟨p, hp⟩) ⟨q, hq⟩
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, onesMat_apply, antiAdj_apply,
      Matrix.one_apply, Subtype.mk.injEq, mul_one] at this
    rw [this]; simp only [eq_comm (a := p)]
  have key2 : ∀ p q : PauliLabel 4, p ≠ 0 →
      f p q = α * (if q = p then 1 else 0) + β * (if sympl p q = 1 then 1 else 0) +
        γ * (1 - if q = 0 then 1 else 0) := fun p q hp => by
    by_cases hq : q = 0
    · subst hq; simp [h2, hp.symm]
    · rw [key p q hp hq]; simp [hq]
  have c256 : (Fintype.card (PauliLabel 4) : ℝ) = 256 := by rw [card_eq]; norm_num
  have cz : ∑ p : PauliLabel 4, (if p = 0 then (1 : ℝ) else 0) = 1 := by simp
  have row : ∀ p, ∑ q, f p q = (α + 128 * β + 255 * γ) * (1 - if p = 0 then 1 else 0) := fun p => by
    by_cases hp : p = 0
    · subst hp; simp [h1]
    · simp only [key2 p _ hp, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_ite_sympl hp, sum_ite_eq', mem_univ,
        ite_true, sum_const, card_univ, nsmul_eq_mul, c256, hp, ite_false]
      ring
  have diag : ∀ p, f p p = (α + γ) * (1 - if p = 0 then 1 else 0) := fun p => by
    by_cases hp : p = 0
    · subst hp; simp [h1]
    · rw [key p p hp hp]; simp [hp]
  have zdiag : ∀ b, f (zLab b) (zLab b) = (α + γ) * (1 - if b = 0 then 1 else 0) := fun b => by
    rw [diag]; simp only [zLab_eq_zero_iff]
  have zrow : ∀ b, ∑ b', f (zLab b) (zLab b') = (α + 15 * γ) * (1 - if b = 0 then 1 else 0) := fun b => by
    by_cases hb : b = 0
    · subst hb; simp [show zLab 0 = 0 from rfl, h1]
    · have hb' : zLab b ≠ 0 := fun h => hb (zLab_eq_zero_iff.mp h)
      simp only [key2 _ _ hb', sympl_zLab, zero_ne_one, ite_false, mul_zero, add_zero, zLab_eq_zero_iff,
        zLab_injective.eq_iff, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sum_const,
        card_univ, card_bits, nsmul_eq_mul, hb]
      push_cast; ring
  have srow : ∀ a a', f (siteLab a) (siteLab a') = α * (if a' = a then 1 else 0) + β * (if a = a' then 0 else 1) + γ :=
    fun a a' => by
      rw [key _ _ (siteLab_ne_zero a) (siteLab_ne_zero a'), sympl_siteLab]
      by_cases h : a = a'
      · subst h; simp
      · have h' : siteLab a' ≠ siteLab a := fun e => by
          have h3 := sympl_siteLab a a'
          rw [e, sympl_self, ite_eq_right h] at h3
          exact zero_ne_one h3
        simp [h, h', Ne.symm h]
  have sdiag : ∑ a, f (siteLab a) (siteLab a) = 3 * (α + γ) := by
    simp only [srow, ite_true, mul_zero, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have ssum : ∑ a, ∑ a', f (siteLab a) (siteLab a') = 3 * α + 6 * β + 9 * γ := by
    simp only [srow, Fin.sum_univ_three]
    simp
    ring
  have hD : ∑ p, f p p = 255 * (α + γ) := by
    simp only [diag, ← mul_sum, sum_sub_distrib, cz, sum_const, card_univ, nsmul_eq_mul, c256]; ring
  have hZ : ∑ b : Bits, (1 - if b = 0 then (1 : ℝ) else 0) = 15 := by
    simp only [sum_sub_distrib, sum_const, card_univ, card_bits, nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true]
    norm_num
  have hZd : ∑ b, f (zLab b) (zLab b) = 15 * (α + γ) := by simp only [zdiag, ← mul_sum, hZ]; ring
  have hZZ : ∑ b, ∑ b', f (zLab b) (zLab b') = 15 * (α + 15 * γ) := by simp only [zrow, ← mul_sum, hZ]; ring
  have hall : ∑ p, ∑ q, f p q = 255 * (α + 128 * β + 255 * γ) := by
    simp only [row, ← mul_sum, sum_sub_distrib, cz, sum_const, card_univ, nsmul_eq_mul, c256]; ring
  have hcomm : ∀ p, (∑ q, if p ≠ q ∧ sympl p q = 0 then f p q else 0) =
      126 * γ * (1 - if p = 0 then 1 else 0) := fun p => by
    by_cases hp : p = 0
    · subst hp; simp [h1]
    · have : ∀ q, (if p ≠ q ∧ sympl p q = 0 then f p q else 0) =
          γ * (1 - (if q = 0 then 1 else 0) - (if q = p then 1 else 0) - (if sympl p q = 1 then 1 else 0)) := by
        intro q
        by_cases hq : q = 0
        · subst hq; simp [h2, Ne.symm hp]
        by_cases hpq : q = p
        · subst hpq; simp [hq]
        · rcases zmod_two_cases (sympl p q) with h | h
          · rw [ite_eq_left ⟨Ne.symm hpq, h⟩, key p q hp hq]; simp [hq, hpq, h]
          · simp [hq, hpq, h]
      simp only [this, ← mul_sum, sum_sub_distrib, sum_ite_sympl hp, sum_ite_eq', mem_univ, ite_true, sum_const,
        card_univ, nsmul_eq_mul, c256, hp, ite_false]
      ring
  have hC : (∑ p, ∑ q, if p ≠ q ∧ sympl p q = 0 then f p q else 0) = 255 * 126 * γ := by
    simp only [hcomm, ← mul_sum, sum_sub_distrib, cz, sum_const, card_univ, nsmul_eq_mul, c256]; ring
  rw [hC, hall, hD, hZZ, hZd, ssum, sdiag]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-! ## The commutators with the Pauli strings -/

variable {n t : ℕ}

/-- `adE` as a linear map. -/
def adEL (t : ℕ) : Matrix (Reg n 2) (Reg n 2) ℂ →ₗ[ℂ] OpVec n t →ₗ[ℂ] OpVec n t where
  toFun := adE t
  map_add' M N := LinearMap.ext fun x => by
    obtain ⟨X, rfl⟩ := vecE.surjective x
    rw [LinearMap.add_apply, adE_vecE, adE_vecE, adE_vecE, Rqc.Weingarten.lieActι_add, ← map_add]
    congr 1; noncomm_ring
  map_smul' c M := adE_smul c M

theorem adEL_apply (M : Matrix (Reg n 2) (Reg n 2) ℂ) : adEL t M = adE t M := rfl

theorem adE_eq_sum (M : Matrix (Reg n 2) (Reg n 2) ℂ) (x : OpVec n t) :
    adE t M x = ∑ a, ∑ b, M a b • adE t (Matrix.single a b (1 : ℂ)) x := by
  have h : ∀ a b, Matrix.single a b (M a b) = M a b • Matrix.single a b (1 : ℂ) := fun a b => by simp
  conv_lhs => rw [Matrix.matrix_eq_sum_single M, ← adEL_apply]
  simp only [map_sum, LinearMap.sum_apply]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
    rw [h, map_smul, LinearMap.smul_apply, adEL_apply]

theorem adE_single_vecE (a b : Reg n 2) (X : Op n 2 t) :
    adE t (Matrix.single a b (1 : ℂ)) (vecE X) = vecE (Rqc.Weingarten.genAct a b X) := by
  rw [adE_vecE, Rqc.Weingarten.genAct_eq_commutator]

/-- The Casimir operator on vectorised operators. -/
def casE (n t : ℕ) : OpVec n t →ₗ[ℂ] OpVec n t := hsOp Rqc.Weingarten.casimirL

theorem casE_eq_sum (x : OpVec n t) :
    casE n t x = ∑ a, ∑ b, adE t (Matrix.single a b (1 : ℂ)) (adE t (Matrix.single b a (1 : ℂ)) x) := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  simp only [adE_single_vecE, ← map_sum]
  rw [casE, hsOp_vecE]
  rfl

theorem casE_isSymmetric : (casE n t).IsSymmetric := fun x y => by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  obtain ⟨Y, rfl⟩ := vecE.surjective y
  rw [casE, hsOp_vecE, hsOp_vecE, inner_vecE, inner_vecE]
  exact Rqc.Weingarten.trace_casimir_conjTranspose_mul X Y

/-- The Casimir operator commutes with every commutator. -/
theorem casE_adE (M : Matrix (Reg n 2) (Reg n 2) ℂ) (x : OpVec n t) : casE n t (adE t M x) = adE t M (casE n t x) := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  rw [adE_eq_sum, adE_eq_sum M (casE n t (vecE X))]
  simp only [map_sum, map_smul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [adE_single_vecE, casE, hsOp_vecE, hsOp_vecE, adE_single_vecE]
  exact congrArg (fun Y => M a b • vecE Y) (Rqc.Weingarten.casimir_genAct a b X)

theorem mem_casimirSpace_iff {L : ℝ} {x : OpVec n t} : x ∈ casimirSpace t L ↔ casE n t x = (L : ℂ) • x := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  rw [casimirSpace, casE, hsOp_vecE]
  refine (Submodule.mem_map_equiv _).trans ?_
  rw [LinearEquiv.symm_apply_apply, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero, ← map_smul, vecE.injective.eq_iff]

/-- The sum of the squares of the commutators with all Pauli strings is `2 ^ n` times the Casimir operator. -/
theorem sum_adE_sq (x : OpVec n t) :
    ∑ p : PauliLabel n, adE t (hPauli p) (adE t (hPauli p) x) = (2 : ℂ) ^ n • casE n t x := by
  have h1 : ∀ a b : Reg n 2, adE t (Matrix.single b a (1 : ℂ)) x =
      ((2 : ℂ) ^ n)⁻¹ • ∑ p : PauliLabel n, hPauli p a b • adE t (hPauli p) x := fun a b => by
    have h2 : ∀ p : PauliLabel n, (hPauli p * Matrix.single b a (1 : ℂ)).trace = hPauli p a b := fun p => by
      rw [Matrix.trace_mul_single]; simp
    conv_lhs => rw [eq_hPauli_expansion (Matrix.single b a (1 : ℂ)), ← adEL_apply]
    simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, h2, adEL_apply]
  have h3 : ∀ p : PauliLabel n, adE t (hPauli p) (adE t (hPauli p) x) =
      ∑ a, ∑ b, hPauli p a b • adE t (Matrix.single a b (1 : ℂ)) (adE t (hPauli p) x) := fun p => adE_eq_sum _ _
  have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [casE_eq_sum]
  simp only [h1, map_smul, map_sum]
  simp only [h3, ← smul_sum, smul_smul, mul_inv_cancel₀ h2n, one_smul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_comm

/-! ## The strings `Z ^ b` act diagonally on the entries -/

/-- An index in `Fin 2` as an element of `ZMod 2`. -/
def toBit (i : Fin 2) : ZMod 2 := i

/-- The basis states of four qubits as elements of `(ℤ/2)⁴`. -/
def toBits : Reg 4 2 ≃ Bits where
  toFun x k := toBit (x k)
  invFun y k := (y k : ZMod 2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem sitePauli_zero_left (c : ZMod 2) (i j : Fin 2) :
    sitePauli (0, c) i j = if i = j then ((sgn (c * toBit i) : ℝ) : ℂ) else 0 := by
  have h0 : toBit 0 = 0 := rfl
  have h1 : toBit 1 = 1 := rfl
  rcases zmod_two_cases c with rfl | rfl
  · rw [sitePauli_zero_zero]; fin_cases i <;> fin_cases j <;> simp
  · rw [sitePauli_zero_one]; fin_cases i <;> fin_cases j <;> simp [h0, h1, sgn]

theorem hPauli_zLab (b : Bits) :
    hPauli (zLab b) = Matrix.diagonal fun x : Reg 4 2 => ((chi b (toBits x) : ℝ) : ℂ) := by
  ext x y
  rw [hPauli_apply, Matrix.diagonal_apply]
  simp only [zLab, sitePauli_zero_left]
  rw [Finset.prod_ite_zero]
  simp only [mem_univ, forall_const, ← funext_iff]
  split_ifs with h
  · rw [chi, sgn_sum, Complex.ofReal_prod]
    rfl
  · rfl

/-- The eigenvalue of the commutator with `Z ^ b` on the entry `(I, J)`. -/
def entryFreq (i : (Fin t → Reg 4 2) × (Fin t → Reg 4 2)) (b : Bits) : ℝ :=
  freq (fun y => Rqc.Weingarten.weight i.1 i.2 (toBits.symm y)) b

theorem entryFreq_eq_sum (i : (Fin t → Reg 4 2) × (Fin t → Reg 4 2)) (b : Bits) :
    entryFreq i b = ∑ x, (Rqc.Weingarten.weight i.1 i.2 x : ℝ) * chi b (toBits x) := by
  rw [entryFreq, freq, ← Equiv.sum_comp toBits]
  simp only [Equiv.symm_apply_apply]

theorem adE_zLab_apply (b : Bits) (x : OpVec 4 t) (i : (Fin t → Reg 4 2) × (Fin t → Reg 4 2)) :
    adE t (hPauli (zLab b)) x i = (entryFreq i b : ℂ) * x i := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  rw [adE_eq_sum]
  simp only [adE_single_vecE, hPauli_zLab, Matrix.diagonal_apply, ite_smul, zero_smul, sum_ite_eq, mem_univ, ite_true,
    ← map_smul, ← map_sum]
  rw [vecE_apply, vecE_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, Rqc.Weingarten.genAct_self_apply, smul_eq_mul, entryFreq_eq_sum, Complex.ofReal_sum,
    sum_mul]
  exact sum_congr rfl fun a _ => by push_cast; ring

theorem entryFreq_eq (i : (Fin t → Reg 4 2) × (Fin t → Reg 4 2)) (b : Bits) :
    entryFreq i b = ∑ r, chi b (toBits (i.1 r)) - ∑ r, chi b (toBits (i.2 r)) := by
  have h : ∀ I : Fin t → Reg 4 2, ∑ x : Reg 4 2, (Rqc.Weingarten.slotCount I x : ℝ) * chi b (toBits x) =
      ∑ r, chi b (toBits (I r)) := by
    intro I
    simp only [Rqc.Weingarten.slotCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul, ite_mul,
      one_mul, zero_mul]
    rw [sum_comm]
    exact sum_congr rfl fun r _ => by simp
  rw [← h, ← h, ← sum_sub_distrib, entryFreq_eq_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Rqc.Weingarten.weight]; push_cast; ring

theorem quarter_zLab (b : Bits) : quarter (zLab b) =
    Matrix.diagonal fun x : Reg 4 2 => Complex.exp (Complex.I * (Real.pi / 4 * chi b (toBits x) : ℝ)) := by
  have hc : ((√2 / 2 : ℝ) : ℂ) = ((√2 : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Real.sqrt_div_self', one_div]
  ext x y
  rw [quarter, hPauli_zLab, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rcases chi_cases b (toBits x) with h1 | h1 <;> rw [h1]
    · rw [mul_one, Real.cos_pi_div_four, Real.sin_pi_div_four, hc, smul_eq_mul, smul_eq_mul, Complex.ofReal_one]
      ring
    · rw [mul_neg_one, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four,
        smul_eq_mul, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_neg, hc, Complex.ofReal_one]
      ring
  · simp

theorem tpowι_diagonal (d : Reg 4 2 → ℂ) :
    tpowι t (Matrix.diagonal d) = Matrix.diagonal fun I : Fin t → Reg 4 2 => ∏ r, d (I r) := by
  ext I J
  simp only [tpowι_apply, Matrix.diagonal_apply]
  rw [Finset.prod_ite_zero]
  simp only [mem_univ, forall_const, ← funext_iff]

/-- The quarter rotation about `Z ^ b` multiplies the entry `i` by `exp (i π a / 4)`, where `a = entryFreq i b`. -/
theorem quarter_zLab_apply (b : Bits) (x : OpVec 4 t) (i : (Fin t → Reg 4 2) × (Fin t → Reg 4 2)) :
    (opSystem 4 t).C (zLab b) x i = Complex.exp (Complex.I * (Real.pi / 4 * entryFreq i b : ℝ)) * x i := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  rw [opSystem_C_vecE, vecE_apply, vecE_apply, quarterConj_apply, quarter_zLab, tpowι_diagonal,
    Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have h : star (∏ r, Complex.exp (Complex.I * (Real.pi / 4 * chi b (toBits (i.2 r)) : ℝ))) =
      ∏ r, Complex.exp (-(Complex.I * (Real.pi / 4 * chi b (toBits (i.2 r)) : ℝ))) := by
    rw [star_prod]
    refine prod_congr rfl fun r _ => ?_
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [Pi.star_apply, h, ← Complex.exp_sum, ← Complex.exp_sum, mul_right_comm, ← Complex.exp_add, entryFreq_eq]
  congr 2
  rw [mul_sub, mul_sum, mul_sum, Complex.ofReal_sub, mul_sub, Complex.ofReal_sum, Complex.ofReal_sum, mul_sum, mul_sum,
    sum_neg_distrib, sub_eq_add_neg]

/-- The projection onto an eigenspace of a diagonal operator. -/
theorem eigProjL_diag_apply {ι : Type*} [Fintype ι] {A : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι} {a : ι → ℝ}
    (hA : ∀ x i, A x i = (a i : ℂ) * x i) (μ : ℝ) (x : EuclideanSpace ℂ ι) (i : ι) :
    eigProjL A μ x i = if a i = μ then x i else 0 := by
  classical
  set y : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i => if a i = μ then x i else 0 with hy
  have h1 : A y = (μ : ℂ) • y := by
    ext i
    rw [hA, PiLp.smul_apply, smul_eq_mul]
    simp only [hy]
    split_ifs with h
    · rw [h]
    · simp
  have h2 : eigProjL A μ x = y := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Module.End.mem_eigenspace_iff.mpr h1) fun w hw => ?_
    have hw' := Module.End.mem_eigenspace_iff.mp hw
    rw [PiLp.inner_apply]
    refine sum_eq_zero fun i _ => ?_
    have h3 : (a i : ℂ) * w i = (μ : ℂ) * w i := by rw [← hA, hw']; rfl
    by_cases h : a i = μ
    · simp [hy, h]
    · have h4 : w i = 0 := by
        have : ((a i : ℂ) - μ) * w i = 0 := by rw [sub_mul, h3, sub_self]
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (by exact_mod_cast h))
      simp [h4]
  rw [h2]

theorem defectL_eq_sub (p : PauliLabel n) (x : OpVec n t) :
    defectL t p x = x - eigProjL (adE t (hPauli p)) 0 x := by rw [defectL_apply, fixProj_axisE_eq_eigProjL]

theorem defectL_zLab_apply (b : Bits) (x : OpVec 4 t) (i : (Fin t → Reg 4 2) × (Fin t → Reg 4 2)) :
    defectL t (zLab b) x i = if entryFreq i b = 0 then 0 else x i := by
  rw [defectL_eq_sub, PiLp.sub_apply, eigProjL_diag_apply (adE_zLab_apply b)]
  split_ifs <;> simp

/-- If `exp (i π a / 4) z = z` with `z ≠ 0`, then `a` is a multiple of `8`. -/
theorem exists_eq_eight_mul {a : ℝ} {z : ℂ} (hz : z ≠ 0) (h : Complex.exp (Complex.I * (Real.pi / 4 * a : ℝ)) * z = z) :
    ∃ m : ℤ, a = 8 * m := by
  have h1 : Complex.exp (Complex.I * (Real.pi / 4 * a : ℝ)) = 1 := mul_right_cancel₀ hz (by rw [h, one_mul])
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
  refine ⟨m, ?_⟩
  have h2 : ((Real.pi / 4 * a : ℝ) : ℂ) = ((m * (2 * Real.pi) : ℝ) : ℂ) := by
    refine mul_left_cancel₀ Complex.I_ne_zero ?_
    rw [hm]; push_cast; ring
  have h3 : Real.pi / 4 * a = m * (2 * Real.pi) := by exact_mod_cast h2
  have h4 : Real.pi * (a - 8 * m) = 0 := by linarith
  linarith [(mul_eq_zero.mp h4).resolve_left Real.pi_ne_zero]

/-- The weight of an entry, as a function on `(ℤ/2)⁴`. -/
def entryWeight (i : (Fin t → Reg 4 2) × (Fin t → Reg 4 2)) (y : Bits) : ℤ :=
  Rqc.Weingarten.weight i.1 i.2 (toBits.symm y)

theorem sum_entryWeight (i : (Fin t → Reg 4 2) × (Fin t → Reg 4 2)) : ∑ y, entryWeight i y = 0 := by
  simp only [entryWeight]
  rw [Equiv.sum_comp toBits.symm fun x => Rqc.Weingarten.weight i.1 i.2 x]
  simp only [Rqc.Weingarten.weight, sum_sub_distrib, ← Nat.cast_sum, Rqc.Weingarten.sum_slotCount, sub_self]

/-- The weight bound of the Casimir operator for a nonzero entry of an eigenvector. -/
theorem entry_spread {L : ℝ} {x : OpVec 4 t} (hx : casE 4 t x = (L : ℂ) • x) {i : (Fin t → Reg 4 2) × (Fin t → Reg 4 2)}
    (hi : x i ≠ 0) :
    ∑ a, (entryWeight i a : ℝ) ^ 2 + (∑ a, ∑ b, |(entryWeight i a : ℝ) - entryWeight i b|) / 2 ≤ L := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  rw [casE, hsOp_vecE, ← map_smul, vecE.injective.eq_iff] at hx
  have h := Rqc.Weingarten.le_casimir_of_weight (X := X) hx (I := i.1) (J := i.2) hi
  simp only [entryWeight]
  rw [Equiv.sum_comp toBits.symm fun x => (Rqc.Weingarten.weight i.1 i.2 x : ℝ) ^ 2,
    Equiv.sum_comp toBits.symm fun x => ∑ b, |(Rqc.Weingarten.weight i.1 i.2 x : ℝ) -
      Rqc.Weingarten.weight i.1 i.2 (toBits.symm b)|]
  have h2 : ∀ x : Reg 4 2,
      ∑ b, |(Rqc.Weingarten.weight i.1 i.2 x : ℝ) - Rqc.Weingarten.weight i.1 i.2 (toBits.symm b)| =
      ∑ y, |(Rqc.Weingarten.weight i.1 i.2 x : ℝ) - Rqc.Weingarten.weight i.1 i.2 y| := fun x =>
    Equiv.sum_comp toBits.symm fun y => |(Rqc.Weingarten.weight i.1 i.2 x : ℝ) - Rqc.Weingarten.weight i.1 i.2 y|
  simp only [h2]
  exact h

theorem exists_entry_ne_zero {x : OpVec n t} (hx : x ≠ 0) : ∃ i, x i ≠ 0 := by
  by_contra h
  push Not at h
  exact hx (by ext i; exact h i)

/-- A vector of spin weight `2 j` for a string `Z ^ b` has a Casimir eigenvalue of at least `16 j + j ^ 2 / 4`. -/
theorem spin_le_casimir {C : ℝ} {j : ℕ} {b : Bits} (hb : b ≠ 0) {w : OpVec 4 t} (hw : w ≠ 0)
    (hC : casE 4 t w = ((4 * C : ℝ) : ℂ) • w) (hj : adE t (hPauli (zLab b)) w = ((2 * j : ℝ) : ℂ) • w) :
    16 * (j : ℝ) + j ^ 2 / 4 ≤ 4 * C := by
  obtain ⟨i, hi⟩ := exists_entry_ne_zero hw
  have h1 := entry_spread hC hi
  have h2 : entryFreq i b = 2 * j := by
    have h3 := adE_zLab_apply b w i
    rw [hj, PiLp.smul_apply, smul_eq_mul] at h3
    exact Complex.ofReal_injective (mul_right_cancel₀ hi h3).symm
  have h3 := sixteen_mul_abs_freq_le (entryWeight i) hb
  have h4 := freq_sq_le (entryWeight i) b
  have h5 : freq (entryWeight i) b = 2 * j := h2
  rw [h5, abs_of_nonneg (by positivity)] at h3
  rw [h5] at h4
  linarith

/-! ## Quarter rotations -/

/-- The quarter rotations permute the commutators with the Pauli strings up to sign. -/
theorem exists_sign_C_adE (r p : PauliLabel n) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ x : OpVec n t,
    (opSystem n t).C r (adE t (hPauli p) x) =
      (ε : ℂ) • adE t (hPauli (transvection r p)) ((opSystem n t).C r x) := by
  have hU := conjTranspose_mul_self_of_mem_unitaryGroup (tpowι_quarter_mem_unitaryGroup (n := n) (t := t) r)
  have key : ∀ x : OpVec n t, (opSystem n t).C r (adE t (hPauli p) x) =
      adE t (quarter r * hPauli p * (quarter r)ᴴ) ((opSystem n t).C r x) := fun x => by
    obtain ⟨X, rfl⟩ := vecE.surjective x
    have hmul : ∀ A B : Op n 2 t, quarterConj t r (A * B) = quarterConj t r A * quarterConj t r B := fun A B => by
      simp only [quarterConj_apply]
      calc _ = tpowι t (quarter r) * A * 1 * B * (tpowι t (quarter r))ᴴ := by
            rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [← hU]; simp only [Matrix.mul_assoc]
    rw [adE_vecE, opSystem_C_vecE, opSystem_C_vecE, adE_vecE, map_sub, hmul, hmul,
      quarterConj_apply r (Rqc.Weingarten.lieActι t _),
      Rqc.Weingarten.conj_lieActι t (quarter_mem_unitaryGroup r)]
  rcases quarter_conj_hPauli r p with h | h
  · exact ⟨1, Or.inl rfl, fun x => by rw [key, h, Complex.ofReal_one, one_smul]⟩
  · refine ⟨-1, Or.inr rfl, fun x => ?_⟩
    rw [key, h, ← neg_one_smul ℂ (hPauli (transvection r p)), adE_smul, LinearMap.smul_apply, Complex.ofReal_neg,
      Complex.ofReal_one]

theorem C_adE_sq (r p : PauliLabel n) (x : OpVec n t) :
    (opSystem n t).C r (adE t (hPauli p) (adE t (hPauli p) x)) =
      adE t (hPauli (transvection r p)) (adE t (hPauli (transvection r p)) ((opSystem n t).C r x)) := by
  obtain ⟨ε, hε, h⟩ := exists_sign_C_adE (t := t) r p
  rw [h, h, map_smul, smul_smul]
  rcases hε with rfl | rfl <;> simp

theorem C_injective (r : PauliLabel n) : Function.Injective ((opSystem n t).C r) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h := (opSystem n t).inner_C r x x
  rw [hx, inner_zero_left] at h
  exact inner_self_eq_zero.1 h.symm

/-- If `x` is fixed by the quarter rotations about `r` and `p`, it is fixed by the one about `transvection r p`. -/
theorem C_transvection_eq_self {r p : PauliLabel n} {x : OpVec n t} (hr : (opSystem n t).C r x = x)
    (hp : (opSystem n t).C p x = x) : (opSystem n t).C (transvection r p) x = x := by
  obtain ⟨X, rfl⟩ := vecE.surjective x
  rw [opSystem_C_vecE, vecE.injective.eq_iff] at hr hp ⊢
  have hUr := conjTranspose_mul_self_of_mem_unitaryGroup (tpowι_quarter_mem_unitaryGroup (n := n) (t := t) r)
  set p' := transvection r p with hp'
  have hUp := conjTranspose_mul_self_of_mem_unitaryGroup (tpowι_quarter_mem_unitaryGroup (n := n) (t := t) p')
  have hUp' := mul_eq_one_comm.mp hUp
  have hq : quarter r * quarter p * (quarter r)ᴴ = quarter p' ∨
      quarter r * quarter p * (quarter r)ᴴ = (quarter p')ᴴ := by
    have h1 : quarter r * (quarter r)ᴴ = 1 :=
      mul_eq_one_comm.mp (conjTranspose_mul_self_of_mem_unitaryGroup (quarter_mem_unitaryGroup r))
    have h2 : quarter r * quarter p * (quarter r)ᴴ =
        ((√2 : ℝ) : ℂ)⁻¹ • (1 + Complex.I • (quarter r * hPauli p * (quarter r)ᴴ)) := by
      conv_lhs => rw [quarter.eq_1 p]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h1, Matrix.mul_smul,
        Matrix.smul_mul]
    rw [h2, conjTranspose_quarter p']
    rcases quarter_conj_hPauli r p with h | h <;> rw [h]
    · exact Or.inl rfl
    · right; rw [smul_neg, sub_eq_add_neg]
  rw [quarterConj_apply] at hr hp ⊢
  have hr' : (tpowι t (quarter r))ᴴ * X * tpowι t (quarter r) = X := by
    conv_lhs => rw [← hr]
    calc _ = ((tpowι t (quarter r))ᴴ * tpowι t (quarter r)) * X *
          ((tpowι t (quarter r))ᴴ * tpowι t (quarter r)) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
  have h3 : tpowι t (quarter r * quarter p * (quarter r)ᴴ) * X * (tpowι t (quarter r * quarter p * (quarter r)ᴴ))ᴴ =
      X := by
    rw [tpowι_mul, tpowι_mul, ← conjTranspose_tpowι, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    calc _ = tpowι t (quarter r) * (tpowι t (quarter p) * ((tpowι t (quarter r))ᴴ * X * tpowι t (quarter r)) *
          (tpowι t (quarter p))ᴴ) * (tpowι t (quarter r))ᴴ := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hr', hp, hr]
  rcases hq with h | h
  · rwa [h] at h3
  · rw [h, ← conjTranspose_tpowι, Matrix.conjTranspose_conjTranspose] at h3
    conv_lhs => rw [← h3]
    calc _ = (tpowι t (quarter p') * (tpowι t (quarter p'))ᴴ) * X *
          (tpowι t (quarter p') * (tpowι t (quarter p'))ᴴ) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hUp', Matrix.one_mul, Matrix.mul_one]

/-- A vector fixed by both Clifford layers is fixed by the quarter rotation about every label. -/
theorem C_eq_self_of_mem_cliffAll (hn : 2 ≤ n) {x : OpVec n t} (hx : x ∈ (opSystem n t).cliffAll) (p : PauliLabel n) :
    (opSystem n t).C p x = x := by
  rw [PauliSystem.mem_cliffAll_iff] at hx
  rcases eq_or_ne p 0 with rfl | hp
  · exact (opSystem n t).C_of_F 0 x (PauliSystem.F_zero_apply _ x)
  have key : ∀ g ∈ pathGroup n, ∀ q, (opSystem n t).C q x = x → (opSystem n t).C (g q) x = x := by
    intro g hg
    induction hg using Subgroup.closure_induction'' with
    | one => exact fun q hq => hq
    | mem g h =>
      obtain ⟨r, hr, rfl⟩ := h
      exact fun q hq => C_transvection_eq_self (hx r hr) hq
    | inv_mem g h =>
      obtain ⟨r, hr, rfl⟩ := h
      exact fun q hq => C_transvection_eq_self (hx r hr) hq
    | mul g g' _ _ ih ih' => exact fun q hq => ih _ (ih' q hq)
  set i₀ : Fin n := ⟨0, by omega⟩
  set q₀ : PauliLabel n := Pi.single i₀ (1, 0)
  have hq₀ : q₀ ≠ 0 := by rw [Ne, Pi.single_eq_zero_iff]; decide
  obtain ⟨g, hg, rfl⟩ := exists_pathGroup_map hn hq₀ hp
  exact key g hg q₀ (hx q₀ ⟨i₀, ⟨1, by omega⟩, rfl, fun k hk _ => Pi.single_eq_of_ne hk _⟩)

/-! ## Joint spectral decomposition -/

section Joint

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem exists_finset_eigProjL (A : V →ₗ[ℂ] V) : ∃ s : Finset ℝ, ∀ μ, μ ∉ s → ∀ x, eigProjL A μ x = 0 := by
  have hfin : (Complex.ofReal ⁻¹' {μ : ℂ | Module.End.HasEigenvalue A μ}).Finite :=
    (Module.End.finite_hasEigenvalue A).preimage Complex.ofReal_injective.injOn
  refine ⟨hfin.toFinset, fun μ hμ x => ?_⟩
  by_contra hne
  exact hμ (hfin.mem_toFinset.mpr (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (apply_eigProjL A μ x), hne⟩))

/-- The joint spectral decomposition of a vector for two commuting symmetric operators. The components are
`E_B (i.2) (E_A (i.1) v)`, where `E_A μ` is the projection onto the eigenspace of `A` for `μ`. -/
theorem exists_joint_decomposition {A B : V →ₗ[ℂ] V} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hAB : ∀ x, A (B x) = B (A x)) (v : V) : ∃ s : Finset (ℝ × ℝ), ∃ y : s → V,
      (∀ i, y i = eigProjL B i.1.2 (eigProjL A i.1.1 v)) ∧ (∀ i, A (y i) = (i.1.1 : ℂ) • y i) ∧
      (∀ i, B (y i) = (i.1.2 : ℂ) • y i) ∧ v = ∑ i, y i ∧ ∀ i j, i ≠ j → inner ℂ (y i) (y j) = 0 := by
  obtain ⟨sA, hsA⟩ := exists_finset_eigProjL A
  obtain ⟨sB, hsB⟩ := exists_finset_eigProjL B
  have h1 : ∀ i : ℝ × ℝ, A (eigProjL B i.2 (eigProjL A i.1 v)) = (i.1 : ℂ) • eigProjL B i.2 (eigProjL A i.1 v) := by
    intro i
    rw [← eigProjL_comm hA (fun x => (hAB x).symm), apply_eigProjL, map_smul]
  have h2 : ∀ i : ℝ × ℝ, B (eigProjL B i.2 (eigProjL A i.1 v)) = (i.2 : ℂ) • eigProjL B i.2 (eigProjL A i.1 v) := fun i =>
    apply_eigProjL _ _ _
  refine ⟨sA ×ˢ sB, fun i => eigProjL B i.1.2 (eigProjL A i.1.1 v), fun _ => rfl, fun i => h1 i.1, fun i => h2 i.1, ?_,
    fun i j hij => ?_⟩
  · rw [Finset.sum_coe_sort (sA ×ˢ sB) fun i => eigProjL B i.2 (eigProjL A i.1 v), sum_product]
    conv_lhs => rw [eq_sum_eigProjL hA v sA fun μ hμ => hsA μ hμ v]
    exact sum_congr rfl fun μ _ => eq_sum_eigProjL hB _ sB fun ν hν => hsB ν hν _
  · by_cases h : i.1.1 = j.1.1
    · have h' : i.1.2 ≠ j.1.2 := fun h' => hij (Subtype.ext (Prod.ext h h'))
      exact inner_eq_zero_of_eigen hB h' (h2 i.1) (h2 j.1)
    · exact inner_eq_zero_of_eigen hA h (h1 i.1) (h1 j.1)

omit [FiniteDimensional ℂ V] in
theorem re_inner_sum_of_orthogonal {κ : Type*} [Fintype κ] {y : κ → V} (hy : ∀ i j, i ≠ j → inner ℂ (y i) (y j) = 0)
    (a b : κ → ℝ) : (inner ℂ (∑ i, (a i : ℂ) • y i) (∑ i, (b i : ℂ) • y i)).re = ∑ i, ‖y i‖ ^ 2 * (a i * b i) := by
  classical
  rw [sum_inner, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum, sum_eq_single i (fun j _ hj => by rw [inner_smul_left, inner_smul_right, hy i j hj.symm]; simp)
    (by simp), inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
  have : (a i : ℂ) * ((b i : ℂ) * ((‖y i‖ : ℝ) : ℂ) ^ 2) = ((‖y i‖ ^ 2 * (a i * b i) : ℝ) : ℂ) := by push_cast; ring
  exact (congrArg Complex.re this).trans (Complex.ofReal_re _)

omit [FiniteDimensional ℂ V] in
theorem sum_sum_re_inner {ι : Type*} [Fintype ι] (e e' : ι → V) :
    ∑ a, ∑ b, (inner ℂ (e a) (e' b)).re = (inner ℂ (∑ a, e a) (∑ b, e' b)).re := by
  rw [sum_inner, Complex.re_sum]
  exact sum_congr rfl fun a _ => by rw [inner_sum, Complex.re_sum]

end Joint

theorem re_inner_of_mul {ι : Type*} [Fintype ι] {v x y : EuclideanSpace ℂ ι} {a b : ι → ℝ}
    (hx : ∀ i, x i = (a i : ℂ) * v i) (hy : ∀ i, y i = (b i : ℂ) * v i) :
    (inner ℂ x y).re = ∑ i, ‖v i‖ ^ 2 * (a i * b i) := by
  rw [PiLp.inner_apply, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : inner ℂ (x i) (y i) = ((‖v i‖ ^ 2 * (a i * b i) : ℝ) : ℂ) := by
    rw [hx, hy, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    push_cast
    rw [← Complex.mul_conj']
    ring
  rw [h, Complex.ofReal_re]

/-! ## The site triangle -/

/-- The commutators with the strings `X`, `Y`, `Z` on the first site. -/
def siteAd (t : ℕ) (a : Fin 3) : OpVec 4 t →ₗ[ℂ] OpVec 4 t := adE t (hPauli (siteLab a))

/-- The exchange of the two labels other than `r`. -/
def siteSwap (r : Fin 3) : Equiv.Perm (Fin 3) := ![Equiv.swap 1 2, Equiv.swap 0 2, Equiv.swap 0 1] r

theorem siteSwap_self (r : Fin 3) : siteSwap r r = r := by revert r; decide

theorem transvection_siteLab (r a : Fin 3) : transvection (siteLab r) (siteLab a) = siteLab (siteSwap r a) := by
  revert r a; decide +kernel

theorem spinTriple_siteAd : SpinTriple (siteAd t 0) (siteAd t 1) (siteAd t 2) := by
  have h := spinTriple_adE (t := t) (p := siteLab 0) (q := siteLab 1) (by rw [sympl_siteLab]; decide)
  have h1 : -Complex.I • (hPauli (siteLab 0) * hPauli (siteLab 1)) = hPauli (siteLab 2) := by
    have h2 : pauliPhase (siteLab 0) (siteLab 1) = Complex.I := by
      rw [pauliPhase, Fin.prod_univ_four]
      simp [siteLab, sitePhase]
    have h3 : siteLab 0 + siteLab 1 = siteLab 2 := by decide +kernel
    rw [hPauli_mul, h2, h3, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rwa [h1] at h

theorem casimir_siteAd (x : OpVec 4 t) :
    Rqc.casimir (siteAd t 0) (siteAd t 1) (siteAd t 2) x = ∑ a, siteAd t a (siteAd t a x) := by
  rw [Rqc.casimir_apply, Fin.sum_univ_three]

theorem spinTriangle_siteAd (x : OpVec 4 t) :
    spinTriangle (siteAd t 0) (siteAd t 1) (siteAd t 2) x = ∑ a, defectL t (siteLab a) x := by
  simp only [Fin.sum_univ_three, defectL_eq_sub, spinTriangle, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.id_apply]
  rfl

/-- The quarter rotations intertwine the projections onto eigenspaces. -/
theorem eigProjL_C {r : PauliLabel n} {A A' : OpVec n t →ₗ[ℂ] OpVec n t}
    (h : ∀ x, (opSystem n t).C r (A x) = A' ((opSystem n t).C r x)) (μ : ℝ) (x : OpVec n t) :
    eigProjL A' μ ((opSystem n t).C r x) = (opSystem n t).C r (eigProjL A μ x) :=
  fixProj_map_isometry ((opSystem n t).inner_C r) (K := Module.End.eigenspace A (μ : ℂ))
    (K' := Module.End.eigenspace A' (μ : ℂ)) (fun x => by
      rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff, ← h, ← map_smul, (C_injective r).eq_iff]) x

theorem C_eigProjL_zero (r p : PauliLabel n) (x : OpVec n t) :
    (opSystem n t).C r (eigProjL (adE t (hPauli p)) 0 x) =
      eigProjL (adE t (hPauli (transvection r p))) 0 ((opSystem n t).C r x) := by
  have h := (opSystem n t).cov r p x
  rw [opSystem_F, opSystem_F, defectL_eq_sub, defectL_eq_sub, map_sub] at h
  exact sub_right_injective h

theorem C_siteAd_eigProjL (r a : Fin 3) (x : OpVec 4 t) : (opSystem 4 t).C (siteLab r) (eigProjL (siteAd t a) 0 x) =
    eigProjL (siteAd t (siteSwap r a)) 0 ((opSystem 4 t).C (siteLab r) x) := by
  rw [siteAd, C_eigProjL_zero, transvection_siteLab, siteAd]

theorem C_casimir_siteAd (r : Fin 3) (x : OpVec 4 t) :
    (opSystem 4 t).C (siteLab r) (Rqc.casimir (siteAd t 0) (siteAd t 1) (siteAd t 2) x) =
      Rqc.casimir (siteAd t 0) (siteAd t 1) (siteAd t 2) ((opSystem 4 t).C (siteLab r) x) := by
  rw [casimir_siteAd, casimir_siteAd, map_sum]
  conv_rhs => rw [← Equiv.sum_comp (siteSwap r)]
  refine sum_congr rfl fun a _ => ?_
  rw [siteAd, C_adE_sq, transvection_siteLab, siteAd]

theorem C_spinTriangle_siteAd (r : Fin 3) (x : OpVec 4 t) :
    (opSystem 4 t).C (siteLab r) (spinTriangle (siteAd t 0) (siteAd t 1) (siteAd t 2) x) =
      spinTriangle (siteAd t 0) (siteAd t 1) (siteAd t 2) ((opSystem 4 t).C (siteLab r) x) := by
  rw [spinTriangle_siteAd, spinTriangle_siteAd, map_sum]
  conv_rhs => rw [← Equiv.sum_comp (siteSwap r)]
  refine sum_congr rfl fun a _ => ?_
  have h := (opSystem 4 t).cov (siteLab r) (siteLab a) x
  rwa [opSystem_F, opSystem_F, transvection_siteLab] at h

/-- If all weights of `y` for the string `transvection r p` are multiples of `8` and `y` is fixed by the quarter
rotation about `r`, then all its weights for `p` are multiples of `8`. -/
theorem weights_of_transvection {r p : PauliLabel n} {y : OpVec n t} (hy : (opSystem n t).C r y = y)
    (h : ∀ μ, eigProjL (adE t (hPauli (transvection r p))) μ y ≠ 0 → ∃ m : ℤ, μ = 8 * m) (μ : ℝ)
    (hμ : eigProjL (adE t (hPauli p)) μ y ≠ 0) : ∃ m : ℤ, μ = 8 * m := by
  obtain ⟨ε, hε, hC⟩ := exists_sign_C_adE (t := t) r p
  set w := eigProjL (adE t (hPauli p)) μ y with hw
  have h1 : adE t (hPauli (transvection r p)) ((opSystem n t).C r w) = ((ε * μ : ℝ) : ℂ) • (opSystem n t).C r w := by
    have h2 := hC w
    rw [hw, apply_eigProjL, ← hw, map_smul] at h2
    have h3 : (ε : ℂ) * ε = 1 := by rcases hε with rfl | rfl <;> simp
    rw [Complex.ofReal_mul, ← smul_smul, h2, smul_smul, h3, one_smul]
  have h4 : eigProjL (adE t (hPauli (transvection r p))) (ε * μ) y ≠ 0 := fun h0 => hμ (by
    have h5 := inner_eigProjL_right h1 y
    rw [h0, inner_zero_right] at h5
    rw [← hy, (opSystem n t).inner_C] at h5
    rw [← inner_self_eq_zero (𝕜 := ℂ), hw, inner_eigProjL_right (apply_eigProjL _ _ _)]
    exact h5.symm)
  obtain ⟨m, hm⟩ := h _ h4
  rcases hε with rfl | rfl
  · exact ⟨m, by linarith⟩
  · exact ⟨-m, by push_cast; linarith⟩

/-- The weights of a vector fixed by the quarter rotation about `Z ^ b` are multiples of `8`. -/
theorem weights_zLab {b : Bits} {y : OpVec 4 t} (hy : (opSystem 4 t).C (zLab b) y = y) (μ : ℝ)
    (hμ : eigProjL (adE t (hPauli (zLab b))) μ y ≠ 0) : ∃ m : ℤ, μ = 8 * m := by
  obtain ⟨i, hi⟩ := exists_entry_ne_zero hμ
  rw [eigProjL_diag_apply (adE_zLab_apply b)] at hi
  split_ifs at hi with h
  · rw [← h]
    exact exists_eq_eight_mul hi (by rw [← quarter_zLab_apply, hy])
  · exact absurd rfl hi

/-- **The joint eigenvalues of the site triangle.** Let `y ≠ 0` be fixed by the quarter rotations about the strings of
the first site, with Casimir eigenvalue `4 C`. If `y` is an eigenvector of the two operators of the site triangle, with
the eigenvalues `l` and `x`, then `(l / 64, x)` is one of the pairs of `LocalPair C`. -/
theorem localPair_of_eigen {C l x : ℝ} {y : OpVec 4 t} (hy : y ≠ 0) (hfix : ∀ a, (opSystem 4 t).C (siteLab a) y = y)
    (hC : casE 4 t y = ((4 * C : ℝ) : ℂ) • y)
    (hl : Rqc.casimir (siteAd t 0) (siteAd t 1) (siteAd t 2) y = (l : ℂ) • y)
    (hx : spinTriangle (siteAd t 0) (siteAd t 1) (siteAd t 2) y = (x : ℂ) • y) : LocalPair C (l / 64) x := by
  have hT := spinTriple_siteAd (t := t)
  have hE : ∀ r a b, siteSwap r a = b →
      eigProjL (siteAd t b) 0 y = (opSystem 4 t).C (siteLab r) (eigProjL (siteAd t a) 0 y) := fun r a b hab => by
    rw [C_siteAd_eigProjL, hfix, hab]
  have hEE : ∀ r a b, siteSwap r a = b →
      eigProjL (siteAd t r) 0 (eigProjL (siteAd t a) 0 y) = eigProjL (siteAd t r) 0 (eigProjL (siteAd t b) 0 y) := by
    intro r a b hab
    rw [hE r a b hab]
    have h1 := C_siteAd_eigProjL r r (eigProjL (siteAd t a) 0 y)
    rw [siteSwap_self] at h1
    rw [← h1]
    refine ((opSystem 4 t).C_of_F _ _ ?_).symm
    rw [opSystem_F, defectL_eq_sub, sub_eq_zero]
    exact (eigProjL_eq_self (apply_eigProjL _ _ _)).symm
  have hz : ∀ r a b, siteSwap r a = b → eigProjL (siteAd t a) 0 y = 0 → eigProjL (siteAd t b) 0 y = 0 :=
    fun r a b hab h0 => by rw [hE r a b hab, h0, map_zero]
  have w₃ : ∀ μ, eigProjL (siteAd t 2) μ y ≠ 0 → ∃ m : ℤ, μ = 8 * m := by
    have h2 := hfix 2
    rw [siteLab_two] at h2
    rw [siteAd, siteLab_two]
    exact weights_zLab h2
  have w₁ : ∀ μ, eigProjL (siteAd t 0) μ y ≠ 0 → ∃ m : ℤ, μ = 8 * m :=
    weights_of_transvection (hfix 1) (by rw [transvection_siteLab]; exact w₃)
  have w₂ : ∀ μ, eigProjL (siteAd t 1) μ y ≠ 0 → ∃ m : ℤ, μ = 8 * m :=
    weights_of_transvection (hfix 0) (by rw [transvection_siteLab]; exact w₃)
  have w₄ : ∀ μ, eigProjL (siteAd t 2) μ (eigProjL (siteAd t 0) 0 y) ≠ 0 → ∃ m : ℤ, μ = 4 * m := fun μ hμ => by
    obtain ⟨i, hi⟩ := exists_entry_ne_zero hμ
    have hC2 : (opSystem 4 t).C (siteLab 2) ((opSystem 4 t).C (siteLab 2) (eigProjL (siteAd t 0) 0 y)) =
        eigProjL (siteAd t 0) 0 y := by rw [← hE 2 0 1 (by decide), ← hE 2 1 0 (by decide)]
    set w := eigProjL (siteAd t 0) 0 y
    rw [siteAd, siteLab_two, eigProjL_diag_apply (adE_zLab_apply _)] at hi
    split_ifs at hi with h
    · have h3 := congrArg (fun z : OpVec 4 t => z i) hC2
      simp only [siteLab_two, quarter_zLab_apply, ← mul_assoc, ← Complex.exp_add] at h3
      obtain ⟨m, hm⟩ := exists_eq_eight_mul (a := 2 * μ) hi (by
        refine Eq.trans ?_ h3
        rw [← h]; congr 2; push_cast; ring)
      exact ⟨m, by linarith⟩
    · exact absurd rfl hi
  obtain ⟨j, hj, ⟨k, μ, hk, hk'⟩, hcases⟩ := site_eigen hT hy hl hx w₁ w₂ w₃ (hEE 0 1 2 (by decide))
    (hEE 1 0 2 (by decide)) (hEE 2 1 0 (by decide)) (hz 2 0 1 (by decide)) (hz 2 1 0 (by decide))
    (hz 1 0 2 (by decide)) w₄
  refine ⟨j, by rw [hj]; ring, ?_, ?_⟩
  · have hcomm : ∀ (a : Fin 3) (z : OpVec 4 t), casE 4 t (siteAd t a z) = siteAd t a (casE 4 t z) :=
      fun a z => casE_adE _ z
    have h0 : casE 4 t (eigProjL (siteAd t 2) μ y) = ((4 * C : ℝ) : ℂ) • eigProjL (siteAd t 2) μ y := by
      rw [← eigProjL_comm casE_isSymmetric (fun z => (hcomm 2 z).symm), hC, map_smul]
    have hpow : ∀ k : ℕ, casE 4 t (((siteAd t 0 + Complex.I • siteAd t 1) ^ k) (eigProjL (siteAd t 2) μ y)) =
        ((4 * C : ℝ) : ℂ) • ((siteAd t 0 + Complex.I • siteAd t 1) ^ k) (eigProjL (siteAd t 2) μ y) := fun k => by
      induction k with
      | zero => simpa using h0
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply]
        generalize ((siteAd t 0 + Complex.I • siteAd t 1) ^ k) (eigProjL (siteAd t 2) μ y) = z at ih
        rw [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, hcomm, hcomm, ih]
        simp only [map_smul, smul_add]
        rw [smul_comm Complex.I]
    rw [siteAd.eq_1 t 2, siteLab_two] at hk'
    refine spin_le_casimir (b := Pi.single 0 1) (by rw [Ne, Pi.single_eq_zero_iff]; decide) hk ?_ ?_
    · exact hpow k
    · rw [siteAd.eq_1 t 2, siteLab_two]; exact hk'
  · rcases hcases with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-! ## The moments of a vector fixed by the Clifford layers -/

/-- The square of the commutator with the Pauli string `P`, divided by `64`, at `v`. -/
def sqAt (v : OpVec n t) (p : PauliLabel n) : OpVec n t :=
  ((64⁻¹ : ℝ) : ℂ) • adE t (hPauli p) (adE t (hPauli p) v)

theorem adE_hPauli_zero (x : OpVec n t) : adE t (hPauli (0 : PauliLabel n)) x = 0 :=
  mem_axisE_iff.1 (defectL_eq_zero_iff.1 (by rw [defectL_zero]; rfl))

theorem sqAt_zero (v : OpVec n t) : sqAt v 0 = 0 := by rw [sqAt, adE_hPauli_zero, smul_zero]

theorem C_sqAt {v : OpVec n t} {r : PauliLabel n} (hr : (opSystem n t).C r v = v) (p : PauliLabel n) :
    (opSystem n t).C r (sqAt v p) = sqAt v (transvection r p) := by
  rw [sqAt, map_smul, C_adE_sq, hr, sqAt]

theorem C_defectL {v : OpVec n t} {r : PauliLabel n} (hr : (opSystem n t).C r v = v) (p : PauliLabel n) :
    (opSystem n t).C r (defectL t p v) = defectL t (transvection r p) v :=
  (opSystem n t).C_F_of_fixed hr p

theorem sum_sqAt {C : ℝ} {v : OpVec 4 t} (hC : casE 4 t v = ((4 * C : ℝ) : ℂ) • v) :
    ∑ p, sqAt v p = (C : ℂ) • v := by
  simp only [sqAt, ← smul_sum]
  rw [sum_adE_sq, hC, smul_smul, smul_smul]
  congr 1; push_cast; ring

theorem inner_sqAt_defectL (v : OpVec n t) (p : PauliLabel n) :
    inner ℂ (sqAt v p) (defectL t p v) = inner ℂ (sqAt v p) v := by
  rw [defectL_eq_sub, inner_sub_right, sub_eq_self, sqAt, inner_smul_left,
    adE_isSymmetric (conjTranspose_hPauli p), SpinTriple.apply_eigProjL_zero, inner_zero_right, mul_zero]

theorem inner_defectL_defectL (v : OpVec n t) (p : PauliLabel n) :
    inner ℂ (defectL t p v) (defectL t p v) = inner ℂ v (defectL t p v) := by
  rw [(defectL_isSymmetricProjection p).isSymmetric]
  exact congrArg _ ((opSystem n t).F_idem p v)

/-- The pair sums of `re ⟨X p, Y q⟩` over the strings `Z ^ b`, for vectors `X p`, `Y q` that are multiples of `v` at
each entry. -/
theorem sum_zLab {v : OpVec 4 t} (X Y : PauliLabel 4 → OpVec 4 t)
    {a c : (Fin t → Reg 4 2) × (Fin t → Reg 4 2) → Bits → ℝ}
    (hX : ∀ b i, X (zLab b) i = (a i b : ℂ) * v i) (hY : ∀ b i, Y (zLab b) i = (c i b : ℂ) * v i) :
    ∑ b, ∑ b', (inner ℂ (X (zLab b)) (Y (zLab b'))).re = ∑ i, ‖v i‖ ^ 2 * ((∑ b, a i b) * ∑ b, c i b) ∧
      ∑ b, (inner ℂ (X (zLab b)) (Y (zLab b))).re = ∑ i, ‖v i‖ ^ 2 * ∑ b, a i b * c i b := by
  constructor
  · rw [sum_sum_re_inner]
    refine re_inner_of_mul (fun i => ?_) fun i => ?_
    · rw [WithLp.ofLp_sum, Finset.sum_apply, Complex.ofReal_sum, sum_mul]; exact sum_congr rfl fun b _ => hX b i
    · rw [WithLp.ofLp_sum, Finset.sum_apply, Complex.ofReal_sum, sum_mul]; exact sum_congr rfl fun b _ => hY b i
  · simp only [re_inner_of_mul (hX _) (hY _), mul_sum]
    exact sum_comm

/-- The identities of `Moments` from the sums over all labels, over the strings `Z ^ b` and over the strings of a
site. -/
theorem moments_of_sums {ι κ : Type*} [Fintype ι] [Fintype κ] {C r₀ h H2 : ℝ} {e : ι → ℝ} {k u v₄ : ι → ℕ}
    {w q x : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (hloc : ∀ i, w i ≠ 0 → LocalPair C (q i) (x i)) (he : ∀ i, 0 ≤ e i)
    (hadm : ∀ i, e i ≠ 0 → AdmType C (k i) (u i) (v₄ i)) (hmass : ∑ i, e i = 1)
    (a1 : h = 17 * ∑ i, e i * (k i : ℝ)) (a2 : h = 85 * ∑ i, w i * x i)
    (a3 : H2 = 153 * ∑ i, e i * ((k i : ℝ) * k i) + 5440 * ∑ i, w i * (x i * x i) - 72 * h)
    (a4 : r₀ = 153 * (∑ i, e i * ((k i : ℝ) * k i) - ∑ i, e i * (k i : ℝ)))
    (b1 : C = 17 * ∑ i, e i * (u i : ℝ)) (b2 : C = 85 * ∑ i, w i * q i)
    (b3 : C * h = 153 * ∑ i, e i * ((u i : ℝ) * k i) + 5440 * ∑ i, w i * (q i * x i) - 72 * C)
    (c3 : C ^ 2 = 153 * ∑ i, e i * ((u i : ℝ) * u i) + 5440 * ∑ i, w i * (q i * q i) -
      72 * (17 * ∑ i, e i * (v₄ i : ℝ)))
    (I0 : ∀ h₀ : ℝ, 2 * h₀ * h - h₀ ^ 2 ≤ H2) :
    Moments C r₀ h (fun i => 17 * e i) k u v₄ (fun i => 85 * w i) q x := by
  have w17 : ∀ f : ι → ℝ, ∑ i, 17 * e i * f i = 17 * ∑ i, e i * f i :=
    fun f => by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  have w85 : ∀ f : κ → ℝ, ∑ i, 85 * w i * f i = 85 * ∑ i, w i * f i :=
    fun f => by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  have d1 : ∀ f g : ι → ℝ, ∑ i, e i * (f i * (g i - 1)) = ∑ i, e i * (f i * g i) - ∑ i, e i * f i := fun f g => by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  have d2 : ∀ (f g : κ → ℝ) (c : ℝ), ∑ i, w i * (f i * (g i - c)) =
      ∑ i, w i * (f i * g i) - c * ∑ i, w i * f i := fun f g c => by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  refine ⟨fun i => mul_nonneg (by norm_num) (he i), fun i => mul_nonneg (by norm_num) (hw i), ?_, ?_, ?_, ?_, ?_, ?_,
    fun h₀ => ?_, ?_, ?_, fun i hi => hadm i (right_ne_zero_of_mul hi), fun i hi => hloc i (right_ne_zero_of_mul hi)⟩
  · rw [← mul_sum, hmass, mul_one]
  · rw [w17]; exact a1.symm
  · rw [w85]; exact a2.symm
  · rw [w17]; exact b1.symm
  · rw [w85]; exact b2.symm
  · rw [w17, d1, a4]; ring
  · have := I0 h₀
    rw [w85, d2]
    linarith
  · rw [w85, w17, d2, d1]
    linarith
  · have e1 : ∑ i, 17 * e i * (9 * (u i : ℝ) ^ 2 - 72 * (v₄ i : ℝ)) =
        153 * ∑ i, e i * ((u i : ℝ) * u i) - 72 * (17 * ∑ i, e i * (v₄ i : ℝ)) := by
      simp only [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, 85 * w i * q i ^ 2 = 85 * ∑ i, w i * (q i * q i) := by
      rw [w85]; exact congrArg _ (sum_congr rfl fun i _ => by ring)
    rw [e1, e2]
    linarith

/-- `re ⟨F p v, F q v⟩`. -/
def pairFF (v : OpVec n t) (p q : PauliLabel n) : ℝ := (inner ℂ (defectL t p v) (defectL t q v)).re

/-- `re ⟨G p v, F q v⟩`, where `G p` is the square of the commutator with `P`, divided by `64`. -/
def pairGF (v : OpVec n t) (p q : PauliLabel n) : ℝ := (inner ℂ (sqAt v p) (defectL t q v)).re

/-- `re ⟨G p v, G q v⟩`. -/
def pairGG (v : OpVec n t) (p q : PauliLabel n) : ℝ := (inner ℂ (sqAt v p) (sqAt v q)).re

/-- The number of the `b` with `z b ≠ 0`. -/
def numNe (z : Bits → ℕ) : ℕ := (univ.filter fun b => z b ≠ 0).card

/-- The sums over the strings `Z ^ b`, in terms of the entries of `v`. The number `8 z i b` is the absolute value of the
eigenvalue of the commutator with `Z ^ b` on the entry `i`. -/
theorem entry_sums {C : ℝ} {v : OpVec 4 t} (hv : v ∈ (opSystem 4 t).cliffAll)
    (hC : casE 4 t v = ((4 * C : ℝ) : ℂ) • v) : ∃ z : (Fin t → Reg 4 2) × (Fin t → Reg 4 2) → Bits → ℕ,
      (∀ i, v i ≠ 0 → ∀ b, z i b = 0 ↔ entryFreq i b = 0) ∧
      (∀ i, v i ≠ 0 → AdmType C (numNe (z i)) (∑ b, z i b ^ 2) (∑ b, z i b ^ 4)) ∧
      ∑ b, ∑ b', pairFF v (zLab b) (zLab b') = ∑ i, ‖v i‖ ^ 2 * ((numNe (z i) : ℝ) * numNe (z i)) ∧
      ∑ b, pairFF v (zLab b) (zLab b) = ∑ i, ‖v i‖ ^ 2 * (numNe (z i) : ℝ) ∧
      ∑ b, ∑ b', pairGF v (zLab b) (zLab b') = ∑ i, ‖v i‖ ^ 2 * (((∑ b, z i b ^ 2 : ℕ) : ℝ) * numNe (z i)) ∧
      ∑ b, pairGF v (zLab b) (zLab b) = ∑ i, ‖v i‖ ^ 2 * ((∑ b, z i b ^ 2 : ℕ) : ℝ) ∧
      ∑ b, ∑ b', pairGG v (zLab b) (zLab b') =
        ∑ i, ‖v i‖ ^ 2 * (((∑ b, z i b ^ 2 : ℕ) : ℝ) * ((∑ b, z i b ^ 2 : ℕ) : ℝ)) ∧
      ∑ b, pairGG v (zLab b) (zLab b) = ∑ i, ‖v i‖ ^ 2 * ((∑ b, z i b ^ 4 : ℕ) : ℝ) := by
  have hfix := C_eq_self_of_mem_cliffAll (by norm_num) hv
  have hm : ∀ i b, ∃ m : ℤ, v i ≠ 0 → entryFreq i b = 8 * m := fun i b => by
    by_cases hi : v i = 0
    · exact ⟨0, fun h => absurd hi h⟩
    · obtain ⟨m, hm⟩ := exists_eq_eight_mul hi (by rw [← quarter_zLab_apply b, hfix])
      exact ⟨m, fun _ => hm⟩
  choose m hm using hm
  obtain ⟨z, hz⟩ : ∃ z : (Fin t → Reg 4 2) × (Fin t → Reg 4 2) → Bits → ℕ, ∀ i b, z i b = (m i b).natAbs :=
    ⟨_, fun _ _ => rfl⟩
  have hz0 : ∀ i, v i ≠ 0 → ∀ b, z i b = 0 ↔ entryFreq i b = 0 := fun i hi b => by
    rw [hm i b hi, hz]; simp
  have hzsq : ∀ i b, ((z i b : ℝ)) ^ 2 = (m i b : ℝ) ^ 2 := fun i b => by
    rw [hz]; simp only [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have eF : ∀ b i, defectL t (zLab b) v i = ((if z i b = 0 then 0 else 1 : ℝ) : ℂ) * v i := fun b i => by
    rw [defectL_zLab_apply]
    by_cases hi : v i = 0
    · simp [hi]
    · simp only [hz0 i hi b]; split_ifs <;> simp
  have eG : ∀ b i, sqAt v (zLab b) i = (((z i b : ℝ) ^ 2 : ℝ) : ℂ) * v i := fun b i => by
    rw [sqAt, PiLp.smul_apply, adE_zLab_apply, adE_zLab_apply, smul_eq_mul]
    by_cases hi : v i = 0
    · simp [hi]
    · rw [hm i b hi, hzsq]; push_cast; ring
  have ck : ∀ i, ∑ b, (if z i b = 0 then 0 else 1 : ℝ) = (numNe (z i) : ℝ) := fun i => by
    rw [numNe, card_filter, Nat.cast_sum]
    exact sum_congr rfl fun b _ => by by_cases h : z i b = 0 <;> simp [h]
  have ck2 : ∀ i, ∑ b, (if z i b = 0 then 0 else 1 : ℝ) * (if z i b = 0 then 0 else 1 : ℝ) =
      (numNe (z i) : ℝ) := fun i => by
    rw [← ck]; exact sum_congr rfl fun b _ => by split_ifs <;> simp
  have cu : ∀ i, ∑ b, (z i b : ℝ) ^ 2 = ((∑ b, z i b ^ 2 : ℕ) : ℝ) := fun i => by push_cast; rfl
  have cu2 : ∀ i, ∑ b, (z i b : ℝ) ^ 2 * (if z i b = 0 then 0 else 1 : ℝ) = ((∑ b, z i b ^ 2 : ℕ) : ℝ) := fun i => by
    push_cast; exact sum_congr rfl fun b _ => by by_cases h : z i b = 0 <;> simp [h]
  have cv : ∀ i, ∑ b, (z i b : ℝ) ^ 2 * (z i b : ℝ) ^ 2 = ((∑ b, z i b ^ 4 : ℕ) : ℝ) := fun i => by
    push_cast; exact sum_congr rfl fun b _ => by ring
  obtain ⟨zF, zFd⟩ := sum_zLab (defectL t · v) (defectL t · v) eF eF
  obtain ⟨zGF, zGFd⟩ := sum_zLab (sqAt v) (defectL t · v) eG eF
  obtain ⟨zG, zGd⟩ := sum_zLab (sqAt v) (sqAt v) eG eG
  simp only [ck, ck2, cu, cu2, cv] at zF zFd zGF zGFd zG zGd
  refine ⟨z, hz0, fun i hi => ?_, zF, zFd, zGF, zGFd, zG, zGd⟩
  have h := (zPattern_of_weight (sum_entryWeight i) (entry_spread hC hi) (w := m i) fun p => hm i p hi).admType
  simp only [← hz] at h
  exact h

/-- The sums over the strings of the first site, in terms of the joint spectral decomposition of `v` for the two
operators of the site triangle. -/
theorem site_sums {C : ℝ} {v : OpVec 4 t} (hv : v ∈ (opSystem 4 t).cliffAll)
    (hC : casE 4 t v = ((4 * C : ℝ) : ℂ) • v) : ∃ (s : Finset (ℝ × ℝ)) (w q x : s → ℝ), (∀ i, 0 ≤ w i) ∧
      (∀ i, w i ≠ 0 → LocalPair C (q i) (x i)) ∧
      ∑ a, ∑ a', pairFF v (siteLab a) (siteLab a') = ∑ i, w i * (x i * x i) ∧
      ∑ a, pairFF v (siteLab a) (siteLab a) = ∑ i, w i * x i ∧
      ∑ a, ∑ a', pairGF v (siteLab a) (siteLab a') = ∑ i, w i * (q i * x i) ∧
      ∑ a, pairGF v (siteLab a) (siteLab a) = ∑ i, w i * q i ∧
      ∑ a, ∑ a', pairGG v (siteLab a) (siteLab a') = ∑ i, w i * (q i * q i) := by
  have hfix := C_eq_self_of_mem_cliffAll (by norm_num) hv
  have hT := spinTriple_siteAd (t := t)
  obtain ⟨s, y, hyE, hyA, hyB, hvy, horth⟩ := exists_joint_decomposition hT.casimir_symm SpinTriple.spinTriangle_symm
    hT.spinTriangle_casimir_comm v
  have sF : ∑ a, defectL t (siteLab a) v = ∑ i, ((i.1.2 : ℝ) : ℂ) • y i := by
    rw [← spinTriangle_siteAd]
    conv_lhs => rw [hvy, map_sum]
    exact sum_congr rfl fun i _ => hyB i
  have sG : ∑ a, sqAt v (siteLab a) = ∑ i, ((i.1.1 / 64 : ℝ) : ℂ) • y i := by
    have h1 : ∑ a, sqAt v (siteLab a) =
        ((64⁻¹ : ℝ) : ℂ) • Rqc.casimir (siteAd t 0) (siteAd t 1) (siteAd t 2) v := by
      rw [casimir_siteAd, smul_sum]; rfl
    rw [h1]
    conv_lhs => rw [hvy, map_sum]
    rw [smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hyA i, smul_smul]; congr 1; push_cast; ring
  have hv1 : v = ∑ i, ((1 : ℝ) : ℂ) • y i := by simpa using hvy
  refine ⟨s, fun i => ‖y i‖ ^ 2, fun i => i.1.1 / 64, fun i => i.1.2, fun i => sq_nonneg _, fun i hi => ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · have hi' : y i ≠ 0 := fun h => hi (by simp [h])
    refine localPair_of_eigen hi' (fun a => ?_) ?_ (hyA i) (hyB i)
    · rw [hyE, ← eigProjL_C (C_spinTriangle_siteAd a), ← eigProjL_C (C_casimir_siteAd a), hfix]
    · have h2 : ∀ a z, siteAd t a (casE 4 t z) = casE 4 t (siteAd t a z) := fun a z => (casE_adE _ z).symm
      have h3 : ∀ z, Rqc.casimir (siteAd t 0) (siteAd t 1) (siteAd t 2) (casE 4 t z) =
          casE 4 t (Rqc.casimir (siteAd t 0) (siteAd t 1) (siteAd t 2) z) := fun z => by
        simp only [Rqc.casimir_apply, h2, map_add]
      have h4 : ∀ z, spinTriangle (siteAd t 0) (siteAd t 1) (siteAd t 2) (casE 4 t z) =
          casE 4 t (spinTriangle (siteAd t 0) (siteAd t 1) (siteAd t 2) z) := fun z => by
        simp only [spinTriangle, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply, map_add, map_sub,
          eigProjL_comm casE_isSymmetric (h2 _)]
      rw [hyE, ← eigProjL_comm casE_isSymmetric h4, ← eigProjL_comm casE_isSymmetric h3, hC, map_smul, map_smul]
  · simp only [pairFF]
    rw [sum_sum_re_inner, sF, re_inner_sum_of_orthogonal horth]
  · simp only [pairFF, inner_defectL_defectL]
    rw [← Complex.re_sum, ← inner_sum, sF]
    conv_lhs => rw [hv1]
    rw [re_inner_sum_of_orthogonal horth]
    simp only [one_mul]
  · simp only [pairGF]
    rw [sum_sum_re_inner, sF, sG, re_inner_sum_of_orthogonal horth]
  · simp only [pairGF, inner_sqAt_defectL]
    rw [← Complex.re_sum, ← sum_inner, sG]
    conv_lhs => rw [hv1]
    rw [re_inner_sum_of_orthogonal horth]
    simp only [mul_one]
  · simp only [pairGG]
    rw [sum_sum_re_inner, sG, re_inner_sum_of_orthogonal horth]

/-- The sums over all labels for a unit vector, in terms of the defect and of the Casimir eigenvalue. -/
theorem label_sums {C : ℝ} {v : OpVec 4 t} (hC : casE 4 t v = ((4 * C : ℝ) : ℂ) • v) (h1 : ‖v‖ = 1) :
    ∑ p, pairFF v p p = (inner ℂ v ((opSystem 4 t).H v)).re ∧
      ∑ p, ∑ q, pairFF v p q = ‖(opSystem 4 t).H v‖ ^ 2 ∧ ∑ p, pairGF v p p = C ∧
      ∑ p, ∑ q, pairGF v p q = C * (inner ℂ v ((opSystem 4 t).H v)).re ∧ ∑ p, ∑ q, pairGG v p q = C ^ 2 := by
  have hvv : inner ℂ v v = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, h1]; simp
  have tF : ∑ p, defectL t p v = (opSystem 4 t).H v := by rw [PauliSystem.H_apply]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [pairFF, inner_defectL_defectL]
    rw [← Complex.re_sum, ← inner_sum, tF]
  · simp only [pairFF]
    rw [sum_sum_re_inner, tF, inner_self_eq_norm_sq_to_K]; norm_cast
  · simp only [pairGF, inner_sqAt_defectL]
    rw [← Complex.re_sum, ← sum_inner, sum_sqAt hC, inner_smul_left, hvv]; simp
  · simp only [pairGF]
    rw [sum_sum_re_inner, sum_sqAt hC, tF, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
  · simp only [pairGG]
    rw [sum_sum_re_inner, sum_sqAt hC, inner_smul_left, inner_smul_right, hvv, mul_one, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re, sq]

/-- The pair defect as a sum over the ordered pairs of distinct commuting labels. -/
theorem re_inner_pairDefect (v : OpVec 4 t) : (inner ℂ v ((opSystem 4 t).pairDefect v)).re =
    ∑ p, ∑ q, if p ≠ q ∧ sympl p q = 0 then pairFF v p q else 0 := by
  rw [PauliSystem.pairDefect, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [LinearMap.sum_apply, inner_sum, Complex.re_sum]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : p ≠ q ∧ sympl p q = 0
  · rw [ite_eq_left h, ite_eq_left h, LinearMap.comp_apply, opSystem_F, opSystem_F, pairFF,
      (defectL_isSymmetricProjection p).isSymmetric]
  · rw [ite_eq_right h, ite_eq_right h, LinearMap.zero_apply, inner_zero_right, Complex.zero_re]

/-- `‖(H - h₀) v‖² ≥ 0` for a unit vector `v`. -/
theorem norm_H_sq_ge {v : OpVec 4 t} (h1 : ‖v‖ = 1) (h₀ : ℝ) :
    2 * h₀ * (inner ℂ v ((opSystem 4 t).H v)).re - h₀ ^ 2 ≤ ‖(opSystem 4 t).H v‖ ^ 2 := by
  generalize (opSystem 4 t).H v = w
  have e : ‖w - (h₀ : ℂ) • v‖ ^ 2 = ‖w‖ ^ 2 - 2 * (h₀ * (inner ℂ v w).re) + h₀ ^ 2 := by
    have h2 : (inner ℂ w ((h₀ : ℂ) • v)).re = h₀ * (inner ℂ v w).re := by
      rw [inner_smul_right, Complex.re_ofReal_mul, ← inner_conj_symm, Complex.conj_re]
    rw [@norm_sub_sq ℂ, norm_smul, h1, Complex.norm_real, mul_one, Real.norm_eq_abs, sq_abs]
    exact congrArg (fun a => ‖w‖ ^ 2 - 2 * a + h₀ ^ 2) h2
  linarith [sq_nonneg ‖w - (h₀ : ℂ) • v‖]

/-- **The moments of a unit vector.** For a unit vector `v` fixed by the Clifford layers with Casimir eigenvalue `4 C`
there are weights that satisfy the identities of `Moments`. The first family is indexed by the entries of `v`, with
`k i` the number of strings `Z ^ b` whose commutator does not vanish on the entry `i`. -/
theorem moments {C : ℝ} {v : OpVec 4 t} (hv : v ∈ (opSystem 4 t).cliffAll) (hC : casE 4 t v = ((4 * C : ℝ) : ℂ) • v)
    (h1 : ‖v‖ = 1) : ∃ (z : (Fin t → Reg 4 2) × (Fin t → Reg 4 2) → Bits → ℕ) (s : Finset (ℝ × ℝ)) (ω q x : s → ℝ),
      (∀ i, v i ≠ 0 → ∀ b, z i b = 0 ↔ entryFreq i b = 0) ∧
      Moments C (inner ℂ v ((opSystem 4 t).pairDefect v)).re (inner ℂ v ((opSystem 4 t).H v)).re
        (fun i => 17 * ‖v i‖ ^ 2) (fun i => numNe (z i)) (fun i => ∑ b, z i b ^ 2) (fun i => ∑ b, z i b ^ 4) ω q x := by
  have loc : ∀ r, IsLocal r → (opSystem 4 t).C r v = v := PauliSystem.mem_cliffAll_iff _ |>.1 hv
  have F0 : ∀ x : OpVec 4 t, defectL t (0 : PauliLabel 4) x = 0 := fun x => by rw [defectL_zero]; rfl
  obtain ⟨a1, a2, a3, a4⟩ := sum_invariant (f := pairFF v)
    (fun q => by rw [pairFF, F0, inner_zero_left, Complex.zero_re])
    (fun p => by rw [pairFF, F0, inner_zero_right, Complex.zero_re])
    (fun r hr p q => by simp only [pairFF, ← C_defectL (loc r hr), (opSystem 4 t).inner_C])
  obtain ⟨b1, b2, b3, -⟩ := sum_invariant (f := pairGF v)
    (fun q => by rw [pairGF, sqAt_zero, inner_zero_left, Complex.zero_re])
    (fun p => by rw [pairGF, F0, inner_zero_right, Complex.zero_re])
    (fun r hr p q => by simp only [pairGF, ← C_defectL (loc r hr), ← C_sqAt (loc r hr), (opSystem 4 t).inner_C])
  obtain ⟨c1, -, c3, -⟩ := sum_invariant (f := pairGG v)
    (fun q => by rw [pairGG, sqAt_zero, inner_zero_left, Complex.zero_re])
    (fun p => by rw [pairGG, sqAt_zero, inner_zero_right, Complex.zero_re])
    (fun r hr p q => by simp only [pairGG, ← C_sqAt (loc r hr), (opSystem 4 t).inner_C])
  rw [← re_inner_pairDefect] at a4
  obtain ⟨l1, l2, l3, l4, l5⟩ := label_sums hC h1
  have I0 := norm_H_sq_ge h1
  have hmass : ∑ i, ‖v i‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, h1, one_pow]
  obtain ⟨z, hz0, hadm, zF, zFd, zGF, zGFd, zG, zGd⟩ := entry_sums hv hC
  obtain ⟨s, w, q, x, hw, hloc, yF, yFd, yGF, yGFd, yG⟩ := site_sums hv hC
  rw [zFd, l1] at a1
  rw [yFd, l1] at a2
  rw [zF, yF, l1, l2] at a3
  rw [zF, zFd] at a4
  rw [zGFd, l3] at b1
  rw [yGFd, l3] at b2
  rw [zGF, yGF, l3, l4] at b3
  rw [zGd] at c1
  rw [zG, yG, c1, l5] at c3
  clear zF zFd zGF zGFd zG zGd yF yFd yGF yGFd yG l1 l2 l3 l4 l5 F0 loc
  refine ⟨z, s, fun i => 85 * w i, q, x, hz0, ?_⟩
  generalize (inner ℂ v ((opSystem 4 t).pairDefect v)).re = r₀ at *
  generalize (inner ℂ v ((opSystem 4 t).H v)).re = h at *
  generalize ‖(opSystem 4 t).H v‖ ^ 2 = H2 at *
  exact moments_of_sums hw hloc (fun i => sq_nonneg _) (fun i hi => hadm i fun h0 => hi (by rw [h0]; simp)) hmass
    a1 a2 a3 a4 b1 b2 b3 c3 I0

/-! ## The bound on the pair defect -/

theorem sum_smul_eq_zero_iff {p q s : PauliLabel n} (h : IndepCommuting p q s) (c : Fin 3 → ZMod 2) :
    ∑ i, c i • (![p, q, s] : Fin 3 → PauliLabel n) i = 0 ↔ c = 0 := by
  obtain ⟨hp, hq, hs, hpq, hps, hqs, hpqs, -⟩ := h
  constructor
  · intro h0
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
    funext i
    rcases zmod_two_cases (c 0) with h1 | h1 <;> rcases zmod_two_cases (c 1) with h2 | h2 <;>
      rcases zmod_two_cases (c 2) with h3 | h3 <;>
      simp only [h1, h2, h3, zero_smul, one_smul, zero_add, add_zero, add_eq_zero_iff_eq, hp, hq, hs, hpq, hps, hqs,
        hpqs] at h0
    fin_cases i <;> assumption
  · rintro rfl; simp

/-- If the products of the defects of `Z ^ b` for three independent `b` vanish at `v`, then the products of any three
independent commuting defects vanish at `v`. -/
theorem triple_eq_zero {v : OpVec 4 t} (hv : v ∈ (opSystem 4 t).cliffAll)
    (h0 : defectL t (zLab (Pi.single 0 1)) (defectL t (zLab (Pi.single 1 1)) (defectL t (zLab (Pi.single 2 1)) v)) = 0)
    {p q s : PauliLabel 4} (h : IndepCommuting p q s) : defectL t p (defectL t q (defectL t s v)) = 0 := by
  have hb : IndepCommuting (zLab (Pi.single 0 1)) (zLab (Pi.single 1 1)) (zLab (Pi.single 2 1)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, sympl_zLab _ _, sympl_zLab _ _, sympl_zLab _ _⟩ <;> decide +kernel
  obtain ⟨g, hg, hgx⟩ := exists_pathGroup_map_tuple (by norm_num)
    (x := ![zLab (Pi.single 0 1), zLab (Pi.single 1 1), zLab (Pi.single 2 1)]) (y := ![p, q, s])
    (fun c => (sum_smul_eq_zero_iff hb c).trans (sum_smul_eq_zero_iff h c).symm) (by
      obtain ⟨-, -, -, -, -, -, -, h1, h2, h3⟩ := h
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [sympl_zLab, h1, h2, h3, sympl_comm q p, sympl_comm s p, sympl_comm s q])
  have key : ∀ g ∈ pathGroup 4, ∀ p q s, defectL t p (defectL t q (defectL t s v)) = 0 →
      defectL t (g p) (defectL t (g q) (defectL t (g s) v)) = 0 := by
    have step : ∀ r p q s, defectL t p (defectL t q (defectL t s v)) = 0 → defectL t (transvection r p)
        (defectL t (transvection r q) (defectL t (transvection r s) v)) = 0 := fun r p q s h => by
      have h1 : ∀ (p : PauliLabel 4) (x : OpVec 4 t), (opSystem 4 t).C r (defectL t p x) =
        defectL t (transvection r p) ((opSystem 4 t).C r x) := (opSystem 4 t).cov r
      have h2 := congrArg ((opSystem 4 t).C r) h
      rwa [h1, h1, h1, C_eq_self_of_mem_cliffAll (by norm_num) hv, map_zero] at h2
    intro g hg
    induction hg using Subgroup.closure_induction'' with
    | one => exact fun _ _ _ h => h
    | mem g h => obtain ⟨r, -, rfl⟩ := h; exact step r
    | inv_mem g h => obtain ⟨r, -, rfl⟩ := h; exact step r
    | mul g g' _ _ ih ih' => exact fun p q s h => ih _ _ _ (ih' p q s h)
  have := key g hg _ _ _ h0
  rwa [show g (zLab (Pi.single 0 1)) = p from hgx 0, show g (zLab (Pi.single 1 1)) = q from hgx 1,
    show g (zLab (Pi.single 2 1)) = s from hgx 2] at this

/-- The bounds for a unit vector. -/
theorem pairDefect_unit {C : ℝ} (hC0 : C ≠ 0) {v : OpVec 4 t} (hv : v ∈ (opSystem 4 t).cliffAll)
    (hC : casE 4 t v = ((4 * C : ℝ) : ℂ) • v) (h1 : ‖v‖ = 1) :
    (28 ≤ C → 252 ≤ (inner ℂ v ((opSystem 4 t).pairDefect v)).re) ∧
      (C < 28 → 234 ≤ (inner ℂ v ((opSystem 4 t).pairDefect v)).re ∧
        defectL t (zLab (Pi.single 0 1))
          (defectL t (zLab (Pi.single 1 1)) (defectL t (zLab (Pi.single 2 1)) v)) = 0) := by
  obtain ⟨z, s, ω, q, x, hz, M⟩ := moments hv hC h1
  refine ⟨M.pairs_ge, fun h => ⟨by rw [M.pairs_eq h]; linarith [M.le_of_ne_zero hC0], ?_⟩⟩
  ext i
  rw [defectL_zLab_apply, defectL_zLab_apply, defectL_zLab_apply]
  by_cases hi : v i = 0
  · simp [hi]
  have hk := ((M.adm i (by positivity)).lt_28 h).1
  split_ifs with e0 e1 e2
  · rfl
  · rfl
  · rfl
  exfalso
  rw [← hz i hi] at e0 e1 e2
  have hsub : ({Pi.single 0 1, Pi.single 1 1, Pi.single 2 1} : Finset Bits) ⊆ univ.filter fun b => z i b ≠ 0 := by
    intro b hb
    simp only [mem_insert, mem_singleton] at hb
    rw [mem_filter]
    rcases hb with rfl | rfl | rfl
    · exact ⟨mem_univ _, e0⟩
    · exact ⟨mem_univ _, e1⟩
    · exact ⟨mem_univ _, e2⟩
  have h3 := card_le_card hsub
  rw [show ({Pi.single 0 1, Pi.single 1 1, Pi.single 2 1} : Finset Bits).card = 3 by decide +kernel] at h3
  change _ ≤ numNe (z i) at h3
  omega

/-- A nonzero vector of the eigenspace that is fixed by the Clifford layers is a multiple of a unit vector. -/
theorem exists_unit {L : ℝ} {v : OpVec 4 t} (hv : v ∈ casimirSpace t L ⊓ (opSystem 4 t).cliffAll) (h0 : v ≠ 0) :
    ∃ u ∈ (opSystem 4 t).cliffAll, casE 4 t u = (L : ℂ) • u ∧ ‖u‖ = 1 ∧ ∃ a : ℝ, v = (a : ℂ) • u := by
  have hn : ((‖v‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
  refine ⟨((‖v‖ : ℝ) : ℂ)⁻¹ • v, Submodule.smul_mem _ _ hv.2, ?_, ?_, ‖v‖, ?_⟩
  · rw [map_smul, mem_casimirSpace_iff.1 hv.1, smul_comm]
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem re_inner_ge_of_unit (c : ℝ) {u : OpVec 4 t} (a : ℝ) (hu : ‖u‖ = 1)
    (h : c ≤ (inner ℂ u ((opSystem 4 t).pairDefect u)).re) :
    c * ‖(a : ℂ) • u‖ ^ 2 ≤ (inner ℂ ((a : ℂ) • u) ((opSystem 4 t).pairDefect ((a : ℂ) • u))).re := by
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    norm_smul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg a)]

/-- **The bound on the pair defect for four qubits.** On the vectors fixed by the Clifford layers in the eigenspace of
the Casimir operator for `4 C ≠ 0`, either the pair defect is at least `252`, or it is at least `234` and the products
of three independent commuting defects vanish. This replaces Lemma 6.6 of arXiv:2609.40164 and its exceptional case. -/
theorem pairDefect_ge {t : ℕ} {C : ℝ} (hC0 : C ≠ 0) :
    (∀ v ∈ casimirSpace t (4 * C) ⊓ (opSystem 4 t).cliffAll,
        252 * ‖v‖ ^ 2 ≤ (inner ℂ v ((opSystem 4 t).pairDefect v)).re) ∨
      ((∀ v ∈ casimirSpace t (4 * C) ⊓ (opSystem 4 t).cliffAll,
          234 * ‖v‖ ^ 2 ≤ (inner ℂ v ((opSystem 4 t).pairDefect v)).re) ∧
        ∀ v ∈ casimirSpace t (4 * C) ⊓ (opSystem 4 t).cliffAll, ∀ p q s, IndepCommuting p q s →
          (opSystem 4 t).F p ((opSystem 4 t).F q ((opSystem 4 t).F s v)) = 0) := by
  rcases le_or_gt 28 C with h | h
  · refine Or.inl fun v hv => ?_
    rcases eq_or_ne v 0 with h0 | h0
    · rw [h0, inner_zero_left, norm_zero, Complex.zero_re]; norm_num
    obtain ⟨u, hu, hCu, h1, a, hvu⟩ := exists_unit hv h0
    rw [hvu]
    exact re_inner_ge_of_unit 252 a h1 ((pairDefect_unit hC0 hu hCu h1).1 h)
  · refine Or.inr ⟨fun v hv => ?_, fun v hv p q s hpqs => ?_⟩
    · rcases eq_or_ne v 0 with h0 | h0
      · rw [h0, inner_zero_left, norm_zero, Complex.zero_re]; norm_num
      obtain ⟨u, hu, hCu, h1, a, hvu⟩ := exists_unit hv h0
      rw [hvu]
      exact re_inner_ge_of_unit 234 a h1 ((pairDefect_unit hC0 hu hCu h1).2 h).1
    · rcases eq_or_ne v 0 with h0 | h0
      · rw [h0, map_zero, map_zero, map_zero]
      obtain ⟨u, hu, hCu, h1, a, hvu⟩ := exists_unit hv h0
      rw [hvu, map_smul, map_smul, map_smul]
      exact smul_eq_zero_of_right _ (triple_eq_zero hu ((pairDefect_unit hC0 hu hCu h1).2 h).2 hpqs)

end PathGap.Qubit

end
