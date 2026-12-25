import RqcLean.Haar.Twirl2
import RqcLean.Haar.Weingarten.Degree3
import RqcLean.Matrix.Pivots.SchurPivot
import RqcLean.Spectral.PowerSums

/-!
# Haar moments of degree at most three

`C = diag(c)` with `Σ c_i = 0`, `C̃ = U C U†` under Haar measure on `U(d)`. The third moments
`m3 c i j k l m n = E C̃_ij C̃_kl C̃_mn` are the entries of the degree-three twirl of `C^{⊗3}`, which the Weingarten
formula gives (`m3_eq`, from `Rqc.Weingarten.twirlK_k3_tpow_diagonal_apply`). `H_val`, `K_val`, `G_val`, `L_val`,
`F_val` and `D_val` are its values on the six index patterns that occur. The second moments come from `Rqc.twirl2_eq`.
Main results: `E_diag`, `E_offdiag_sq`, `E_diag_sq`, `E_diag_cube`, `E_colAbove_normSq`, `E_bCb`
(`E b†C'b`, `b` the column above the diagonal and `C'` the top-left block of `C̃`).

All declarations live in the nested namespace `Rqc.Cubic` (flat names such as `d_ne` and `H_val` are too generic
for `Rqc`). `Dm` and `Ct` are abbreviations, so `Ct c U = cj U (Dm c)` (`Ct_eq_cj`) is seen through by `simp`, `rfl`
and `change`. The lemma `continuous_Ct_apply` carries the `fun_prop` attribute: the continuity of `U ↦ Ct c U i j` is
what `fun_prop` uses for all integrability side goals of this file and of the downstream moment tables
(`RqcLean.Haar.DiagMoments`).
-/

open MeasureTheory Matrix

noncomputable section

namespace Rqc.Cubic

variable {d : ℕ} (c : Fin d → ℝ)

/-- the diagonal matrix `C = diag(c)` -/
abbrev Dm : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => (c i : ℂ)

/-- `C̃ = U C U†` -/
abbrev Ct (U : UG d) : Matrix (Fin d) (Fin d) ℂ := cj U (Dm c)

/-- `C̃ = U diag(c) U†`, spelled with `cj` -/
theorem Ct_eq_cj (U : UG d) :
    Ct c U = cj U (Matrix.diagonal fun i => (c i : ℂ)) := rfl

theorem Ct_mul (V U : UG d) : Ct c (V * U) = cj V (Ct c U) := by
  simp only [Ct, cj, Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

@[fun_prop]
theorem continuous_Ct_apply (i j : Fin d) : Continuous fun U : UG d => Ct c U i j :=
  (continuous_cj (Dm c)).matrix_elem i j

theorem Ct_star (U : UG d) (i j : Fin d) : star (Ct c U i j) = Ct c U j i := by
  have h : (Ct c U)ᴴ = Ct c U := by
    simp only [Ct, cj, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext i j
    simp [Matrix.diagonal_apply]
  rw [← Matrix.conjTranspose_apply, h]

theorem trace_Ct (U : UG d) (hc0 : ∑ i, c i = 0) : ∑ i, Ct c U i i = 0 := by
  have := trace_cj U (Dm c)
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq] at this
  rw [this]; exact_mod_cast hc0

/-! ## Degree-three pattern moments -/

/-- `m3 i j k l m n = E C̃_ij C̃_kl C̃_mn` -/
def m3 (i j k l m n : Fin d) : ℂ := ∫ U, Ct c U i j * Ct c U k l * Ct c U m n ∂haarU

theorem m3_swap12 (i j k l m n : Fin d) : m3 c i j k l m n = m3 c k l i j m n := by
  unfold m3; congr 1; ext U; ring

theorem m3_swap23 (i j k l m n : Fin d) : m3 c i j k l m n = m3 c i j m n k l := by
  unfold m3; congr 1; ext U; ring

theorem cj_perm_apply (σ : Equiv.Perm (Fin d)) (M : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    cj (permU σ) M i j = M (σ i) (σ j) := by
  simp only [cj, permU, Matrix.conjTranspose_permMatrix]
  simp only [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul,
    Matrix.submatrix_apply, id, Equiv.Perm.inv_def, Equiv.symm_symm]

/-- a permutation sending a given triple of distinct indices to another -/
theorem exists_perm_triple {a b e a' b' e' : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (hab' : a' ≠ b') (hae' : a' ≠ e') (hbe' : b' ≠ e') :
    ∃ σ : Equiv.Perm (Fin d), σ a = a' ∧ σ b = b' ∧ σ e = e' := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair ![a, b, e] ![a', b', e']
    (by intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all [eq_comm])
    (by intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all [eq_comm])
  exact ⟨σ, hσ 0, hσ 1, hσ 2⟩

theorem m3_def (i j k l m n : Fin d) :
    ∫ U, Ct c U i j * Ct c U k l * Ct c U m n ∂haarU = m3 c i j k l m n := rfl

theorem twirl2_apply (X : Matrix (Fin d) (Fin d) ℂ) (p q : Fin d × Fin d) :
    twirl2 X p q = ∫ U, cj U X p.1 q.1 * cj U X p.2 q.2 ∂haarU := by
  simp only [twirl2, Matrix.of_apply]; rfl

/-! ### Splitting a sum over `Fin d` -/

theorem sum_split1 (x : Fin d) (F : Fin d → ℂ) (A Z : ℂ)
    (hA : F x = A) (hZ : ∀ z, z ≠ x → F z = Z) : ∑ z, F z = A + ((d : ℂ) - 1) * Z := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hA,
    Finset.sum_congr rfl fun z hz => hZ z (Finset.ne_of_mem_erase hz), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact x.elim0)
  push_cast [this]; ring

/-! ### The values -/

section values

variable {c}

theorem trace_Dm : (Dm c).trace = ((∑ i, c i : ℝ) : ℂ) := by
  simp [Matrix.trace, Matrix.diagonal_apply_eq]

theorem d_ne (hd : 3 ≤ d) :
    (d : ℂ) ≠ 0 ∧ (d : ℂ) - 1 ≠ 0 ∧ (d : ℂ) + 1 ≠ 0 ∧ (d : ℂ) + 2 ≠ 0 ∧ (d : ℂ) - 2 ≠ 0 := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · have : ((d : ℝ) : ℂ) = ((0 : ℝ) : ℂ) := by exact_mod_cast h
    have := Complex.ofReal_injective this; linarith
  · have : ((d - 1 : ℝ) : ℂ) = ((0 : ℝ) : ℂ) := by push_cast; exact h
    have := Complex.ofReal_injective this; linarith
  · have : ((d + 1 : ℝ) : ℂ) = ((0 : ℝ) : ℂ) := by push_cast; exact h
    have := Complex.ofReal_injective this; linarith
  · have : ((d + 2 : ℝ) : ℂ) = ((0 : ℝ) : ℂ) := by push_cast; exact h
    have := Complex.ofReal_injective this; linarith
  · have : ((d - 2 : ℝ) : ℂ) = ((0 : ℝ) : ℂ) := by push_cast; exact h
    have := Complex.ofReal_injective this; linarith

/-- **The third moments from the Weingarten formula.** The three brackets with coefficient `-2d` are the
transpositions, the two with coefficient `d²` the 3-cycles, matching the column indices `(j, l, n)` with the row
indices `(i, k, m)`. -/
theorem m3_eq (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) (i j k l m n : Fin d) :
    m3 c i j k l m n
      = ((Rqc.PowerSums.p c 3 : ℝ) : ℂ) / ((d : ℂ) * (d - 1) * (d + 1) * (d - 2) * (d + 2)) *
          (4 * (if j = i ∧ l = k ∧ n = m then 1 else 0)
            - 2 * d * ((if j = k ∧ l = i ∧ n = m then 1 else 0) + (if j = m ∧ l = k ∧ n = i then 1 else 0)
                + (if j = i ∧ l = m ∧ n = k then 1 else 0))
            + d ^ 2 * ((if j = k ∧ l = m ∧ n = i then 1 else 0) + (if j = m ∧ l = i ∧ n = k then 1 else 0))) := by
  have h : m3 c i j k l m n
      = Weingarten.twirlK 3 (Weingarten.tpow 3 (Dm c)) ![i, k, m] ![j, l, n] := by
    rw [Weingarten.twirlK_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    beta_reduce
    rw [Weingarten.conjTranspose_tpow, ← Weingarten.tpow_mul, ← Weingarten.tpow_mul, Weingarten.tpow_apply,
      Fin.prod_univ_three]
    rfl
  have hc0' : ∑ a, (c a : ℂ) = 0 := by exact_mod_cast hc0
  have hp : ∑ a, (c a : ℂ) ^ 3 = ((Rqc.PowerSums.p c 3 : ℝ) : ℂ) := by simp [Rqc.PowerSums.p]
  have hvec : ∀ f : Fin 3 → Fin d, ![j, l, n] = f ↔ j = f 0 ∧ l = f 1 ∧ n = f 2 := fun f => by
    rw [eq_comm, Weingarten.idx_three_ext_iff, eq_comm, @eq_comm _ (f 1), @eq_comm _ (f 2)]
  have e1 : (![j, l, n] = ![i, k, m] ∘ ⇑(1 : Equiv.Perm (Fin 3))) ↔ j = i ∧ l = k ∧ n = m := hvec _
  have e2 : (![j, l, n] = ![i, k, m] ∘ ⇑(Equiv.swap (0 : Fin 3) 1)) ↔ j = k ∧ l = i ∧ n = m := hvec _
  have e3 : (![j, l, n] = ![i, k, m] ∘ ⇑(Equiv.swap (0 : Fin 3) 2)) ↔ j = m ∧ l = k ∧ n = i := hvec _
  have e4 : (![j, l, n] = ![i, k, m] ∘ ⇑(Equiv.swap (1 : Fin 3) 2)) ↔ j = i ∧ l = m ∧ n = k := hvec _
  have e5 : (![j, l, n] = ![i, k, m] ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))) ↔ j = k ∧ l = m ∧ n = i :=
    hvec _
  have e6 : (![j, l, n] = ![i, k, m] ∘ ⇑(Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3))) ↔ j = m ∧ l = i ∧ n = k :=
    hvec _
  have c1 : Weingarten.cycles3 1 = 3 := by decide
  have c2 : Weingarten.cycles3 (Equiv.swap 0 1) = 2 := by decide
  have c3 : Weingarten.cycles3 (Equiv.swap 0 2) = 2 := by decide
  have c4 : Weingarten.cycles3 (Equiv.swap 1 2) = 2 := by decide
  have c5 : Weingarten.cycles3 (Equiv.swap 0 1 * Equiv.swap 1 2) = 1 := by decide
  have c6 : Weingarten.cycles3 (Equiv.swap 1 2 * Equiv.swap 0 1) = 1 := by decide
  have hq : (d : ℂ) * ((d : ℂ) ^ 2 - 1) * ((d : ℂ) ^ 2 - 4) = (d : ℂ) * (d - 1) * (d + 1) * (d - 2) * (d + 2) := by
    ring
  rw [h, Weingarten.twirlK_k3_tpow_diagonal_apply hd _ hc0', hp, hq, Weingarten.sum_perm_fin_three]
  simp only [e1, e2, e3, e4, e5, e6, c1, c2, c3, c4, c5, c6]
  norm_num only [ite_true, ite_false]
  ring

/-- `E C̃_xx³` -/
theorem H_val (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) (x : Fin d) :
    m3 c x x x x x x = 2 * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ) / ((d : ℂ) * (d + 1) * (d + 2)) := by
  obtain ⟨h0, h1, h1', h2', h2⟩ := d_ne hd
  simp only [m3_eq hc0 hd, and_self, ite_true]
  field_simp
  ring

/-- `E C̃_xx² C̃_yy` -/
theorem K_val (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {x y : Fin d} (hxy : x ≠ y) :
    m3 c x x x x y y
      = -(2 * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ)) / ((d : ℂ) * (d + 1) * (d + 2) * (d - 1)) := by
  obtain ⟨h0, h1, h1', h2', h2⟩ := d_ne hd
  simp only [m3_eq hc0 hd, hxy, hxy.symm, and_self, and_false, ite_true, ite_false]
  field_simp
  ring

/-- `E C̃_xx |C̃_xy|²` -/
theorem G_val (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {x y : Fin d} (hxy : x ≠ y) :
    m3 c x x x y y x = ((Rqc.PowerSums.p c 3 : ℝ) : ℂ) / (((d : ℂ) - 1) * (d + 1) * (d + 2)) := by
  obtain ⟨h0, h1, h1', h2', h2⟩ := d_ne hd
  simp only [m3_eq hc0 hd, hxy, hxy.symm, and_self, and_false, false_and, ite_true, ite_false]
  field_simp
  ring

/-- `E C̃_zz |C̃_xy|²` -/
theorem L_val (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {x y z : Fin d} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    m3 c z z x y y x
      = -(2 * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ)) / (((d : ℂ) - 2) * (d - 1) * (d + 1) * (d + 2)) := by
  obtain ⟨h0, h1, h1', h2', h2⟩ := d_ne hd
  simp only [m3_eq hc0 hd, hxy, hxy.symm, hxz, hxz.symm, hyz, hyz.symm, and_self, and_false, false_and, ite_true,
    ite_false]
  field_simp
  ring

/-- `E C̃_xy C̃_yz C̃_zx` -/
theorem F_val (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {x y z : Fin d} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) :
    m3 c x y y z z x
      = (d : ℂ) * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ) / (((d : ℂ) - 2) * (d - 1) * (d + 1) * (d + 2)) := by
  obtain ⟨h0, h1, h1', h2', h2⟩ := d_ne hd
  simp only [m3_eq hc0 hd, hxy, hxy.symm, hxz, hxz.symm, hyz, hyz.symm, and_self, and_false, false_and, ite_true,
    ite_false]
  field_simp
  ring

/-- `E C̃_xx C̃_yy C̃_zz` -/
theorem D_val (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {x y z : Fin d} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) :
    m3 c x x y y z z
      = 4 * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ) / ((d : ℂ) * (d - 1) * (d + 1) * (d - 2) * (d + 2)) := by
  simp only [m3_eq hc0 hd, hxy, hxy.symm, hxz, hxz.symm, hyz, hyz.symm, and_self, and_false, false_and, ite_true,
    ite_false]
  ring

end values

/-! ## Main statements (real-valued) -/

section main

variable {c}

theorem Ct_diag_real (U : UG d) (k : Fin d) : (((Ct c U k k).re : ℝ) : ℂ) = Ct c U k k := by
  have h := Ct_star c U k k
  exact Complex.conj_eq_iff_re.mp h

/-- `E C̃_kk = 0` (complex form) -/
theorem E_diag_complex (hc0 : ∑ i, c i = 0) (k : Fin d) : ∫ U, Ct c U k k ∂haarU = 0 := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => by subst h; exact k.elim0
  have h := congrFun (congrFun (twirl_eq (Dm c) hd) k) k
  simp only [twirl, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, trace_Dm, hc0] at h
  simp only [Ct, h, Complex.ofReal_zero, zero_div]

/-- **`E C̃_kk = 0`** -/
theorem E_diag (hc0 : ∑ i, c i = 0) (k : Fin d) : ∫ U, (Ct c U k k).re ∂haarU = 0 := by
  rw [integral_re_haarU (by fun_prop), E_diag_complex hc0, Complex.zero_re]

theorem trace_Dm2 : (Dm c * Dm c).trace = ((Rqc.PowerSums.p c 2 : ℝ) : ℂ) := by
  simp only [Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq,
    Rqc.PowerSums.p]
  push_cast; congr 1; ext i; ring

theorem d2_ne (hd : 2 ≤ d) : (d : ℂ) * ((d : ℂ) ^ 2 - 1) ≠ 0 := by
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have : ((d * (d ^ 2 - 1) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; apply mul_ne_zero <;> nlinarith
  exact_mod_cast this

/-- **`E |C̃_ik|² = p₂/(d²-1)`** for `i ≠ k` -/
theorem E_offdiag_sq (hc0 : ∑ i, c i = 0) (hd : 2 ≤ d) {i k : Fin d} (hik : i ≠ k) :
    ∫ U, ‖Ct c U i k‖ ^ 2 ∂haarU = Rqc.PowerSums.p c 2 / ((d : ℝ) ^ 2 - 1) := by
  have h := twirl2_apply (Dm c) (i, k) (k, i)
  rw [twirl2_eq (Dm c) hd] at h
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, swapOp,
    Matrix.of_apply, Prod.mk.injEq, hik, Ne.symm hik, and_self, ite_true, ite_false,
    mul_zero, mul_one, zero_add, trace_Dm, hc0, trace_Dm2] at h
  have hpt : ∀ U : UG d, ‖Ct c U i k‖ ^ 2 = (Ct c U i k * Ct c U k i).re := by
    intro U
    rw [← Ct_star c U i k, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  simp only [hpt]
  rw [integral_re_haarU (by fun_prop), ← h]
  have hne := d2_ne hd
  have : ((d : ℂ) * (((Rqc.PowerSums.p c 2 : ℝ) : ℂ)) - ((0 : ℝ) : ℂ) ^ 2) / ((d : ℂ) * ((d : ℂ) ^ 2 - 1))
      = (((Rqc.PowerSums.p c 2 / ((d : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by
    have hd0 : (d : ℂ) ≠ 0 := left_ne_zero_of_mul hne
    push_cast
    field_simp
    ring
  rw [this, Complex.ofReal_re]

/-- **`E C̃_kk² = p₂/(d(d+1))`** -/
theorem E_diag_sq (hc0 : ∑ i, c i = 0) (hd : 2 ≤ d) (k : Fin d) :
    ∫ U, (Ct c U k k).re ^ 2 ∂haarU = Rqc.PowerSums.p c 2 / ((d : ℝ) * (d + 1)) := by
  have h := twirl2_apply (Dm c) (k, k) (k, k)
  rw [twirl2_eq (Dm c) hd] at h
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, swapOp,
    Matrix.of_apply, and_self, ite_true, mul_one, trace_Dm, hc0, trace_Dm2] at h
  have hpt : ∀ U : UG d, (Ct c U k k).re ^ 2 = (Ct c U k k * Ct c U k k).re := by
    intro U
    rw [← Ct_diag_real U k, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re, sq]
  simp only [hpt]
  rw [integral_re_haarU (by fun_prop), ← h]
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hne := d2_ne hd
  have hd0 : (d : ℂ) ≠ 0 := left_ne_zero_of_mul hne
  have hd1 : (d : ℂ) - 1 ≠ 0 := by
    have : ((d - 1 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; linarith
    exact_mod_cast this
  have hd1' : (d : ℂ) + 1 ≠ 0 := by
    have : ((d + 1 : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; linarith
    exact_mod_cast this
  have : ((d : ℂ) * ((0 : ℝ) : ℂ) ^ 2 - ((Rqc.PowerSums.p c 2 : ℝ) : ℂ)) / ((d : ℂ) * ((d : ℂ) ^ 2 - 1))
      + ((d : ℂ) * ((Rqc.PowerSums.p c 2 : ℝ) : ℂ) - ((0 : ℝ) : ℂ) ^ 2) / ((d : ℂ) * ((d : ℂ) ^ 2 - 1))
      = (((Rqc.PowerSums.p c 2 / ((d : ℝ) * (d + 1))) : ℝ) : ℂ) := by
    have : (d : ℂ) ^ 2 - 1 = ((d : ℂ) - 1) * (d + 1) := by ring
    rw [this]
    push_cast
    field_simp
    ring
  rw [this, Complex.ofReal_re]

/-- **`E C̃_kk³ = 2 p₃/(d(d+1)(d+2))`** -/
theorem E_diag_cube (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) (k : Fin d) :
    ∫ U, (Ct c U k k).re ^ 3 ∂haarU = 2 * Rqc.PowerSums.p c 3 / ((d : ℝ) * (d + 1) * (d + 2)) := by
  have hpt : ∀ U : UG d, (Ct c U k k).re ^ 3 = (Ct c U k k * Ct c U k k * Ct c U k k).re := by
    intro U
    rw [← Ct_diag_real U k, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.ofReal_re]; ring
  simp only [hpt]
  rw [integral_re_haarU (by fun_prop), m3_def, H_val hc0 hd]
  have : 2 * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ) / ((d : ℂ) * (d + 1) * (d + 2))
      = (((2 * Rqc.PowerSums.p c 3 / ((d : ℝ) * (d + 1) * (d + 2))) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_re]

/-- **`E ‖b‖² = k p₂/(d²-1)`** for the column `b = (C̃_ik)_{i<k}` -/
theorem E_colAbove_normSq (hc0 : ∑ i, c i = 0) (k : ℕ) (hk : k < d) :
    ∫ U, ∑ i : Fin k, ‖Rqc.colAbove k hk (Ct c U) i‖ ^ 2 ∂haarU
      = k * Rqc.PowerSums.p c 2 / ((d : ℝ) ^ 2 - 1) := by
  simp only [Rqc.colAbove]
  rw [integral_finsetSum _ (fun i _ => integrable_haarU_of_continuous _
    (by fun_prop : Continuous fun U : UG d => ‖Ct c U (Fin.castLE hk.le i) ⟨k, hk⟩‖ ^ 2))]
  have : ∀ i : Fin k, ∫ U, ‖Ct c U (Fin.castLE hk.le i) ⟨k, hk⟩‖ ^ 2 ∂haarU
      = Rqc.PowerSums.p c 2 / ((d : ℝ) ^ 2 - 1) := by
    intro i
    have hne : Fin.castLE hk.le i ≠ ⟨k, hk⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    exact E_offdiag_sq hc0 (by have := i.isLt; omega) hne
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `b† C' b = Σ_{i,j<k} C̃_ki C̃_ij C̃_jk` -/
theorem bCb_eq (k : ℕ) (hk : k < d) (U : UG d) :
    star (Rqc.colAbove k hk (Ct c U)) ⬝ᵥ
        (Rqc.topLeft k hk.le (Ct c U) *ᵥ Rqc.colAbove k hk (Ct c U))
      = ∑ i : Fin k, ∑ j : Fin k, Ct c U ⟨k, hk⟩ (Fin.castLE hk.le i) *
          Ct c U (Fin.castLE hk.le i) (Fin.castLE hk.le j) * Ct c U (Fin.castLE hk.le j) ⟨k, hk⟩ := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Rqc.colAbove, Rqc.topLeft,
    Ct_star, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **`E b† C' b = k (d k - 2) p₃ / ((d-2)(d-1)(d+1)(d+2))`** -/
theorem E_bCb (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) (k : ℕ) (hk : k < d) :
    ∫ U, (star (Rqc.colAbove k hk (Ct c U)) ⬝ᵥ
        (Rqc.topLeft k hk.le (Ct c U) *ᵥ Rqc.colAbove k hk (Ct c U))).re ∂haarU
      = k * (d * k - 2) * Rqc.PowerSums.p c 3 / (((d : ℝ) - 2) * (d - 1) * (d + 1) * (d + 2)) := by
  simp only [bCb_eq]
  rw [integral_re_haarU (by fun_prop), integral_finsetSum _ (fun i _ => integrable_haarU_of_continuous _ (by fun_prop))]
  set K : Fin d := ⟨k, hk⟩
  set ι := Fin.castLE hk.le
  have hιK : ∀ i, ι i ≠ K := by
    intro i h; have := congrArg Fin.val h; simp [ι, K] at this; omega
  set G := ((Rqc.PowerSums.p c 3 : ℝ) : ℂ) / (((d : ℂ) - 1) * (d + 1) * (d + 2))
  set F := (d : ℂ) * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ) / (((d : ℂ) - 2) * (d - 1) * (d + 1) * (d + 2))
  have hrow : ∀ i : Fin k, ∫ U, ∑ j : Fin k, Ct c U K (ι i) * Ct c U (ι i) (ι j) * Ct c U (ι j) K
      ∂haarU = G + ((k : ℂ) - 1) * F := by
    intro i
    rw [integral_finsetSum _ (fun j _ => integrable_haarU_of_continuous _ (by fun_prop))]
    refine sum_split1 i _ G F ?_ ?_
    · show m3 c K (ι i) (ι i) (ι i) (ι i) K = G
      rw [m3_swap12, m3_swap23]; exact G_val hc0 hd (hιK i)
    · intro j hj
      show m3 c K (ι i) (ι i) (ι j) (ι j) K = F
      exact F_val hc0 hd (Ne.symm (hιK i)) (Ne.symm (hιK j))
        (fun h => hj (Fin.castLE_injective hk.le h).symm)
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨h0, h1, h1', h2', h2⟩ := d_ne hd
  have : (k : ℂ) * (G + ((k : ℂ) - 1) * F)
      = (((k * (d * k - 2) * Rqc.PowerSums.p c 3 / (((d : ℝ) - 2) * (d - 1) * (d + 1) * (d + 2)))
          : ℝ) : ℂ) := by
    simp only [G, F]
    push_cast
    field_simp
    ring
  rw [this, Complex.ofReal_re]

end main

end Rqc.Cubic
