import RqcLean.Haar.Twirl2
import RqcLean.Matrix.Pivot
import RqcLean.Spectral.PowerSums
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Haar moments of degree at most three (Lemmas inv, deg2, deg3 and Cor. means of the pivot note)

`C = diag(c)` with `Σ c_i = 0`, `C̃ = U C U†` under Haar measure on `U(d)`. By invariance only
(no Weingarten calculus): diagonal phases (`m3_phase`), permutations (`m3_perm`), the polarised
degree-two twirl (`polar`, from `Rqc.twirl2_eq`), `tr C̃ = 0`, and one rational rotation
(`rel_R`, via `rotU`), the five pattern moments `h₃, k₃, g₃, l₃, f₃` are determined (`solve`).
Main results: `E_diag`, `E_offdiag_sq`, `E_diag_sq`, `E_diag_cube`, `E_colAbove_normSq`, `E_bCb`
(`E b†C'b = E₃(k+1)`).

All declarations live in the nested namespace `Rqc.Cubic` (flat names such as `solve`, `polar`, `d_ne`,
`K_eq` are too generic for `Rqc`). `Dm` and `Ct` are abbreviations, so `Ct c U = cj U (Dm c)` is seen through by
`simp`, `rfl` and `change`. The lemma `continuous_Ct_apply` carries the `fun_prop` attribute: the continuity of
`U ↦ Ct c U i j` is what `fun_prop` uses for all integrability side goals of this file and of the downstream moment
tables (`RqcLean.Haar.DiagMoments`). The three `Mathlib` imports `Deriv.Inv`, `Deriv.Slope`, `Vandermonde` are not
used by the code; they keep the `Mathlib` import closure of the project module that this file replaces.
-/

open MeasureTheory Matrix

noncomputable section

namespace Rqc.Cubic

variable {d : ℕ} (c : Fin d → ℝ)

/-- the diagonal matrix `C = diag(c)` -/
abbrev Dm : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => (c i : ℂ)

/-- `C̃ = U C U†` -/
abbrev Ct (U : UG d) : Matrix (Fin d) (Fin d) ℂ := cj U (Dm c)

theorem Ct_mul (V U : UG d) : Ct c (V * U) = cj V (Ct c U) := by
  simp only [Ct, cj, Submonoid.coe_mul, star_mul, Matrix.mul_assoc]

/-- the basic invariance: `E f(V C̃ V†) = E f(C̃)` -/
theorem E_inv (V : UG d) (f : Matrix (Fin d) (Fin d) ℂ → ℂ) :
    ∫ U, f (cj V (Ct c U)) ∂haarU = ∫ U, f (Ct c U) ∂haarU := by
  simp_rw [← Ct_mul]
  exact integral_mul_left_eq_self (fun U => f (Ct c U)) V

@[fun_prop]
theorem continuous_Ct_apply (i j : Fin d) : Continuous fun U : UG d => Ct c U i j :=
  (continuous_conj (Dm c)).matrix_elem i j

theorem Ct_star (U : UG d) (i j : Fin d) : star (Ct c U i j) = Ct c U j i := by
  have h : (Ct c U)ᴴ = Ct c U := by
    simp only [Ct, cj, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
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
  simp only [cj, permU, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix]
  simp only [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul,
    Matrix.submatrix_apply, id, Equiv.Perm.inv_def, Equiv.symm_symm]

theorem m3_perm (σ : Equiv.Perm (Fin d)) (i j k l m n : Fin d) :
    m3 c (σ i) (σ j) (σ k) (σ l) (σ m) (σ n) = m3 c i j k l m n := by
  have := E_inv c (permU σ) fun M => M i j * M k l * M m n
  simp only [cj_perm_apply] at this
  exact this


/-! ### Diagonal phases -/

/-- multiplicity of `a` in the index triple `(x, y, z)` -/
def cnt3 (a x y z : Fin d) : ℕ :=
  (if x = a then 1 else 0) + (if y = a then 1 else 0) + (if z = a then 1 else 0)

theorem cnt3_le (a x y z : Fin d) : cnt3 a x y z ≤ 3 := by
  unfold cnt3; split_ifs <;> omega

theorem phase_ne_one3 {a b : ℕ} (ha : a ≤ 3) (hb : b ≤ 3) (hab : a ≠ b) :
    Complex.I ^ a * (star Complex.I) ^ b ≠ 1 := by
  rw [Complex.star_def, Complex.conj_I]
  interval_cases a <;> interval_cases b <;> first
    | exact absurd rfl hab
    | norm_num [pow_succ, Complex.ext_iff]

theorem phase_fn (a x : Fin d) :
    (if x = a then Complex.I else 1) = Complex.I ^ (if x = a then 1 else 0) := by
  split_ifs <;> simp

theorem cj_phase_apply (a : Fin d) (M : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    cj (phaseU a) M i j
      = Complex.I ^ (if i = a then 1 else 0) * M i j * (star Complex.I) ^ (if j = a then 1 else 0) := by
  simp only [cj, phaseU, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply]
  rw [phase_fn, phase_fn, star_pow]

/-- **(Φ)**: a degree-three moment vanishes unless the row and column multisets agree -/
theorem m3_phase (a : Fin d) {i j k l m n : Fin d} (h : cnt3 a i k m ≠ cnt3 a j l n) :
    m3 c i j k l m n = 0 := by
  have hE := E_inv c (phaseU a) fun M => M i j * M k l * M m n
  simp only [cj_phase_apply] at hE
  set z := Complex.I ^ cnt3 a i k m * (star Complex.I) ^ cnt3 a j l n with hz
  have hpt : ∀ U : UG d, Complex.I ^ (if i = a then 1 else 0) * Ct c U i j *
      (star Complex.I) ^ (if j = a then 1 else 0) *
      (Complex.I ^ (if k = a then 1 else 0) * Ct c U k l * (star Complex.I) ^ (if l = a then 1 else 0)) *
      (Complex.I ^ (if m = a then 1 else 0) * Ct c U m n * (star Complex.I) ^ (if n = a then 1 else 0))
      = z * (Ct c U i j * Ct c U k l * Ct c U m n) := by
    intro U
    simp only [hz, cnt3, pow_add]
    ring
  simp only [hpt, integral_const_mul] at hE
  have hne : z ≠ 1 := phase_ne_one3 (cnt3_le _ _ _ _) (cnt3_le _ _ _ _) h
  have h2 : (z - 1) * m3 c i j k l m n = 0 := by
    unfold m3; rw [sub_mul, hE, one_mul, sub_self]
  rcases mul_eq_zero.mp h2 with h0 | h0
  · exact absurd (sub_eq_zero.mp h0) hne
  · exact h0

/-! ### Permutations -/

theorem exists_perm_triple {a b e a' b' e' : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (hab' : a' ≠ b') (hae' : a' ≠ e') (hbe' : b' ≠ e') :
    ∃ σ : Equiv.Perm (Fin d), σ a = a' ∧ σ b = b' ∧ σ e = e' := by
  obtain ⟨σ0, h1, h2⟩ := exists_perm_pair hab hab'
  have hx1 : σ0 e ≠ a' := by rw [← h1]; exact fun h => hae (σ0.injective h).symm
  have hx2 : σ0 e ≠ b' := by rw [← h2]; exact fun h => hbe (σ0.injective h).symm
  refine ⟨Equiv.swap (σ0 e) e' * σ0, ?_, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, h1]
    exact Equiv.swap_apply_of_ne_of_ne hx1.symm hae'
  · simp only [Equiv.Perm.mul_apply, h2]
    exact Equiv.swap_apply_of_ne_of_ne hx2.symm hbe'
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]


theorem m3_def (i j k l m n : Fin d) :
    ∫ U, Ct c U i j * Ct c U k l * Ct c U m n ∂haarU = m3 c i j k l m n := rfl

/-! ### The polarised degree-two twirl -/

theorem cj_add (U : UG d) (X Y : Matrix (Fin d) (Fin d) ℂ) : cj U (X + Y) = cj U X + cj U Y := by
  simp only [cj, Matrix.mul_add, Matrix.add_mul]

theorem twirl2_apply (X : Matrix (Fin d) (Fin d) ℂ) (p q : Fin d × Fin d) :
    twirl2 X p q = ∫ U, cj U X p.1 q.1 * cj U X p.2 q.2 ∂haarU := by
  simp only [twirl2, Matrix.of_apply]; rfl

/-- polarisation of `twirl2_eq`: the symmetrised bilinear degree-two twirl -/
theorem polar (X Y : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (p q : Fin d × Fin d) :
    ∫ U, (cj U X p.1 q.1 * cj U Y p.2 q.2 + cj U Y p.1 q.1 * cj U X p.2 q.2) ∂haarU
      = (2 * d * X.trace * Y.trace - (X * Y).trace - (Y * X).trace) / (d * (d ^ 2 - 1))
          * (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) p q
        + (d * ((X * Y).trace + (Y * X).trace) - 2 * X.trace * Y.trace) / (d * (d ^ 2 - 1))
          * swapOp p q := by
  have e1 := congrFun (congrFun (twirl2_eq (X + Y) hd) p) q
  have e2 := congrFun (congrFun (twirl2_eq X hd) p) q
  have e3 := congrFun (congrFun (twirl2_eq Y hd) p) q
  rw [twirl2_apply] at e1 e2 e3
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, cj_add] at e1 e2 e3
  have hX : Continuous fun U : UG d => cj U X p.1 q.1 := (continuous_conj X).matrix_elem _ _
  have hX' : Continuous fun U : UG d => cj U X p.2 q.2 := (continuous_conj X).matrix_elem _ _
  have hY : Continuous fun U : UG d => cj U Y p.1 q.1 := (continuous_conj Y).matrix_elem _ _
  have hY' : Continuous fun U : UG d => cj U Y p.2 q.2 := (continuous_conj Y).matrix_elem _ _
  have hpt : ∀ U : UG d, cj U X p.1 q.1 * cj U Y p.2 q.2 + cj U Y p.1 q.1 * cj U X p.2 q.2
      = (cj U X p.1 q.1 + cj U Y p.1 q.1) * (cj U X p.2 q.2 + cj U Y p.2 q.2)
        - cj U X p.1 q.1 * cj U X p.2 q.2 - cj U Y p.1 q.1 * cj U Y p.2 q.2 := fun U => by ring
  simp only [hpt]
  have i1 : Integrable (fun U : UG d => (cj U X p.1 q.1 + cj U Y p.1 q.1) *
      (cj U X p.2 q.2 + cj U Y p.2 q.2)) haarU := integrable_haarU_of_continuous _ ((hX.add hY).mul (hX'.add hY'))
  have i2 : Integrable (fun U : UG d => cj U X p.1 q.1 * cj U X p.2 q.2) haarU := integrable_haarU_of_continuous _ (hX.mul hX')
  have i3 : Integrable (fun U : UG d => cj U Y p.1 q.1 * cj U Y p.2 q.2) haarU := integrable_haarU_of_continuous _ (hY.mul hY')
  have i12 : Integrable (fun U : UG d => (cj U X p.1 q.1 + cj U Y p.1 q.1) *
      (cj U X p.2 q.2 + cj U Y p.2 q.2) - cj U X p.1 q.1 * cj U X p.2 q.2) haarU := i1.sub i2
  rw [integral_sub i12 i3, integral_sub i1 i2, e1, e2, e3]
  simp only [Matrix.trace_add, Matrix.add_mul, Matrix.mul_add]
  ring

/-! ### Pattern constants -/

section patterns

variable {c}

theorem K_eq {x y x' y' : Fin d} (h : x ≠ y) (h' : x' ≠ y') :
    m3 c x x x x y y = m3 c x' x' x' x' y' y' := by
  obtain ⟨σ, h1, h2⟩ := exists_perm_pair h h'
  have := m3_perm c σ x x x x y y
  rw [h1, h2] at this; exact this.symm

theorem G_eq {x y x' y' : Fin d} (h : x ≠ y) (h' : x' ≠ y') :
    m3 c x x x y y x = m3 c x' x' x' y' y' x' := by
  obtain ⟨σ, h1, h2⟩ := exists_perm_pair h h'
  have := m3_perm c σ x x x y y x
  rw [h1, h2] at this; exact this.symm

theorem H_eq (x x' : Fin d) : m3 c x x x x x x = m3 c x' x' x' x' x' x' := by
  have := m3_perm c (Equiv.swap x x') x x x x x x
  rw [Equiv.swap_apply_left] at this; exact this.symm

theorem L_eq {x y z x' y' z' : Fin d} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxy' : x' ≠ y') (hxz' : x' ≠ z') (hyz' : y' ≠ z') :
    m3 c z z x y y x = m3 c z' z' x' y' y' x' := by
  obtain ⟨σ, h1, h2, h3⟩ := exists_perm_triple hxy hxz hyz hxy' hxz' hyz'
  have := m3_perm c σ z z x y y x
  rw [h1, h2, h3] at this; exact this.symm

theorem F_eq {x y z x' y' z' : Fin d} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxy' : x' ≠ y') (hxz' : x' ≠ z') (hyz' : y' ≠ z') :
    m3 c x y y z z x = m3 c x' y' y' z' z' x' := by
  obtain ⟨σ, h1, h2, h3⟩ := exists_perm_triple hxy hxz hyz hxy' hxz' hyz'
  have := m3_perm c σ x y y z z x
  rw [h1, h2, h3] at this; exact this.symm

end patterns

/-! ### Splitting sums over `Fin d` -/

theorem sum_split1 (x : Fin d) (F : Fin d → ℂ) (A Z : ℂ)
    (hA : F x = A) (hZ : ∀ z, z ≠ x → F z = Z) : ∑ z, F z = A + ((d : ℂ) - 1) * Z := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hA,
    Finset.sum_congr rfl fun z hz => hZ z (Finset.ne_of_mem_erase hz), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact x.elim0)
  push_cast [this]; ring

theorem sum_split2 {x y : Fin d} (hxy : x ≠ y) (F : Fin d → ℂ) (A B Z : ℂ)
    (hA : F x = A) (hB : F y = B) (hZ : ∀ z, z ≠ x → z ≠ y → F z = Z) :
    ∑ z, F z = A + B + ((d : ℂ) - 2) * Z := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hA,
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩), hB,
    Finset.sum_congr rfl fun z hz => hZ z (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz))
      (Finset.ne_of_mem_erase hz), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : 2 ≤ d := by
    have := Fintype.card_le_of_injective (fun i : Fin 2 => if i = 0 then x else y) (by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
    simpa using this
  have h2 : ((d - 1 - 1 : ℕ) : ℂ) = (d : ℂ) - 2 := by
    rw [Nat.sub_sub, Nat.cast_sub this]; norm_num
  rw [h2]; ring


/-! ### Five linear relations -/

section relations

variable {c}

theorem trace_Dm : (Dm c).trace = ((∑ i, c i : ℝ) : ℂ) := by
  simp [Matrix.trace, Matrix.diagonal_apply_eq]

theorem trace_Dm3 : (Dm c * (Dm c * Dm c)).trace = ((Rqc.PowerSums.p c 3 : ℝ) : ℂ) := by
  simp only [Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq,
    Rqc.PowerSums.p]
  push_cast; congr 1; ext i; ring

theorem trace_Dm3' : (Dm c * Dm c * Dm c).trace = ((Rqc.PowerSums.p c 3 : ℝ) : ℂ) := by
  rw [Matrix.mul_assoc]; exact trace_Dm3

theorem cj_sq_apply (U : UG d) (i j : Fin d) :
    cj U (Dm c * Dm c) i j = ∑ z, Ct c U i z * Ct c U z j := by
  rw [← cj_mul, Matrix.mul_apply]


/-- (v) `h₃ + (d-1) k₃ = 0` -/
theorem rel_v (hc0 : ∑ i, c i = 0) {a b : Fin d} (hab : a ≠ b) :
    m3 c a a a a a a + ((d : ℂ) - 1) * m3 c a a a a b b = 0 := by
  have hs : ∑ z, m3 c a a a a z z = 0 := by
    unfold m3
    rw [← integral_finsetSum _ (fun z _ => integrable_haarU_of_continuous _ (by fun_prop))]
    have : ∀ U : UG d, ∑ z, Ct c U a a * Ct c U a a * Ct c U z z = 0 := by
      intro U; rw [← Finset.mul_sum, trace_Ct c U hc0, mul_zero]
    simp [this]
  rwa [sum_split1 a (fun z => m3 c a a a a z z) (m3 c a a a a a a) (m3 c a a a a b b) rfl
    (fun z hz => K_eq (Ne.symm hz) hab)] at hs

/-- (vii) `2 g₃ + (d-2) l₃ = 0` -/
theorem rel_vii (hc0 : ∑ i, c i = 0) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) :
    2 * m3 c a a a b b a + ((d : ℂ) - 2) * m3 c e e a b b a = 0 := by
  have hs : ∑ z, m3 c z z a b b a = 0 := by
    unfold m3
    rw [← integral_finsetSum _ (fun z _ => integrable_haarU_of_continuous _ (by fun_prop))]
    have : ∀ U : UG d, ∑ z, Ct c U z z * Ct c U a b * Ct c U b a = 0 := by
      intro U; rw [← Finset.sum_mul, ← Finset.sum_mul, trace_Ct c U hc0, zero_mul, zero_mul]
    simp [this]
  rw [sum_split2 hab (fun z => m3 c z z a b b a) (m3 c a a a b b a) (m3 c a a a b b a) (m3 c e e a b b a) rfl
    (by rw [m3_swap23 c b b a b b a]; exact G_eq (Ne.symm hab) hab)
    (fun z hza hzb => L_eq hab (Ne.symm hza) (Ne.symm hzb) hab hae hbe)] at hs
  linear_combination hs

theorem polar_Ct (hd : 2 ≤ d) (p q : Fin d × Fin d) :
    ∫ U, (Ct c U p.1 q.1 * (∑ z, Ct c U p.2 z * Ct c U z q.2)
      + (∑ z, Ct c U p.1 z * Ct c U z q.1) * Ct c U p.2 q.2) ∂haarU
      = (2 * d * (Dm c).trace * (Dm c * Dm c).trace - 2 * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ))
            / (d * (d ^ 2 - 1)) * (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) p q
        + (2 * d * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ) - 2 * (Dm c).trace * (Dm c * Dm c).trace)
            / (d * (d ^ 2 - 1)) * swapOp p q := by
  have := polar (Dm c) (Dm c * Dm c) hd p q
  simp only [cj_sq_apply, trace_Dm3, trace_Dm3'] at this
  rw [this]; ring

/-- (viii) `2 k₃ + 2 g₃ + 2 (d-2) l₃ = -2 p₃/(d(d²-1))` -/
theorem rel_viii (hc0 : ∑ i, c i = 0) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (hd : 2 ≤ d) :
    2 * m3 c a a a a b b + 2 * m3 c a a a b b a + 2 * ((d : ℂ) - 2) * m3 c e e a b b a
      = -2 * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ) / (d * (d ^ 2 - 1)) := by
  have h := polar_Ct (c := c) hd (a, b) (a, b)
  have htr : (Dm c).trace = 0 := by rw [trace_Dm, hc0]; simp
  simp only [htr, Matrix.one_apply_eq, swapOp, Matrix.of_apply, hab, false_and, ite_false,
    mul_zero, zero_mul, add_zero, mul_one] at h
  have hs : ∫ U, (Ct c U a a * (∑ z, Ct c U b z * Ct c U z b)
      + (∑ z, Ct c U a z * Ct c U z a) * Ct c U b b) ∂haarU
      = ∑ z, (m3 c a a b z z b + m3 c a z z a b b) := by
    unfold m3
    have : ∀ U : UG d, Ct c U a a * (∑ z, Ct c U b z * Ct c U z b)
        + (∑ z, Ct c U a z * Ct c U z a) * Ct c U b b
        = ∑ z, (Ct c U a a * Ct c U b z * Ct c U z b + Ct c U a z * Ct c U z a * Ct c U b b) := by
      intro U
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => by ring
    simp only [this]
    rw [integral_finsetSum _ (fun z _ => integrable_haarU_of_continuous _ (by fun_prop))]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact integral_add (integrable_haarU_of_continuous _ (by fun_prop)) (integrable_haarU_of_continuous _ (by fun_prop))
  rw [hs, sum_split2 hab (fun z => m3 c a a b z z b + m3 c a z z a b b)
      (m3 c a a a b b a + m3 c a a a a b b)
      (m3 c a a a a b b + m3 c a a a b b a) (m3 c e e a b b a + m3 c e e a b b a)
      (by rw [m3_swap23 c a a b a a b])
      (by
        rw [m3_swap12 c a a b b b b, m3_swap23 c b b a a b b, K_eq (Ne.symm hab) hab,
          m3_swap23 c a b b a b b, m3_swap12 c a b b b b a, m3_swap23 c b b a b b a,
          G_eq (Ne.symm hab) hab])
      (fun z hza hzb => by
        rw [L_eq (x := b) (y := z) (z := a) (Ne.symm hzb) hab.symm hza hab hae hbe,
          m3_swap23 c a z z a b b, m3_swap12 c a z b b z a,
          L_eq (x := a) (y := z) (z := b) (Ne.symm hza) hab hzb hab hae hbe])] at h
  linear_combination h

/-- (iv) `4 g₃ + 2 (d-2) f₃ = 2 d p₃/(d(d²-1))` -/
theorem rel_iv (hc0 : ∑ i, c i = 0) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (hd : 2 ≤ d) :
    4 * m3 c a a a b b a + 2 * ((d : ℂ) - 2) * m3 c a b b e e a
      = 2 * d * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ) / (d * (d ^ 2 - 1)) := by
  have h := polar_Ct (c := c) hd (a, b) (b, a)
  have htr : (Dm c).trace = 0 := by rw [trace_Dm, hc0]; simp
  simp only [htr, Matrix.one_apply, swapOp, Matrix.of_apply, Prod.mk.injEq, hab, Ne.symm hab,
    and_self, ite_true, ite_false, mul_zero, zero_mul, zero_add, mul_one,
    sub_zero] at h
  have hs : ∫ U, (Ct c U a b * (∑ z, Ct c U b z * Ct c U z a)
      + (∑ z, Ct c U a z * Ct c U z b) * Ct c U b a) ∂haarU
      = ∑ z, (m3 c a b b z z a + m3 c a z z b b a) := by
    unfold m3
    have : ∀ U : UG d, Ct c U a b * (∑ z, Ct c U b z * Ct c U z a)
        + (∑ z, Ct c U a z * Ct c U z b) * Ct c U b a
        = ∑ z, (Ct c U a b * Ct c U b z * Ct c U z a + Ct c U a z * Ct c U z b * Ct c U b a) := by
      intro U
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => by ring
    simp only [this]
    rw [integral_finsetSum _ (fun z _ => integrable_haarU_of_continuous _ (by fun_prop))]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact integral_add (integrable_haarU_of_continuous _ (by fun_prop)) (integrable_haarU_of_continuous _ (by fun_prop))
  have hGb : m3 c a b b b b a = m3 c a a a b b a := by
    rw [m3_swap12 c a b b b b a, m3_swap23 c b b a b b a]; exact G_eq (Ne.symm hab) hab
  rw [hs, sum_split2 hab (fun z => m3 c a b b z z a + m3 c a z z b b a)
      (m3 c a a a b b a + m3 c a a a b b a)
      (m3 c a a a b b a + m3 c a a a b b a) (m3 c a b b e e a + m3 c a b b e e a)
      (by rw [m3_swap23 c a b b a a a, m3_swap12 c a b a a b a])
      (by rw [hGb])
      (fun z hza hzb => by
        rw [F_eq (x := a) (y := b) (z := z) hab (Ne.symm hza) (Ne.symm hzb) hab hae hbe,
          F_eq (x := a) (y := z) (z := b) (Ne.symm hza) hab hzb hab hae hbe])] at h
  linear_combination h

theorem cj_rot_apply {a b : Fin d} (hab : a ≠ b) (M : Matrix (Fin d) (Fin d) ℂ) :
    cj (rotU a b hab) M a a
      = 9/25 * M a a + 12/25 * M a b + 12/25 * M b a + 16/25 * M b b := by
  have hl : ∀ g : Fin d → ℂ, ∑ y, rotM a b a y * g y = 3/5 * g a + 4/5 * g b := by
    intro g
    simp only [rotM_row_i a b hab, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    push_cast; ring
  have hr : ∀ g : Fin d → ℂ, ∑ y, g y * star (rotM a b a y) = 3/5 * g a + 4/5 * g b := by
    intro g
    simp only [rotM_row_i a b hab, star_add, apply_ite star, star_zero, mul_add, mul_ite,
      mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  simp only [cj, rotU, Matrix.mul_apply, Matrix.star_apply]
  rw [hr, hl, hl]
  ring

/-- (R) the rotation relation `h₃ = k₃ + 2 g₃` -/
theorem rel_R {a b : Fin d} (hab : a ≠ b) :
    m3 c a a a a a a = m3 c a a a a b b + 2 * m3 c a a a b b a := by
  have hE := E_inv c (rotU a b hab) fun M => M a a ^ 3
  simp only [cj_rot_apply] at hE
  have hpt : ∀ U : UG d, (9/25 * Ct c U a a + 12/25 * Ct c U a b + 12/25 * Ct c U b a
      + 16/25 * Ct c U b b) ^ 3 =
      (729/15625:ℂ) * (Ct c U a a * Ct c U a a * Ct c U a a) +
        (3888/15625:ℂ) * (Ct c U a a * Ct c U a a * Ct c U b b) +
        (2916/15625:ℂ) * (Ct c U a a * Ct c U a a * Ct c U a b) +
        (2916/15625:ℂ) * (Ct c U a a * Ct c U a a * Ct c U b a) +
        (6912/15625:ℂ) * (Ct c U a a * Ct c U b b * Ct c U b b) +
        (10368/15625:ℂ) * (Ct c U a a * Ct c U b b * Ct c U a b) +
        (10368/15625:ℂ) * (Ct c U a a * Ct c U b b * Ct c U b a) +
        (3888/15625:ℂ) * (Ct c U a a * Ct c U a b * Ct c U a b) +
        (7776/15625:ℂ) * (Ct c U a a * Ct c U a b * Ct c U b a) +
        (3888/15625:ℂ) * (Ct c U a a * Ct c U b a * Ct c U b a) +
        (4096/15625:ℂ) * (Ct c U b b * Ct c U b b * Ct c U b b) +
        (9216/15625:ℂ) * (Ct c U b b * Ct c U b b * Ct c U a b) +
        (9216/15625:ℂ) * (Ct c U b b * Ct c U b b * Ct c U b a) +
        (6912/15625:ℂ) * (Ct c U b b * Ct c U a b * Ct c U a b) +
        (13824/15625:ℂ) * (Ct c U b b * Ct c U a b * Ct c U b a) +
        (6912/15625:ℂ) * (Ct c U b b * Ct c U b a * Ct c U b a) +
        (1728/15625:ℂ) * (Ct c U a b * Ct c U a b * Ct c U a b) +
        (5184/15625:ℂ) * (Ct c U a b * Ct c U a b * Ct c U b a) +
        (5184/15625:ℂ) * (Ct c U a b * Ct c U b a * Ct c U b a) +
        (1728/15625:ℂ) * (Ct c U b a * Ct c U b a * Ct c U b a) := fun U => by ring
  have h3 : ∀ U : UG d, Ct c U a a ^ 3 = Ct c U a a * Ct c U a a * Ct c U a a := fun U => by ring
  simp only [hpt, h3] at hE
  simp (disch := exact integrable_haarU_of_continuous _ (by fun_prop)) only [integral_add, integral_const_mul, m3_def] at hE
  rw [m3_phase c a (i := a) (j := a) (k := a) (l := a) (m := a) (n := b) (by simp [cnt3, hab.symm]),
    m3_phase c a (i := a) (j := a) (k := a) (l := a) (m := b) (n := a) (by simp [cnt3, hab.symm]),
    m3_phase c a (i := a) (j := a) (k := b) (l := b) (m := a) (n := b) (by simp [cnt3, hab.symm]),
    m3_phase c a (i := a) (j := a) (k := b) (l := b) (m := b) (n := a) (by simp [cnt3, hab.symm]),
    m3_phase c a (i := a) (j := a) (k := a) (l := b) (m := a) (n := b) (by simp [cnt3, hab.symm]),
    m3_phase c a (i := a) (j := a) (k := b) (l := a) (m := b) (n := a) (by simp [cnt3, hab.symm]),
    m3_phase c a (i := b) (j := b) (k := b) (l := b) (m := a) (n := b) (by simp [cnt3, hab.symm]),
    m3_phase c a (i := b) (j := b) (k := b) (l := b) (m := b) (n := a) (by simp [cnt3, hab.symm]),
    m3_phase c a (i := b) (j := b) (k := a) (l := b) (m := a) (n := b) (by simp [cnt3, hab.symm]),
    m3_phase c a (i := b) (j := b) (k := b) (l := a) (m := b) (n := a) (by simp [cnt3, hab.symm]),
    m3_phase c a (i := a) (j := b) (k := a) (l := b) (m := a) (n := b) (by simp [cnt3, hab.symm]),
    m3_phase c a (i := a) (j := b) (k := a) (l := b) (m := b) (n := a) (by simp [cnt3, hab.symm]),
    m3_phase c a (i := a) (j := b) (k := b) (l := a) (m := b) (n := a) (by simp [cnt3, hab.symm]),
    m3_phase c a (i := b) (j := a) (k := b) (l := a) (m := b) (n := a) (by simp [cnt3, hab.symm])] at hE
  rw [H_eq b a, m3_swap12 c a a b b b b, m3_swap23 c b b a a b b, K_eq (Ne.symm hab) hab,
    m3_swap23 c b b a b b a, G_eq (Ne.symm hab) hab] at hE
  linear_combination (-15625 / 10800 : ℂ) * hE

/-! ### Solving the linear system -/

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

/-- the solution of the five relations (Lemma deg3): `g₃`, `f₃`, `h₃` -/
theorem solve (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {a b e : Fin d} (hab : a ≠ b) (hae : a ≠ e)
    (hbe : b ≠ e) :
    m3 c a a a b b a = ((Rqc.PowerSums.p c 3 : ℝ) : ℂ) / (((d : ℂ) - 1) * (d + 1) * (d + 2)) ∧
    m3 c a b b e e a
      = (d : ℂ) * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ) / (((d : ℂ) - 2) * (d - 1) * (d + 1) * (d + 2)) ∧
    m3 c a a a a a a = 2 * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ) / ((d : ℂ) * (d + 1) * (d + 2)) := by
  obtain ⟨h0, h1, h1', h2', h2⟩ := d_ne hd
  have hv := rel_v hc0 hab
  have hR := rel_R (c := c) hab
  have hvii := rel_vii hc0 hab hae hbe
  have hviii := rel_viii hc0 hab hae hbe (by omega)
  have hiv := rel_iv hc0 hab hae hbe (by omega)
  set P := ((Rqc.PowerSums.p c 3 : ℝ) : ℂ)
  set D := (d : ℂ)
  have hden : D * (D ^ 2 - 1) ≠ 0 := by
    have : D ^ 2 - 1 = (D - 1) * (D + 1) := by ring
    rw [this]; exact mul_ne_zero h0 (mul_ne_zero h1 h1')
  rw [eq_div_iff hden] at hviii hiv
  have hG : m3 c a a a b b a * ((D - 1) * (D + 1) * (D + 2)) = P := by
    linear_combination (-1/2 : ℂ) * hviii + D * (D ^ 2 - 1) * hvii + (D ^ 2 - 1) * (hv - hR)
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_div_iff (mul_ne_zero (mul_ne_zero h1 h1') h2')]; exact hG
  · rw [eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h1) h1') h2')]
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero h0) ?_
    linear_combination (D + 2) * hiv - 4 * D * hG
  · rw [eq_div_iff (mul_ne_zero (mul_ne_zero h0 h1') h2')]
    linear_combination (D + 1) * (D + 2) * ((D - 1) * hR + hv) + 2 * hG

end relations

/-! ### The pattern values at arbitrary indices -/

section values

variable {c}

theorem three_distinct (hd : 3 ≤ d) :
    ∃ a b e : Fin d, a ≠ b ∧ a ≠ e ∧ b ≠ e :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff],
    by simp [Fin.ext_iff]⟩

theorem G_val (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {x y : Fin d} (hxy : x ≠ y) :
    m3 c x x x y y x = ((Rqc.PowerSums.p c 3 : ℝ) : ℂ) / (((d : ℂ) - 1) * (d + 1) * (d + 2)) := by
  obtain ⟨a, b, e, hab, hae, hbe⟩ := three_distinct hd
  rw [G_eq hxy hab]; exact (solve hc0 hd hab hae hbe).1

theorem F_val (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) {x y z : Fin d} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) :
    m3 c x y y z z x
      = (d : ℂ) * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ) / (((d : ℂ) - 2) * (d - 1) * (d + 1) * (d + 2)) := by
  obtain ⟨a, b, e, hab, hae, hbe⟩ := three_distinct hd
  rw [F_eq hxy hxz hyz hab hae hbe]; exact (solve hc0 hd hab hae hbe).2.1

theorem H_val (hc0 : ∑ i, c i = 0) (hd : 3 ≤ d) (x : Fin d) :
    m3 c x x x x x x = 2 * ((Rqc.PowerSums.p c 3 : ℝ) : ℂ) / ((d : ℂ) * (d + 1) * (d + 2)) := by
  obtain ⟨a, b, e, hab, hae, hbe⟩ := three_distinct hd
  rw [H_eq x a]; exact (solve hc0 hd hab hae hbe).2.2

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

/-- **`E b† C' b = k (d k - 2) p₃ / ((d-2)(d-1)(d+1)(d+2))`** (the paper's `E₃(m)`, `m = k+1`) -/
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
