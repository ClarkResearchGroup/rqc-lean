import PathGap.Qubit.Defs

/-!
# Products of Hermitian Pauli strings and their quarter rotations

The Hermitian Pauli string `hPauli p` of a label `p` is the tensor product of the matrices `1, X, Y, Z` on the sites.

## Main results

* `hPauli_eq_regKron`: `hPauli p` is the tensor product of the site matrices `sitePauli (p k)`;
* `conjTranspose_hPauli`, `hPauli_mul_self`, `hPauli_zero`: `hPauli p` is Hermitian with square `1`, and
  `hPauli 0 = 1`;
* `hPauli_mul`: `hPauli p * hPauli q = pauliPhase p q • hPauli (p + q)`, with `pauliPhase p q * pauliPhase q p = 1`;
* **`hPauli_mul_comm`**: `hPauli p * hPauli q = (-1) ^ (sympl p q) • (hPauli q * hPauli p)`;
* `pauliPhase_of_anticomm`: for anticommuting labels the phase is `i` or `-i`;
* `quarter_mem_unitaryGroup`, **`quarter_conj_hPauli`**: conjugation by the quarter rotation about `r` maps `hPauli p`
  to `hPauli (transvection r p)` or to its negative;
* `mem_axisFix_iff_quarter_conj`: this conjugation on `t` copies maps `axisFix t p` onto
  `axisFix t (transvection r p)`;
* `pauliRot θ p = exp (i θ P)` and **`mem_axisFix_iff_pauliRot`**: `axisFix t p` is the space of the operators that are
  fixed by conjugation with `(pauliRot θ p)^{⊗t}` for all real `θ`;
* `eq_hPauli_expansion`: `M = 2 ^ (-n) ∑ p, tr (hPauli p * M) • hPauli p`.
-/

open Matrix Rqc Rqc.PauliLabel
open Rqc.Weingarten (lieActι lieCommutant mem_lieCommutant)

noncomputable section

namespace PathGap.Qubit

variable {n : ℕ}

/-! ## One site -/

/-- The matrices `1, X, Z, Y` for the labels `(0, 0), (1, 0), (0, 1), (1, 1)`. -/
def sitePauli (w : ZMod 2 × ZMod 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (if w = (1, 1) then Complex.I else 1) • weyl 2 w

theorem omega_two : omega 2 = -1 := by
  rw [omega, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

theorem sitePauli_zero_zero : sitePauli (0, 0) = !![1, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sitePauli, weyl]
  exact pow_zero _

theorem sitePauli_one_zero : sitePauli (1, 0) = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sitePauli, weyl]
  exact pow_zero _

theorem sitePauli_zero_one : sitePauli (0, 1) = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sitePauli, weyl, omega_two]
  exact pow_one _

theorem sitePauli_one_one : sitePauli (1, 1) = !![0, -Complex.I; Complex.I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sitePauli, weyl, omega_two]
  exact (congrArg (Complex.I * ·) (pow_one (-1 : ℂ))).trans (mul_neg_one _)

theorem site_cases (w : ZMod 2 × ZMod 2) : w = (0, 0) ∨ w = (1, 0) ∨ w = (0, 1) ∨ w = (1, 1) := by
  revert w; decide

/-- The phase in the product of two of the matrices `1, X, Y, Z`: `XY = iZ`, `YZ = iX`, `ZX = iY`. -/
def sitePhase (a b : ZMod 2 × ZMod 2) : ℂ :=
  if a.1 * b.2 + a.2 * b.1 = 0 then 1
  else if (a, b) = ((1, 0), (1, 1)) ∨ (a, b) = ((1, 1), (0, 1)) ∨ (a, b) = ((0, 1), (1, 0)) then Complex.I
  else -Complex.I

theorem conjTranspose_sitePauli (a : ZMod 2 × ZMod 2) : (sitePauli a)ᴴ = sitePauli a := by
  rcases site_cases a with rfl | rfl | rfl | rfl <;>
    simp only [sitePauli_zero_zero, sitePauli_one_zero, sitePauli_zero_one, sitePauli_one_one] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp

theorem sitePauli_mul (a b : ZMod 2 × ZMod 2) :
    sitePauli a * sitePauli b = sitePhase a b • sitePauli (a + b) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases site_cases a with rfl | rfl | rfl | rfl <;> rcases site_cases b with rfl | rfl | rfl | rfl <;>
    simp only [Prod.mk_add_mk, add_zero, zero_add, h11, sitePauli_zero_zero, sitePauli_one_zero, sitePauli_zero_one,
      sitePauli_one_one, sitePhase] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [h11]

theorem sitePhase_comm (a b : ZMod 2 × ZMod 2) :
    sitePhase a b = (sgn (a.1 * b.2 + a.2 * b.1) : ℂ) * sitePhase b a := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases site_cases a with rfl | rfl | rfl | rfl <;> rcases site_cases b with rfl | rfl | rfl | rfl <;>
    simp [sitePhase, h11]

theorem sitePhase_mul_swap (a b : ZMod 2 × ZMod 2) : sitePhase a b * sitePhase b a = 1 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases site_cases a with rfl | rfl | rfl | rfl <;> rcases site_cases b with rfl | rfl | rfl | rfl <;>
    simp [sitePhase, h11]

/-! ## Strings -/

/-- The phase in the product of two Hermitian Pauli strings. -/
def pauliPhase (p q : PauliLabel n) : ℂ := ∏ k, sitePhase (p k) (q k)

theorem hPauli_eq_regKron (p : PauliLabel n) : hPauli p = regKron fun k => sitePauli (p k) := by
  ext x y
  simp only [hPauli, sitePauli, regKron, pauliStr, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

theorem hPauli_apply (p : PauliLabel n) (x y : Reg n 2) : hPauli p x y = ∏ k, sitePauli (p k) (x k) (y k) := by
  rw [hPauli_eq_regKron]
  rfl

@[simp] theorem hPauli_zero : hPauli (0 : PauliLabel n) = 1 := by
  rw [hPauli_eq_regKron, ← regKron_one]
  congr 1
  funext k
  change sitePauli (0, 0) = 1
  rw [sitePauli_zero_zero, Matrix.one_fin_two]

/-- `hPauli p` is Hermitian. -/
theorem conjTranspose_hPauli (p : PauliLabel n) : (hPauli p)ᴴ = hPauli p := by
  rw [hPauli_eq_regKron, conjTranspose_regKron]
  simp only [conjTranspose_sitePauli]

theorem hPauli_mul (p q : PauliLabel n) : hPauli p * hPauli q = pauliPhase p q • hPauli (p + q) := by
  simp only [hPauli_eq_regKron, regKron_mul, sitePauli_mul]
  ext x y
  simp only [regKron, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, pauliPhase,
    Pi.add_apply]

theorem sgn_sum {κ : Type*} (s : Finset κ) (f : κ → ZMod 2) : sgn (∑ k ∈ s, f k) = ∏ k ∈ s, sgn (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add, ih]

theorem pauliPhase_comm (p q : PauliLabel n) : pauliPhase p q = (sgn (sympl p q) : ℂ) * pauliPhase q p := by
  rw [sympl, sgn_sum, Complex.ofReal_prod, pauliPhase, pauliPhase, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => sitePhase_comm _ _

theorem pauliPhase_mul_swap (p q : PauliLabel n) : pauliPhase p q * pauliPhase q p = 1 := by
  rw [pauliPhase, pauliPhase, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun k _ => sitePhase_mul_swap _ _

theorem pauliPhase_mul_self (p q : PauliLabel n) : pauliPhase p q * pauliPhase p q = (sgn (sympl p q) : ℂ) := by
  have h := pauliPhase_mul_swap p q
  calc pauliPhase p q * pauliPhase p q = pauliPhase p q * ((sgn (sympl p q) : ℂ) * pauliPhase q p) := by
        rw [← pauliPhase_comm]
    _ = (sgn (sympl p q) : ℂ) * (pauliPhase p q * pauliPhase q p) := by ring
    _ = _ := by rw [h, mul_one]

/-- For anticommuting labels the phase is `i` or `-i`. -/
theorem pauliPhase_of_anticomm {p q : PauliLabel n} (h : sympl p q = 1) :
    pauliPhase p q = Complex.I ∨ pauliPhase p q = -Complex.I := by
  have h2 := pauliPhase_mul_self p q
  rw [h, sgn_one, Complex.ofReal_neg, Complex.ofReal_one, ← Complex.I_mul_I] at h2
  exact mul_self_eq_mul_self_iff.1 h2

/-- For commuting labels the phase is `1` or `-1`. -/
theorem pauliPhase_of_comm {p q : PauliLabel n} (h : sympl p q = 0) :
    pauliPhase p q = 1 ∨ pauliPhase p q = -1 := by
  have h2 := pauliPhase_mul_self p q
  rw [h, sgn_zero, Complex.ofReal_one] at h2
  exact mul_self_eq_one_iff.1 h2

/-- **Two Pauli strings commute or anticommute, as the symplectic form says.** -/
theorem hPauli_mul_comm (p q : PauliLabel n) :
    hPauli p * hPauli q = (sgn (sympl p q) : ℂ) • (hPauli q * hPauli p) := by
  rw [hPauli_mul, hPauli_mul q p, smul_smul, ← pauliPhase_comm, add_comm q p]

theorem hPauli_comm {p q : PauliLabel n} (h : sympl p q = 0) : hPauli p * hPauli q = hPauli q * hPauli p := by
  rw [hPauli_mul_comm, h, sgn_zero, Complex.ofReal_one, one_smul]

theorem hPauli_anticomm {p q : PauliLabel n} (h : sympl p q = 1) :
    hPauli p * hPauli q = -(hPauli q * hPauli p) := by
  rw [hPauli_mul_comm, h, sgn_one, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]

@[simp] theorem hPauli_mul_self (p : PauliLabel n) : hPauli p * hPauli p = 1 := by
  have h : pauliPhase p p = 1 := Finset.prod_eq_one fun k _ => by
    rw [sitePhase, ite_eq_left_iff]
    intro h
    exact absurd (by rw [mul_comm (p k).2, CharTwo.add_self_eq_zero]) h
  rw [hPauli_mul, h, one_smul, PauliLabel.add_self, hPauli_zero]

theorem hPauli_mem_unitaryGroup (p : PauliLabel n) : hPauli p ∈ Matrix.unitaryGroup (Reg n 2) ℂ := by
  rw [mem_unitaryGroup_iff_mul_conjTranspose, conjTranspose_hPauli, hPauli_mul_self]

/-! ## Rotations -/

/-- The rotation `exp (i θ P) = cos θ + i sin θ P` about the Pauli string `P` with label `p`. -/
def pauliRot (θ : ℝ) (p : PauliLabel n) : Matrix (Reg n 2) (Reg n 2) ℂ :=
  (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • hPauli p

theorem conjTranspose_pauliRot (θ : ℝ) (p : PauliLabel n) :
    (pauliRot θ p)ᴴ = (Real.cos θ : ℂ) • 1 - (Complex.I * Real.sin θ) • hPauli p := by
  rw [pauliRot, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_one, conjTranspose_hPauli,
    sub_eq_add_neg, ← neg_smul]
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul]

theorem cos_sq_add_sin_sq_complex (θ : ℝ) : (Real.cos θ : ℂ) * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq, Real.cos_sq_add_sin_sq,
    Complex.ofReal_one]

theorem pauliRot_mem_unitaryGroup (θ : ℝ) (p : PauliLabel n) :
    pauliRot θ p ∈ Matrix.unitaryGroup (Reg n 2) ℂ := by
  rw [mem_unitaryGroup_iff_mul_conjTranspose, conjTranspose_pauliRot, pauliRot]
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    hPauli_mul_self]
  have h : (Real.cos θ : ℂ) * Real.cos θ - (Complex.I * Real.sin θ) * (Complex.I * Real.sin θ) = 1 := by
    linear_combination cos_sq_add_sin_sq_complex θ - (Real.sin θ : ℂ) * Real.sin θ * Complex.I_mul_I
  calc _ = ((Real.cos θ : ℂ) * Real.cos θ - (Complex.I * Real.sin θ) * (Complex.I * Real.sin θ)) •
        (1 : Matrix (Reg n 2) (Reg n 2) ℂ) := by module
    _ = 1 := by rw [h, one_smul]

/-- The quarter rotation is the rotation by `π / 4`. -/
theorem quarter_eq_pauliRot (p : PauliLabel n) : quarter p = pauliRot (Real.pi / 4) p := by
  have h : ((√2 / 2 : ℝ) : ℂ) = ((√2 : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    congr 1
    have h2 : √2 ≠ 0 := by positivity
    field_simp
    exact Real.sq_sqrt (by norm_num)
  rw [quarter, pauliRot, Real.cos_pi_div_four, Real.sin_pi_div_four, h, smul_add, smul_smul, mul_comm Complex.I]

/-- The quarter rotation is unitary. -/
theorem quarter_mem_unitaryGroup (p : PauliLabel n) : quarter p ∈ Matrix.unitaryGroup (Reg n 2) ℂ := by
  rw [quarter_eq_pauliRot]
  exact pauliRot_mem_unitaryGroup _ p

theorem sqrt_two_inv_mul_self : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem conjTranspose_quarter (p : PauliLabel n) :
    (quarter p)ᴴ = ((√2 : ℝ) : ℂ)⁻¹ • (1 - Complex.I • hPauli p) := by
  rw [quarter, conjTranspose_smul, conjTranspose_add, conjTranspose_smul, conjTranspose_one, conjTranspose_hPauli,
    sub_eq_add_neg, ← neg_smul]
  simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal, Complex.conj_I]

/-- The quarter rotation about `r` commutes with the Pauli strings that commute with `r`. -/
theorem quarter_conj_of_comm {r p : PauliLabel n} (h : sympl p r = 0) :
    quarter r * hPauli p * (quarter r)ᴴ = hPauli p := by
  have hc : quarter r * hPauli p = hPauli p * quarter r := by
    rw [quarter, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hPauli_comm h]
  rw [hc, Matrix.mul_assoc, mul_conjTranspose_self_of_mem_unitaryGroup (quarter_mem_unitaryGroup r), Matrix.mul_one]

/-- For an anticommuting pair the quarter rotation about `R` maps `P` to `i R P`. -/
theorem quarter_conj_of_anticomm {r p : PauliLabel n} (h : sympl p r = 1) :
    quarter r * hPauli p * (quarter r)ᴴ = Complex.I • (hPauli r * hPauli p) := by
  have h1 : hPauli p * (1 - Complex.I • hPauli r) = (1 + Complex.I • hPauli r) * hPauli p := by
    rw [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
      hPauli_anticomm h, smul_neg, sub_neg_eq_add]
  have h2 : (1 + Complex.I • hPauli r) * (1 + Complex.I • hPauli r) = (2 * Complex.I) • hPauli r := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      hPauli_mul_self, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
    module
  rw [conjTranspose_quarter, quarter, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    sqrt_two_inv_mul_self, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h2, Matrix.smul_mul, smul_smul]
  congr 1
  ring

/-- **Conjugation by the quarter rotation about `r` maps `hPauli p` to `± hPauli (transvection r p)`.** -/
theorem quarter_conj_hPauli (r p : PauliLabel n) :
    quarter r * hPauli p * (quarter r)ᴴ = hPauli (transvection r p) ∨
      quarter r * hPauli p * (quarter r)ᴴ = -hPauli (transvection r p) := by
  rcases zmod_two_cases (sympl p r) with h | h
  · exact Or.inl (by rw [quarter_conj_of_comm h, transvection_of_sympl_zero h])
  · rw [quarter_conj_of_anticomm h, transvection_of_sympl_one h, hPauli_mul, smul_smul, add_comm p r]
    rcases pauliPhase_of_anticomm (p := r) (q := p) (by rw [sympl_comm, h]) with hp | hp
    · exact Or.inr (by rw [hp, Complex.I_mul_I, neg_one_smul])
    · exact Or.inl (by rw [hp, mul_neg, Complex.I_mul_I, neg_neg, one_smul])

/-! ## The operators fixed by the rotations about one axis -/

variable {t : ℕ}

theorem mem_axisFix {p : PauliLabel n} {X : Op n 2 t} :
    X ∈ axisFix t p ↔ lieActι t (hPauli p) * X = X * lieActι t (hPauli p) := Iff.rfl

/-- `X` lies in `axisFix t p` iff `hPauli p` lies in the Lie algebra of the matrices whose infinitesimal action commutes
with `X`. -/
theorem mem_axisFix_iff_mem_lieCommutant {p : PauliLabel n} {X : Op n 2 t} :
    X ∈ axisFix t p ↔ hPauli p ∈ lieCommutant t X := Iff.rfl

/-- Every operator is fixed by the rotations about the label `0`. -/
@[simp] theorem axisFix_zero : axisFix t (0 : PauliLabel n) = ⊤ := by
  refine eq_top_iff.2 fun X _ => ?_
  rw [mem_axisFix, hPauli_zero, Rqc.Weingarten.lieActι_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]

/-- If the infinitesimal action of `P` commutes with `X`, then so does `(a + b P)^{⊗t}`. -/
theorem tpowι_comm_of_mem_axisFix {p : PauliLabel n} {X : Op n 2 t} (h : X ∈ axisFix t p) (a b : ℂ) :
    tpowι t (a • 1 + b • hPauli p) * X = X * tpowι t (a • 1 + b • hPauli p) := by
  have h1 : (1 : Matrix (Reg n 2) (Reg n 2) ℂ) ∈ lieCommutant t X := by
    rw [← hPauli_zero, ← mem_axisFix_iff_mem_lieCommutant, axisFix_zero]
    exact Submodule.mem_top
  have hpow : ∀ j : ℕ, ∃ c d : ℂ, (a • 1 + b • hPauli p) ^ j = c • 1 + d • hPauli p := by
    intro j
    induction j with
    | zero => exact ⟨1, 0, by rw [pow_zero, one_smul, zero_smul, add_zero]⟩
    | succ j ih =>
      obtain ⟨c, d, hcd⟩ := ih
      refine ⟨c * a + d * b, c * b + d * a, ?_⟩
      rw [pow_succ, hcd]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        hPauli_mul_self]
      module
  refine Rqc.Weingarten.commute_tpowι_of_commute_lieActι_pow _ fun j _ => ?_
  obtain ⟨c, d, hcd⟩ := hpow j
  rw [hcd]
  exact mem_lieCommutant.1 (Submodule.add_mem _ (Submodule.smul_mem _ c h1) (Submodule.smul_mem _ d h))

/-- **`axisFix t p` is the space of the operators fixed by all rotations about `p`**, acting on `t` copies by
conjugation. -/
theorem mem_axisFix_iff_pauliRot {p : PauliLabel n} {X : Op n 2 t} :
    X ∈ axisFix t p ↔ ∀ θ : ℝ, tpowι t (pauliRot θ p) * X * (tpowι t (pauliRot θ p))ᴴ = X := by
  have hU : ∀ θ : ℝ, tpowι t (pauliRot θ p) ∈ Matrix.unitaryGroup (Fin t → Reg n 2) ℂ := fun θ =>
    tpowι_mem_unitaryGroup t ⟨_, pauliRot_mem_unitaryGroup θ p⟩
  refine ⟨fun h θ => ?_, fun h => ?_⟩
  · rw [pauliRot, tpowι_comm_of_mem_axisFix h, Matrix.mul_assoc]
    change X * (tpowι t (pauliRot θ p) * (tpowι t (pauliRot θ p))ᴴ) = X
    rw [mul_conjTranspose_self_of_mem_unitaryGroup (hU θ), Matrix.mul_one]
  · have hcomm : ∀ θ : ℝ, tpowι t (pauliRot θ p) * X = X * tpowι t (pauliRot θ p) := fun θ =>
      mul_comm_of_conj_eq (hU θ) (h θ)
    -- the derivative at `θ = 0`
    have h0 : pauliRot 0 p = 1 := by simp [pauliRot]
    have hγ : ∀ x y, HasDerivAt (fun θ : ℝ => pauliRot θ p x y) ((Complex.I • hPauli p) x y) 0 := by
      intro x y
      have hc : HasDerivAt (fun θ : ℝ => (Real.cos θ : ℂ)) 0 0 := by
        simpa using (Real.hasDerivAt_cos 0).ofReal_comp
      have hs : HasDerivAt (fun θ : ℝ => (Real.sin θ : ℂ)) 1 0 := by
        simpa using (Real.hasDerivAt_sin 0).ofReal_comp
      have h1 := (hc.mul_const ((1 : Matrix (Reg n 2) (Reg n 2) ℂ) x y)).add
        ((hs.const_mul Complex.I).mul_const (hPauli p x y))
      simpa [pauliRot, Pi.add_def] using h1
    have hT : ∀ i j : Fin t → Reg n 2, HasDerivAt (fun θ : ℝ => tpowι t (pauliRot θ p) i j)
        (lieActι t (Complex.I • hPauli p) i j) 0 := by
      intro i j
      have h1 := HasDerivAt.fun_finsetProd (u := Finset.univ) (x := (0 : ℝ))
        (f := fun m θ => pauliRot θ p (i m) (j m)) (f' := fun m => (Complex.I • hPauli p) (i m) (j m))
        fun m _ => hγ (i m) (j m)
      simp only [h0] at h1
      exact h1
    have hI : lieActι t (Complex.I • hPauli p) * X = X * lieActι t (Complex.I • hPauli p) := by
      ext i j
      have h2 : HasDerivAt (fun θ : ℝ => ∑ l, tpowι t (pauliRot θ p) i l * X l j)
          (∑ l, lieActι t (Complex.I • hPauli p) i l * X l j) 0 :=
        HasDerivAt.fun_sum fun l _ => (hT i l).mul_const (X l j)
      have h3 : HasDerivAt (fun θ : ℝ => ∑ l, X i l * tpowι t (pauliRot θ p) l j)
          (∑ l, X i l * lieActι t (Complex.I • hPauli p) l j) 0 :=
        HasDerivAt.fun_sum fun l _ => (hT l j).const_mul (X i l)
      have h4 : (fun θ : ℝ => ∑ l, tpowι t (pauliRot θ p) i l * X l j) =
          fun θ : ℝ => ∑ l, X i l * tpowι t (pauliRot θ p) l j := by
        funext θ
        simpa only [Matrix.mul_apply] using congrFun (congrFun (hcomm θ) i) j
      rw [h4] at h2
      simpa only [Matrix.mul_apply] using h2.unique h3
    have hm : -Complex.I • (Complex.I • hPauli p) ∈ lieCommutant t X := Submodule.smul_mem _ _ hI
    rwa [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at hm

/-! ## The quarter rotation on `t` copies -/

theorem quarterConj_apply (r : PauliLabel n) (X : Op n 2 t) :
    quarterConj t r X = tpowι t (quarter r) * X * (tpowι t (quarter r))ᴴ := rfl

theorem tpowι_quarter_mem_unitaryGroup (r : PauliLabel n) :
    tpowι t (quarter r) ∈ Matrix.unitaryGroup (Fin t → Reg n 2) ℂ :=
  tpowι_mem_unitaryGroup t ⟨_, quarter_mem_unitaryGroup r⟩

/-- Conjugation by the quarter rotation preserves the Hilbert–Schmidt inner product. -/
theorem trace_quarterConj (r : PauliLabel n) (X Y : Op n 2 t) :
    ((quarterConj t r X)ᴴ * quarterConj t r Y).trace = (Xᴴ * Y).trace := by
  have hU := conjTranspose_mul_self_of_mem_unitaryGroup (tpowι_quarter_mem_unitaryGroup (t := t) r)
  rw [quarterConj_apply, quarterConj_apply, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc _ = (tpowι t (quarter r) * (Xᴴ * ((tpowι t (quarter r))ᴴ * tpowι t (quarter r)) * Y *
        (tpowι t (quarter r))ᴴ)).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_comm, hU, Matrix.mul_one, Matrix.mul_assoc _ _ (tpowι t (quarter r)), hU,
      Matrix.mul_one]

/-- The operators fixed by the rotations about `p` are fixed by the quarter rotation about `p`. -/
theorem quarterConj_eq_self_of_mem_axisFix {p : PauliLabel n} {X : Op n 2 t} (h : X ∈ axisFix t p) :
    quarterConj t p X = X := by
  rw [quarterConj_apply, quarter_eq_pauliRot]
  exact mem_axisFix_iff_pauliRot.1 h _

/-- **Conjugation by the quarter rotation about `r` maps `axisFix t p` onto `axisFix t (transvection r p)`.** -/
theorem mem_axisFix_iff_quarter_conj (r p : PauliLabel n) (X : Op n 2 t) :
    quarterConj t r X ∈ axisFix t (transvection r p) ↔ X ∈ axisFix t p := by
  have hU := tpowι_quarter_mem_unitaryGroup (t := t) r
  have h1 := conjTranspose_mul_self_of_mem_unitaryGroup hU
  have hc : ∀ A B : Op n 2 t, quarterConj t r (A * B) = quarterConj t r A * quarterConj t r B := fun A B =>
    calc _ = tpowι t (quarter r) * A * 1 * B * (tpowι t (quarter r))ᴴ := by
          simp only [quarterConj_apply, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [← h1]; simp only [quarterConj_apply, Matrix.mul_assoc]
  have hinj : ∀ A B : Op n 2 t, quarterConj t r A = quarterConj t r B → A = B := fun A B hAB => by
    have e : ∀ C : Op n 2 t, (tpowι t (quarter r))ᴴ * quarterConj t r C * tpowι t (quarter r) = C := fun C =>
      calc _ = ((tpowι t (quarter r))ᴴ * tpowι t (quarter r)) * C * ((tpowι t (quarter r))ᴴ * tpowι t (quarter r)) := by
            simp only [quarterConj_apply, Matrix.mul_assoc]
        _ = C := by rw [h1, Matrix.one_mul, Matrix.mul_one]
    rw [← e A, hAB, e B]
  have hneg : ∀ (M : Matrix (Reg n 2) (Reg n 2) ℂ) (Z : Op n 2 t), -M ∈ lieCommutant t Z ↔ M ∈ lieCommutant t Z :=
    fun M Z => neg_mem_iff
  have hL : hPauli (transvection r p) ∈ lieCommutant t (quarterConj t r X) ↔
      quarter r * hPauli p * (quarter r)ᴴ ∈ lieCommutant t (quarterConj t r X) := by
    rcases quarter_conj_hPauli r p with h | h
    · rw [h]
    · rw [h, hneg]
  rw [mem_axisFix_iff_mem_lieCommutant, hL, mem_lieCommutant,
    ← Rqc.Weingarten.conj_lieActι t (quarter_mem_unitaryGroup r), mem_axisFix]
  change quarterConj t r _ * _ = _ * quarterConj t r _ ↔ _
  rw [← hc, ← hc]
  exact ⟨hinj _ _, fun h => by rw [h]⟩

/-! ## Expansion in Pauli strings -/

/-- **Expansion in Hermitian Pauli strings.** -/
theorem eq_hPauli_expansion (M : Matrix (Reg n 2) (Reg n 2) ℂ) :
    M = ((2 : ℂ) ^ n)⁻¹ • ∑ p : PauliLabel n, (hPauli p * M).trace • hPauli p := by
  have h := eq_pauliStr_expansion (n := n) (q := 2) M
  rw [Nat.cast_ofNat] at h
  refine h.trans (congrArg _ (Finset.sum_congr rfl fun (p : PauliLabel n) _ => ?_))
  have hc : ∀ k : ℕ, star (Complex.I ^ k) * Complex.I ^ k = 1 := fun k => by
    rw [star_pow, ← mul_pow, Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_pow]
  have e : ((hPauli p)ᴴ * M).trace • hPauli p = ((pauliStr (q := 2) p)ᴴ * M).trace • pauliStr (q := 2) p := by
    rw [hPauli, conjTranspose_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, smul_smul, mul_right_comm, hc, one_mul]
  rw [← e, conjTranspose_hPauli]

end PathGap.Qubit

end
