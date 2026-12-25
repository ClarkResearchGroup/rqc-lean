import Designs.TwoCopies.ConnectedBlocks.TwoCopyOperators

/-!
# The global Haar moment in the `Q_x`
-/

open Matrix MeasureTheory Finset
open scoped Kronecker

noncomputable section

namespace BlockEquilibration

open ExactEntropyStatement

variable {n q : ℕ}

/-- The parity of a configuration is `1` or `-1`. -/
theorem parity_cases (x : Config n) : parity x = 1 ∨ parity x = -1 := by
  have h : parity x ^ 2 = 1 := by
    rw [parity, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun i _ => ?_
    cases x i <;> simp [spin]
  have h' : (parity x - 1) * (parity x + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h' | h'
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

private theorem sum_prod_bool (f : Bool → ℝ) :
    ∑ y : Config n, ∏ i, f (y i) = (f true + f false) ^ n := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset Bool)) (fun _ b => f b)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp

private theorem sum_pi (hq : 2 ≤ q) : ∑ y : Config n, piWeight (q : ℝ) y = 1 := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  simp only [piWeight]
  rw [sum_prod_bool fun b => (1 + spin b / (q : ℝ)) / 2]
  simp only [spin, ↓reduceIte, Bool.false_eq_true]
  rw [show (1 + 1 / (q : ℝ)) / 2 + (1 + -1 / (q : ℝ)) / 2 = 1 by field_simp; ring, one_pow]

private theorem sum_pi_parity (hq : 2 ≤ q) :
    ∑ y : Config n, piWeight (q : ℝ) y * parity y = 1 / (q : ℝ) ^ n := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  simp only [piWeight, parity, ← Finset.prod_mul_distrib]
  rw [sum_prod_bool fun b => (1 + spin b / (q : ℝ)) / 2 * spin b]
  simp only [spin, ↓reduceIte, Bool.false_eq_true]
  rw [show (1 + 1 / (q : ℝ)) / 2 * 1 + (1 + -1 / (q : ℝ)) / 2 * -1 = 1 / q by field_simp; ring,
    one_div, inv_pow, one_div]

/-- The total weight of a parity sector: `∑_{χ(y)=s} π(y) = (1 + s q⁻ⁿ)/2`. -/
theorem sector_sum (hq : 2 ≤ q) (τ : Config n) :
    ∑ y : Config n with parity y = parity τ, piWeight (q : ℝ) y =
      (1 + parity τ / (q : ℝ) ^ n) / 2 := by
  have hs : parity τ * parity τ = 1 := by rcases parity_cases τ with h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_filter]
  have h : ∀ y : Config n, (if parity y = parity τ then piWeight (q : ℝ) y else 0) =
      (piWeight (q : ℝ) y + parity τ * (piWeight (q : ℝ) y * parity y)) / 2 := by
    intro y
    split_ifs with hy
    · rw [hy]; linear_combination (-piWeight (q : ℝ) y / 2) * hs
    · have hy' : parity y = -parity τ := by
        rcases parity_cases y with h1 | h1 <;> rcases parity_cases τ with h2 | h2 <;>
          rw [h1, h2] at hy ⊢ <;> first | exact absurd rfl hy | norm_num
      rw [hy']; linear_combination (piWeight (q : ℝ) y / 2) * hs
  simp only [h]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, sum_pi hq, sum_pi_parity hq]
  ring

private theorem conj_transfer (V : Matrix (Basis n q) (Basis n q) ℂ) (Z : Op n q) :
    dbl V * Z * (dbl V)ᴴ = ((V ⊗ₖ V) * Z.submatrix dblEquiv dblEquiv * (V ⊗ₖ V)ᴴ).submatrix
      dblEquiv.symm dblEquiv.symm := by
  rw [← Matrix.submatrix_mul_equiv _ _ _ dblEquiv.symm,
    ← Matrix.submatrix_mul_equiv _ _ _ dblEquiv.symm, ← Matrix.conjTranspose_submatrix]
  have hZ : (Z.submatrix dblEquiv dblEquiv).submatrix dblEquiv.symm dblEquiv.symm = Z := by
    ext f g; simp
  rw [hZ]
  exact congrArg (fun A => A * Z * Aᴴ) (dbl_eq_reindex V).symm

private theorem trace_transfer (A : Matrix (Basis n q × Basis n q) (Basis n q × Basis n q) ℂ) :
    (A.submatrix dblEquiv.symm dblEquiv.symm).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp dblEquiv.symm fun p => A p p

private theorem dim_ne (hD : 2 ≤ q ^ n) : ((q ^ n : ℕ) : ℂ) ≠ 0 ∧ ((q ^ n : ℕ) : ℂ) + 1 ≠ 0 ∧
    ((q ^ n : ℕ) : ℂ) - 1 ≠ 0 := by
  have hR : (2 : ℝ) ≤ ((q ^ n : ℕ) : ℝ) := by exact_mod_cast hD
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have : ((q ^ n : ℕ) : ℝ) = 0 := by exact_mod_cast h
    linarith
  · have : ((q ^ n : ℕ) : ℝ) + 1 = 0 := by exact_mod_cast h
    linarith
  · have : ((q ^ n : ℕ) : ℝ) - 1 = 0 := by exact_mod_cast h
    linarith

private theorem parity_cases_complex (x : Config n) : (parity x : ℂ) = 1 ∨ (parity x : ℂ) = -1 := by
  rcases parity_cases x with h | h <;> simp [h]

/-- `sectorWeight / tr Q_τ = 2/(D(D+χ(τ)))`. -/
private theorem sector_ratio (hq : 2 ≤ q) (hD : 2 ≤ q ^ n) (τ : Config n) :
    ((sectorWeight (q : ℝ) τ : ℝ) : ℂ) / (Qop (q := q) τ).trace =
      2 / (((q ^ n : ℕ) : ℂ) * (((q ^ n : ℕ) : ℂ) + (parity τ : ℂ))) := by
  have hp : ((piWeight (q : ℝ) τ : ℝ) : ℂ) ≠ 0 := by
    have := Qop_trace_ne (n := n) hq τ
    rw [Qop_trace] at this
    exact right_ne_zero_of_mul this
  obtain ⟨h0, h1, h2⟩ := dim_ne hD
  have hq2 : (q : ℂ) ^ (2 * n) = ((q ^ n : ℕ) : ℂ) ^ 2 := by push_cast; rw [pow_mul']
  have hc : (((1 + parity τ / (q : ℝ) ^ n) / 2 : ℝ) : ℂ) =
      (1 + (parity τ : ℂ) / ((q ^ n : ℕ) : ℂ)) / 2 := by push_cast; rfl
  rw [sectorWeight, sector_sum hq, Complex.ofReal_div, hc, Qop_trace, hq2]
  generalize ((piWeight (q : ℝ) τ : ℝ) : ℂ) = p at hp ⊢
  generalize ((q ^ n : ℕ) : ℂ) = D at *
  rcases parity_cases_complex τ with h | h <;> rw [h]
  · rw [show 1 + 1 / D = (D + 1) / D by field_simp]
    field_simp
  · have h3 : D + -1 ≠ 0 := by rwa [← sub_eq_add_neg]
    rw [show 1 + -1 / D = (D + -1) / D by field_simp]
    field_simp

private theorem moment_algebra (hq : 2 ≤ q) (hD : 2 ≤ q ^ n) (Z : Op n q) :
    ((((q ^ n : ℕ) : ℂ) * Z.trace - ((prodOp fun _ => siteSwap q) * Z).trace) /
          (((q ^ n : ℕ) : ℂ) * (((q ^ n : ℕ) : ℂ) ^ 2 - 1))) • (1 : Op n q) +
        ((((q ^ n : ℕ) : ℂ) * ((prodOp fun _ => siteSwap q) * Z).trace - Z.trace) /
          (((q ^ n : ℕ) : ℂ) * (((q ^ n : ℕ) : ℂ) ^ 2 - 1))) • (prodOp fun _ => siteSwap q) =
      ∑ τ : Config n, ∑ σ : Config n,
        (((if parity σ = parity τ then sectorWeight (q : ℝ) τ else 0 : ℝ) : ℂ) * qCoeff τ Z) •
          Qop σ := by
  obtain ⟨h0, h1, h2⟩ := dim_ne hD
  have htr : Z.trace = ∑ τ : Config n, (Qop (q := q) τ * Z).trace := by
    rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_Qop, one_mul]
  have hstr : ((prodOp fun _ => siteSwap q) * Z).trace =
      ∑ τ : Config n, (parity τ : ℂ) * (Qop (q := q) τ * Z).trace := by
    rw [← sum_parity_Qop, Finset.sum_mul, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun τ _ => by rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  rw [hstr, htr, ← sum_parity_Qop, ← sum_Qop, Finset.sum_comm, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_smul, ← add_smul, ← Finset.sum_smul]
  congr 1
  have h3 : ((q ^ n : ℕ) : ℂ) ^ 2 - 1 ≠ 0 := by
    rw [show ((q ^ n : ℕ) : ℂ) ^ 2 - 1 = (((q ^ n : ℕ) : ℂ) - 1) * (((q ^ n : ℕ) : ℂ) + 1) by ring]
    exact mul_ne_zero h2 h1
  have hterm : ∀ τ : Config n,
      ((if parity σ = parity τ then sectorWeight (q : ℝ) τ else 0 : ℝ) : ℂ) * qCoeff τ Z =
      ((((q ^ n : ℕ) : ℂ) - parity σ) / (((q ^ n : ℕ) : ℂ) * (((q ^ n : ℕ) : ℂ) ^ 2 - 1))) *
          (Qop (q := q) τ * Z).trace +
        ((((q ^ n : ℕ) : ℂ) * parity σ - 1) /
          (((q ^ n : ℕ) : ℂ) * (((q ^ n : ℕ) : ℂ) ^ 2 - 1))) *
          ((parity τ : ℂ) * (Qop (q := q) τ * Z).trace) := by
    intro τ
    have hr := sector_ratio hq hD τ
    rw [qCoeff]
    by_cases h : parity σ = parity τ
    · have e : ∀ a b c : ℂ, a * (b / c) = a / c * b := fun a b c => by ring
      simp only [h, ↓reduceIte]
      rw [e, hr]
      generalize (Qop (q := q) τ * Z).trace = t
      generalize ((q ^ n : ℕ) : ℂ) = D at *
      rcases parity_cases_complex τ with hs | hs <;> rw [hs]
      · field_simp
        ring
      · have h4 : D + -1 ≠ 0 := by rwa [← sub_eq_add_neg]
        field_simp
        ring
    · have hs' : (parity σ : ℂ) = -(parity τ : ℂ) := by
        rcases parity_cases σ with h1' | h1' <;> rcases parity_cases τ with h2' | h2' <;>
          rw [h1', h2'] at h ⊢ <;> first | exact absurd rfl h | norm_num
      simp only [h, ↓reduceIte, Complex.ofReal_zero, zero_mul]
      rw [hs']
      generalize (Qop (q := q) τ * Z).trace = t
      generalize ((q ^ n : ℕ) : ℂ) = D at *
      rcases parity_cases_complex τ with hs | hs <;> rw [hs]
      · field_simp
        ring
      · field_simp
        ring
  simp only [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- `∫ (C ⊗ C) Z (C ⊗ C)† dC` for Haar `C`, as a measure-and-prepare map. -/
theorem globalMoment_expansion (hn : 1 ≤ n) (hq : 2 ≤ q) (Z : Op n q) (f g : W n q) :
    ∫ u : U (q ^ n), (dbl (globalUnitary (n := n) (q := q) u) * Z *
        (dbl (globalUnitary (n := n) (q := q) u))ᴴ) f g ∂(haar : Measure (U (q ^ n))) =
      (∑ τ : Config n, ∑ σ : Config n,
        (((if parity σ = parity τ then sectorWeight (q : ℝ) τ else 0 : ℝ) : ℂ) * qCoeff τ Z) •
          Qop σ) f g := by
  have hD : 2 ≤ q ^ n := le_trans hq (Nat.le_self_pow (by omega) q)
  have key := twirl_general (finFunctionFinEquiv : Basis n q ≃ Fin (q ^ n)) hD
    (Z.submatrix dblEquiv dblEquiv) (dblEquiv.symm f) (dblEquiv.symm g)
  have hu : ∀ u : U (q ^ n), (dbl (globalUnitary (n := n) (q := q) u) * Z *
      (dbl (globalUnitary (n := n) (q := q) u))ᴴ) f g =
      (((u : Matrix (Fin (q ^ n)) (Fin (q ^ n)) ℂ).submatrix
            (finFunctionFinEquiv : Basis n q ≃ Fin (q ^ n)) finFunctionFinEquiv ⊗ₖ
          (u : Matrix (Fin (q ^ n)) (Fin (q ^ n)) ℂ).submatrix
            (finFunctionFinEquiv : Basis n q ≃ Fin (q ^ n)) finFunctionFinEquiv) *
        Z.submatrix dblEquiv dblEquiv *
        ((u : Matrix (Fin (q ^ n)) (Fin (q ^ n)) ℂ).submatrix
            (finFunctionFinEquiv : Basis n q ≃ Fin (q ^ n)) finFunctionFinEquiv ⊗ₖ
          (u : Matrix (Fin (q ^ n)) (Fin (q ^ n)) ℂ).submatrix
            (finFunctionFinEquiv : Basis n q ≃ Fin (q ^ n)) finFunctionFinEquiv)ᴴ)
        (dblEquiv.symm f) (dblEquiv.symm g) := fun u => by
    rw [conj_transfer]; rfl
  simp only [hu]
  have hZ : (Z.submatrix dblEquiv dblEquiv).submatrix dblEquiv.symm dblEquiv.symm = Z := by
    ext f g; simp
  have h1 : (Z.submatrix dblEquiv dblEquiv).trace = Z.trace := by
    rw [← trace_transfer, hZ]
  have h2 : (swapIdx (Basis n q) * Z.submatrix dblEquiv dblEquiv).trace =
      ((prodOp fun _ => siteSwap q) * Z).trace := by
    rw [← trace_transfer, ← Matrix.submatrix_mul_equiv _ _ _ dblEquiv.symm, swapIdx_basis_eq, hZ]
  have h3 : (1 : Matrix (Basis n q × Basis n q) (Basis n q × Basis n q) ℂ)
      (dblEquiv.symm f) (dblEquiv.symm g) = (1 : Op n q) f g := by
    rw [← Matrix.submatrix_one_equiv (dblEquiv (n := n) (q := q)).symm]; rfl
  have h4 : swapIdx (Basis n q) (dblEquiv.symm f) (dblEquiv.symm g) =
      (prodOp fun _ => siteSwap q : Op n q) f g :=
    congrFun (congrFun (swapIdx_basis_eq (n := n) (q := q)) f) g
  refine key.trans ?_
  rw [h1, h2, ← moment_algebra hq hD Z, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, h3, h4]

theorem globalMoment_integrable (Z : Op n q) (f g : W n q) :
    Integrable (fun u : U (q ^ n) => (dbl (globalUnitary (n := n) (q := q) u) * Z *
        (dbl (globalUnitary (n := n) (q := q) u))ᴴ) f g) (haar : Measure (U (q ^ n))) := by
  have h := twirl_integrable (finFunctionFinEquiv : Basis n q ≃ Fin (q ^ n))
    (Z.submatrix dblEquiv dblEquiv) (dblEquiv.symm f) (dblEquiv.symm g)
  refine h.congr (ae_of_all _ fun u => ?_)
  show _ = (dbl (globalUnitary (n := n) (q := q) u) * Z *
    (dbl (globalUnitary (n := n) (q := q) u))ᴴ) f g
  rw [conj_transfer]; rfl

end BlockEquilibration
