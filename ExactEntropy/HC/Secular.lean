import ExactEntropy.HC.BoxIntegral
import ExactEntropy.HC.DirichletRow
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# HC stage S4: the secular map, its Jacobian, and eigenvalues of a compression

Setting: `z : Fin (k+1) → ℝ` strictly decreasing, `box z = ∏_j (z_{j+1}, z_j)`.

* (A) `phiW z ν i = ∏_j (z_i - ν_j) / ∏_{m ≠ i} (z_i - z_m)` (over any field);
  Lagrange identities `sum_phiW_mul_prod` (polynomial form), `sum_phiW_mul_prod_eval`, `sum_phiW`;
  on the box: `phiW_pos`, `phi_mem_simplexSet`, `snoc_phi` (`Fin.snoc (phi z ν) (1 - Σ) = phiW z ν`),
  `phi_injOn`.
* (B) `hasFDerivAt_phi` (everywhere, derivative `phiDeriv z ν = toLin' (jacM z ν)`) and
  `abs_det_jacM`: `|det Dφ(ν)| = Δ⁺(ν)/Δ⁺(z)` with `vdmP v = ∏_{i<j} (v i - v j)`.
  Route: `D_ij = -c_i ∏_{l≠j}(z_i - ν_l)`, and `[q_j(x_i)] = V(x)·[coeff]` (`eval_matrix_eq_vandermonde_mul`)
  compared at `x = z` and `x = ν` (no Cauchy determinant needed).
* (C) `lintegral_simplexSet_eq_box`, `integral_simplexSet_eq_box`: Lebesgue measure on
  `simplexSet k` pulls back to density `Δ⁺(ν)/Δ⁺(z)` on the box. Null complement via
  `volume_simplexSet` (= 1/k!, from S5) and `integral_box_vdmP` (= Δ⁺(z)/k!, from S1).
  Combined with S5: `lintegral_rowNormSq_haar_box` (Dixon–Anderson).
* (D) `charpoly_compression`: the lower-right block of `V diag(d) V†` has characteristic polynomial
  `Σ_i |V₀ᵢ|² ∏_{m≠i} (X - d_m)`; `charpoly_compression_eq_prod`, `eigenvalues_compression`,
  `exists_unitary_compression` (`A' = U diag(ν) U†`) when `|V₀·|² = phiW z ν`, `ν ∈ box z`.
-/

namespace HC

open Finset Polynomial Matrix MeasureTheory

/-! ## Products and the Vandermonde product `Δ⁺` -/

/-- `Δ⁺(v) = ∏_{i<j} (v i - v j)` (positive for strictly decreasing `v`). -/
def vdmP {n : ℕ} (v : Fin n → ℝ) : ℝ := ∏ i, ∏ j ∈ Ioi i, (v i - v j)

theorem vdmP_eq_ite {n : ℕ} (v : Fin n → ℝ) :
    vdmP v = ∏ i, ∏ j, if i < j then v i - v j else 1 := by
  unfold vdmP
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter, Finset.filter_lt_eq_Ioi]

theorem vdmP_pos {n : ℕ} {v : Fin n → ℝ} (hv : StrictAnti v) : 0 < vdmP v :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ hj => sub_pos.2 (hv (Finset.mem_Ioi.1 hj))

/-- The sign relating the Vandermonde determinant to `Δ⁺`. -/
def vdmSign (n : ℕ) : ℝ := ∏ i : Fin n, (-1 : ℝ) ^ #(Ioi i)

theorem abs_vdmSign (n : ℕ) : |vdmSign n| = 1 := by
  unfold vdmSign
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ => by simp

theorem det_vandermonde_eq_vdmSign_mul {n : ℕ} (v : Fin n → ℝ) :
    (vandermonde v).det = vdmSign n * vdmP v := by
  rw [det_vandermonde, vdmSign, vdmP, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_neg]
  exact Finset.prod_congr rfl fun j _ => by ring

theorem abs_det_vandermonde {n : ℕ} (v : Fin n → ℝ) :
    |(vandermonde v).det| = |vdmP v| := by
  rw [det_vandermonde_eq_vdmSign_mul, abs_mul, abs_vdmSign, one_mul]

theorem vdmP_castSucc {k : ℕ} (v : Fin (k + 1) → ℝ) :
    vdmP v = vdmP (v ∘ Fin.castSucc) * ∏ j : Fin k, (v j.castSucc - v (Fin.last k)) := by
  rw [vdmP_eq_ite, vdmP_eq_ite, Fin.prod_univ_castSucc]
  have hlast : (∏ j : Fin (k + 1), if Fin.last k < j then v (Fin.last k) - v j else 1) = 1 :=
    Finset.prod_eq_one fun j _ => by rw [ite_eq_right (not_lt.2 (Fin.le_last j))]
  rw [hlast, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_castSucc]
  simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last]

theorem prod_erase_eq_ite {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M) (i : Fin n) :
    ∏ j ∈ univ.erase i, f j = ∏ j, if j = i then 1 else f j := by
  rw [← Finset.prod_erase_mul univ (fun j => if j = i then 1 else f j) (mem_univ i), ite_eq_left rfl,
    mul_one]
  exact Finset.prod_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]

theorem prod_erase_succAbove {M : Type*} [CommMonoid M] {k : ℕ} (f : Fin (k + 1) → M)
    (i : Fin (k + 1)) : ∏ j ∈ univ.erase i, f j = ∏ j : Fin k, f (i.succAbove j) := by
  rw [prod_erase_eq_ite, Fin.prod_univ_succAbove _ i, ite_eq_left rfl, one_mul]
  exact Finset.prod_congr rfl fun j _ => by rw [ite_eq_right (Fin.succAbove_ne i j)]

theorem prod_erase_abs {n : ℕ} (v : Fin n → ℝ) :
    ∏ i, ∏ j ∈ univ.erase i, |v i - v j| = |vdmP v| ^ 2 := by
  have h1 : ∀ i, ∏ j ∈ univ.erase i, |v i - v j|
      = (∏ j, if i < j then |v i - v j| else 1) * ∏ j, if j < i then |v i - v j| else 1 := by
    intro i
    rw [prod_erase_eq_ite, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | rfl | h
    · rw [ite_eq_right (ne_of_gt h), ite_eq_left h, ite_eq_right (not_lt.2 h.le), mul_one]
    · simp
    · rw [ite_eq_right (ne_of_lt h), ite_eq_right (not_lt.2 h.le), ite_eq_left h, one_mul]
  have habs : |vdmP v| = ∏ i, ∏ j, if i < j then |v i - v j| else 1 := by
    rw [vdmP_eq_ite, Finset.abs_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.abs_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_comm (f := fun i j => if j < i then |v i - v j| else 1),
    ← habs, sq]
  congr 1
  rw [habs]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rw [abs_sub_comm]

/-! ## The weight map and Lagrange interpolation -/

section Lagrange

variable {K : Type*} [Field K]

/-- The secular weights `w_i = ∏_j (z_i - ν_j) / ∏_{m ≠ i} (z_i - z_m)`. -/
def phiW {k : ℕ} (z : Fin (k + 1) → K) (ν : Fin k → K) (i : Fin (k + 1)) : K :=
  (∏ j, (z i - ν j)) / ∏ m ∈ univ.erase i, (z i - z m)

theorem natDegree_prod_erase_X_sub_C {n : ℕ} (v : Fin n → K) (i : Fin n) :
    (∏ m ∈ univ.erase i, (X - C (v m))).natDegree = n - 1 := by
  rw [natDegree_prod_of_monic _ _ (fun m _ => monic_X_sub_C (v m))]
  simp [Finset.card_erase_of_mem]

theorem monic_prod_erase_X_sub_C {n : ℕ} (v : Fin n → K) (i : Fin n) :
    (∏ m ∈ univ.erase i, (X - C (v m))).Monic :=
  monic_prod_of_monic _ _ fun m _ => monic_X_sub_C (v m)

/-- Lagrange interpolation of the monic polynomial `∏ (X - ν_j)` at the `k+1` nodes `z`. -/
theorem sum_phiW_mul_prod {k : ℕ} {z : Fin (k + 1) → K} (hz : Function.Injective z)
    (ν : Fin k → K) :
    ∑ i, C (phiW z ν i) * ∏ m ∈ univ.erase i, (X - C (z m)) = ∏ j, (X - C (ν j)) := by
  classical
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hz
  · intro a
    simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    rw [Finset.sum_eq_single a]
    · have hden : ∏ m ∈ univ.erase a, (z a - z m) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun m hm =>
          sub_ne_zero.2 fun h => Finset.ne_of_mem_erase hm (hz h).symm
      rw [phiW, div_mul_cancel₀ _ hden]
    · intro i _ hia
      rw [Finset.prod_eq_zero (i := a) (Finset.mem_erase.2 ⟨Ne.symm hia, mem_univ _⟩) (sub_self _),
        mul_zero]
    · intro h; exact absurd (mem_univ a) h
  · have hQ : (∑ i, C (phiW z ν i) * ∏ m ∈ univ.erase i, (X - C (z m))).natDegree ≤ k := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_prod_erase_X_sub_C]; simp
    have hP : (∏ j, (X - C (ν j))).natDegree ≤ k := by
      rw [natDegree_prod_of_monic _ _ (fun m _ => monic_X_sub_C (ν m))]; simp
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt (max_le hQ hP) (Nat.lt_succ_self k)

/-- Evaluated form of the Lagrange identity. -/
theorem sum_phiW_mul_prod_eval {k : ℕ} {z : Fin (k + 1) → K} (hz : Function.Injective z)
    (ν : Fin k → K) (x : K) :
    ∑ i, phiW z ν i * ∏ m ∈ univ.erase i, (x - z m) = ∏ j, (x - ν j) := by
  have h := congrArg (Polynomial.eval x) (sum_phiW_mul_prod hz ν)
  simpa only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X] using h

/-- The weights sum to one (leading coefficient of the Lagrange interpolant). -/
theorem sum_phiW {k : ℕ} {z : Fin (k + 1) → K} (hz : Function.Injective z) (ν : Fin k → K) :
    ∑ i, phiW z ν i = 1 := by
  have h := congrArg (fun p => Polynomial.coeff p k) (sum_phiW_mul_prod hz ν)
  simp only [finsetSum_coeff, coeff_C_mul] at h
  have h1 : ∀ i, (∏ m ∈ univ.erase i, (X - C (z m))).coeff k = 1 := by
    intro i
    have := (monic_prod_erase_X_sub_C z i).coeff_natDegree
    rwa [natDegree_prod_erase_X_sub_C, Nat.add_sub_cancel] at this
  have h2 : (∏ j, (X - C (ν j))).coeff k = 1 := by
    have hm : (∏ j, (X - C (ν j))).Monic := monic_prod_of_monic _ _ fun m _ => monic_X_sub_C (ν m)
    have := hm.coeff_natDegree
    rw [natDegree_prod_of_monic _ _ (fun m _ => monic_X_sub_C (ν m))] at this
    simpa only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] using this
  simpa [h1, h2] using h

end Lagrange

/-! ## Real case: the interlacing box, positivity, injectivity -/

section Box

variable {k : ℕ} {z : Fin (k + 1) → ℝ}

/-- The interlacing box `∏_j (z_{j+1}, z_j)`. -/
def box (z : Fin (k + 1) → ℝ) : Set (Fin k → ℝ) :=
  Set.pi Set.univ fun j : Fin k => Set.Ioo (z j.succ) (z j.castSucc)

theorem measurableSet_box (z : Fin (k + 1) → ℝ) : MeasurableSet (box z) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem mem_box {ν : Fin k → ℝ} : ν ∈ box z ↔ ∀ j, z j.succ < ν j ∧ ν j < z j.castSucc := by
  simp [box, Set.mem_pi]

theorem strictAnti_of_mem_box (hz : StrictAnti z) {ν : Fin k → ℝ} (hν : ν ∈ box z) :
    StrictAnti ν := by
  intro a b hab
  have h1 := (mem_box.1 hν a).1
  have h2 := (mem_box.1 hν b).2
  have hab' := Fin.lt_def.1 hab
  have h3 : z b.castSucc ≤ z a.succ :=
    hz.antitone (Fin.le_iff_val_le_val.2 (by simp only [Fin.val_succ, Fin.val_castSucc]; omega))
  linarith

theorem phiW_pos (hz : StrictAnti z) {ν : Fin k → ℝ} (hν : ν ∈ box z) (i : Fin (k + 1)) :
    0 < phiW z ν i := by
  rw [phiW, prod_erase_succAbove (fun m => z i - z m) i, ← Finset.prod_div_distrib]
  refine Finset.prod_pos fun j _ => ?_
  obtain ⟨h1, h2⟩ := mem_box.1 hν j
  by_cases h : j.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt i j h]
    have h3 : z i < z j.castSucc := hz h
    have h' := Fin.lt_def.1 h
    have h4 : z i ≤ z j.succ :=
      hz.antitone (Fin.le_iff_val_le_val.2 (by simp only [Fin.val_succ, Fin.val_castSucc] at h' ⊢; omega))
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  · rw [Fin.succAbove_of_le_castSucc i j (not_lt.1 h)]
    have h3 : z j.castSucc ≤ z i := hz.antitone (not_lt.1 h)
    have h4 : z j.succ < z j.castSucc := hz (Fin.castSucc_lt_succ (i := j))
    exact div_pos (by linarith) (by linarith)

/-- The secular map `ν ↦ (w_0, …, w_{k-1})` (the last weight is `1 - Σ`). -/
noncomputable def phi (z : Fin (k + 1) → ℝ) (ν : Fin k → ℝ) : Fin k → ℝ := fun i => phiW z ν i.castSucc

theorem phiW_last (hz : Function.Injective z) (ν : Fin k → ℝ) :
    phiW z ν (Fin.last k) = 1 - ∑ i, phi z ν i := by
  have := sum_phiW hz ν
  rw [Fin.sum_univ_castSucc] at this
  simp only [phi]
  linarith

theorem snoc_phi (hz : Function.Injective z) (ν : Fin k → ℝ) :
    (Fin.snoc (phi z ν) (1 - ∑ i, phi z ν i) : Fin (k + 1) → ℝ) = phiW z ν := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [phiW_last hz]
  · simp [phi]

theorem phi_mem_simplexSet (hz : StrictAnti z) {ν : Fin k → ℝ} (hν : ν ∈ box z) :
    phi z ν ∈ simplexSet k := by
  refine ⟨fun i => (phiW_pos hz hν _).le, ?_⟩
  have h1 := phiW_last hz.injective ν
  have h2 := phiW_pos hz hν (Fin.last k)
  linarith

theorem phi_injOn (hz : StrictAnti z) : Set.InjOn (phi z) (box z) := by
  intro ν hν μ hμ h
  have hW : phiW z ν = phiW z μ := by
    rw [← snoc_phi hz.injective ν, ← snoc_phi hz.injective μ, h]
  have heval : ∀ x, ∏ j, (x - ν j) = ∏ j, (x - μ j) := by
    intro x
    rw [← sum_phiW_mul_prod_eval hz.injective ν x, ← sum_phiW_mul_prod_eval hz.injective μ x, hW]
  funext j
  have h0 : ∏ l, (ν j - μ l) = 0 := by
    rw [← heval]; exact Finset.prod_eq_zero (mem_univ j) (sub_self _)
  obtain ⟨l, -, hl⟩ := Finset.prod_eq_zero_iff.1 h0
  have hl' : ν j = μ l := sub_eq_zero.1 hl
  obtain ⟨a1, a2⟩ := mem_box.1 hν j
  obtain ⟨b1, b2⟩ := mem_box.1 hμ l
  rcases lt_trichotomy l j with hlj | rfl | hlj
  · have := Fin.lt_def.1 hlj
    have : z j.castSucc ≤ z l.succ :=
      hz.antitone (Fin.le_iff_val_le_val.2 (by simp only [Fin.val_succ, Fin.val_castSucc]; omega))
    linarith
  · exact hl'
  · have := Fin.lt_def.1 hlj
    have : z l.castSucc ≤ z j.succ :=
      hz.antitone (Fin.le_iff_val_le_val.2 (by simp only [Fin.val_succ, Fin.val_castSucc]; omega))
    linarith

end Box

/-! ## The Jacobian of the secular map -/

section Jacobian

variable {k : ℕ}

/-- Coefficient factorisation `[q_j(x_i)] = V(x) · [coeff_l q_j]`. -/
theorem eval_matrix_eq_vandermonde_mul {R : Type*} [CommRing R] {n : ℕ} (q : Fin n → R[X])
    (hq : ∀ j, (q j).natDegree < n) (x : Fin n → R) :
    (Matrix.of fun i j => (q j).eval (x i))
      = vandermonde x * Matrix.of fun (l j : Fin n) => (q j).coeff l := by
  ext i j
  rw [of_apply, mul_apply, eval_eq_sum_range' (hq j),
    ← Fin.sum_univ_eq_sum_range (fun l => (q j).coeff l * x i ^ l) n]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [vandermonde, mul_comm]

theorem det_eval_mul_det_vandermonde {R : Type*} [CommRing R] {n : ℕ} (q : Fin n → R[X])
    (hq : ∀ j, (q j).natDegree < n) (x y : Fin n → R) :
    (Matrix.of fun i j => (q j).eval (x i)).det * (vandermonde y).det
      = (vandermonde x).det * (Matrix.of fun i j => (q j).eval (y i)).det := by
  rw [eval_matrix_eq_vandermonde_mul q hq x, eval_matrix_eq_vandermonde_mul q hq y, det_mul,
    det_mul]
  ring

/-- The Jacobian matrix of `phi z`: `∂φ_i/∂ν_j = -∏_{l≠j}(z_i - ν_l) / ∏_{m≠i}(z_i - z_m)`. -/
noncomputable def jacM (z : Fin (k + 1) → ℝ) (ν : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => -(∏ l ∈ univ.erase j, (z i.castSucc - ν l))
    / ∏ m ∈ univ.erase i.castSucc, (z i.castSucc - z m)

/-- The derivative of `phi z` as a continuous linear map. -/
noncomputable def phiDeriv (z : Fin (k + 1) → ℝ) (ν : Fin k → ℝ) :
    (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (jacM z ν))

theorem det_phiDeriv (z : Fin (k + 1) → ℝ) (ν : Fin k → ℝ) :
    (phiDeriv z ν).det = (jacM z ν).det := by
  rw [phiDeriv, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin']

theorem hasFDerivAt_phi (z : Fin (k + 1) → ℝ) (ν : Fin k → ℝ) :
    HasFDerivAt (phi z) (phiDeriv z ν) ν := by
  classical
  rw [hasFDerivAt_pi']
  intro i
  set den := ∏ m ∈ univ.erase i.castSucc, (z i.castSucc - z m) with hden
  have hfun : (fun ν' : Fin k → ℝ => phi z ν' i)
      = fun ν' => (∏ j, (z i.castSucc - ν' j)) * den⁻¹ := by
    funext ν'; simp only [phi, phiW, div_eq_mul_inv, hden]
  rw [hfun]
  have h1 : HasFDerivAt (fun ν' : Fin k → ℝ => ∏ j, (z i.castSucc - ν' j))
      (∑ j, (∏ l ∈ univ.erase j, (z i.castSucc - ν l))
        • -(ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ)) ν :=
    HasFDerivAt.finsetProd (u := univ) (g := fun j (ν' : Fin k → ℝ) => z i.castSucc - ν' j)
      fun j _ => (hasFDerivAt_apply j ν).const_sub _
  refine (h1.mul_const den⁻¹).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [_root_.smul_apply, _root_.sum_apply,
    _root_.neg_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
    phiDeriv, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, mulVec, dotProduct,
    jacM, of_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hden]
  ring

theorem abs_det_jacM {z : Fin (k + 1) → ℝ} (hz : StrictAnti z) {ν : Fin k → ℝ}
    (hν : StrictAnti ν) : |(jacM z ν).det| = vdmP ν / vdmP z := by
  classical
  set z' : Fin k → ℝ := z ∘ Fin.castSucc with hz'
  have hz'a : StrictAnti z' := hz.comp_strictMono Fin.strictMono_castSucc
  set p : Fin k → ℝ[X] := fun j => ∏ l ∈ univ.erase j, (X - C (ν l)) with hp
  set den : Fin k → ℝ := fun i => ∏ m ∈ univ.erase i.castSucc, (z i.castSucc - z m) with hden
  set P : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => (p j).eval (z' i) with hPdef
  have hJ : jacM z ν = Matrix.of fun i j => (-(den i)⁻¹) * P i j := by
    ext i j
    simp only [jacM, P, p, den, z', of_apply, eval_prod, eval_sub, eval_X, eval_C,
      Function.comp_apply, div_eq_mul_inv]
    ring
  have hpdeg : ∀ j, (p j).natDegree < k := by
    intro j
    simp only [hp]
    rw [natDegree_prod_erase_X_sub_C]
    exact Nat.sub_lt (Fin.pos j) one_pos
  have hdiag : (Matrix.of fun i j => (p j).eval (ν i))
      = diagonal fun j => ∏ l ∈ univ.erase j, (ν j - ν l) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [p, eval_prod]
    · rw [of_apply, diagonal_apply_ne _ h]
      simp only [p, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero (i := i) (Finset.mem_erase.2 ⟨h, mem_univ _⟩) (sub_self _)
  have hkey := det_eval_mul_det_vandermonde p hpdeg z' ν
  rw [hdiag, det_diagonal] at hkey
  have hνpos := vdmP_pos hν
  have hz'pos := vdmP_pos hz'a
  have hzpos := vdmP_pos hz
  have hVν : |(vandermonde ν).det| = vdmP ν := by
    rw [abs_det_vandermonde, abs_of_pos hνpos]
  have hVz : |(vandermonde z').det| = vdmP z' := by
    rw [abs_det_vandermonde, abs_of_pos hz'pos]
  have hsq : |∏ j, ∏ l ∈ univ.erase j, (ν j - ν l)| = vdmP ν ^ 2 := by
    rw [Finset.abs_prod]; simp_rw [Finset.abs_prod]; rw [prod_erase_abs, abs_of_pos hνpos]
  have hPabs : |P.det| = vdmP z' * vdmP ν := by
    have h := congrArg abs hkey
    rw [abs_mul, abs_mul, hVν, hVz, hsq] at h
    apply mul_right_cancel₀ hνpos.ne'
    rw [h]; ring
  set R : ℝ := ∏ j : Fin k, (z j.castSucc - z (Fin.last k)) with hR
  have hRpos : 0 < R := Finset.prod_pos fun j _ => sub_pos.2 (hz (Fin.castSucc_lt_last j))
  have hfull := prod_erase_abs z
  rw [Fin.prod_univ_castSucc, prod_erase_succAbove (fun m => |z (Fin.last k) - z m|) (Fin.last k),
    abs_of_pos hzpos] at hfull
  simp only [Fin.succAbove_last] at hfull
  have hRabs : ∏ j : Fin k, |z (Fin.last k) - z j.castSucc| = R := by
    rw [hR]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 (hz (Fin.castSucc_lt_last j)))]
  have hzsplit : vdmP z = vdmP z' * R := vdmP_castSucc z
  rw [hRabs, hzsplit] at hfull
  have hdenabs : ∏ i, |den i| = vdmP z' * vdmP z := by
    have h2 : ∏ i, |den i| = ∏ i : Fin k, ∏ m ∈ univ.erase i.castSucc, |z i.castSucc - z m| := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hden]; exact Finset.abs_prod _ _
    rw [h2, hzsplit]
    apply mul_right_cancel₀ hRpos.ne'
    rw [hfull]; ring
  rw [hJ, det_mul_column, abs_mul, hPabs, Finset.abs_prod]
  simp_rw [abs_neg, abs_inv]
  rw [Finset.prod_inv_distrib, hdenabs]
  field_simp

end Jacobian

/-! ## Change of variables: box → simplex -/

section ChangeOfVariables

open scoped ENNReal

variable {k : ℕ} {z : Fin (k + 1) → ℝ}

theorem continuous_vdmP (n : ℕ) : Continuous (vdmP (n := n)) := by
  unfold vdmP
  exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
    (continuous_apply i).sub (continuous_apply j)

theorem box_subset_Icc (z : Fin (k + 1) → ℝ) :
    box z ⊆ Set.Icc (fun j : Fin k => z j.succ) (fun j => z j.castSucc) :=
  fun _ hν => ⟨fun j => (mem_box.1 hν j).1.le, fun j => (mem_box.1 hν j).2.le⟩

theorem integrableOn_vdmP_box (z : Fin (k + 1) → ℝ) : IntegrableOn vdmP (box z) :=
  ((continuous_vdmP k).integrableOn_Icc).mono_set (box_subset_Icc z)

theorem prod_inv_succ (k : ℕ) :
    ∏ l : Fin k, (((l : ℕ) : ℝ) + 1)⁻¹ = ((k.factorial : ℕ) : ℝ)⁻¹ := by
  rw [Finset.prod_inv_distrib, Fin.prod_univ_eq_prod_range (fun l => ((l : ℝ) + 1)) k]
  congr 1
  rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod]
  push_cast
  rfl

/-- `∫_box Δ⁺(ν) dν = Δ⁺(z) / k!` (from S1). -/
theorem integral_box_vdmP (hz : StrictAnti z) :
    ∫ ν in box z, vdmP ν = vdmP z / (k.factorial : ℝ) := by
  have hab : ∀ j : Fin k, z j.succ ≤ z j.castSucc :=
    fun j => (hz (Fin.castSucc_lt_succ (i := j))).le
  have hS1 : ∫ ν in box z, (vandermonde ν).det
      = (Matrix.of fun (j l : Fin k) => ∫ x in (z j.succ)..(z j.castSucc), x ^ (l : ℕ)).det :=
    integral_box_det (fun j => z j.succ) (fun j => z j.castSucc) hab
      (fun (l : Fin k) (x : ℝ) => x ^ (l : ℕ)) (fun _ _ => (continuous_pow _).intervalIntegrable _ _)
  have hstep1 : (Matrix.of fun (j l : Fin k) => ∫ x in (z j.succ)..(z j.castSucc), x ^ (l : ℕ))
      = Matrix.of fun (j l : Fin k) => (((l : ℕ) : ℝ) + 1)⁻¹
          * ((z j.castSucc) ^ ((l : ℕ) + 1) - (z j.succ) ^ ((l : ℕ) + 1)) := by
    ext j l
    rw [of_apply, of_apply, integral_pow, div_eq_inv_mul]
  have hdmr := Matrix.det_mul_row (fun l : Fin k => (((l : ℕ) : ℝ) + 1)⁻¹)
    (Matrix.of fun (j l : Fin k) => (z j.castSucc) ^ ((l : ℕ) + 1) - (z j.succ) ^ ((l : ℕ) + 1))
  simp only [Matrix.of_apply] at hdmr
  have htel := det_telescope (fun (l : Fin k) (x : ℝ) => x ^ ((l : ℕ) + 1)) z
  have hmatch : (Matrix.of fun (j l : Fin (k + 1)) =>
        (Fin.lastCases (1 : ℝ) (fun l' : Fin k => (z j) ^ ((l' : ℕ) + 1)) l : ℝ))
      = (vandermonde z).submatrix id (finRotate (k + 1)) := by
    ext j l
    refine Fin.lastCases ?_ (fun l' => ?_) l
    · simp [vandermonde]
    · simp only [of_apply, Fin.lastCases_castSucc, submatrix_apply, id, vandermonde]
      rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last l').ne]
      simp
  rw [hstep1, hdmr, htel, hmatch, prod_inv_succ, det_permute'] at hS1
  have hsign : ∀ σ : Equiv.Perm (Fin (k + 1)), |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hLHS : ∫ ν in box z, (vandermonde ν).det = vdmSign k * ∫ ν in box z, vdmP ν := by
    simp_rw [det_vandermonde_eq_vdmSign_mul]
    exact integral_const_mul _ _
  rw [hLHS] at hS1
  have hnn : 0 ≤ ∫ ν in box z, vdmP ν :=
    setIntegral_nonneg (measurableSet_box z)
      fun ν hν => (vdmP_pos (strictAnti_of_mem_box hz hν)).le
  have habs := congrArg abs hS1
  rw [abs_mul, abs_vdmSign, one_mul, abs_of_nonneg hnn, abs_mul, abs_mul, hsign, one_mul,
    abs_det_vandermonde, abs_of_pos (vdmP_pos hz),
    abs_of_pos (inv_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos k)))] at habs
  rw [habs, div_eq_inv_mul]

/-- `∫⁻_box Δ⁺(ν)/Δ⁺(z) = 1/k!`. -/
theorem lintegral_box_density (hz : StrictAnti z) :
    ∫⁻ ν in box z, ENNReal.ofReal (vdmP ν / vdmP z) = ((k.factorial : ℝ≥0∞))⁻¹ := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_div, integral_box_vdmP hz, div_div_cancel_left' (vdmP_pos hz).ne',
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  · exact (integrableOn_vdmP_box z).div_const _
  · filter_upwards [ae_restrict_mem (measurableSet_box z)] with ν hν
    exact div_nonneg (vdmP_pos (strictAnti_of_mem_box hz hν)).le (vdmP_pos hz).le

/-- The volume of the projected simplex is `1/k!` (from S5 with `g = 1`). -/
theorem volume_simplexSet (k : ℕ) : volume (simplexSet k) = ((k.factorial : ℝ≥0∞))⁻¹ := by
  have h := lintegral_rowNormSq_haar k (fun _ => 1) measurable_const
  simp only [lintegral_const, measure_univ, one_mul, Measure.restrict_apply_univ] at h
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h.symm)

theorem hasFDerivWithinAt_phi (z : Fin (k + 1) → ℝ) :
    ∀ ν ∈ box z, HasFDerivWithinAt (phi z) (phiDeriv z ν) (box z) ν :=
  fun ν _ => (hasFDerivAt_phi z ν).hasFDerivWithinAt

theorem abs_det_phiDeriv (hz : StrictAnti z) {ν : Fin k → ℝ} (hν : ν ∈ box z) :
    |(phiDeriv z ν).det| = vdmP ν / vdmP z := by
  rw [det_phiDeriv, abs_det_jacM hz (strictAnti_of_mem_box hz hν)]

theorem image_phi_subset (hz : StrictAnti z) : phi z '' box z ⊆ simplexSet k := by
  rintro _ ⟨ν, hν, rfl⟩
  exact phi_mem_simplexSet hz hν

theorem measurableSet_image_phi (hz : StrictAnti z) : MeasurableSet (phi z '' box z) :=
  measurable_image_of_fderivWithin (measurableSet_box z) (hasFDerivWithinAt_phi z) (phi_injOn hz)

/-- The image of the box has full measure in the simplex. -/
theorem image_phi_ae_eq (hz : StrictAnti z) : (phi z '' box z : Set (Fin k → ℝ)) =ᵐ[volume] simplexSet k := by
  have himg_vol : volume (phi z '' box z) = ((k.factorial : ℝ≥0∞))⁻¹ := by
    have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_box z)
      (hasFDerivWithinAt_phi z) (phi_injOn hz) (fun _ => 1)
    rw [setLIntegral_one] at h
    rw [h, ← lintegral_box_density hz]
    refine setLIntegral_congr_fun (measurableSet_box z) fun ν hν => ?_
    simp only [mul_one]
    rw [abs_det_phiDeriv hz hν]
  rw [ae_eq_set]
  constructor
  · rw [Set.sdiff_eq_empty.2 (image_phi_subset hz), measure_empty]
  · rw [measure_sdiff (image_phi_subset hz) (measurableSet_image_phi hz).nullMeasurableSet
      (by rw [himg_vol]; simp [Nat.factorial_ne_zero]), himg_vol, volume_simplexSet, tsub_self]

/-- **Change of variables** (lintegral form): Lebesgue measure on the simplex pulls back under the
secular map to the density `Δ⁺(ν)/Δ⁺(z)` on the interlacing box. -/
theorem lintegral_simplexSet_eq_box (hz : StrictAnti z) (g : (Fin k → ℝ) → ℝ≥0∞) :
    ∫⁻ x in simplexSet k, g x
      = ∫⁻ ν in box z, g (phi z ν) * ENNReal.ofReal (vdmP ν / vdmP z) := by
  rw [← setLIntegral_congr (image_phi_ae_eq hz),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_box z)
      (hasFDerivWithinAt_phi z) (phi_injOn hz)]
  refine setLIntegral_congr_fun (measurableSet_box z) fun ν hν => ?_
  rw [abs_det_phiDeriv hz hν, mul_comm]

/-- **Change of variables** (Bochner form). -/
theorem integral_simplexSet_eq_box {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hz : StrictAnti z) (f : (Fin k → ℝ) → E) :
    ∫ x in simplexSet k, f x = ∫ ν in box z, (vdmP ν / vdmP z) • f (phi z ν) := by
  rw [← setIntegral_congr_set (image_phi_ae_eq hz),
    integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_box z)
      (hasFDerivWithinAt_phi z) (phi_injOn hz)]
  refine setIntegral_congr_fun (measurableSet_box z) fun ν hν => ?_
  rw [abs_det_phiDeriv hz hν]

/-- **Dixon–Anderson** (combined with S5): for `V` Haar on `U(k+1)`, the weights
`w = (|V₀ᵢ|²)ᵢ` have the law of `phiW z ν` with `ν` of density `k! Δ⁺(ν)/Δ⁺(z)` on the box. -/
theorem lintegral_rowNormSq_haar_box (hz : StrictAnti z) (g : (Fin (k + 1) → ℝ) → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ V, g (rowNormSq V) ∂HaarTwirl.haarU
      = (k.factorial : ℝ≥0∞) * ∫⁻ ν in box z, g (phiW z ν) * ENNReal.ofReal (vdmP ν / vdmP z) := by
  rw [lintegral_rowNormSq_haar k g hg, lintegral_simplexSet_eq_box hz]
  congr 1
  refine setLIntegral_congr_fun (measurableSet_box z) fun ν _ => ?_
  simp only [snocS, snoc_phi hz.injective]

end ChangeOfVariables

/-! ## Eigenvalues of the compression -/

section Compression

variable {k : ℕ}

/-- The adjugate commutes with conjugation `M ↦ U M W` when `U W = W U = 1`. -/
theorem adjugate_conj {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (U W M : Matrix n n R) (hUW : U * W = 1) (hWU : W * U = 1) :
    adjugate (U * M * W) = U * adjugate M * W := by
  have hU : adjugate U = U.det • W := by
    calc adjugate U = adjugate U * (U * W) := by rw [hUW, mul_one]
    _ = (adjugate U * U) * W := by rw [mul_assoc]
    _ = U.det • W := by rw [adjugate_mul, smul_mul_assoc, one_mul]
  have hW : adjugate W = W.det • U := by
    calc adjugate W = adjugate W * (W * U) := by rw [hWU, mul_one]
    _ = (adjugate W * W) * U := by rw [mul_assoc]
    _ = W.det • U := by rw [adjugate_mul, smul_mul_assoc, one_mul]
  have hdet : W.det * U.det = 1 := by rw [← det_mul, hWU, det_one]
  rw [adjugate_mul_distrib, adjugate_mul_distrib, hU, hW]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_assoc]
  rw [mul_comm U.det, hdet, one_smul]

/-- The characteristic matrix commutes with conjugation `M ↦ V M W` when `V W = 1`. -/
theorem charmatrix_conj {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (V W D : Matrix n n R) (hVW : V * W = 1) :
    charmatrix (V * D * W)
      = (C : R →+* R[X]).mapMatrix V * charmatrix D * (C : R →+* R[X]).mapMatrix W := by
  have hcomm : ∀ M : Matrix n n R[X],
      M * Matrix.scalar n (X : R[X]) = Matrix.scalar n (X : R[X]) * M :=
    fun M => ((Matrix.scalar_commute (X : R[X]) (fun r' => Commute.all _ r') M).eq).symm
  simp only [charmatrix, map_mul, mul_sub, sub_mul]
  rw [hcomm, mul_assoc (Matrix.scalar n (X : R[X])), ← map_mul (C : R →+* R[X]).mapMatrix V W,
    hVW, map_one, mul_one]

/-- The charpoly of the lower-right block of `V diag(d) V†` is `Σ_i |V₀ᵢ|² ∏_{m≠i} (X - d_m)`. -/
theorem charpoly_compression (d : Fin (k + 1) → ℂ) (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (hV : V ∈ unitary (Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)) :
    ((V * diagonal d * star V).submatrix Fin.succ Fin.succ).charpoly
      = ∑ i, C (V 0 i * star (V 0 i)) * ∏ m ∈ univ.erase i, (X - C (d m)) := by
  have hVW : V * star V = 1 := Unitary.mul_star_self_of_mem hV
  have hWV : star V * V = 1 := Unitary.star_mul_self_of_mem hV
  set A := V * diagonal d * star V with hA
  set φ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ →+* Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ[X] :=
    (C : ℂ →+* ℂ[X]).mapMatrix with hφ
  have hsub : charmatrix (A.submatrix Fin.succ Fin.succ) = (charmatrix A).submatrix Fin.succ Fin.succ := by
    refine Matrix.ext fun i j => ?_
    simp [charmatrix_apply, diagonal_apply, Fin.succ_inj]
  have h1 : (A.submatrix Fin.succ Fin.succ).charpoly = adjugate (charmatrix A) 0 0 := by
    rw [adjugate_fin_succ_eq_det_submatrix, Matrix.charpoly, hsub]
    simp
  rw [h1, hA, charmatrix_conj V (star V) (diagonal d) hVW,
    adjugate_conj (φ V) (φ (star V)) _ (by rw [← map_mul, hVW, map_one])
      (by rw [← map_mul, hWV, map_one]),
    charmatrix_diagonal, adjugate_diagonal]
  rw [mul_apply]
  simp only [mul_diagonal, hφ, RingHom.mapMatrix_apply, map_apply, star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C_mul]
  ring

/-- Real-diagonal version with `|V₀ᵢ|²` as `Complex.normSq`. -/
theorem charpoly_compression_real (z : Fin (k + 1) → ℝ) (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (hV : V ∈ unitary (Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)) :
    ((V * diagonal (fun i => (z i : ℂ)) * star V).submatrix Fin.succ Fin.succ).charpoly
      = ∑ i, C ((Complex.normSq (V 0 i) : ℝ) : ℂ) * ∏ m ∈ univ.erase i, (X - C ((z m : ℝ) : ℂ)) := by
  rw [charpoly_compression _ V hV]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_conj]

theorem phiW_ofReal (z : Fin (k + 1) → ℝ) (ν : Fin k → ℝ) (i : Fin (k + 1)) :
    phiW (fun m => (z m : ℂ)) (fun j => (ν j : ℂ)) i = ((phiW z ν i : ℝ) : ℂ) := by
  simp [phiW]

/-- If the weights `|V₀ᵢ|²` are the secular weights of `ν`, the compression has
characteristic polynomial `∏ (X - ν_j)`. -/
theorem charpoly_compression_eq_prod {z : Fin (k + 1) → ℝ} (hz : Function.Injective z)
    (ν : Fin k → ℝ) (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (hV : V ∈ unitary (Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ))
    (hw : ∀ i, Complex.normSq (V 0 i) = phiW z ν i) :
    ((V * diagonal (fun i => (z i : ℂ)) * star V).submatrix Fin.succ Fin.succ).charpoly
      = ∏ j, (X - C ((ν j : ℝ) : ℂ)) := by
  rw [charpoly_compression_real z V hV,
    ← sum_phiW_mul_prod (K := ℂ) (z := fun m => (z m : ℂ))
      (Complex.ofReal_injective.comp hz) (fun j => (ν j : ℂ))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hw i, phiW_ofReal]

theorem isHermitian_compression (z : Fin (k + 1) → ℝ) (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    ((V * diagonal (fun i => (z i : ℂ)) * star V).submatrix Fin.succ Fin.succ).IsHermitian := by
  refine IsHermitian.submatrix ?_ _
  rw [star_eq_conjTranspose]
  refine isHermitian_mul_mul_conjTranspose V ?_
  refine isHermitian_diagonal_of_self_adjoint _ ?_
  funext i
  simp [Complex.conj_ofReal]

/-- **Eigenvalues of the compression**: the eigenvalues of the lower-right block are the `ν_j`
(up to a permutation). -/
theorem eigenvalues_compression {z : Fin (k + 1) → ℝ} (hz : StrictAnti z) {ν : Fin k → ℝ}
    (hν : ν ∈ box z) (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (hV : V ∈ unitary (Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ))
    (hw : ∀ i, Complex.normSq (V 0 i) = phiW z ν i)
    (hA : ((V * diagonal (fun i => (z i : ℂ)) * star V).submatrix Fin.succ Fin.succ).IsHermitian) :
    ∃ σ : Equiv.Perm (Fin k), hA.eigenvalues ∘ σ = ν := by
  have hcp := charpoly_compression_eq_prod hz.injective ν V hV hw
  have hroot : ∀ j, ∃ i, hA.eigenvalues i = ν j := by
    intro j
    have hne : ((V * diagonal (fun i => (z i : ℂ)) * star V).submatrix Fin.succ Fin.succ).charpoly
        ≠ 0 := by
      rw [hcp]; exact (monic_prod_of_monic _ _ fun m _ => monic_X_sub_C _).ne_zero
    have hmem : ((ν j : ℝ) : ℂ) ∈
        ((V * diagonal (fun i => (z i : ℂ)) * star V).submatrix Fin.succ Fin.succ).charpoly.roots := by
      rw [mem_roots hne, IsRoot, hcp, eval_prod]
      exact Finset.prod_eq_zero (mem_univ j) (by simp)
    rw [hA.roots_charpoly_eq_eigenvalues] at hmem
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 hmem
    exact ⟨i, by simpa using hi⟩
  choose f hf using hroot
  have hfinj : Function.Injective f := fun a b hab =>
    (strictAnti_of_mem_box hz hν).injective (by rw [← hf a, ← hf b, hab])
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj), funext hf⟩

/-- **Unitary diagonalisation of the compression**: `A' = U diag(ν) U†` for a unitary `U`. -/
theorem exists_unitary_compression {z : Fin (k + 1) → ℝ} (hz : StrictAnti z) {ν : Fin k → ℝ}
    (hν : ν ∈ box z) (V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (hV : V ∈ unitary (Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ))
    (hw : ∀ i, Complex.normSq (V 0 i) = phiW z ν i) :
    ∃ U ∈ unitary (Matrix (Fin k) (Fin k) ℂ),
      (V * diagonal (fun i => (z i : ℂ)) * star V).submatrix Fin.succ Fin.succ
        = U * diagonal (fun j => (ν j : ℂ)) * star U := by
  set A' := (V * diagonal (fun i => (z i : ℂ)) * star V).submatrix Fin.succ Fin.succ
  have hA : A'.IsHermitian := isHermitian_compression z V
  obtain ⟨σ, hσ⟩ := eigenvalues_compression hz hν V hV hw hA
  set U : Matrix (Fin k) (Fin k) ℂ := (hA.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)
  have hU : U ∈ unitary (Matrix (Fin k) (Fin k) ℂ) := hA.eigenvectorUnitary.prop
  have hspec : A' = U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    conv_lhs => rw [hA.spectral_theorem]
    rfl
  refine ⟨U.submatrix id σ, ?_, ?_⟩
  · have h1 : star (U.submatrix id σ) = (star U).submatrix σ id := by
      rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_submatrix]
    refine ⟨?_, ?_⟩
    · rw [h1, ← submatrix_mul (star U) U σ id σ Function.bijective_id,
        Unitary.star_mul_self_of_mem hU]
      exact submatrix_one_equiv σ
    · rw [h1, submatrix_mul_equiv U (star U) id σ id, Unitary.mul_star_self_of_mem hU]
      exact submatrix_id_id 1
  · have h1 : star (U.submatrix id σ) = (star U).submatrix σ id := by
      rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_submatrix]
    have hd : diagonal (fun j => ((ν j : ℝ) : ℂ))
        = (diagonal (RCLike.ofReal ∘ hA.eigenvalues)).submatrix σ σ := by
      rw [submatrix_diagonal_equiv, ← hσ]
      rfl
    rw [h1, hd, submatrix_mul_equiv U _ id σ σ, submatrix_mul_equiv _ (star U) id σ id,
      submatrix_id_id, ← hspec]

end Compression

end HC

#print axioms HC.sum_phiW_mul_prod
#print axioms HC.sum_phiW
#print axioms HC.phiW_pos
#print axioms HC.phi_injOn
#print axioms HC.hasFDerivAt_phi
#print axioms HC.abs_det_jacM
#print axioms HC.integral_box_vdmP
#print axioms HC.lintegral_simplexSet_eq_box
#print axioms HC.integral_simplexSet_eq_box
#print axioms HC.lintegral_rowNormSq_haar_box
#print axioms HC.charpoly_compression
#print axioms HC.charpoly_compression_eq_prod
#print axioms HC.eigenvalues_compression
#print axioms HC.exists_unitary_compression
