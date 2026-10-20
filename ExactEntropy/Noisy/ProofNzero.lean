import ExactEntropy.Noisy.ProofNcor
import Mathlib.Algebra.Polynomial.Roots

/-!
# The chain started at `1` is almost surely nonzero

`pathMeasure t {V | X_t(V) = 0} = 0` (`measure_chain_eq_zero`), so the intersection with `{tr X_t > 0}` in
`TheoremN2` and `CorollaryN` can be dropped (`TheoremN2'`, `CorollaryN'`).

* `haar_mulVec_coord_eq_zero`: for `a ≠ 0`, `haar {v | (v a)_j = 0} = 0`. Left translates by `g_n = F D_{z_n}`
  (`F = 1 + β J` unitary with no zero entry, `D_z = diag(z^k)`, `z_n` distinct points of the unit circle) have equal
  measure, and every `v` lies in at most `d − 1` of them: `(g_n v a)_j = ∑_k F_{jk} (v a)_k z_n^k` is a nonzero
  polynomial of degree `≤ d − 1` in `z_n`. Hence `N · haar ≤ d − 1` for all `N`.
* `haar_effStep_eq_zero`: for `X ⪰ 0`, `X ≠ 0`, `haar {u | Φ*(u† X u) = 0} = 0`: with `L' = A Λ A†`, `X = B M B†`,
  `tr Φ*(u†Xu) = tr(L' u† X u) = ∑ᵢⱼ λᵢ μⱼ |(B† u A)ⱼᵢ|²`, so the set lies in `{u | (B† u A)_{j₀ i₀} = 0}`.
* induction on `t` with `piFinSuccAbove` (Fubini) as in `integral_chain`.
-/

open Matrix MeasureTheory HaarTwirl Filter Topology Polynomial
open scoped ComplexOrder

noncomputable section

namespace NoisyStatement

open ExactEntropyStatement (U haar pathMeasure)

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-! ## A unitary with no zero entry, and phases -/

/-- `β = (i − 1)/d` -/
def βF (d : ℕ) : ℂ := (Complex.I - 1) / d

/-- `F = 1 + β J` (`J` the all-ones matrix) -/
def Fmat (d : ℕ) : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun j k => (if j = k then 1 else 0) + βF d

theorem Fmat_unitary (hd : 0 < d) : Fmat d ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hs : star (βF d) = (-Complex.I - 1) / d := by
    unfold βF
    simp [star_div₀]
  have key : βF d + star (βF d) + d * (βF d * star (βF d)) = 0 := by
    rw [hs, βF]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  ext j k
  simp only [Fmat, Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply, star_add,
    apply_ite star, star_one, star_zero, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  split_ifs with h <;> linear_combination key

theorem Fmat_apply_ne_zero (hd : 0 < d) (j k : Fin d) : Fmat d j k ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  simp only [Fmat, βF, Matrix.of_apply, Complex.add_im, Complex.zero_im] at him
  rw [Complex.div_natCast_im] at him
  split_ifs at him <;> simp at him <;> exact absurd him (by positivity)

/-- distinct points of the unit circle `z_n = (1 + i n)/(1 − i n)` -/
def zpt (n : ℕ) : ℂ := (1 + Complex.I * n) / (1 - Complex.I * n)

theorem one_sub_I_mul_ne_zero (n : ℕ) : (1 : ℂ) - Complex.I * n ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem one_add_I_mul_ne_zero (n : ℕ) : (1 : ℂ) + Complex.I * n ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem star_zpt_mul (n : ℕ) : star (zpt n) * zpt n = 1 := by
  have h1 := one_sub_I_mul_ne_zero n
  have h2 := one_add_I_mul_ne_zero n
  have hs : star (zpt n) = (1 - Complex.I * n) / (1 + Complex.I * n) := by
    unfold zpt
    simp [star_div₀]
    ring
  rw [hs, zpt]
  field_simp

theorem zpt_injective : Function.Injective zpt := by
  intro m n h
  unfold zpt at h
  rw [div_eq_div_iff (one_sub_I_mul_ne_zero m) (one_sub_I_mul_ne_zero n)] at h
  have h2 : Complex.I * (2 * ((m : ℂ) - n)) = 0 := by linear_combination h
  have h3 : ((m : ℂ) - n) = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h Complex.I_ne_zero
    · rcases mul_eq_zero.mp h with h | h
      · norm_num at h
      · exact h
  exact_mod_cast sub_eq_zero.mp h3

/-- `D_z = diag(z^k)` -/
def Dmat (z : ℂ) : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun k => z ^ (k : ℕ)

theorem Dmat_unitary (n : ℕ) : Dmat (d := d) (zpt n) ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Dmat, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext k
  simp only [Pi.star_apply, star_pow, ← mul_pow, star_zpt_mul, one_pow]

/-- `g_n = F D_{z_n}` as an element of `U(d)` -/
def gU (hd : 0 < d) (n : ℕ) : UG d :=
  ⟨Fmat d * Dmat (zpt n), Submonoid.mul_mem _ (Fmat_unitary hd) (Dmat_unitary n)⟩

/-! ## `haar {v | (v a)_j = 0} = 0` -/

theorem gU_mulVec (hd : 0 < d) (n : ℕ) (w : Fin d → ℂ) (j : Fin d) :
    (((gU hd n : UG d) : Matrix (Fin d) (Fin d) ℂ) *ᵥ w) j = ∑ k, Fmat d j k * w k * zpt n ^ (k : ℕ) := by
  simp only [gU, Matrix.mulVec, dotProduct, Dmat, Matrix.mul_diagonal]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- the counting step: for `w ≠ 0`, at most `d − 1` of the `z_n` are roots of `∑_k F_{jk} w_k z^k` -/
theorem card_roots_le (hd : 0 < d) {w : Fin d → ℂ} (hw : w ≠ 0) (j : Fin d) (N : ℕ) :
    ((Finset.range N).filter fun n => ∑ k, Fmat d j k * w k * zpt n ^ (k : ℕ) = 0).card ≤ d - 1 := by
  set p : ℂ[X] := ∑ k : Fin d, C (Fmat d j k * w k) * X ^ (k : ℕ) with hp
  have heval : ∀ z, p.eval z = ∑ k, Fmat d j k * w k * z ^ (k : ℕ) := by
    intro z; simp [hp, eval_finsetSum]
  obtain ⟨k0, hk0⟩ : ∃ k0, w k0 ≠ 0 := by
    by_contra h; push Not at h; exact hw (funext h)
  have hcoeff : p.coeff k0 = Fmat d j k0 * w k0 := by
    simp only [hp, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k0]
    · simp
    · intro b _ hb; exact ite_eq_right_iff.mpr fun h => absurd (Fin.ext h.symm) hb
    · simp
  have hp0 : p ≠ 0 := by
    intro h
    have := hcoeff
    rw [h, coeff_zero] at this
    exact mul_ne_zero (Fmat_apply_ne_zero hd j k0) hk0 this.symm
  have hdeg : p.natDegree ≤ d - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro k _
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  set J := (Finset.range N).filter fun n => ∑ k, Fmat d j k * w k * zpt n ^ (k : ℕ) = 0 with hJ
  have hcard : (J.image zpt).card = J.card := Finset.card_image_of_injective _ zpt_injective
  rw [← hcard]
  refine le_trans (card_le_degree_of_subset_roots ?_) hdeg
  intro z hz
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hz)
  rw [mem_roots hp0, IsRoot, heval]
  exact (Finset.mem_filter.mp hn).2

theorem unitary_mulVec_ne_zero (v : UG d) {a : Fin d → ℂ} (ha : a ≠ 0) :
    (v : Matrix (Fin d) (Fin d) ℂ) *ᵥ a ≠ 0 := by
  intro h
  apply ha
  have h2 := congrArg (fun w => (star (v : Matrix (Fin d) (Fin d) ℂ)) *ᵥ w) h
  simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h2
  rwa [Matrix.UnitaryGroup.star_mul_self, Matrix.one_mulVec] at h2

theorem haar_mulVec_coord_eq_zero (hd : 0 < d) {a : Fin d → ℂ} (ha : a ≠ 0) (j : Fin d) :
    haarU {v : UG d | ((v : Matrix (Fin d) (Fin d) ℂ) *ᵥ a) j = 0} = 0 := by
  set Z := {v : UG d | ((v : Matrix (Fin d) (Fin d) ℂ) *ᵥ a) j = 0} with hZ
  have hc : Continuous fun v : UG d => ((v : Matrix (Fin d) (Fin d) ℂ) *ᵥ a) j :=
    (continuous_apply j).comp (continuous_coe.matrix_mulVec continuous_const)
  have hZm : MeasurableSet Z := (isClosed_singleton.preimage hc).measurableSet
  set T : ℕ → Set (UG d) := fun n => (fun v => gU hd n * v) ⁻¹' Z with hT
  have hTm : ∀ n, MeasurableSet (T n) := fun n => measurable_const_mul _ hZm
  have hTμ : ∀ n, haarU.real (T n) = haarU.real Z := fun n => by
    simp only [measureReal_def, hT, measure_preimage_mul]
  have hpt : ∀ (N : ℕ) (v : UG d), ∑ n ∈ Finset.range N, (T n).indicator 1 v ≤ ((d - 1 : ℕ) : ℝ) := by
    intro N v
    classical
    have hw := unitary_mulVec_ne_zero v ha
    have e : ∀ n, (T n).indicator (1 : UG d → ℝ) v
        = if ∑ k, Fmat d j k * ((v : Matrix (Fin d) (Fin d) ℂ) *ᵥ a) k * zpt n ^ (k : ℕ) = 0 then 1 else 0 := by
      intro n
      have hmem : v ∈ T n ↔ ∑ k, Fmat d j k * ((v : Matrix (Fin d) (Fin d) ℂ) *ᵥ a) k * zpt n ^ (k : ℕ) = 0 := by
        show (((gU hd n * v : UG d) : Matrix (Fin d) (Fin d) ℂ) *ᵥ a) j = 0 ↔ _
        rw [show ((gU hd n * v : UG d) : Matrix (Fin d) (Fin d) ℂ)
            = (gU hd n : Matrix (Fin d) (Fin d) ℂ) * (v : Matrix (Fin d) (Fin d) ℂ) from rfl,
          ← Matrix.mulVec_mulVec, gU_mulVec]
      rw [Set.indicator_apply]
      simp only [hmem, Pi.one_apply]
    simp only [e]
    rw [Finset.sum_boole]
    exact_mod_cast card_roots_le hd hw j N
  have hN : ∀ N : ℕ, (N : ℝ) * haarU.real Z ≤ ((d - 1 : ℕ) : ℝ) := by
    intro N
    have hint : ∀ n, Integrable ((T n).indicator (1 : UG d → ℝ)) haarU :=
      fun n => (integrable_const (1 : ℝ)).indicator (hTm n)
    calc (N : ℝ) * haarU.real Z = ∑ n ∈ Finset.range N, haarU.real (T n) := by
          simp [hTμ]
      _ = ∑ n ∈ Finset.range N, ∫ v, (T n).indicator 1 v ∂haarU := by
          simp only [integral_indicator_one (hTm _)]
      _ = ∫ v, ∑ n ∈ Finset.range N, (T n).indicator 1 v ∂haarU :=
          (integral_finsetSum _ fun n _ => hint n).symm
      _ ≤ ∫ _, ((d - 1 : ℕ) : ℝ) ∂haarU :=
          integral_mono (integrable_finsetSum _ fun n _ => hint n) (integrable_const _) (hpt N)
      _ = ((d - 1 : ℕ) : ℝ) := by simp
  have h0 : haarU.real Z = 0 := by
    by_contra hne
    have hpos : 0 < haarU.real Z := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    obtain ⟨N, hN'⟩ := exists_nat_gt (((d - 1 : ℕ) : ℝ) / haarU.real Z)
    have := hN N
    rw [div_lt_iff₀ hpos] at hN'
    linarith
  exact (measureReal_eq_zero_iff (by finiteness)).mp h0

/-- `haar {u | (B† u A)_{ji} = 0} = 0` for unitaries `A, B` -/
theorem haar_conj_entry_eq_zero (hd : 0 < d) (A B : UG d) (i j : Fin d) :
    haarU {u : UG d | (star (B : Matrix (Fin d) (Fin d) ℂ) * (u : Matrix (Fin d) (Fin d) ℂ)
      * (A : Matrix (Fin d) (Fin d) ℂ)) j i = 0} = 0 := by
  set a : Fin d → ℂ := fun l => (A : Matrix (Fin d) (Fin d) ℂ) l i with ha
  have ha0 : a ≠ 0 := by
    intro h
    have h1 := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self A) i) i
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h1
    have : ∀ l, (A : Matrix (Fin d) (Fin d) ℂ) l i = 0 := fun l => congrFun h l
    simp [this] at h1
  have e : {u : UG d | (star (B : Matrix (Fin d) (Fin d) ℂ) * (u : Matrix (Fin d) (Fin d) ℂ)
      * (A : Matrix (Fin d) (Fin d) ℂ)) j i = 0}
      = (fun u => star B * u) ⁻¹' {v : UG d | ((v : Matrix (Fin d) (Fin d) ℂ) *ᵥ a) j = 0} := by
    ext u
    show _ = 0 ↔ (((star B * u : UG d) : Matrix (Fin d) (Fin d) ℂ) *ᵥ a) j = 0
    rw [show ((star B * u : UG d) : Matrix (Fin d) (Fin d) ℂ)
        = star (B : Matrix (Fin d) (Fin d) ℂ) * (u : Matrix (Fin d) (Fin d) ℂ) from rfl]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, ha]
  rw [e, measure_preimage_mul]
  exact haar_mulVec_coord_eq_zero hd ha0 j

/-! ## `haar {u | Φ*(u† X u) = 0} = 0` -/

/-- `tr(L u† X u) = ∑ᵢⱼ λᵢ μⱼ |(B† u A)ⱼᵢ|²` (`L = A Λ A†`, `X = B M B†`) -/
theorem trace_conj_eq_sum {L X : Matrix (Fin d) (Fin d) ℂ} (hL : L.IsHermitian) (hX : X.IsHermitian)
    (u : Matrix (Fin d) (Fin d) ℂ) :
    (L * (star u * X * u)).trace.re
      = ∑ i, ∑ j, hL.eigenvalues i * hX.eigenvalues j
          * ‖(star (hX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) * u
              * (hL.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) j i‖ ^ 2 := by
  set A : Matrix (Fin d) (Fin d) ℂ := (hL.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hA
  set B : Matrix (Fin d) (Fin d) ℂ := (hX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hB
  set W := star B * u * A with hW
  set Λ := diagonal (fun i => (hL.eigenvalues i : ℂ)) with hΛ
  set M := diagonal (fun j => (hX.eigenvalues j : ℂ)) with hM
  have hLs : A * Λ * star A = L := by
    conv_rhs => rw [hL.spectral_theorem]
    rfl
  have hXs : B * M * star B = X := by
    conv_rhs => rw [hX.spectral_theorem]
    rfl
  have key : (L * (star u * X * u)).trace = (Λ * star W * M * W).trace := by
    calc (L * (star u * X * u)).trace = ((A * Λ * star A) * (star u * (B * M * star B) * u)).trace := by
          rw [hLs, hXs]
      _ = (Λ * star W * M * W).trace := by
          rw [hW, star_mul, star_mul, star_star]
          simp only [Matrix.mul_assoc]
          rw [Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
  have hdiag : ∀ i, (Λ * star W * M * W) i i
      = (hL.eigenvalues i : ℂ) * ∑ j, star (W j i) * ((hX.eigenvalues j : ℂ) * W j i) := by
    intro i
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hΛ, Matrix.diagonal_mul, Matrix.mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hM, Matrix.diagonal_mul, Matrix.star_apply]
  rw [key]
  simp only [Matrix.trace, Matrix.diag, hdiag, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hn : star (W j i) * W j i = ((‖W j i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']
    push_cast; rfl
  rw [show (hL.eigenvalues i : ℂ) * (star (W j i) * ((hX.eigenvalues j : ℂ) * W j i))
      = ((hL.eigenvalues i * hX.eigenvalues j : ℝ) : ℂ) * (star (W j i) * W j i) by push_cast; ring, hn,
    ← Complex.ofReal_mul, Complex.ofReal_re]

theorem exists_eigenvalue_pos {L : Matrix (Fin d) (Fin d) ℂ} (hL : L.PosSemidef) (hL0 : L ≠ 0) :
    ∃ i, 0 < hL.1.eigenvalues i := by
  by_contra h
  push Not at h
  apply hL0
  apply hL.1.eigenvalues_eq_zero_iff.mp
  funext i
  exact le_antisymm (h i) (hL.eigenvalues_nonneg i)

theorem haar_trace_conj_eq_zero (hd : 0 < d) {L X : Matrix (Fin d) (Fin d) ℂ} (hL : L.PosSemidef)
    (hX : X.PosSemidef) (hL0 : L ≠ 0) (hX0 : X ≠ 0) :
    haarU {u : UG d | (L * (star (u : Matrix (Fin d) (Fin d) ℂ) * X * (u : Matrix (Fin d) (Fin d) ℂ))).trace
      = 0} = 0 := by
  obtain ⟨i0, hi0⟩ := exists_eigenvalue_pos hL hL0
  obtain ⟨j0, hj0⟩ := exists_eigenvalue_pos hX hX0
  refine measure_mono_null ?_ (haar_conj_entry_eq_zero hd hL.1.eigenvectorUnitary hX.1.eigenvectorUnitary i0 j0)
  intro u hu
  simp only [Set.mem_ofPred_eq] at hu ⊢
  have h := trace_conj_eq_sum hL.1 hX.1 (u : Matrix (Fin d) (Fin d) ℂ)
  rw [hu, Complex.zero_re] at h
  set W := star (hX.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) * (u : Matrix (Fin d) (Fin d) ℂ)
    * (hL.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hW
  have hterm : ∀ i j, 0 ≤ hL.1.eigenvalues i * hX.1.eigenvalues j * ‖W j i‖ ^ 2 := fun i j =>
    mul_nonneg (mul_nonneg (hL.eigenvalues_nonneg i) (hX.eigenvalues_nonneg j)) (sq_nonneg _)
  have hle : hL.1.eigenvalues i0 * hX.1.eigenvalues j0 * ‖W j0 i0‖ ^ 2
      ≤ ∑ i, ∑ j, hL.1.eigenvalues i * hX.1.eigenvalues j * ‖W j i‖ ^ 2 :=
    calc _ ≤ ∑ j, hL.1.eigenvalues i0 * hX.1.eigenvalues j * ‖W j i0‖ ^ 2 :=
          Finset.single_le_sum (fun j _ => hterm i0 j) (Finset.mem_univ j0)
      _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j, hL.1.eigenvalues i * hX.1.eigenvalues j * ‖W j i‖ ^ 2)
          (fun i _ => Finset.sum_nonneg fun j _ => hterm i j) (Finset.mem_univ i0)
  rw [← h] at hle
  have hpos : 0 < hL.1.eigenvalues i0 * hX.1.eigenvalues j0 := mul_pos hi0 hj0
  have h0 : ‖W j0 i0‖ ^ 2 ≤ 0 := by nlinarith
  have : ‖W j0 i0‖ = 0 := by nlinarith [norm_nonneg (W j0 i0)]
  exact norm_eq_zero.mp this

theorem Lfw_posSemidef (K : ι → Matrix (Fin d) (Fin d) ℂ) : (Lfw K).PosSemidef :=
  posSemidef_sum _ fun i _ => posSemidef_self_mul_conjTranspose (K i)

/-- for `X ⪰ 0`, `X ≠ 0` and `Φ(1) ≠ 0`, `Φ*(u† X u) ≠ 0` for Haar-a.e. `u` -/
theorem haar_effStep_eq_zero (hd : 0 < d) (K : ι → Matrix (Fin d) (Fin d) ℂ) (hK : Lfw K ≠ 0)
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosSemidef) (hX0 : X ≠ 0) :
    haarU {u : UG d | effStep K u X = 0} = 0 := by
  refine measure_mono_null ?_ (haar_trace_conj_eq_zero hd (Lfw_posSemidef K) hX hK hX0)
  intro u hu
  simp only [Set.mem_ofPred_eq] at hu ⊢
  rw [← trace_effStep, hu, Matrix.trace_zero]

/-! ## On path space -/

theorem measure_chain_eq_zero_aux (hd : 0 < d) (K : ι → Matrix (Fin d) (Fin d) ℂ) (hK : Lfw K ≠ 0) :
    ∀ (t : ℕ) (X : Matrix (Fin d) (Fin d) ℂ), X.PosSemidef → X ≠ 0 →
      pathMeasure t {V | chain K t X V = 0} = 0
  | 0, X, _, hX0 => by
    have : {V : Fin 0 → UG d | chain K 0 X V = 0} = ∅ := by
      ext V
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact hX0
    rw [this, measure_empty]
  | t + 1, X, hX, hX0 => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) => UG d) 0
    have hmp : MeasurePreserving e (pathMeasure (d := d) (t + 1)) (haarU.prod (pathMeasure t)) :=
      measurePreserving_piFinSuccAbove (fun _ => haarU) 0
    set S' : Set (UG d × (Fin t → UG d)) := {p | chain K t (effStep K p.1 X) p.2 = 0} with hS'
    have hS'm : MeasurableSet S' := by
      have hc : Continuous fun p : UG d × (Fin t → UG d) => chain K t (effStep K p.1 X) p.2 :=
        (continuous_chain K t).comp
          ((continuous_effStep_comp K continuous_fst continuous_const).prodMk continuous_snd)
      exact (isClosed_singleton.preimage hc).measurableSet
    have hpre : {V : Fin (t + 1) → UG d | chain K (t + 1) X V = 0} = e ⁻¹' S' := by
      ext V
      rw [Set.mem_preimage, Set.mem_ofPred_eq, chain_succ]
      show _ ↔ chain K t (effStep K (e V).1 X) (e V).2 = 0
      simp [e, MeasurableEquiv.piFinSuccAbove_apply]
    rw [hpre, hmp.measure_preimage hS'm.nullMeasurableSet, Measure.prod_apply hS'm]
    set Z := {u : UG d | effStep K u X = 0} with hZdef
    have hZm : MeasurableSet Z := (isClosed_singleton.preimage (continuous_effStep K X)).measurableSet
    have hZ : haarU Z = 0 := haar_effStep_eq_zero hd K hK hX hX0
    have hle : ∀ u, pathMeasure t (Prod.mk u ⁻¹' S') ≤ Z.indicator 1 u := by
      intro u
      by_cases hu : u ∈ Z
      · rw [Set.indicator_of_mem hu]; exact prob_le_one
      · rw [Set.indicator_of_notMem hu]
        exact le_of_eq (measure_chain_eq_zero_aux hd K hK t (effStep K u X) (effStep_posSemidef K u hX) hu)
    refine le_antisymm ?_ zero_le
    calc ∫⁻ u, pathMeasure t (Prod.mk u ⁻¹' S') ∂haarU ≤ ∫⁻ u, Z.indicator 1 u ∂haarU := lintegral_mono hle
      _ = haarU Z := lintegral_indicator_one hZm
      _ = 0 := hZ

theorem chainNonzero : ChainNonzero := by
  intro d hd ι _ K hL t
  have hd0 : 0 < d := by omega
  have : NeZero d := ⟨by omega⟩
  have hK : Lfw K ≠ 0 := by
    intro h
    have := congrArg (fun A => (Matrix.trace A).re) h
    simp only [trace_Lfw, hL, Matrix.trace_zero, Complex.zero_re] at this
    have : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
    linarith
  exact measure_chain_eq_zero_aux hd0 K hK t 1 Matrix.PosSemidef.one one_ne_zero

/-- the event `E` is covered by `E ∩ {tr X_t > 0}` and `{X_t = 0}` -/
theorem event_subset_union (K : ι → Matrix (Fin d) (Fin d) ℂ) (t : ℕ) (P : Matrix (Fin d) (Fin d) ℂ → Prop) :
    {V : Fin t → UG d | P (chain K t 1 V)}
      ⊆ {V | 0 < (chain K t 1 V).trace.re ∧ P (chain K t 1 V)} ∪ {V | chain K t 1 V = 0} := by
  intro V hV
  have hY := chain_posSemidef K t 1 V Matrix.PosSemidef.one
  have h0 : 0 ≤ (chain K t 1 V).trace.re := (Complex.nonneg_iff.mp hY.trace_nonneg).1
  rcases h0.eq_or_lt with h | h
  · right
    apply hY.trace_eq_zero_iff.mp
    apply Complex.ext
    · simpa using h.symm
    · simpa using ((Complex.nonneg_iff.mp hY.trace_nonneg).2).symm
  · exact Or.inl ⟨h, hV⟩

theorem theoremN2' : TheoremN2' := by
  intro d hd ι _ K hL hp1 k t s u hs0 hs1 hu
  have h := theoremN2 d hd ι K hL hp1 k t s u hs0 hs1 hu
  have hz := chainNonzero d hd ι K hL t
  calc (pathMeasure t {V | Real.log (1 + u) ≤ Real.log d - vNE (chain K t 1 V)}).toReal
      ≤ (pathMeasure t).real ({V | 0 < (chain K t 1 V).trace.re
          ∧ Real.log (1 + u) ≤ Real.log d - vNE (chain K t 1 V)} ∪ {V | chain K t 1 V = 0}) :=
        measureReal_mono (event_subset_union K t fun X => Real.log (1 + u) ≤ Real.log d - vNE X)
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by
        rw [measureReal_def _ {V | chain K t 1 V = 0}, hz, ENNReal.toReal_zero, add_zero]
        exact h

theorem corollaryN' : CorollaryN' := by
  intro d ι _ K hd hL hp1 hyb hρ x hx δ hδ
  filter_upwards [corollaryN d ι K hd hL hp1 hyb hρ x hx δ hδ] with n hn
  intro t
  have hz := chainNonzero (d n) (hd n) (ι n) (K n) (hL n) t
  calc (pathMeasure t {V | x ≤ Real.log (d n) - vNE (chain (K n) t 1 V)}).toReal
      ≤ (pathMeasure t).real ({V | 0 < (chain (K n) t 1 V).trace.re
          ∧ x ≤ Real.log (d n) - vNE (chain (K n) t 1 V)} ∪ {V | chain (K n) t 1 V = 0}) :=
        measureReal_mono (event_subset_union (K n) t fun X => x ≤ Real.log (d n) - vNE X)
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ δ := by
        rw [measureReal_def _ {V | chain (K n) t 1 V = 0}, hz, ENNReal.toReal_zero, add_zero]
        exact hn t

end NoisyStatement

#print axioms NoisyStatement.chainNonzero
#print axioms NoisyStatement.theoremN2'
#print axioms NoisyStatement.corollaryN'
