import Misc.BrickworkGap.Staircase.Statement

/-!
# Block-norm bound on eigenvalues (Theorem 56 of arXiv 2411.13739)

* `le_spectralRadius_of_subinvariant`: a Collatz-Wielandt-type lemma. If `B` is a nonnegative real
  matrix, `x ≥ 0` is nonzero, `r ≥ 0` and `r x ≤ B x` entrywise, then `r ≤ ρ(B)`, where `ρ` is the
  spectral radius (over `ℂ`). The proof iterates the inequality, bounds `r ^ n` by the maximal row
  sum of `B ^ n`, i.e. by the `ℓ∞` operator norm, and applies Gelfand's formula.
* `le_spectralRadius_of_subinvariant_mono`: the same conclusion for `B ≥ A ≥ 0` entrywise when
  `r x ≤ A x`.
* `theorem56`: **Theorem 56** (paper L1269-1298). Every eigenvalue `c` of `T` satisfies
  `‖c‖ ≤ ρ(A)` where `A_{ij} = ‖P_i T P_j‖`. This replaces the subgradient argument of the paper
  (L1286-1297) by the Collatz-Wielandt argument above applied to `x_i = ‖P_i v‖`.

Only `P_i² = P_i` and `∑ P_i = 1` are used; orthogonality is not needed.
-/

open scoped NNReal ENNReal Topology
open Filter

noncomputable section

namespace BrickworkGap

section CollatzWielandt

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A matrix with nonnegative entries is monotone for `mulVec`. -/
private lemma mulVec_mono_of_nonneg (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j) {x y : ι → ℝ}
    (hxy : ∀ i, x i ≤ y i) (i : ι) : (B.mulVec x) i ≤ (B.mulVec y) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxy j) (hB i j)

/-- Powers of a nonnegative matrix are nonnegative. -/
private lemma pow_nonneg_entries (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j) (n : ℕ) :
    ∀ i j, 0 ≤ (B ^ n) i j := by
  induction n with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hB k j)

/-- Iterating `r x ≤ B x`. -/
private lemma pow_mul_le_pow_mulVec (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j) (x : ι → ℝ)
    (r : ℝ) (hr : 0 ≤ r) (h : ∀ i, r * x i ≤ ∑ j, B i j * x j) (n : ℕ) :
    ∀ i, r ^ n * x i ≤ ((B ^ n).mulVec x) i := by
  induction n with
  | zero => intro i; simp
  | succ n ih =>
    intro i
    have h1 : ((B ^ (n + 1)).mulVec x) i = (B.mulVec ((B ^ n).mulVec x)) i := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [h1]
    calc r ^ (n + 1) * x i = r ^ n * (r * x i) := by ring
      _ ≤ r ^ n * ∑ j, B i j * x j := mul_le_mul_of_nonneg_left (h i) (pow_nonneg hr n)
      _ = (B.mulVec (fun j => r ^ n * x j)) i := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (B.mulVec ((B ^ n).mulVec x)) i := mulVec_mono_of_nonneg B hB ih i

/-- For `x ≥ 0` nonzero, `r x ≤ B x` gives `r ^ n ≤` (some row sum of `B ^ n`). -/
private lemma pow_le_rowSum (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j) (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx0 : x ≠ 0) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i, r * x i ≤ ∑ j, B i j * x j) (n : ℕ) :
    ∃ i, r ^ n ≤ ∑ j, (B ^ n) i j := by
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra hcon
    apply hx0
    funext i
    exact absurd ⟨i, Finset.mem_univ i⟩ hcon
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ x hne
  have hpos : 0 < x i₀ := by
    rcases (hx i₀).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      apply hx0
      funext k
      have := hmax k (Finset.mem_univ k)
      have := hx k
      simp only [Pi.zero_apply]
      linarith
  refine ⟨i₀, ?_⟩
  have h1 := pow_mul_le_pow_mulVec B hB x r hr h n i₀
  have h2 : ((B ^ n).mulVec x) i₀ ≤ (∑ j, (B ^ n) i₀ j) * x i₀ := by
    rw [Finset.sum_mul]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hmax j (Finset.mem_univ j)) (pow_nonneg_entries B hB n i₀ j)
  have h3 : r ^ n * x i₀ ≤ (∑ j, (B ^ n) i₀ j) * x i₀ := h1.trans h2
  exact le_of_mul_le_mul_right h3 hpos

omit [DecidableEq ι] in
/-- The `ℓ∞` operator norm of the complexification of `C` is at least each row sum of `C`
(for `C ≥ 0`). -/
private lemma rowSum_le_norm (C : Matrix ι ι ℝ) (hC : ∀ i j, 0 ≤ C i j) (i : ι) :
    ∑ j, C i j ≤
      @norm _ (Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℂ)).toNorm
        (C.map (fun a => (a : ℂ))) := by
  let _ : NormedAddCommGroup (Matrix ι ι ℂ) := Matrix.linftyOpNormedAddCommGroup
  rw [Matrix.linfty_opNorm_def]
  have : (∑ j, C i j) = ((∑ j, ‖(C.map (fun a => (a : ℂ))) i j‖₊ : ℝ≥0) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.map_apply, abs_of_nonneg (hC i j)]
  rw [this]
  exact_mod_cast Finset.le_sup (f := fun i : ι => ∑ j : ι, ‖(C.map (fun a => (a : ℂ))) i j‖₊)
    (Finset.mem_univ i)

/-- **Collatz-Wielandt-type lemma.** If `B ≥ 0` is a real matrix, `x ≥ 0` is a nonzero vector,
`r ≥ 0` and `r x ≤ B x` entrywise, then `r` is at most the spectral radius of `B` (viewed as a
complex matrix). The spectral radius of a matrix does not depend on the norm used. -/
theorem le_spectralRadius_of_subinvariant (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hx0 : x ≠ 0) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i, r * x i ≤ ∑ j, B i j * x j) :
    (Real.toNNReal r : ℝ≥0∞) ≤ spectralRadius ℂ (B.map (fun a => (a : ℂ))) := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  have _ : CompleteSpace (Matrix ι ι ℂ) := inferInstanceAs (CompleteSpace (ι → ι → ℂ))
  set a : Matrix ι ι ℂ := B.map (fun a => (a : ℂ)) with ha
  have hgel := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius a
  refine ge_of_tendsto hgel ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨i, hi⟩ := pow_le_rowSum B hB x hx hx0 r hr h n
  have hpow : a ^ n = (B ^ n).map (fun a => (a : ℂ)) := by
    simp only [ha]
    exact ((algebraMap ℝ ℂ).mapMatrix.map_pow B n).symm
  have hnorm : r ^ n ≤ ‖a ^ n‖ := by
    refine hi.trans ?_
    rw [hpow]
    exact rowSum_le_norm (B ^ n) (pow_nonneg_entries B hB n) i
  have hnn : (Real.toNNReal r) ^ n ≤ ‖a ^ n‖₊ := by
    rw [← NNReal.coe_le_coe]
    simpa [Real.coe_toNNReal r hr] using hnorm
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  calc (Real.toNNReal r : ℝ≥0∞)
      = (((Real.toNNReal r : ℝ≥0∞)) ^ (n : ℝ)) ^ (1 / n : ℝ) := by
        rw [← ENNReal.rpow_mul]
        field_simp
        simp
    _ ≤ ((‖a ^ n‖₊ : ℝ≥0) : ℝ≥0∞) ^ (1 / n : ℝ) := by
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        rw [ENNReal.rpow_natCast]
        exact_mod_cast hnn

/-- Monotone variant of `le_spectralRadius_of_subinvariant`: if `0 ≤ A ≤ B` entrywise and
`r x ≤ A x` for some nonzero `x ≥ 0`, then `r ≤ ρ(B)`. -/
theorem le_spectralRadius_of_subinvariant_mono (A B : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hAB : ∀ i j, A i j ≤ B i j)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hx0 : x ≠ 0) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i, r * x i ≤ ∑ j, A i j * x j) :
    (Real.toNNReal r : ℝ≥0∞) ≤ spectralRadius ℂ (B.map (fun a => (a : ℂ))) :=
  le_spectralRadius_of_subinvariant B (fun i j => (hA i j).trans (hAB i j)) x hx hx0 r hr
    fun i => (h i).trans
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hAB i j) (hx j))

end CollatzWielandt

/-- **Theorem 56** (paper L1269-1298). For a complete family of orthogonal projections `P_i` and an
operator `T`, every eigenvalue `c` of `T` satisfies `‖c‖ ≤ ρ(A)` for the block-norm matrix
`A_{ij} = ‖P_i T P_j‖`, where `ρ` is the spectral radius. -/
theorem theorem56 : Theorem56 := by
  intro V _ _ _ ι _ _ P T hP c hc
  obtain ⟨hPi, -, hsum⟩ := hP
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hTv : T v = c • v := Module.End.mem_eigenspace_iff.mp hv.1
  have hv0 : v ≠ 0 := hv.2
  have hv' : v = ∑ j, P j v := by
    have := congrArg (fun S => S v) hsum
    simpa using this.symm
  have key : ∀ i, P i (T v) = ∑ j, (P i * T * P j) (P j v) := by
    intro i
    calc P i (T v) = P i (T (∑ j, P j v)) := by rw [← hv']
      _ = ∑ j, P i (T (P j v)) := by simp only [map_sum]
      _ = ∑ j, (P i * T * P j) (P j v) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have : P j (P j v) = P j v := by
          have := congrArg (fun S => S v) (hPi j).1.eq
          simpa using this
        simp [this]
  set x : ι → ℝ := fun i => ‖P i v‖ with hxdef
  have hx : ∀ i, 0 ≤ x i := fun i => norm_nonneg _
  have hx0 : x ≠ 0 := by
    intro h0
    apply hv0
    rw [hv']
    refine Finset.sum_eq_zero fun j _ => ?_
    have := congrFun h0 j
    simpa [hxdef] using this
  have hineq : ∀ i, ‖c‖ * x i ≤ ∑ j, ‖P i * T * P j‖ * x j := by
    intro i
    have h1 : ‖c‖ * x i = ‖P i (T v)‖ := by
      rw [hTv, map_smul, norm_smul]
    rw [h1, key i]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact ContinuousLinearMap.le_opNorm _ _
  have := le_spectralRadius_of_subinvariant (Matrix.of fun i j => ‖P i * T * P j‖)
    (fun i j => by simp) x hx hx0 ‖c‖ (norm_nonneg _) hineq
  have hmat : blockNormMatrix P T = (Matrix.of fun i j => ‖P i * T * P j‖).map
      (fun a => (a : ℂ)) := by
    ext i j
    simp [blockNormMatrix]
  rw [hmat]
  simpa [Real.toNNReal_coe] using this

end BrickworkGap
