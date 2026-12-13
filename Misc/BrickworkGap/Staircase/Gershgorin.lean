import Misc.BrickworkGap.Staircase.Statement

/-!
# Lemma 18 of arXiv 2411.13739: the weighted Gershgorin bound for the staircase matrix

Proves `Lemma18` (every eigenvalue of the bound matrix `stairBound n λ √(λ(1-λ))` has modulus at most
`(1 + √(1-λ))² λ`), together with the real-analysis facts used to assemble Theorem 19:
* `bound_identity`: `(√(λ(1-λ)) + √λ)² = (1 + √(1-λ))² λ`;
* `one_le_bound`: for `λ ≥ 1/2` the bound `(1 + √(1-λ))² λ` is at least `1`.

The argument is the weighted row-sum bound `stairBound_weighted` with weights `ρ^j`,
`ρ = μ + √λ` (the paper's diagonal conjugation by `M`, L478-L491), followed by the elementary
"largest weighted coordinate of an eigenvector" argument (equivalent to Gershgorin for `M A M⁻¹`).
-/

noncomputable section

namespace BrickworkGap

open Finset Matrix

/-- A sum over `Fin n` with a single possibly-nonzero term is at most that term. -/
theorem sum_fin_ite_eq_le {n : ℕ} (c : ℝ) (hc : 0 ≤ c) (m : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = m then c else 0) ≤ c := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j = m then c else 0) n, sum_ite_eq']
  split_ifs <;> simp [hc]

/-- Sum over `Fin n` of a function cut off at `j ≤ i` equals the sum over `range (i + 1)`. -/
theorem sum_fin_ite_le_eq {n : ℕ} (g : ℕ → ℝ) (i : Fin n) :
    ∑ j : Fin n, (if (j : ℕ) ≤ (i : ℕ) then g j else 0) = ∑ j ∈ range ((i : ℕ) + 1), g j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ (i : ℕ) then g j else 0) n, ← sum_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_range]
  have := i.isLt
  omega

/-- General weighted row-sum bound: for `0 ≤ λ`, `0 ≤ μ`, and `ρ = μ + √λ`, every row `i` of
`stairBound n λ μ` satisfies `∑_j |A_{ij}| ρ^j ≤ ρ² ρ^i`. -/
theorem stairBound_weighted_aux (n : ℕ) (lb μ : ℝ) (h0 : 0 ≤ lb) (hμ : 0 ≤ μ) (i : Fin n) :
    ∑ j, ‖stairBound n lb μ i j‖ * (μ + Real.sqrt lb) ^ (j : ℕ) ≤
      (μ + Real.sqrt lb) ^ 2 * (μ + Real.sqrt lb) ^ (i : ℕ) := by
  set ρ := μ + Real.sqrt lb with hρ
  have hs : 0 ≤ Real.sqrt lb := Real.sqrt_nonneg _
  have hρ0 : 0 ≤ ρ := by positivity
  have hss : Real.sqrt lb * Real.sqrt lb = lb := Real.mul_self_sqrt h0
  -- geometric sum
  have hgeom : lb * ∑ j ∈ range ((i : ℕ) + 1), μ ^ ((i : ℕ) - j) * ρ ^ j ≤
      Real.sqrt lb * ρ ^ ((i : ℕ) + 1) := by
    have h := geom_sum₂_mul ρ μ ((i : ℕ) + 1)
    have h2 : (∑ j ∈ range ((i : ℕ) + 1), μ ^ ((i : ℕ) - j) * ρ ^ j) * Real.sqrt lb =
        ρ ^ ((i : ℕ) + 1) - μ ^ ((i : ℕ) + 1) := by
      rw [← h]
      have : ρ - μ = Real.sqrt lb := by rw [hρ]; ring
      rw [this]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      simp only [Nat.add_sub_cancel]
      ring
    have hle : (∑ j ∈ range ((i : ℕ) + 1), μ ^ ((i : ℕ) - j) * ρ ^ j) * Real.sqrt lb ≤
        ρ ^ ((i : ℕ) + 1) := by
      rw [h2]; have := pow_nonneg hμ ((i : ℕ) + 1); linarith
    calc lb * ∑ j ∈ range ((i : ℕ) + 1), μ ^ ((i : ℕ) - j) * ρ ^ j
        = (Real.sqrt lb * Real.sqrt lb) * ∑ j ∈ range ((i : ℕ) + 1), μ ^ ((i : ℕ) - j) * ρ ^ j := by
            rw [hss]
      _ = Real.sqrt lb * ((∑ j ∈ range ((i : ℕ) + 1), μ ^ ((i : ℕ) - j) * ρ ^ j) *
            Real.sqrt lb) := by ring
      _ ≤ Real.sqrt lb * ρ ^ ((i : ℕ) + 1) := mul_le_mul_of_nonneg_left hle hs
  -- pointwise bound
  have hpt : ∀ j : Fin n, ‖stairBound n lb μ i j‖ * ρ ^ (j : ℕ) ≤
      (if (j : ℕ) = (i : ℕ) + 1 then μ * ρ ^ ((i : ℕ) + 1) else 0) +
        (if (j : ℕ) ≤ (i : ℕ) then lb * (μ ^ ((i : ℕ) - j) * ρ ^ (j : ℕ)) else 0) := by
    intro j
    unfold stairBound
    simp only [Matrix.of_apply]
    by_cases h1 : (j : ℕ) = (i : ℕ) + 1
    · have : ¬ (j : ℕ) ≤ (i : ℕ) := by omega
      simp [h1, abs_of_nonneg hμ]
    · by_cases h2 : j ≤ i
      · have h2' : (j : ℕ) ≤ (i : ℕ) := h2
        simp only [h1, h2, h2', ite_false, ite_true, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg (by positivity)]
        simp [mul_assoc]
      · have h2' : ¬ (j : ℕ) ≤ (i : ℕ) := fun h => h2 h
        simp [h1, h2, h2']
  calc ∑ j, ‖stairBound n lb μ i j‖ * ρ ^ (j : ℕ)
      ≤ ∑ j : Fin n, ((if (j : ℕ) = (i : ℕ) + 1 then μ * ρ ^ ((i : ℕ) + 1) else 0) +
        (if (j : ℕ) ≤ (i : ℕ) then lb * (μ ^ ((i : ℕ) - j) * ρ ^ (j : ℕ)) else 0)) :=
        sum_le_sum fun j _ => hpt j
    _ = (∑ j : Fin n, (if (j : ℕ) = (i : ℕ) + 1 then μ * ρ ^ ((i : ℕ) + 1) else 0)) +
        ∑ j : Fin n, (if (j : ℕ) ≤ (i : ℕ) then lb * (μ ^ ((i : ℕ) - j) * ρ ^ (j : ℕ)) else 0) :=
        sum_add_distrib
    _ ≤ μ * ρ ^ ((i : ℕ) + 1) + lb * ∑ j ∈ range ((i : ℕ) + 1), μ ^ ((i : ℕ) - j) * ρ ^ j := by
      apply add_le_add
      · exact sum_fin_ite_eq_le _ (by positivity) _
      · rw [sum_fin_ite_le_eq (fun j => lb * (μ ^ ((i : ℕ) - j) * ρ ^ j)) i, ← mul_sum]
    _ ≤ μ * ρ ^ ((i : ℕ) + 1) + Real.sqrt lb * ρ ^ ((i : ℕ) + 1) := by linarith
    _ = ρ ^ 2 * ρ ^ (i : ℕ) := by rw [hρ]; ring

/-- `(√(λ(1-λ)) + √λ)² = (1 + √(1-λ))² λ` for `0 ≤ λ ≤ 1` (L489-L491). -/
theorem bound_identity (lb : ℝ) (h0 : 0 ≤ lb) (h1 : lb ≤ 1) :
    (Real.sqrt (lb * (1 - lb)) + Real.sqrt lb) ^ 2 = (1 + Real.sqrt (1 - lb)) ^ 2 * lb := by
  have h1' : 0 ≤ 1 - lb := by linarith
  rw [Real.sqrt_mul h0]
  have : Real.sqrt lb ^ 2 = lb := Real.sq_sqrt h0
  calc (Real.sqrt lb * Real.sqrt (1 - lb) + Real.sqrt lb) ^ 2
      = (1 + Real.sqrt (1 - lb)) ^ 2 * Real.sqrt lb ^ 2 := by ring
    _ = (1 + Real.sqrt (1 - lb)) ^ 2 * lb := by rw [this]

/-- For `λ ≥ 1/2` the bound `(1 + √(1-λ))² λ` of Lemma 18 is at least `1`. (For `λ ≥ 1`, Lean's
`√(1-λ) = 0`.) -/
theorem one_le_bound (lb : ℝ) (h : 1 / 2 ≤ lb) : 1 ≤ (1 + Real.sqrt (1 - lb)) ^ 2 * lb := by
  by_cases h1 : lb ≤ 1
  · set t := Real.sqrt (1 - lb) with ht
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have ht2 : t ^ 2 = 1 - lb := Real.sq_sqrt (by linarith)
    have hlb : lb = 1 - t ^ 2 := by linarith
    have ht2' : t ^ 2 ≤ 1 / 2 := by linarith
    have ht1 : t ≤ 1 := by nlinarith
    rw [hlb]
    have h3 : t ^ 3 ≤ 1 / 2 := by nlinarith [pow_nonneg ht0 2]
    nlinarith [mul_nonneg ht0 (show (0:ℝ) ≤ 2 - 2 * t ^ 2 - t ^ 3 by nlinarith)]
  · have h1 := not_le.mp h1
    rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]
    nlinarith

/-- **Weighted row-sum bound.** With `μ = √(λ(1-λ))`, `ρ = μ + √λ` and weights `w j = ρ^j`, every
row of `stairBound n λ μ` satisfies `∑_j |A_{ij}| w_j ≤ (1 + √(1-λ))² λ · w_i`. -/
theorem stairBound_weighted (n : ℕ) (lb : ℝ) (h0 : 0 ≤ lb) (h1 : lb ≤ 1) (i : Fin n) :
    ∑ j, ‖stairBound n lb (Real.sqrt (lb * (1 - lb))) i j‖ *
        (Real.sqrt (lb * (1 - lb)) + Real.sqrt lb) ^ (j : ℕ) ≤
      (1 + Real.sqrt (1 - lb)) ^ 2 * lb *
        (Real.sqrt (lb * (1 - lb)) + Real.sqrt lb) ^ (i : ℕ) := by
  have := stairBound_weighted_aux n lb (Real.sqrt (lb * (1 - lb))) h0 (Real.sqrt_nonneg _) i
  rwa [bound_identity lb h0 h1] at this

/-- **Lemma 18.** Every eigenvalue (point of the spectrum) of the staircase bound matrix with
`μ = √(λ(1-λ))` has modulus at most `(1 + √(1-λ))² λ`. -/
theorem lemma18 : Lemma18 := by
  intro n lb h0 h1 c hc
  set μ := Real.sqrt (lb * (1 - lb)) with hμ
  set B := (1 + Real.sqrt (1 - lb)) ^ 2 * lb with hB
  set A := stairBound n lb μ with hA
  have hB0 : 0 ≤ B := by positivity
  -- eigenvector
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff] at hc
  obtain ⟨v, hv0, hv⟩ := hc
  -- eigenvalue equation: `c • v = A *ᵥ v`
  have hev : ∀ i, c * v i = ∑ j, A i j * v j := by
    intro i
    have h2 : c • v = A *ᵥ v := by
      have : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) c) *ᵥ v = c • v := by
        simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
      rw [Matrix.sub_mulVec, this, sub_eq_zero] at hv
      exact hv
    have := congrFun h2 i
    simpa [Matrix.mulVec, dotProduct] using this
  rcases h0.eq_or_lt with hl | hl
  · -- `λ = 0`: the matrix is zero
    have hA0 : ∀ i j, A i j = 0 := by
      intro i j
      simp [hA, stairBound, hμ, ← hl]
    have : ∀ i, c * v i = 0 := fun i => by simp [hev i, hA0]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hv0
    have := (mul_eq_zero.mp (this k)).resolve_right hk
    rw [this, norm_zero]; exact hB0
  · -- `λ > 0`: weights `ρ^j` with `ρ > 0`
    set ρ := μ + Real.sqrt lb with hρ
    have hρ0 : 0 < ρ := by
      have : 0 < Real.sqrt lb := Real.sqrt_pos.mpr hl
      have : 0 ≤ μ := Real.sqrt_nonneg _
      positivity
    have hw : ∀ j : Fin n, 0 < ρ ^ (j : ℕ) := fun j => pow_pos hρ0 _
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hv0
    have hn : (Finset.univ : Finset (Fin n)).Nonempty := ⟨k, mem_univ _⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ (fun j : Fin n => ‖v j‖ / ρ ^ (j : ℕ)) hn
    set M := ‖v i‖ / ρ ^ (i : ℕ) with hM
    have hvle : ∀ j, ‖v j‖ ≤ M * ρ ^ (j : ℕ) := fun j => by
      have := hi j (mem_univ _)
      rwa [div_le_iff₀ (hw j)] at this
    have hMpos : 0 < M := by
      have := hi k (mem_univ _)
      have : 0 < ‖v k‖ / ρ ^ (k : ℕ) := div_pos (norm_pos_iff.mpr hk) (hw k)
      linarith
    have hMw : M * ρ ^ (i : ℕ) = ‖v i‖ := by rw [hM]; field_simp
    have hvi : 0 < ‖v i‖ := by rw [← hMw]; exact mul_pos hMpos (hw i)
    have hrow := stairBound_weighted n lb h0 h1 i
    have key : ‖c‖ * ‖v i‖ ≤ B * ‖v i‖ := by
      calc ‖c‖ * ‖v i‖ = ‖c * v i‖ := (norm_mul _ _).symm
        _ = ‖∑ j, A i j * v j‖ := by rw [hev i]
        _ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
        _ ≤ ∑ j, ‖A i j‖ * (M * ρ ^ (j : ℕ)) := by
            refine sum_le_sum fun j _ => ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hvle j) (norm_nonneg _)
        _ = M * ∑ j, ‖A i j‖ * ρ ^ (j : ℕ) := by
            rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
        _ ≤ M * (B * ρ ^ (i : ℕ)) := mul_le_mul_of_nonneg_left hrow hMpos.le
        _ = B * ‖v i‖ := by rw [← hMw]; ring
    exact le_of_mul_le_mul_right key hvi

end BrickworkGap
