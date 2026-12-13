import Misc.BrickworkGap.Staircase.Statement

/-!
# Lemma 13: `μ_i = √(λ_i (1 - λ_i))` for `λ_i ≤ 1/2`

This file proves `Lemma13` (paper L362–378) and exports the inequality
`Staircase.mu_le : λ_i ≤ lb ≤ 1/2 → μ_i ≤ √(lb (1 - lb))`, which is what Lemma 15 and Lemma 17 use.

The proof avoids functional calculus.  With `X = (1 - Π_i) G_i Π_i` and `H = P_i G_i P_i = K_i - Π_{i+1}`
we have `X† X = K_i - K_i² = H - H²`, `H = (G_i P_i)† (G_i P_i) ≥ 0` is self-adjoint with `‖H‖ = λ_i`,
so `‖X v‖² = ⟨v, H v⟩ - ‖H v‖² ≤ a - a² ‖v‖⁻²` where `a = ⟨v, H v⟩ ∈ [0, λ_i ‖v‖²]`.
For the lower bound, in finite dimension an eigenvector of `H` with eigenvalue `λ_i` gives equality.
-/

open scoped InnerProductSpace

noncomputable section

namespace BrickworkGap

namespace Staircase

section Algebra

variable {R : Type*} [Ring R] [StarRing R] {u w g : R}

omit [StarRing R] in
/-- `(Π_i - Π_{i+1}) G (Π_i - Π_{i+1}) = Π_i G Π_i - Π_{i+1}`. -/
private theorem alg_H (h1 : u * w = w) (h2 : w * u = w) (h3 : g * w = w) (h4 : w * g = w)
    (hw : w * w = w) : (u - w) * g * (u - w) = u * g * u - w := by
  have e1 : u * g * w = w := by rw [mul_assoc, h3, h1]
  have e2 : w * g * u = w := by rw [h4, h2]
  have e3 : w * g * w = w := by rw [h4, hw]
  calc (u - w) * g * (u - w) = u * g * u - u * g * w - w * g * u + w * g * w := by noncomm_ring
    _ = u * g * u - w := by rw [e1, e2, e3]; abel

/-- `H = (G (u - w))† (G (u - w))` for the projections `u`, `w`, `g`. -/
private theorem alg_H_pos (hus : star u = u) (hws : star w = w) (hgs : star g = g)
    (hg : g * g = g) (h1 : u * w = w) (h2 : w * u = w) (h3 : g * w = w) (h4 : w * g = w)
    (hw : w * w = w) : u * g * u - w = star (g * (u - w)) * (g * (u - w)) := by
  rw [← alg_H h1 h2 h3 h4 hw]
  rw [star_mul, star_sub, hus, hws, hgs]
  calc (u - w) * g * (u - w) = (u - w) * (g * g) * (u - w) := by rw [hg]
    _ = (u - w) * g * (g * (u - w)) := by simp only [mul_assoc]

/-- `H = Π_i G Π_i - Π_{i+1}` is self-adjoint. -/
private theorem alg_H_sa (hus : star u = u) (hws : star w = w) (hgs : star g = g) :
    star (u * g * u - w) = u * g * u - w := by
  rw [star_sub, star_mul, star_mul, hus, hws, hgs, mul_assoc]

/-- `X† X = H - H²` for `X = (1 - u) g u`. -/
private theorem alg_X (hus : star u = u) (hgs : star g = g) (hu : u * u = u) (hg : g * g = g)
    (h1 : u * w = w) (h2 : w * u = w) (h3 : g * w = w) (h4 : w * g = w) (hw : w * w = w) :
    star ((1 - u) * g * u) * ((1 - u) * g * u) =
      (u * g * u - w) - (u * g * u - w) * (u * g * u - w) := by
  have e1 : u * g * u * w = w := by rw [mul_assoc (u * g) u w, h1, mul_assoc, h3, h1]
  have e2 : w * (u * g * u) = w := by
    calc w * (u * g * u) = w * u * g * u := by simp only [mul_assoc]
      _ = w := by rw [h2, h4, h2]
  have hK : u * g * u * (u * g * u) = u * g * u - (u * g * u - u * g * u * (u * g * u)) := by abel
  have lhs : star ((1 - u) * g * u) * ((1 - u) * g * u) =
      u * g * u - u * g * u * (u * g * u) := by
    rw [star_mul, star_mul, star_sub, star_one, hus, hgs]
    calc u * (g * (1 - u)) * ((1 - u) * g * u)
        = u * g * ((1 - u) * (1 - u)) * g * u := by simp only [mul_assoc]
      _ = u * g * (1 - u) * g * u := by
          congr 3
          calc (1 - u) * (1 - u) = 1 - u - u + u * u := by noncomm_ring
            _ = 1 - u := by rw [hu]; abel
      _ = u * (g * g) * u - u * g * u * (u * g * u) := by
          calc u * g * (1 - u) * g * u = u * g * g * u - u * g * u * g * u := by noncomm_ring
            _ = u * (g * g) * u - u * g * u * (u * g * u) := by
                congr 1
                · simp only [mul_assoc]
                · calc u * g * u * g * u = u * g * (u * u) * g * u := by rw [hu]
                    _ = u * g * u * (u * g * u) := by simp only [mul_assoc]
      _ = u * g * u - u * g * u * (u * g * u) := by rw [hg]
  rw [lhs]
  calc u * g * u - u * g * u * (u * g * u)
      = (u * g * u - w) - (u * g * u * (u * g * u) - w) := by abel
    _ = (u * g * u - w) - (u * g * u - w) * (u * g * u - w) := by
        congr 1
        calc u * g * u * (u * g * u) - w
            = u * g * u * (u * g * u) - u * g * u * w - w * (u * g * u) + w * w := by
              rw [e1, e2, hw]; abel
          _ = (u * g * u - w) * (u * g * u - w) := by noncomm_ring

end Algebra

section Analysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private theorem inner_map_map (A : V →L[ℂ] V) (x y : V) :
    ⟪A x, A y⟫_ℂ = ⟪x, (star A * A) y⟫_ℂ := by
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

omit [CompleteSpace V] in
private theorem inner_self_ofReal (x : V) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- `⟨v, H v⟩ = ‖Y v‖²` for `H = Y† Y`. -/
private theorem inner_H (H Y : V →L[ℂ] V) (hY : H = star Y * Y) (v : V) :
    ⟪v, H v⟫_ℂ = ((‖Y v‖ ^ 2 : ℝ) : ℂ) := by
  rw [hY, ← inner_map_map, inner_self_ofReal]

/-- `‖X v‖² = ‖Y v‖² - ‖H v‖²` when `X† X = H - H²` and `H = Y† Y`. -/
private theorem X_norm_sq (X H Y : V →L[ℂ] V) (hX : star X * X = H - H * H)
    (hY : H = star Y * Y) (v : V) : ‖X v‖ ^ 2 = ‖Y v‖ ^ 2 - ‖H v‖ ^ 2 := by
  have hsa : star H = H := by
    conv_lhs => rw [hY]
    rw [star_mul, star_star]
    exact hY.symm
  have h1 : ⟪X v, X v⟫_ℂ = ⟪v, (H - H * H) v⟫_ℂ := by rw [inner_map_map, hX]
  have h2 : ⟪H v, H v⟫_ℂ = ⟪v, (H * H) v⟫_ℂ := by
    rw [inner_map_map, hsa]
  rw [sub_apply, inner_sub_right, ← h2, inner_H H Y hY, inner_self_ofReal,
    inner_self_ofReal] at h1
  exact_mod_cast h1

/-- Pointwise bound: `‖X v‖² ≤ lb (1 - lb) ‖v‖²` if `‖H‖ ≤ lb ≤ 1/2`. -/
private theorem X_bound (X H Y : V →L[ℂ] V) (hX : star X * X = H - H * H)
    (hY : H = star Y * Y) (lb : ℝ) (hH : ‖H‖ ≤ lb) (hlb : lb ≤ 1 / 2) (v : V) :
    ‖X v‖ ^ 2 ≤ lb * (1 - lb) * ‖v‖ ^ 2 := by
  rw [X_norm_sq X H Y hX hY v]
  have hlb0 : 0 ≤ lb := (norm_nonneg H).trans hH
  have hHv : ‖H v‖ ≤ lb * ‖v‖ := (H.le_opNorm v).trans (by gcongr)
  have ha : ‖Y v‖ ^ 2 ≤ ‖v‖ * ‖H v‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) v (H v)
    rw [inner_H H Y hY, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
    exact h
  have h0 : 0 ≤ ‖H v‖ := norm_nonneg _
  have ht : 0 ≤ ‖v‖ := norm_nonneg _
  nlinarith [mul_nonneg (sub_nonneg.2 hHv) (show 0 ≤ ‖v‖ - ‖H v‖ - lb * ‖v‖ by nlinarith)]

/-- Upper bound `‖X‖ ≤ √(lb (1 - lb))` if `‖H‖ ≤ lb ≤ 1/2`. -/
private theorem X_opNorm_le (X H Y : V →L[ℂ] V) (hX : star X * X = H - H * H)
    (hY : H = star Y * Y) (lb : ℝ) (hH : ‖H‖ ≤ lb) (hlb : lb ≤ 1 / 2) :
    ‖X‖ ≤ Real.sqrt (lb * (1 - lb)) := by
  have hlb0 : 0 ≤ lb := (norm_nonneg H).trans hH
  have hc : 0 ≤ lb * (1 - lb) := mul_nonneg hlb0 (by linarith)
  refine X.opNorm_le_bound (Real.sqrt_nonneg _) fun v => ?_
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (two_ne_zero),
    mul_pow, Real.sq_sqrt hc]
  exact X_bound X H Y hX hY lb hH hlb v

/-- Lower bound `√(‖H‖ (1 - ‖H‖)) ≤ ‖X‖` in finite dimension. -/
private theorem X_opNorm_ge [FiniteDimensional ℂ V] (X H Y : V →L[ℂ] V)
    (hX : star X * X = H - H * H) (hY : H = star Y * Y) (hpos : 0 < ‖H‖) :
    Real.sqrt (‖H‖ * (1 - ‖H‖)) ≤ ‖X‖ := by
  have hsa : IsSelfAdjoint H := by
    show star H = H
    conv_lhs => rw [hY]
    rw [star_mul, star_star]
    exact hY.symm
  have hne : H ≠ 0 := norm_pos_iff.1 hpos
  have : Nontrivial (V →L[ℂ] V) := nontrivial_of_ne H 0 hne
  obtain ⟨k, hk, hkr⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty
    (spectrum.nonempty H)
  rw [hsa.spectralRadius_eq_nnnorm, ENNReal.coe_inj] at hkr
  have hkn : ‖k‖ = ‖H‖ := congrArg NNReal.toReal hkr
  rw [ContinuousLinearMap.spectrum_eq] at hk
  obtain ⟨v, hv, hv0⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.2 hk).exists_hasEigenvector
  have hHv : H v = k • v := Module.End.mem_eigenspace_iff.1 hv
  set l := ‖H‖ with hl
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  -- `k` is the nonnegative real number `l`
  have hnpos : 0 < ‖v‖ ^ 2 := by positivity
  have hinner : ((‖Y v‖ ^ 2 : ℝ) : ℂ) = k * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_H H Y hY, hHv, inner_smul_right, inner_self_ofReal]
  have hkreal : k = ((‖Y v‖ ^ 2 / ‖v‖ ^ 2 : ℝ) : ℂ) := by
    have : ((‖v‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
    rw [Complex.ofReal_div, eq_div_iff this]
    exact hinner.symm
  have hκ : ‖Y v‖ ^ 2 / ‖v‖ ^ 2 = l := by
    rw [← hkn, hkreal, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hkl : k = (l : ℂ) := by rw [hkreal, hκ]
  have ha : ‖Y v‖ ^ 2 = l * ‖v‖ ^ 2 := (div_eq_iff hnpos.ne').1 hκ
  have hHn : ‖H v‖ = l * ‖v‖ := by
    rw [hHv, hkl, norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have hXv : ‖X v‖ ^ 2 = l * (1 - l) * ‖v‖ ^ 2 := by
    rw [X_norm_sq X H Y hX hY v, ha, hHn]; ring
  have hle : ‖X v‖ ^ 2 ≤ ‖X‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm v) 2
  rw [hXv] at hle
  rw [Real.sqrt_le_iff]
  exact ⟨norm_nonneg _, le_of_mul_le_mul_right hle hnpos⟩

end Analysis

section Main

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable (D : Staircase V) {i : ℕ}

/-- The four relations between `Π_i`, `Π_{i+1}` and `G_i` used in this file. -/
private theorem rel (hi : 1 ≤ i) (hiN : i < D.N) :
    D.U i * D.U (i + 1) = D.U (i + 1) ∧ D.U (i + 1) * D.U i = D.U (i + 1) ∧
      D.G i * D.U (i + 1) = D.U (i + 1) ∧ D.U (i + 1) * D.G i = D.U (i + 1) := by
  have h1 := D.U_nested i (i + 1) hi (by omega) (by omega)
  have h3 := D.G_absorb i (i + 1) hi (by omega) (by omega)
  have h2 := congrArg star h1
  have h4 := congrArg star h3
  rw [star_mul, (D.U_sa i).star_eq, (D.U_sa (i + 1)).star_eq] at h2
  rw [star_mul, (D.U_sa (i + 1)).star_eq, (D.G_sa i).star_eq] at h4
  exact ⟨h1, h2, h3, h4⟩

/-- `P_i G_i P_i = K_i - Π_{i+1}`. -/
private theorem H_eq (hi : 1 ≤ i) (hiN : i < D.N) :
    D.P i * D.G i * D.P i = D.K i - D.U (i + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := D.rel hi hiN
  exact alg_H h1 h2 h3 h4 (D.U_idem (i + 1))

/-- `K_i - Π_{i+1} = (G_i P_i)† (G_i P_i)`. -/
private theorem H_pos (hi : 1 ≤ i) (hiN : i < D.N) :
    D.K i - D.U (i + 1) = star (D.G i * D.P i) * (D.G i * D.P i) := by
  obtain ⟨h1, h2, h3, h4⟩ := D.rel hi hiN
  exact alg_H_pos (D.U_sa i).star_eq (D.U_sa (i + 1)).star_eq (D.G_sa i).star_eq (D.G_idem i)
    h1 h2 h3 h4 (D.U_idem (i + 1))

/-- `X† X = H - H²` with `X = (1 - Π_i) G_i Π_i` and `H = K_i - Π_{i+1}`. -/
private theorem X_star (hi : 1 ≤ i) (hiN : i < D.N) :
    star ((1 - D.U i) * D.G i * D.U i) * ((1 - D.U i) * D.G i * D.U i) =
      (D.K i - D.U (i + 1)) - (D.K i - D.U (i + 1)) * (D.K i - D.U (i + 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := D.rel hi hiN
  exact alg_X (D.U_sa i).star_eq (D.G_sa i).star_eq (D.U_idem i) (D.G_idem i)
    h1 h2 h3 h4 (D.U_idem (i + 1))

private theorem lam_eq (hi : 1 ≤ i) (hiN : i < D.N) :
    D.lam i = ‖D.K i - D.U (i + 1)‖ := by
  unfold lam
  rw [D.H_eq hi hiN]

/-- **Lemma 13, inequality form** (paper L362–378): if `λ_i ≤ lb ≤ 1/2` then
`μ_i ≤ √(lb (1 - lb))`.  Holds in any (not necessarily finite-dimensional) Hilbert space. -/
theorem mu_le (hi : 1 ≤ i) (hiN : i < D.N) (lb : ℝ) (h : D.lam i ≤ lb) (hlb : lb ≤ 1 / 2) :
    D.mu i ≤ Real.sqrt (lb * (1 - lb)) := by
  rw [D.lam_eq hi hiN] at h
  exact X_opNorm_le _ _ _ (D.X_star hi hiN) (D.H_pos hi hiN) lb h hlb

end Main

end Staircase

/-- **Lemma 13** (paper L362–378): if `λ_i ≤ 1/2` then `μ_i = √(λ_i (1 - λ_i))`. -/
theorem lemma13 : Lemma13 := by
  intro V _ _ _ D i hi hiN hle
  have hlam := D.lam_eq hi hiN
  have hup := D.mu_le hi hiN (D.lam i) le_rfl hle
  rcases (norm_nonneg (D.K i - D.U (i + 1))).eq_or_lt with h0 | hpos
  · have h : D.lam i = 0 := by rw [hlam, ← h0]
    rw [h] at hup ⊢
    simp only [zero_mul, Real.sqrt_zero] at hup ⊢
    exact le_antisymm hup (norm_nonneg _)
  · refine le_antisymm hup ?_
    rw [hlam]
    exact Staircase.X_opNorm_ge _ _ _ (D.X_star hi hiN) (D.H_pos hi hiN) hpos

end BrickworkGap
