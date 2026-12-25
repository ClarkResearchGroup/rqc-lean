import PathGap.Chain
import RqcLean.Matrix.Projections.Eigenspaces

/-!
# The three-site bound as a statement on eigenvalues

`E₀, E₁` are the twirls on the edges `(0, 1)`, `(1, 2)` of three sites and `G` is the global twirl.

## Main results

* `trace_threeSite`: `tr (((E₁ E₀ − G) X)ᴴ (E₁ E₀ − G) X) = tr (Xᴴ (E₀ E₁ E₀ − G) X)`;
* **`threeSiteBound_iff_eigenvalue`**: the three-site bound holds if and only if `E₀ E₁ E₀` has no eigenvalue strictly
  between `overlap(q)²` and `1`.
-/

open Matrix Rqc

noncomputable section

namespace PathGap

variable {q t : ℕ}

/-- `(E₁ E₀ − G)ᴴ (E₁ E₀ − G) = E₀ E₁ E₀ − G` as quadratic forms. -/
theorem trace_threeSite (X : Op 3 q t) :
    ((edgeTwirl q t (n := 3) 1 (edgeTwirl q t (n := 3) 0 X) - globalTwirl q t 3 X)ᴴ *
      (edgeTwirl q t (n := 3) 1 (edgeTwirl q t (n := 3) 0 X) - globalTwirl q t 3 X)).trace =
    (Xᴴ * (edgeTwirl q t (n := 3) 0 (edgeTwirl q t (n := 3) 1 (edgeTwirl q t (n := 3) 0 X)) -
      globalTwirl q t 3 X)).trace := by
  have h0 := isHSProjection_edgeTwirlL q t (n := 3) 0
  have h1 := isHSProjection_edgeTwirlL q t (n := 3) 1
  have hG := isHSProjection_globalTwirlL q t 3
  have e0 := edgeTwirl_globalTwirl q t (n := 3) 0
  have e1 := edgeTwirl_globalTwirl q t (n := 3) 1
  have g0 := globalTwirl_edgeTwirl q t (n := 3) 0
  have g1 := globalTwirl_edgeTwirl q t (n := 3) 1
  simp only [← edgeTwirlL_apply, ← globalTwirlL_apply] at e0 e1 g0 g1 ⊢
  rw [conjTranspose_sub, Matrix.sub_mul, trace_sub, h1.trace_symm, h0.trace_symm, hG.trace_symm]
  simp only [map_sub, h1.idem, hG.idem, e0, e1, g0, g1, sub_self, Matrix.mul_zero, trace_zero, sub_zero]

/-- A nonzero eigenvalue of `E₀ E₁ E₀` has its eigenvectors in the range of `E₀`. -/
theorem edgeTwirl_eq_of_eigenvector {x : ℝ} (hx : x ≠ 0) {X : Op 3 q t}
    (h : edgeTwirl q t (n := 3) 0 (edgeTwirl q t (n := 3) 1 (edgeTwirl q t (n := 3) 0 X)) = (x : ℂ) • X) :
    edgeTwirl q t (n := 3) 0 X = X := by
  have h' := congrArg (edgeTwirlL q t (n := 3) 0) h
  rw [← edgeTwirlL_apply, (isHSProjection_edgeTwirlL q t (n := 3) 0).idem, map_smul, edgeTwirlL_apply, h] at h'
  exact (smul_right_injective _ (Complex.ofReal_ne_zero.2 hx) h').symm

/-- An operator fixed by `E₀` with `E₀ E₁ E₀ X = x X` satisfies `re tr (Xᴴ E₁ X) = x re tr (Xᴴ X)`. -/
theorem hsRe_edgeTwirl_of_eigenvector {x : ℝ} {X : Op 3 q t} (h0 : edgeTwirl q t (n := 3) 0 X = X)
    (h : edgeTwirl q t (n := 3) 0 (edgeTwirl q t (n := 3) 1 (edgeTwirl q t (n := 3) 0 X)) = (x : ℂ) • X) :
    hsRe X (edgeTwirl q t (n := 3) 1 X) = x * hsRe X X := by
  have h1 := (isHSProjection_edgeTwirlL q t (n := 3) 0).trace_symm X (edgeTwirl q t (n := 3) 1 X)
  rw [h0] at h
  rw [edgeTwirlL_apply, edgeTwirlL_apply, h0, h] at h1
  rw [hsRe, h1, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hsRe]

/-- **The three-site bound holds if and only if every eigenvalue `x < 1` of `E₀ E₁ E₀` is at most `overlap(q)²`.** -/
theorem threeSiteBound_iff_eigenvalue (hq : 2 ≤ q) :
    ThreeSiteBound q t ↔ ∀ (x : ℝ) (X : Op 3 q t), X ≠ 0 →
      edgeTwirl q t (n := 3) 0 (edgeTwirl q t (n := 3) 1 (edgeTwirl q t (n := 3) 0 X)) = (x : ℂ) • X →
      x < 1 → x ≤ overlap q ^ 2 := by
  -- an eigenvector with eigenvalue `x ≠ 1` is orthogonal to the range of `G`
  have hGE : ∀ X : Op 3 q t, globalTwirl q t 3
      (edgeTwirl q t (n := 3) 0 (edgeTwirl q t (n := 3) 1 (edgeTwirl q t (n := 3) 0 X))) = globalTwirl q t 3 X :=
    fun X => by rw [globalTwirl_edgeTwirl, globalTwirl_edgeTwirl, globalTwirl_edgeTwirl]
  constructor
  · intro h x X hX hx hx1
    rcases eq_or_ne x 0 with rfl | hx0
    · positivity
    have hG : globalTwirl q t 3 X = 0 := by
      have h1 := hGE X
      rw [hx, ← globalTwirlL_apply, map_smul, globalTwirlL_apply] at h1
      refine (smul_eq_zero.1 (show ((x : ℂ) - 1) • globalTwirl q t 3 X = 0 by
        rw [sub_smul, one_smul, h1, sub_self])).resolve_left (sub_ne_zero.2 ?_)
      exact_mod_cast hx1.ne
    have h2 := h X
    rw [trace_threeSite, hG, sub_zero, hx, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h2
    exact le_of_mul_le_mul_right h2 (hsRe_self_pos hX)
  · intro h X
    rw [trace_threeSite]
    have h0 := isHSProjection_edgeTwirlL q t (n := 3) 0
    have h1 := isHSProjection_edgeTwirlL q t (n := 3) 1
    have hG := isHSProjection_globalTwirlL q t 3
    refine hsRe_le_of_eigenvalue_le (T := edgeTwirlL q t (n := 3) 0 ∘ₗ edgeTwirlL q t (n := 3) 1 ∘ₗ
      edgeTwirlL q t (n := 3) 0 - globalTwirlL q t 3) (fun Y Z => ?_) (fun x Y hY hx => ?_) X
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
        trace_sub, h0.trace_symm, h1.trace_symm, hG.trace_symm]
    · by_contra hlt
      have hpos : 0 < x := lt_of_le_of_lt (sq_nonneg _) (not_le.1 hlt)
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, edgeTwirlL_apply, globalTwirlL_apply] at hx
      have hGY : globalTwirl q t 3 Y = 0 := by
        have h2 := congrArg (globalTwirlL q t 3) hx
        rw [map_sub, map_smul, globalTwirlL_apply, hGE, ← globalTwirlL_apply, hG.idem, sub_self] at h2
        exact (smul_eq_zero.1 h2.symm).resolve_left (Complex.ofReal_ne_zero.2 hpos.ne')
      rw [hGY, sub_zero] at hx
      have hx1 : 1 ≤ x := not_lt.1 fun hx1 => hlt (h x Y hY hx hx1)
      -- `x ≥ 1` forces `Y` to be fixed by both twirls, hence by `G`
      have hf0 := edgeTwirl_eq_of_eigenvector hpos.ne' hx
      have hf1 : edgeTwirl q t (n := 3) 1 Y = Y := by
        by_contra hne
        have h3 := hsRe_self_pos (sub_ne_zero.2 (Ne.symm hne))
        rw [← edgeTwirlL_apply, ← hsRe_sub_proj h1, edgeTwirlL_apply] at h3
        have h4 : hsRe Y (Y - edgeTwirl q t (n := 3) 1 Y) = hsRe Y Y - hsRe Y (edgeTwirl q t (n := 3) 1 Y) := by
          simp [hsRe, Matrix.mul_sub]
        rw [h4, hsRe_edgeTwirl_of_eigenvector hf0 hx] at h3
        nlinarith only [h3, hx1, hsRe_self_nonneg Y]
      refine hY ?_
      rw [← hGY]
      exact (globalTwirlL_of_edge_fixed hq (by norm_num) (Fin.forall_fin_two.2 ⟨hf0, hf1⟩)).symm

end PathGap

end
