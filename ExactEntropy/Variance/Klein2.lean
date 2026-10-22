import ExactEntropy.Variance.AffSq
import ExactEntropy.Variance.Spectral
import ExactEntropy.Variance.Pointwise
import ExactEntropy.Walk.Moments
import RqcLean.Matrix.SpecSum
import RqcLean.Matrix.Klein

/-!
# The two-sided Klein bound and `G = |∇_aff S|²` (plan §0(b))

* `Gm X`: `G` of the normalised state `X / tr X`, `Σ ρᵢ² (log ρᵢ + S)²` with `ρᵢ = λᵢ/Σλ`
  (`0` off the Hermitian matrices); `vnGradSq_of_isHermitian` identifies it with `Pointwise.G` on the
  normalised eigenvalue vector (`normEig`), and `normEig_pos`, `normEig_sum` give the hypotheses of
  the `Pointwise` bounds; `vnEntropy_eq_Sent` is the matching statement for `Sm`.
* `vnGradSq_nonneg`, `isSpectral_vnGradSq`;
* `vnGradSq_eq_specSum`: `Gm` through unnormalised spectral sums (for PD `X`), whence
  `continuousOn_vnGradSq` (on `specIn a b`, `0 < a`), `continuous_vnGradSq_comp`, `continuous_Gm_X`.
* `klein2`: for `X, X' ≻ 0`, `Sm X' − Sm X ≤ √(Gm X · affSq X (X' − X)) · tr X / tr X'`.
* `mt_normEig` (`m̃ₙ = m̂ₙ/Zⁿ` for `l = normEig X`), `Gbar_nonneg`: the two facts about `Pointwise.mt`, `Pointwise.Gbar` that
  the pointwise splits of `Tier2` and `Route2` use.
-/

/-! **W3**: Everything except `continuous_Gm_X` moved to `RqcLean.Matrix.Klein` (W3). -/

open Rqc
open Matrix
open scoped ComplexOrder

noncomputable section

namespace Variance

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- `Gm` along the walk is continuous in the path -/
theorem continuous_Gm_X (B : Mat) (hB : IsUnit B.det) (t : ℕ) :
    Continuous fun U => Rqc.vnGradSq (Walk.X B t U) :=
  continuous_vnGradSq_comp (Walk.winLo_pos B t) (Walk.continuous_X B t) (Walk.X_mem_specIn B hB t)

/-- with `l = normEig X`, `m̃ₙ = m̂ₙ / Zⁿ` (`m̂ₙ = tr Xⁿ / d`, `Z = tr X / d`) -/
theorem mt_normEig {X : Mat} (hX : X.PosDef) (hd : 0 < d) (n : ℕ) :
    Pointwise.mt (normEig hX.1) n
      = (Rqc.specSum (fun x => x ^ n) X / d) / (Rqc.specSum id X / d) ^ n := by
  have hp := hX.eigenvalues_pos
  have hc : 0 < ∑ j, hX.1.eigenvalues j :=
    Finset.sum_pos (fun j _ => hp j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Rqc.specSum_of_isHermitian hX.1, Rqc.specSum_of_isHermitian hX.1]
  unfold Pointwise.mt normEig
  simp only [id]
  rw [Finset.sum_div, Finset.sum_div, one_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp
  rw [← mul_pow]
  congr 1
  field_simp

/-- the uniform bound `Ḡ_d` of the entropy gradient is nonnegative -/
theorem Gbar_nonneg (hd : 2 ≤ d) : 0 ≤ Pointwise.Gbar d := by
  unfold Pointwise.Gbar
  have h1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hl := Real.log_nonneg h1
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  positivity

end Variance

#print axioms Variance.continuous_Gm_X
#print axioms Variance.mt_normEig
#print axioms Variance.Gbar_nonneg
