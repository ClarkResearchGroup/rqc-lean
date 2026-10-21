import ExactEntropy.Variance.AffSq
import ExactEntropy.Variance.Spectral
import ExactEntropy.Variance.Pointwise
import ExactEntropy.Walk.Moments
import RqcLean.Matrix.SpecSum
import RqcLean.Matrix.Klein

/-!
# The two-sided Klein bound and `G = |∇_aff S|²` (plan §0(b))

* `Gm X`: `G` of the normalised state `X / tr X`, `Σ ρᵢ² (log ρᵢ + S)²` with `ρᵢ = λᵢ/Σλ`
  (`0` off the Hermitian matrices); `Gm_of_isHermitian` identifies it with `Pointwise.G` on the
  normalised eigenvalue vector (`normEig`), and `normEig_pos`, `normEig_sum` give the hypotheses of
  the `Pointwise` bounds; `Sm_eq_Sent` is the matching statement for `Sm`.
* `Gm_nonneg`, `Gm_spectral`;
* `Gm_eq_specSum`: `Gm` through unnormalised spectral sums (for PD `X`), whence
  `continuousOn_Gm` (on `specIn a b`, `0 < a`), `continuous_Gm_comp`, `continuous_Gm_X`.
* `klein2`: for `X, X' ≻ 0`, `Sm X' − Sm X ≤ √(Gm X · affSq X (X' − X)) · tr X / tr X'`,
  and `klein2_symm` (roles swapped).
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
  continuous_Gm_comp (Walk.winLo_pos B t) (Walk.continuous_X B t) (Walk.X_mem_specIn B hB t)

end Variance

#print axioms Variance.continuous_Gm_X
