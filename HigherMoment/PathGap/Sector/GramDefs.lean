import Mathlib

/-!
# Six vectors attached to an eigenvector of large Casimir eigenvalue: definitions

Let `v` be a unit eigenvector of `E₁ E₀ E₁` in an eigenspace of the Casimir operator with eigenvalue `L`, let `z²` be
its eigenvalue, and let `y` be the normalisation of `E₀ v`. `SectorGram q L z` lists the relations between `v`, `y` and
their images under three parts of the Casimir operator (`Mv, Cv` are the images of `v` under the parts on the first and
second site and on the first and third site; `My, Cy` are the images of `y` under the parts on the second and third site
and on the first and third site). The eigenvalue bound `z ≤ q / (q² + 1)` follows from these relations alone when `L` is
large.
-/

noncomputable section

namespace PathGap

/-- `κ` in the fourth-order bound, for legs of dimension `a` and `n`. -/
def kappa (a n : ℝ) : ℝ := 2 * a * (n ^ 2 - 1) / n - 2 * a / n - 2 * n / a - a * (n ^ 2 - 4) / (2 * n)

/-- `γ` in the fourth-order bound, for legs of dimension `a` and `n`. -/
def gammaC (a n : ℝ) : ℝ := a * (n ^ 2 - 4) ^ 2 / (8 * n ^ 2) - n ^ 2 * (a ^ 2 - 4) / (8 * a) - 2 * a / n ^ 2

/-- The bound on `tS + tA`. -/
def boundOne (a n L : ℝ) : ℝ := L ^ 2 * (1 - 1 / (n ^ 2 - 1)) + kappa a n * L

/-- The remaining term in the bound on `(n/4 − 1) tS + (n/4 + 1) tA`. -/
def boundTwo (a n L : ℝ) : ℝ := gammaC a n * L - L ^ 2 / (n * (n ^ 2 - 1))

/-- The two fourth-order bounds on the weights `tS` (symmetric) and `tA` (antisymmetric). -/
structure QuarticBounds (a n L tS tA : ℝ) : Prop where
  nonneg_S : 0 ≤ tS
  nonneg_A : 0 ≤ tA
  one : tS + tA ≤ boundOne a n L
  two : (n / 4 - 1) * tS + (n / 4 + 1) * tA ≤ n / 4 * boundOne a n L + boundTwo a n L

/-- `θ = 1 / (q² + 1)`. -/
def theta (q : ℝ) : ℝ := 1 / (q ^ 2 + 1)

/-- `K = 2 (q² − 1)² / (q⁴ (q⁴ − 1))`. -/
def varConst (q : ℝ) : ℝ := 2 * (q ^ 2 - 1) ^ 2 / (q ^ 4 * (q ^ 4 - 1))

/-- The relations between two unit vectors `y`, `v` with overlap `z` and their images `My, Cy, Mv, Cv` under parts of
the Casimir operator, on the eigenspace with eigenvalue `L`. All three sites have dimension `q`. -/
structure SectorGram {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (q L z : ℝ) (y v My Cy Mv Cv : V)
    (tS tA tS' tA' : ℝ) : Prop where
  norm_y : ‖y‖ = 1
  norm_v : ‖v‖ = 1
  inner_y_v : inner ℂ y v = (z : ℂ)
  nonneg : 0 ≤ z
  inner_v_Mv : (inner ℂ v Mv).re = theta q * L
  inner_v_Cv : (inner ℂ v Cv).re = theta q * L
  inner_y_My : (inner ℂ y My).re = theta q * L
  inner_y_Cy : (inner ℂ y Cy).re = theta q * L
  inner_y_Mv : inner ℂ y Mv = 0
  inner_My_v : inner ℂ My v = 0
  inner_Cy_v : inner ℂ Cy v = inner ℂ y Cv
  norm_Mv : ‖Mv‖ ^ 2 - (theta q * L) ^ 2 = varConst q * (tS / (q ^ 2 + 3) + tA / (q ^ 2 - 3))
  norm_Cv : ‖Cv‖ ^ 2 - (theta q * L) ^ 2 = varConst q * (tS / (q ^ 2 + 3) + tA / (q ^ 2 - 3))
  inner_Mv_Cv : (inner ℂ Mv Cv).re - (theta q * L) ^ 2 = varConst q * (tS / (q ^ 2 + 3) - tA / (q ^ 2 - 3))
  norm_My : ‖My‖ ^ 2 - (theta q * L) ^ 2 = varConst q * (tS' / (q ^ 2 + 3) + tA' / (q ^ 2 - 3))
  norm_Cy : ‖Cy‖ ^ 2 - (theta q * L) ^ 2 = varConst q * (tS' / (q ^ 2 + 3) + tA' / (q ^ 2 - 3))
  inner_My_Cy : (inner ℂ My Cy).re - (theta q * L) ^ 2 = varConst q * (tS' / (q ^ 2 + 3) - tA' / (q ^ 2 - 3))
  cross_My_Mv : inner ℂ My Mv = -(4 / q : ℂ) * (L * z - inner ℂ y Cv)
  cross_My_Cv : inner ℂ My Cv = (4 * (q ^ 2 - 1) / q : ℂ) * inner ℂ y Cv - (4 / q : ℂ) * (L * z - inner ℂ y Cv)
  cross_Cy_Mv : inner ℂ Cy Mv = (4 * (q ^ 2 - 1) / q : ℂ) * inner ℂ y Cv - (4 / q : ℂ) * (L * z - inner ℂ y Cv)
  quartic_v : QuarticBounds q (q ^ 2) L tS tA
  quartic_y : QuarticBounds q (q ^ 2) L tS' tA'

end PathGap

end
