import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.Data
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.ExitLoad

/-!
# The weight hypotheses of the scale argument

Definitions only. `Rw` is the size function that bounds the Bell defects after a wait, and `WeightHyp` lists what the
analysis of the Bell weights supplies for the one-gate inequality and the change of scale.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset StrongDesign SetChain

variable {n : ℕ} {d : DC} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- The weighted size function: `eps j` weights the product weight of scale `j + 1`, and `epsK` the constant weight of the
finest scale. -/
def Rw (J : ℕ) (eps : ℕ → ℝ) (epsK : ℝ) (b : ℕ → Fin n → ℝ) (A : Finset (Fin n)) : ℝ :=
  1 + ∑ j ∈ range J, eps j * prodW (b (j + 1)) A + epsK * prodW (b J) A

/-- What the analysis of the Bell weights supplies for all times `t ≥ TB`. -/
structure WeightHyp (Y : DecayData d G) (c K J TB : ℕ) (g β b₁ C₁ C₂ : ℝ) (eps : ℕ → ℝ) (epsK : ℝ)
    (b : ℕ → Fin n → ℝ) : Prop where
  b_mem : ∀ j x, 1 ≤ b j x ∧ b j x ≤ β
  b_top : ∀ x, b J x = β
  weight : ∀ j ≤ J, ∀ A : Finset (Fin n), A.Nonempty → A.card ≤ K →
    g * (bd G A).card ≤ ∑ p ∈ bd G A, (1 - d.lam / 2 * (b j p.2 + 1 / b j p.1))
  weight_const : ∀ A : Finset (Fin n),
    g * (bd G A).card ≤ ∑ _p ∈ bd G A, (1 - d.lam / 2 * (β + 1 / β))
  eps_nonneg : (∀ j, 0 ≤ eps j) ∧ 0 ≤ epsK
  eps_sum : ∑ j ∈ range J, eps j ≤ 2 ∧ epsK ≤ 1
  vol_sum : ∑ j ∈ range J, eps j * ∑ x, (deg G x : ℝ) * (b (j + 1) x - 1) +
    epsK * ∑ x, (deg G x : ℝ) * (b J x - 1) ≤ C₂ * c
  H_geom : ∀ t A, Y.H t A ≤ C₁ * b₁ ^ A.card
  H_le_R : ∀ t, TB ≤ t → ∀ A : Finset (Fin n), A.Nonempty → A.card ≤ K → Y.H t A ≤ C₂ * Rw J eps epsK b A

end StrongKDesign.ScaleChain
