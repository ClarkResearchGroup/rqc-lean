import ExactEntropy.Variance.ExpectedGradient
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Matrix.Order
import RqcLean.Matrix.HilbertSchmidt.Norm
import RqcLean.Matrix.Eigenvalues.SpectralSum
import RqcLean.Probability.Integrable
import RqcLean.Channel.HaarStep
import RqcLean.Entropy.Gradient
import RqcLean.Entropy.Klein
import RqcLean.Matrix.Positive.Loewner

/-!
# The path push-forward

Conventions (factor form of the route-2 note §3; `gradS` and the weighted norm `Nw` are in `RqcLean/Entropy/Gradient.lean`):
* `push B k V Y = W_Vᴴ Y W_V` (`W = Walk.W`): the state after the `k` steps `V` started at `Y`,
  so `Pk B f k Y = ∫ f (push B k V Y) ∂P k` (`Pk_eq_integral`).
* `push_posDef`, `continuous_push_left`, `push_mem_specIn`: the pushed state stays positive definite, depends continuously
  on `V`, and stays in a spectral window.
* `EU_swap`: Fubini between a Haar `U`-integral and the `k`-step path integral.
-/

open Rqc
open MeasureTheory Matrix Rqc
open scoped ComplexOrder

noncomputable section

namespace ThetaFree

open Variance

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## The path push-forward `push` -/

/-- the state after the steps `V` (the walk's increments), started at `Y`: `W_Vᴴ Y W_V` -/
def push (B : Mat) (k : ℕ) (V : Fin k → Rqc.UG d) (Y : Mat) : Mat :=
  (Walk.W B k V)ᴴ * Y * Walk.W B k V

theorem push_zero (B : Mat) (V : Fin 0 → Rqc.UG d) (Y : Mat) : push B 0 V Y = Y := by
  simp [push, Walk.W]

theorem push_cons (B : Mat) (k : ℕ) (u : Rqc.UG d) (V : Fin k → Rqc.UG d) (Y : Mat) :
    push B (k + 1) (Fin.cons u V) Y = HaarStep.step B u (push B k V Y) := by
  unfold push
  rw [Walk.W_cons, step_eq]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

theorem push_posDef {B : Mat} (hB : IsUnit B.det) (k : ℕ) (V : Fin k → Rqc.UG d) {Y : Mat}
    (hY : Y.PosDef) : (push B k V Y).PosDef :=
  hY.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (Walk.isUnit_W B hB k V))

theorem continuous_push_left (B : Mat) (k : ℕ) (Y : Mat) :
    Continuous fun V : Fin k → Rqc.UG d => push B k V Y := by
  unfold push
  have hW := Walk.continuous_W B k
  exact (hW.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hW

theorem push_mem_specIn {B : Mat} (hB : IsUnit B.det) (k : ℕ) {a b : ℝ} (ha : 0 < a) :
    ∃ a' b' : ℝ, 0 < a' ∧ ∀ Y ∈ Rqc.specIn (d := d) a b, ∀ V : Fin k → Rqc.UG d,
      push B k V Y ∈ Rqc.specIn a' b' := by
  induction k with
  | zero => exact ⟨a, b, ha, fun Y hY V => by rwa [push_zero]⟩
  | succ k ih =>
    obtain ⟨a', b', ha', h⟩ := ih
    refine ⟨a' / (Rqc.frobSq B⁻¹ + 1), max b' 0 * Rqc.frobSq B,
      div_pos ha' (by linarith [Rqc.frobSq_nonneg B⁻¹]), fun Y hY V => ?_⟩
    rw [← Fin.cons_self_tail V, push_cons]
    exact step_mem_specIn hB ha' (h Y hY _) _

/-- `P^k f (Y) = E f(W_Vᴴ Y W_V)` over the path measure (`Rqc.Chain.integral_chain` for the
newest-first process `push B · · Y`) -/
theorem Pk_eq_integral {f : Mat → ℝ} (hf : WinReg f) {B : Mat} (hB : IsUnit B.det) (k : ℕ)
    {Y : Mat} (hY : Y.PosDef) :
    Pk B f k Y = ∫ V, f (push B k V Y) ∂Walk.P k := by
  obtain ⟨a, b, ha, hab⟩ := posDef_mem_specIn hY
  have hc : ∀ s, Continuous fun U : Fin s → Rqc.UG d => f (push B s U Y) := fun s => by
    obtain ⟨a', b', ha', hm⟩ := push_mem_specIn hB s ha
    exact (hf a' b' ha').1.comp_continuous (continuous_push_left B s Y) fun U => hm Y hab U
  have h0 : ∀ V : Fin 0 → Rqc.UG d, push B 0 V Y = Y := fun V => push_zero B V Y
  have hs : ∀ (t : ℕ) (u : Rqc.UG d) (V : Fin t → Rqc.UG d),
      push B (t + 1) (Fin.cons u V) Y = HaarStep.step B u (push B t V Y) :=
    fun t u V => push_cons B t u V Y
  show Chain.markovOpPow Rqc.haarU (HaarStep.step B) k f Y = _
  rw [← Chain.integral_chain
    (Chain.ChainIntegrable.of_continuous_process (X := fun t V => push B t V Y) h0 hs hc) k]
  exact (Chain.integral_eq_chain (X := fun t V => push B t V Y) h0 hs f k).symm

/-- **Fubini** between a Haar `U`-integral and the `k`-step path integral -/
theorem EU_swap (k : ℕ) {Φ : Rqc.UG d → (Fin k → Rqc.UG d) → ℝ}
    (hΦ : Continuous (Function.uncurry Φ)) :
    ∫ u, ∫ V, Φ u V ∂Walk.P k ∂Rqc.haarU = ∫ V, ∫ u, Φ u V ∂Rqc.haarU ∂Walk.P k :=
  integral_integral_swap (hΦ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

end ThetaFree
