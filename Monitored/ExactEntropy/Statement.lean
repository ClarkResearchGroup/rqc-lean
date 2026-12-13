import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Statement of Theorem 4 and the objects of the mean-entropy statements (self-contained)

This file imports **only Mathlib**. It defines from scratch the random walk (`U d`, `haar`, `pathMeasure`, `W`, `X`,
the entropy `S`), the scalars `c`, `p`, `ε`, `κ` of the one-step matrix, the limiting profile `D`, the variance bound
`Vb` and the second-order profiles `g`, `φ`, and states Proposition 7.1 of rate_note4 as the proposition `Theorem4`
(second order, all `t ≥ 1` with no `τ ≤ d/8` hypothesis, closed-form limiting profile `φ(τ)` in place of the
finite-`d` `φ_d(τ)`, `(1+τ)³log(2+τ)/d³` remainder). Its proof is `ExactEntropyStatement.theorem4` in
`EntropyRates/Proof.lean` (library `EntropyRates`, which imports `ExactEntropy`), which connects these definitions to
the library. To check what has been proved, it suffices to read this file and to run
`#print axioms ExactEntropyStatement.theorem4` with the library `EntropyRates` imported. The other Statement files of
`ExactEntropy` and those of `Noisy` and `BlockEquilibration` build on the definitions here.

Theorems 1 and 2 of `exact_entropy_critical.tex` and Theorem 1 of rate_note3 (Theorems 3 and 3'), which `Theorem4`
beats asymptotically, are stated in `Misc/ExactEntropy/Statement.lean` (outside the main line), together with the
definitions only they use.

Invertibility of `B` is not assumed: it follows from `‖C‖ < 1`.

There are no hypotheses beyond those displayed in `Theorem4`; in particular the classical results used in the proof
(Harish-Chandra's formula, the degree-four spherical-function values) are themselves proved in the library.
-/

open Matrix MeasureTheory Real

noncomputable section

namespace ExactEntropyStatement

variable {d : ℕ}

/-! ## The random walk -/

/-- the unitary group `U(d)` -/
abbrev U (d : ℕ) := Matrix.unitaryGroup (Fin d) ℂ

/-- `U(d)` is compact (a proposition; needed only so that Haar measure can be normalised). -/
instance : CompactSpace (U d) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hK : IsCompact {M : Matrix (Fin d) (Fin d) ℂ | ∀ i j, M i j ∈ Metric.closedBall (0 : ℂ) 1} := by
    have : {M : Matrix (Fin d) (Fin d) ℂ | ∀ i j, M i j ∈ Metric.closedBall (0 : ℂ) 1} =
        Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) 1 := by
      ext M
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun h => Set.mem_univ_pi.mpr fun i => Set.mem_univ_pi.mpr fun j => h i j,
        fun h i j => Set.mem_univ_pi.mp (Set.mem_univ_pi.mp h i) j⟩
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hK.of_isClosed_subset (isClosed_unitary (R := Matrix (Fin d) (Fin d) ℂ)) fun M hM i j => ?_
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hM) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have hsum : ∑ k, ‖M i k‖ ^ 2 = 1 := by
    have : ∑ k, M i k * star (M i k) = ∑ k, ((‖M i k‖ ^ 2 : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun k _ => by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact_mod_cast this ▸ h
  have : ‖M i j‖ ^ 2 ≤ 1 := hsum ▸ Finset.single_le_sum (f := fun k => ‖M i k‖ ^ 2)
    (fun k _ => by positivity) (Finset.mem_univ j)
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg (M i j)]

instance : Nonempty (U d) := ⟨1⟩

/-- Haar probability measure on `U(d)` -/
def haar : Measure (U d) := Measure.haarMeasure ⊤

/-- law of `(U₁, …, U_t)`: i.i.d. Haar -/
def pathMeasure (t : ℕ) : Measure (Fin t → U d) := Measure.pi fun _ => haar

/-- `W_t = (U_t B)(U_{t−1} B) ⋯ (U_1 B)`; here `U : Fin t → U(d)` and `U 0` is the innermost step, i.e.
`W_{t+1}(U) = W_t(U 1, …, U t) · (U 0 · B)`. (All factors are i.i.d., so the labelling is immaterial.) -/
def W (B : Matrix (Fin d) (Fin d) ℂ) : (t : ℕ) → (Fin t → U d) → Matrix (Fin d) (Fin d) ℂ
  | 0, _ => 1
  | t + 1, V => W B t (Fin.tail V) * ((V 0 : Matrix (Fin d) (Fin d) ℂ) * B)

/-- `X_t = W_t† W_t` -/
def X (B : Matrix (Fin d) (Fin d) ℂ) (t : ℕ) (V : Fin t → U d) : Matrix (Fin d) (Fin d) ℂ :=
  star (W B t V) * W B t V

/-- eigenvalues of `X_t` -/
def eigX (B : Matrix (Fin d) (Fin d) ℂ) (t : ℕ) (V : Fin t → U d) : Fin d → ℝ :=
  (isHermitian_conjTranspose_mul_self (W B t V)).eigenvalues

/-- `S_t = −tr ρ_t log ρ_t`, `ρ_t = X_t / tr X_t` (von Neumann entropy) -/
def S (B : Matrix (Fin d) (Fin d) ℂ) (t : ℕ) (V : Fin t → U d) : ℝ :=
  -∑ i, (eigX B t V i / ∑ j, eigX B t V j) * Real.log (eigX B t V i / ∑ j, eigX B t V j)

/-! ## Scalars of the one-step matrix `A = B†B` (same spectrum as `BB†`) -/

/-- `c = eigenvalues of C = A − I` -/
def c (B : Matrix (Fin d) (Fin d) ℂ) : Fin d → ℝ :=
  fun i => (isHermitian_conjTranspose_mul_self B).eigenvalues i - 1

/-- `p_j = tr C^j` -/
def p (B : Matrix (Fin d) (Fin d) ℂ) (j : ℕ) : ℝ := ∑ i, c B i ^ j

/-- `ε = ‖C‖ = maxᵢ |cᵢ|` (the norm on `Fin d → ℝ` is the sup norm) -/
def ε (B : Matrix (Fin d) (Fin d) ℂ) : ℝ := ‖c B‖

/-- `κ = d p₂ / (d² − 1)` -/
def κ (B : Matrix (Fin d) (Fin d) ℂ) : ℝ := d * p B 2 / ((d : ℝ) ^ 2 - 1)

/-! ## The limiting profile -/

/-- exponential integral `E₁(τ) = ∫_τ^∞ e^{−u}/u du` -/
def E1 (τ : ℝ) : ℝ := ∫ u in Set.Ioi τ, Real.exp (-u) / u

/-- `D(τ) = γ + log τ + E₁(τ) − 1 + (1 − e^{−τ})/τ` -/
def D (τ : ℝ) : ℝ :=
  eulerMascheroniConstant + Real.log τ + E1 τ - 1 + (1 - Real.exp (-τ)) / τ

/-! ## Variance bound and second-order profiles -/

/-- `V = τ²/(2d²) (1 − 1/d²) e^{τ(d−1)/d²}` (bounds `Var tr X_t / d`) -/
def Vb (d τ : ℝ) : ℝ := τ ^ 2 / (2 * d ^ 2) * (1 - 1 / d ^ 2) * Real.exp (τ * (d - 1) / d ^ 2)

/-- exact `d⁻²` coefficient `g(τ) = (11τ² + 22τ − 10 + 10e^{−τ})/24` -/
def g (τ : ℝ) : ℝ := (11 * τ ^ 2 + 22 * τ - 10 + 10 * Real.exp (-τ)) / 24

/-- first-order profile `φ(τ) = τ∫₀¹ x(1−x)e^{−τx}dx` -/
def φ (τ : ℝ) : ℝ := (τ * (1 + Real.exp (-τ)) - 2 * (1 - Real.exp (-τ))) / τ ^ 2

/-! ## Theorem 4 (second order, all `τ`, with a `(1+τ)³log(2+τ)/d³` remainder) -/

/-- **Theorem 4.** For `d ≥ 16`, `B` with `tr B†B = d`, `‖C‖ ≤ 1/33`, `p₂ > 0` and `t ≥ 1`, second order with a
`(1+τ)³log(2+τ)` remainder (no `τ ≤ d/8` restriction):
`|E S_t − (log d − D(τ) + (p₃/p₂) φ(τ) + g(τ)/d²)| ≤ 15.4 ε² + 1300 (1+τ)³ log(2+τ)/d³ + 9(1+τ)⁴(1+log d)²/d⁴`,
`τ = κ t`. -/
def Theorem4 : Prop :=
  ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℂ), (Bᴴ * B).trace.re = d → 16 ≤ d →
      ε B ≤ 1 / 33 → 0 < p B 2 →
      ∀ t : ℕ, 1 ≤ t →
        |∫ V, S B t V ∂(pathMeasure t)
            - (Real.log d - D (κ B * t) + p B 3 / p B 2 * φ (κ B * t) + g (κ B * t) / (d : ℝ) ^ 2)|
          ≤ 15.4 * ε B ^ 2 + 1300 * (1 + κ B * t) ^ 3 * Real.log (2 + κ B * t) / (d : ℝ) ^ 3
            + 9 * (1 + κ B * t) ^ 4 * (1 + Real.log d) ^ 2 / (d : ℝ) ^ 4

end ExactEntropyStatement
