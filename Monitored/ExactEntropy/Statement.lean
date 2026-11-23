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
# Statements of Theorems 1, 2, 3, 3' and 4 (self-contained)

This file imports **only Mathlib**. It defines from scratch every object appearing in Theorems 1 and 2 of
`exact_entropy_critical.tex`, Theorem 1 of rate_note3 (here Theorems 3 and 3', the latter with the explicit
`R′(τ)/d³` remainder valid for `τ ≤ d/8`) and Proposition 7.1 of rate_note4 (here Theorem 4, second order,
all `τ`, with a `(1+τ)³log(2+τ)/d³` remainder), and states them as propositions `Theorem1`, `Theorem2`,
`Theorem3`, `Theorem3'`, `Theorem4`. `Theorem1`, `Theorem3` and `Theorem4` hold for all `t ≥ 1` (no `τ ≤ d/8`
hypothesis), with `Theorem3` and `Theorem4` using the closed-form limiting profile `φ(τ)` in place of the
finite-`d` `φ_d(τ)`. The proofs of Theorems 1 and 2 are in `ExactEntropy/Proof.lean`
(`ExactEntropyStatement.theorem1 : Theorem1`, `theorem2`) and those of Theorems 3, 3' and 4 in
`EntropyRates/Proof.lean` (library `EntropyRates`, which imports `ExactEntropy`); they connect these definitions to
the library. To check what has been proved, it suffices to read this file and to run
`#print axioms ExactEntropyStatement.theorem1` (and likewise for `theorem2`, and, with the library `EntropyRates`
imported, for `theorem3`, `theorem3'`, `theorem4`).

Invertibility of `B` is not assumed: it follows from `‖C‖ < 1`.

There are no hypotheses beyond those displayed in `Theorem1`, `Theorem2`, `Theorem3`, `Theorem3'` and `Theorem4`;
in particular the classical results used in the proof (Harish-Chandra's formula, the degree-four spherical-function
values) are themselves proved in the library.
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

/-! ## Theorem 1 -/

/-- **Theorem 1.** For `d ≥ 16`, `B` with `tr B†B = d`, `0 < ‖C‖ ≤ 1/33` and `t ≥ 1`:
`|E S_t − (log d − D(τ))| ≤ |p₃|/p₂ + 3.4 ε² + (1 + τ)³ log d / d`, `τ = κ t`. -/
def Theorem1 : Prop :=
  ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℂ), (Bᴴ * B).trace.re = d → 16 ≤ d →
      ε B ≤ 1 / 33 → 0 < p B 2 →
      ∀ t : ℕ, 1 ≤ t →
        |∫ V, S B t V ∂(pathMeasure t) - (Real.log d - D (κ B * t))|
          ≤ |p B 3| / p B 2 + 3.4 * ε B ^ 2 + (1 + κ B * t) ^ 3 * Real.log d / d

/-! ## Theorem 2 (explicit form) -/

/-- `q = |p₃|/p₂` -/
def q (B : Matrix (Fin d) (Fin d) ℂ) : ℝ := |p B 3| / p B 2

/-- Euler–Maclaurin comparison terms: `δD(τ) = (τ² − 10τ − 2 + 2e^{−τ})/24` -/
def δD (τ : ℝ) : ℝ := (τ ^ 2 - 10 * τ - 2 + 2 * Real.exp (-τ)) / 24

/-- `K(τ) = [|6 − τ⁴/4 − e^{−τ}(6 + 6τ + 3τ² + τ³)| + τ⁵/5 + (4/3)(1 − e^{−τ})τ³] / 720` -/
def K (τ : ℝ) : ℝ :=
  (|6 - τ ^ 4 / 4 - Real.exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)| + τ ^ 5 / 5
    + 4 / 3 * (1 - Real.exp (-τ)) * τ ^ 3) / 720

/-- per-step constants `ρ_m = q σ_m + ε²/(1−ε)`, `σ_m = (d(m−1) − 2)/(d² − 4)` (`2 ≤ m ≤ d`) -/
def ρ (B : Matrix (Fin d) (Fin d) ℂ) (m : ℕ) : ℝ :=
  q B * ((d * ((m : ℝ) - 1) - 2) / ((d : ℝ) ^ 2 - 4)) + ε B ^ 2 / (1 - ε B)

/-- `η̄ = max_{2 ≤ m ≤ d} (ρ_m + κ(1 + ρ_m)²)` (supremum over the finite, nonempty for `d ≥ 2`, index set) -/
def ηbar (B : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ⨆ m : Finset.Icc 2 d, ρ B m + κ B * (1 + ρ B m) ^ 2

/-- `ρ₁ = 2q/(3(d+2)) + ε²/(6(1−ε)³)` -/
def ρ₁ (B : Matrix (Fin d) (Fin d) ℂ) : ℝ := 2 * q B / (3 * (d + 2)) + ε B ^ 2 / (6 * (1 - ε B) ^ 3)

/-- `V = τ²/(2d²) (1 − 1/d²) e^{τ(d−1)/d²}` (bounds `Var tr X_t / d`) -/
def Vb (d τ : ℝ) : ℝ := τ ^ 2 / (2 * d ^ 2) * (1 - 1 / d ^ 2) * Real.exp (τ * (d - 1) / d ^ 2)

/-- `𝓜 = e^{6τ/d}[(1+τ)² + 8τ³/(3d) + 4τ⁴/d² + (33/5)τε e^{13τε/d²}]` (bounds `E (tr X_t²/d)²`) -/
def Mb (d τ ε : ℝ) : ℝ :=
  Real.exp (6 * τ / d) * ((1 + τ) ^ 2 + 8 * τ ^ 3 / (3 * d) + 4 * τ ^ 4 / d ^ 2
    + 33 / 5 * τ * ε * Real.exp (13 * τ * ε / d ^ 2))

/-- `Λ₀ = −(t/d) log det(B†B)` -/
def Λ₀ (B : Matrix (Fin d) (Fin d) ℂ) (t : ℕ) : ℝ := -((t : ℝ) / d * Real.log (Bᴴ * B).det.re)

/-- `L_𝒜 = d Λ₀ + (d − 1) log(d/2)` -/
def LA (d Λ : ℝ) : ℝ := d * Λ + (d - 1) * Real.log (d / 2)

/-- `c(ε) = ε²/(1−ε) + κ(1 + ε + ε²/(1−ε))²` -/
def cε (B : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ε B ^ 2 / (1 - ε B) + κ B * (1 + (ε B + ε B ^ 2 / (1 - ε B))) ^ 2

/-- the simplified right-hand side, valid for `τ ≤ d/8` -/
def RHSsimple (d τ ε q c : ℝ) : ℝ :=
  |δD τ| / d ^ 2 + K τ / d ^ 4 + (q + c) + 1.1 * (q + c) ^ 2 + τ * ε / d ^ 2 + τ * ε ^ 2 / (10 * d)
    + (τ * (2.75 + 2.61 * τ) + τ ^ 2 * (1.16 * τ + 2.27 * Real.log (d / 2))) / d
    + 2.84 * τ ^ 2 * (1 + 0.41 * τ) / d ^ 2

/-- **Theorem 2.** For `d ≥ 16`, `B` with `tr B†B = d`, `C ≠ 0`, `‖C‖ ≤ 1/33`, `t ≥ 1`, `τ = κ t`:
`|E S_t − (log d − D(τ))| ≤ |δD|/d² + K/d⁴ + η̄/(1−η̄) + τ(d−1)ρ₁/(2d²) + 2√V(√𝓜 + e⁻¹) + (5 + 4Λ₀ + 4L_𝒜)V`,
and if moreover `τ ≤ d/8`, `|E S_t − (log d − D(τ))| ≤ RHSsimple(d, τ, ε, q, c(ε))`. -/
def Theorem2 : Prop :=
  ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℂ), (Bᴴ * B).trace.re = d → 16 ≤ d →
      ε B ≤ 1 / 33 → 0 < p B 2 →
      ∀ t : ℕ, 1 ≤ t →
        |∫ V, S B t V ∂(pathMeasure t) - (Real.log d - D (κ B * t))|
          ≤ |δD (κ B * t)| / (d : ℝ) ^ 2 + K (κ B * t) / (d : ℝ) ^ 4 + ηbar B / (1 - ηbar B)
            + κ B * t * ((d : ℝ) - 1) * ρ₁ B / (2 * (d : ℝ) ^ 2)
            + 2 * √(Vb d (κ B * t)) * (√(Mb d (κ B * t) (ε B)) + Real.exp (-1))
            + (5 + 4 * Λ₀ B t + 4 * LA d (Λ₀ B t)) * Vb d (κ B * t)
        ∧ (κ B * t ≤ (d : ℝ) / 8 →
          |∫ V, S B t V ∂(pathMeasure t) - (Real.log d - D (κ B * t))|
            ≤ RHSsimple d (κ B * t) (ε B) (q B) (cε B))

/-! ## Theorem 3 (second order in `1/d`, with the first-order `p₃/p₂` term) -/

/-- exact `d⁻²` coefficient `g(τ) = (11τ² + 22τ − 10 + 10e^{−τ})/24` -/
def g (τ : ℝ) : ℝ := (11 * τ ^ 2 + 22 * τ - 10 + 10 * Real.exp (-τ)) / 24

/-- first-order profile `φ(τ) = τ∫₀¹ x(1−x)e^{−τx}dx` -/
def φ (τ : ℝ) : ℝ := (τ * (1 + Real.exp (-τ)) - 2 * (1 - Real.exp (-τ))) / τ ^ 2

/-- **Theorem 3.** For `d ≥ 16`, `B` with `tr B†B = d`, `C ≠ 0`, `‖C‖ ≤ 1/33` and `t ≥ 1`:
`|E S_t − (log d − D(τ) + (p₃/p₂) φ(τ) + g(τ)/d²)| ≤ 16 ε² + 490 (1 + τ)⁵ / d³`, `τ = κ t`. -/
def Theorem3 : Prop :=
  ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℂ), (Bᴴ * B).trace.re = d → 16 ≤ d →
      ε B ≤ 1 / 33 → 0 < p B 2 →
      ∀ t : ℕ, 1 ≤ t →
        |∫ V, S B t V ∂(pathMeasure t)
            - (Real.log d - D (κ B * t) + p B 3 / p B 2 * φ (κ B * t) + g (κ B * t) / (d : ℝ) ^ 2)|
          ≤ 16 * ε B ^ 2 + 490 * (1 + κ B * t) ^ 5 / (d : ℝ) ^ 3

/-! ## Theorem 3' (explicit remainder, `τ ≤ d/8`) -/

/-- `ℓ_τ = 1.134 + log(1+τ)` -/
def ellT (τ : ℝ) : ℝ := 1.134 + Real.log (1 + τ)

/-- `s_τ = 3.25τ + 0.373√τ` -/
def sT (τ : ℝ) : ℝ := 3.25 * τ + 0.373 * √τ

/-- `M_τ = e^{3/4}(1 + 1.19τ)²` -/
def MT (τ : ℝ) : ℝ := Real.exp (3 / 4) * (1 + 1.19 * τ) ^ 2

/-- `R_m(τ) = 1.06 τ s_τ √M_τ + (17.5 + 8.7τ) s_τ² M_τ + 2.83 s_τ^{3/2} M_τ`
(`s^{3/2}` written `s√s`) -/
def Rm (τ : ℝ) : ℝ :=
  1.06 * τ * sT τ * √(MT τ) + (17.5 + 8.7 * τ) * sT τ ^ 2 * MT τ
    + 2.83 * (sT τ * √(sT τ)) * MT τ

/-- `R(τ) = 0.084(1+τ)³ + [(0.635ℓ_τ + 3.840)(1+τ)³ + τ³] + K(τ)/16 + R_m(τ)` -/
def Rcoef (τ : ℝ) : ℝ :=
  0.084 * (1 + τ) ^ 3 + ((0.635 * ellT τ + 3.840) * (1 + τ) ^ 3 + τ ^ 3) + K τ / 16 + Rm τ

/-- `P(τ) = τ(15.5 + 0.51τ)` -/
def Pt (τ : ℝ) : ℝ := τ * (15.5 + 0.51 * τ)

/-- `R′(τ) = R(τ) + 0.445 P(τ)²` -/
def Rprime (τ : ℝ) : ℝ := Rcoef τ + 0.445 * Pt τ ^ 2

/-- **Theorem 3′.** For `d ≥ 16`, `B` with `tr B†B = d`, `C ≠ 0`, `‖C‖ ≤ 1/33`, `t ≥ 1` and
`τ = κ t ≤ d/8`:
`|E S_t − (log d − D(τ) + (p₃/p₂) φ(τ) + g(τ)/d²)| ≤ 15.4 ε² + τε/(2d²) + R′(τ)/d³`. -/
def Theorem3' : Prop :=
  ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℂ), (Bᴴ * B).trace.re = d → 16 ≤ d →
      ε B ≤ 1 / 33 → 0 < p B 2 →
      ∀ t : ℕ, 1 ≤ t → κ B * t ≤ (d : ℝ) / 8 →
        |∫ V, S B t V ∂(pathMeasure t)
            - (Real.log d - D (κ B * t) + p B 3 / p B 2 * φ (κ B * t) + g (κ B * t) / (d : ℝ) ^ 2)|
          ≤ 15.4 * ε B ^ 2 + κ B * t * ε B / (2 * (d : ℝ) ^ 2) + Rprime (κ B * t) / (d : ℝ) ^ 3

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
