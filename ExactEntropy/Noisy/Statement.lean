import ExactEntropy.Statement
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Theorems P and N for random compositions of a CP map (self-contained statements)

This file imports only `ExactEntropy/Statement.lean` (which imports only Mathlib), from which it uses
`U d` (the unitary group), `haar` (Haar probability measure) and `pathMeasure t` (i.i.d. Haar on `U(d)^t`).

**Setting.** `Φ(X) = ∑ᵢ Kᵢ X Kᵢ†` for an arbitrary finite Kraus family `K : ι → M_d(ℂ)` (no trace
preservation), `Φ*(X) = ∑ᵢ Kᵢ† X Kᵢ`. The *effect chain* is `X_s = Φ*(U_s† X_{s−1} U_s)` with `U_s` i.i.d. Haar
(`effStep`; for one Kraus operator `B` this is `HaarTwirl.step B`). `L = Φ*(1)`, `L' = Φ(1)`.

* `Ek K t f X` is `E f(X_t)` for the chain started at `X_0 = X` (Markov form, as `HaarTwirl.Ex`).
* `chain K t X V` is `X_t` as a function of the path `V : Fin t → U(d)` (`V 0` is the first step).

**Theorem P** (`TheoremP`, blueprint `exact_purity.tex`, Theorem 1): for every `t` and every `X`,
`(E (tr X_t)², E tr X_t²)ᵀ = M^t ((tr X)², tr X²)ᵀ` with the explicit `2×2` matrix
`M = (d²−1)⁻¹ [[u − w'/d, w' − u/d], [w − r/d, r − w/d]]`, `u = (tr L)²`, `w = tr L²`, `w' = tr L'²`,
`r = ∑ᵢⱼ |tr Kᵢ†Kⱼ|²`; and `E tr X_t = (tr L / d)^t tr X`.

**Theorem P′** (`TheoremPineq`, blueprint Theorem 5, the one-sided bound): with `tr L = d`, for every Hermitian
start with `tr X ≠ 0`, the excess-purity ratio `y_t = d E tr X_t² / E (tr X_t)² − 1` satisfies `y_t ≥ 0`,
the exact recursion `y_{t+1} = (v* + p̂ y_t)/(1 + ε y_t)`, the one-sided inequality `y_{t+1} ≤ v* + p y_t`,
and `y_t ≤ v* ∑_{j<t} p^j + p^t y_0`, where `v* = tr(L−1)²/d`, `v♯ = tr(L'−1)²/d`, `p = d⁻²∑ᵢⱼ|tr Kᵢ†Kⱼ|²`,
`ε = v♯/(d²−1)`, `p̂ = (d²p − 1 − v* − v♯)/(d²−1)`. Also `p ≤ 1`.

**Theorem N(1)** (`TheoremN1`, blueprint `noise_floor.tex`, Theorem N(1), here for the chain `effStep` started at
`X_0 = 1`): with `tr L = d`, for all `t`, `0 < s < 1`, `u > 0`,
`P(log d − S(ρ_t) ≥ log(1+u)) ≤ ŷ_t/((1−s)²u) + (W_t − 1)/s²`, `ρ_t = X_t / tr X_t`, where `(W_t, ŷ_t)` is the
explicit linear recursion `W_{t+1} = W_t + ε ŷ_t`, `ŷ_{t+1} = v* W_t + p̂ ŷ_t` from `(1, 0)`; moreover
`W_t = E Z_t²` (`Z_t = tr X_t/d`) and `ŷ_t = E[d tr X_t² − (tr X_t)²]/d²`.
(In the notation of `noise_floor.tex` the chain here is the pre-rotation chain `X ↦ Ψ(U X U†)` of `Ψ = Φ*`, with
`U` replaced by `U†` (same law), so its `v` is our `v* = tr(Φ*(1) − 1)²/d` and its `v♯` is our
`v♯ = tr(Φ(1) − 1)²/d`. The event is not intersected with `{tr X_t > 0}`: if `tr X_t = 0` then `Z_t = 0 < 1 − s`.)
**Theorem N(1), explicit form** (`TheoremN1explicit`): if moreover `p < 1`, with `ȳ = v*/(1−p)`,
`P(…) ≤ ȳ(1−p^t)e^{tεȳ}/((1−s)²u) + (e^{tεȳ} − 1)/s²`.

Proofs: `ExactEntropy/Noisy/Proof.lean`.
-/

open Matrix MeasureTheory Real

noncomputable section

namespace NoisyStatement

open ExactEntropyStatement (U haar pathMeasure)

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-! ## The chain -/

/-- one step of the effect chain, `X ↦ Φ*(U† X U) = ∑ᵢ Kᵢ† (U† X U) Kᵢ` -/
def effStep (K : ι → Matrix (Fin d) (Fin d) ℂ) (u : U d) (X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ i, (K i)ᴴ * ((u : Matrix (Fin d) (Fin d) ℂ)ᴴ * X * (u : Matrix (Fin d) (Fin d) ℂ)) * K i

/-- `E f(X_t)` for the chain `X_s = Φ*(U_s† X_{s−1} U_s)`, `X_0 = X`, `U_s` i.i.d. Haar (Markov form: the
first unitary is integrated outermost) -/
def Ek (K : ι → Matrix (Fin d) (Fin d) ℂ) :
    ℕ → (Matrix (Fin d) (Fin d) ℂ → ℂ) → Matrix (Fin d) (Fin d) ℂ → ℂ
  | 0, f, X => f X
  | t + 1, f, X => ∫ u, Ek K t f (effStep K u X) ∂haar

/-- the chain on path space: `X_t(V)` with `X_0 = X` and `V s` the unitary of step `s + 1`
(`X_{t+1}(V) = X_t(Fin.tail V)` started from `effStep K (V 0) X`) -/
def chain (K : ι → Matrix (Fin d) (Fin d) ℂ) :
    (t : ℕ) → Matrix (Fin d) (Fin d) ℂ → (Fin t → U d) → Matrix (Fin d) (Fin d) ℂ
  | 0, X, _ => X
  | t + 1, X, V => chain K t (effStep K (V 0) X) (Fin.tail V)

/-! ## Scalars of the Kraus family -/

/-- `L = Φ*(1) = ∑ᵢ Kᵢ† Kᵢ` -/
def Lst (K : ι → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ := ∑ i, (K i)ᴴ * K i

/-- `L' = Φ(1) = ∑ᵢ Kᵢ Kᵢ†` -/
def Lfw (K : ι → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ := ∑ i, K i * (K i)ᴴ

/-- `u = (tr L)²` -/
def uK (K : ι → Matrix (Fin d) (Fin d) ℂ) : ℂ := (Lst K).trace ^ 2

/-- `w = tr L²` -/
def wK (K : ι → Matrix (Fin d) (Fin d) ℂ) : ℂ := (Lst K * Lst K).trace

/-- `w' = tr L'²` -/
def w'K (K : ι → Matrix (Fin d) (Fin d) ℂ) : ℂ := (Lfw K * Lfw K).trace

/-- `r = ∑ᵢⱼ |tr Kᵢ† Kⱼ|²` -/
def rK (K : ι → Matrix (Fin d) (Fin d) ℂ) : ℂ := ∑ i, ∑ j, ((‖((K i)ᴴ * K j).trace‖ ^ 2 : ℝ) : ℂ)

/-- the transfer matrix `M = T·Wg = (d²−1)⁻¹ [[u − w'/d, w' − u/d], [w − r/d, r − w/d]]` -/
def transferM (K : ι → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / ((d : ℂ) ^ 2 - 1)) • !![uK K - w'K K / d, w'K K - uK K / d; wK K - rK K / d, rK K - wK K / d]

/-- `v* = tr (L − 1)² / d` -/
def vS (K : ι → Matrix (Fin d) (Fin d) ℂ) : ℝ := ((Lst K - 1) * (Lst K - 1)).trace.re / d

/-- `v♯ = tr (L' − 1)² / d` -/
def vF (K : ι → Matrix (Fin d) (Fin d) ℂ) : ℝ := ((Lfw K - 1) * (Lfw K - 1)).trace.re / d

/-- Choi purity `p = d⁻² ∑ᵢⱼ |tr Kᵢ† Kⱼ|²` -/
def purity (K : ι → Matrix (Fin d) (Fin d) ℂ) : ℝ := (∑ i, ∑ j, ‖((K i)ᴴ * K j).trace‖ ^ 2) / (d : ℝ) ^ 2

/-- `ε = v♯ / (d² − 1)` -/
def epsK (K : ι → Matrix (Fin d) (Fin d) ℂ) : ℝ := vF K / ((d : ℝ) ^ 2 - 1)

/-- `p̂ = (d² p − 1 − v* − v♯) / (d² − 1)` -/
def phat (K : ι → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ((d : ℝ) ^ 2 * purity K - 1 - vS K - vF K) / ((d : ℝ) ^ 2 - 1)

/-- the excess-purity ratio `y_t = d E tr X_t² / E (tr X_t)² − 1` (real parts; both are real for Hermitian `X`) -/
def yR (K : ι → Matrix (Fin d) (Fin d) ℂ) (t : ℕ) (X : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  d * (Ek K t (fun Y => (Y * Y).trace) X).re / (Ek K t (fun Y => Y.trace ^ 2) X).re - 1

/-- the linear recursion `(W, ŷ) ↦ (W + ε ŷ, v* W + p̂ ŷ)` from `(1, 0)` -/
def Wy (K : ι → Matrix (Fin d) (Fin d) ℂ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | t + 1 => ((Wy K t).1 + epsK K * (Wy K t).2, vS K * (Wy K t).1 + phat K * (Wy K t).2)

/-- von Neumann entropy of `ρ = X / tr X` for Hermitian `X` (`0` if `X` is not Hermitian) -/
def vNE (X : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  if h : X.IsHermitian then
    -∑ i, (h.eigenvalues i / ∑ j, h.eigenvalues j) * Real.log (h.eigenvalues i / ∑ j, h.eigenvalues j)
  else 0

/-! ## Theorem P -/

/-- **Theorem P.** Exact second (and first) moments of the effect chain, for an arbitrary finite Kraus family and
an arbitrary start `X`. -/
def TheoremP : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (ι : Type) [Fintype ι] (K : ι → Matrix (Fin d) (Fin d) ℂ) (t : ℕ)
    (X : Matrix (Fin d) (Fin d) ℂ),
    ![Ek K t (fun Y => Y.trace ^ 2) X, Ek K t (fun Y => (Y * Y).trace) X]
        = (transferM K ^ t) *ᵥ ![X.trace ^ 2, (X * X).trace]
      ∧ Ek K t (fun Y => Y.trace) X = ((Lst K).trace / d) ^ t * X.trace

/-- **Theorem P′.** The excess-purity ratio: positivity, exact recursion, one-sided inequality and its iterate.
Hypotheses: `tr L = d`, `X` Hermitian with `tr X ≠ 0`. -/
def TheoremPineq : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (ι : Type) [Fintype ι] (K : ι → Matrix (Fin d) (Fin d) ℂ),
    (Lst K).trace.re = d → purity K ≤ 1 ∧
    ∀ X : Matrix (Fin d) (Fin d) ℂ, X.IsHermitian → X.trace ≠ 0 → ∀ t : ℕ,
      0 ≤ yR K t X
      ∧ yR K (t + 1) X = (vS K + phat K * yR K t X) / (1 + epsK K * yR K t X)
      ∧ yR K (t + 1) X ≤ vS K + purity K * yR K t X
      ∧ yR K t X ≤ vS K * ∑ j ∈ Finset.range t, purity K ^ j + purity K ^ t * yR K 0 X

/-! ## Theorem N(1) -/

/-- **Theorem N(1)** for the effect chain started at `X_0 = 1`, with the moment identification of `(W_t, ŷ_t)`. -/
def TheoremN1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (ι : Type) [Fintype ι] (K : ι → Matrix (Fin d) (Fin d) ℂ),
    (Lst K).trace.re = d → ∀ t : ℕ,
      ∫ V, ((chain K t 1 V).trace.re / d) ^ 2 ∂(pathMeasure t) = (Wy K t).1
      ∧ ∫ V, (d * (chain K t 1 V * chain K t 1 V).trace.re - (chain K t 1 V).trace.re ^ 2) / (d : ℝ) ^ 2
          ∂(pathMeasure t) = (Wy K t).2
      ∧ ∀ s u : ℝ, 0 < s → s < 1 → 0 < u →
        (pathMeasure t {V | Real.log (1 + u) ≤ Real.log d - vNE (chain K t 1 V)}).toReal
          ≤ (Wy K t).2 / ((1 - s) ^ 2 * u) + ((Wy K t).1 - 1) / s ^ 2

/-- **Theorem N(1), explicit form** (`p < 1`, `ȳ = v*/(1−p)`). -/
def TheoremN1explicit : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (ι : Type) [Fintype ι] (K : ι → Matrix (Fin d) (Fin d) ℂ),
    (Lst K).trace.re = d → purity K < 1 → ∀ (t : ℕ) (s u : ℝ), 0 < s → s < 1 → 0 < u →
      (pathMeasure t {V | Real.log (1 + u) ≤ Real.log d - vNE (chain K t 1 V)}).toReal
        ≤ vS K / (1 - purity K) * (1 - purity K ^ t) * Real.exp (t * epsK K * (vS K / (1 - purity K)))
            / ((1 - s) ^ 2 * u)
          + (Real.exp (t * epsK K * (vS K / (1 - purity K))) - 1) / s ^ 2

/-! ## Theorem N(1) for an arbitrary deterministic start; Theorem N(2); Corollary N(a)

**Theorem N(1), arbitrary start** (`TheoremN1start`, blueprint `noise_floor.tex`, Proposition "master bound"): for a
deterministic start `Y ⪰ 0` with `tr Y > 0` (not normalised; `Z_t = tr X_t / tr Y`), `(W_t, ŷ_t)` follows the same
linear recursion from `(1, y₀(Y))`, `y₀(Y) = (d tr Y² − (tr Y)²)/(tr Y)²` (`= tr Y²/d − 1` when `tr Y = d`), and the
tail bound of N(1) holds. `TheoremN1startExplicit`: with `p < 1`, `ŷ_t ≤ (ȳ + p^t y₀) e^Γ`, `W_t ≤ e^Γ`,
`Γ = ε (t ȳ + y₀/(1−p))`.

**Theorem N(2)** (`TheoremN2`, uniform in `t`, by restart): for every `k` and every `t`,
`P(tr X_t > 0, log d − S(ρ_t) ≥ log(1+u)) ≤ A_k e^{Γ_k}/((1−s)²u) + (e^{Γ_k} − 1)/s²`,
`A_k = ȳ + p^k (d−1)`, `Γ_k = ε (k ȳ + (d−1)/(1−p))`. As in the blueprint, the deficit is considered on
`{tr X_t > 0}` (there `ρ_t = X_t / tr X_t` is a state); `vNE 0 = 0`, so without this intersection the event would
contain `{X_t = 0}`.

**Corollary N(a)** (`CorollaryN`, noise-dominated regime): for sequences `(d_n, K_n)` with `tr L_n = d_n`, `p_n < 1`,
`ȳ_n = v*_n/(1−p_n) → 0` (i.e. `θ_n → ∞`, blueprint's `θ = (1−p)/v` with its `v` our `v*`) and
`v♯_n/((d_n+1)(1−p_n)) → 0` (i.e. `(d_n+1) θ♯_n → ∞`, which is what makes `Γ → 0`), for every `x > 0`,
`sup_t P(tr X_t > 0, log d_n − S(ρ_t) ≥ x) → 0`, stated as: for every `δ > 0`, eventually in `n`, for all `t`, the
probability is `≤ δ`.
-/

open Filter Topology
open scoped ComplexOrder

/-- initial excess purity `y₀(Y) = (d tr Y² − (tr Y)²)/(tr Y)²` -/
def yInit (Y : Matrix (Fin d) (Fin d) ℂ) : ℝ := (d * (Y * Y).trace.re - Y.trace.re ^ 2) / Y.trace.re ^ 2

/-- the linear recursion `(W, ŷ) ↦ (W + ε ŷ, v* W + p̂ ŷ)` from `(1, y₀)` -/
def WyFrom (K : ι → Matrix (Fin d) (Fin d) ℂ) (y₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, y₀)
  | t + 1 => ((WyFrom K y₀ t).1 + epsK K * (WyFrom K y₀ t).2,
      vS K * (WyFrom K y₀ t).1 + phat K * (WyFrom K y₀ t).2)

/-- `ȳ = v*/(1−p)` -/
def yBar (K : ι → Matrix (Fin d) (Fin d) ℂ) : ℝ := vS K / (1 - purity K)

/-- `A_k = ȳ + p^k (d − 1)` -/
def Ak (K : ι → Matrix (Fin d) (Fin d) ℂ) (k : ℕ) : ℝ := yBar K + purity K ^ k * ((d : ℝ) - 1)

/-- `Γ_k = ε (k ȳ + (d − 1)/(1 − p))` -/
def Gk (K : ι → Matrix (Fin d) (Fin d) ℂ) (k : ℕ) : ℝ :=
  epsK K * (k * yBar K + ((d : ℝ) - 1) / (1 - purity K))

/-- **Theorem N(1), arbitrary deterministic start** `Y ⪰ 0`, `tr Y > 0`, with the moment identification. -/
def TheoremN1start : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (ι : Type) [Fintype ι] (K : ι → Matrix (Fin d) (Fin d) ℂ),
    (Lst K).trace.re = d → ∀ Y : Matrix (Fin d) (Fin d) ℂ, Y.PosSemidef → 0 < Y.trace.re → ∀ t : ℕ,
      ∫ V, ((chain K t Y V).trace.re / Y.trace.re) ^ 2 ∂(pathMeasure t) = (WyFrom K (yInit Y) t).1
      ∧ ∫ V, (d * (chain K t Y V * chain K t Y V).trace.re - (chain K t Y V).trace.re ^ 2) / Y.trace.re ^ 2
          ∂(pathMeasure t) = (WyFrom K (yInit Y) t).2
      ∧ ∀ s u : ℝ, 0 < s → s < 1 → 0 < u →
        (pathMeasure t {V | Real.log (1 + u) ≤ Real.log d - vNE (chain K t Y V)}).toReal
          ≤ (WyFrom K (yInit Y) t).2 / ((1 - s) ^ 2 * u) + ((WyFrom K (yInit Y) t).1 - 1) / s ^ 2

/-- **Theorem N(1), arbitrary start, explicit form** (`p < 1`); also `0 ≤ y₀(Y) ≤ d − 1`. -/
def TheoremN1startExplicit : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (ι : Type) [Fintype ι] (K : ι → Matrix (Fin d) (Fin d) ℂ),
    (Lst K).trace.re = d → purity K < 1 → ∀ Y : Matrix (Fin d) (Fin d) ℂ, Y.PosSemidef → 0 < Y.trace.re →
      0 ≤ yInit Y ∧ yInit Y ≤ d - 1 ∧
      ∀ (t : ℕ) (s u : ℝ), 0 < s → s < 1 → 0 < u →
        (pathMeasure t {V | Real.log (1 + u) ≤ Real.log d - vNE (chain K t Y V)}).toReal
          ≤ (yBar K + purity K ^ t * yInit Y)
                * Real.exp (epsK K * (t * yBar K + yInit Y / (1 - purity K))) / ((1 - s) ^ 2 * u)
            + (Real.exp (epsK K * (t * yBar K + yInit Y / (1 - purity K))) - 1) / s ^ 2

/-- **Theorem N(2)** (uniform in `t`): the chain started at `1`, any restart depth `k`, any time `t`. -/
def TheoremN2 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (ι : Type) [Fintype ι] (K : ι → Matrix (Fin d) (Fin d) ℂ),
    (Lst K).trace.re = d → purity K < 1 → ∀ (k t : ℕ) (s u : ℝ), 0 < s → s < 1 → 0 < u →
      (pathMeasure t {V | 0 < (chain K t 1 V).trace.re
          ∧ Real.log (1 + u) ≤ Real.log d - vNE (chain K t 1 V)}).toReal
        ≤ Ak K k * Real.exp (Gk K k) / ((1 - s) ^ 2 * u) + (Real.exp (Gk K k) - 1) / s ^ 2

/-- **Corollary N(a)** (noise-dominated regime): `ȳ_n → 0` and `v♯_n/((d_n+1)(1−p_n)) → 0` imply
`sup_t P(tr X_t > 0, log d_n − S(ρ_t) ≥ x) → 0` for every `x > 0`. -/
def CorollaryN : Prop :=
  ∀ (d : ℕ → ℕ) (ι : ℕ → Type) [∀ n, Fintype (ι n)] (K : ∀ n, ι n → Matrix (Fin (d n)) (Fin (d n)) ℂ),
    (∀ n, 2 ≤ d n) → (∀ n, (Lst (K n)).trace.re = d n) → (∀ n, purity (K n) < 1) →
    Tendsto (fun n => vS (K n) / (1 - purity (K n))) atTop (𝓝 0) →
    Tendsto (fun n => vF (K n) / (((d n : ℝ) + 1) * (1 - purity (K n)))) atTop (𝓝 0) →
    ∀ x > 0, ∀ δ > 0, ∀ᶠ n in atTop, ∀ t : ℕ,
      (pathMeasure t {V | 0 < (chain (K n) t 1 V).trace.re
          ∧ x ≤ Real.log (d n) - vNE (chain (K n) t 1 V)}).toReal ≤ δ

/-! ## The chain is almost surely nonzero; N(2) and Corollary N(a) without the restriction to `{tr X_t > 0}`

`ChainNonzero`: `P(X_t = 0) = 0` for the chain started at `1` (with `tr L = d`). Consequently (`TheoremN2'`,
`CorollaryN'`) the bounds of `TheoremN2` and `CorollaryN` hold for the plain events
`{log d − S(ρ_t) ≥ log(1+u)}`, resp. `{log d − S(ρ_t) ≥ x}` (where `vNE 0 = 0`).
-/

/-- `X_t ≠ 0` almost surely for the chain started at `1`. -/
def ChainNonzero : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (ι : Type) [Fintype ι] (K : ι → Matrix (Fin d) (Fin d) ℂ),
    (Lst K).trace.re = d → ∀ t : ℕ, pathMeasure t {V | chain K t 1 V = 0} = 0

/-- **Theorem N(2)**, plain event. -/
def TheoremN2' : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (ι : Type) [Fintype ι] (K : ι → Matrix (Fin d) (Fin d) ℂ),
    (Lst K).trace.re = d → purity K < 1 → ∀ (k t : ℕ) (s u : ℝ), 0 < s → s < 1 → 0 < u →
      (pathMeasure t {V | Real.log (1 + u) ≤ Real.log d - vNE (chain K t 1 V)}).toReal
        ≤ Ak K k * Real.exp (Gk K k) / ((1 - s) ^ 2 * u) + (Real.exp (Gk K k) - 1) / s ^ 2

/-- **Corollary N(a)**, plain event: `sup_t P(log d_n − S(ρ_t) ≥ x) → 0`. -/
def CorollaryN' : Prop :=
  ∀ (d : ℕ → ℕ) (ι : ℕ → Type) [∀ n, Fintype (ι n)] (K : ∀ n, ι n → Matrix (Fin (d n)) (Fin (d n)) ℂ),
    (∀ n, 2 ≤ d n) → (∀ n, (Lst (K n)).trace.re = d n) → (∀ n, purity (K n) < 1) →
    Tendsto (fun n => vS (K n) / (1 - purity (K n))) atTop (𝓝 0) →
    Tendsto (fun n => vF (K n) / (((d n : ℝ) + 1) * (1 - purity (K n)))) atTop (𝓝 0) →
    ∀ x > 0, ∀ δ > 0, ∀ᶠ n in atTop, ∀ t : ℕ,
      (pathMeasure t {V | x ≤ Real.log (d n) - vNE (chain (K n) t 1 V)}).toReal ≤ δ

end NoisyStatement
