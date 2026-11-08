import ExactEntropy.Statement

/-!
# Theorem 1, qualitative form (self-contained statement)

Imports only `ExactEntropy/Statement.lean`.  `od_note.tex`, Theorem conc, "consequently": if
`d_n → ∞`, `ε_n → 0` and `τ_n/d_n → 0` (`τ_n = κ_n t_n`), then `S_{t_n} − (log d_n − D(τ_n)) → 0` in
probability.  `p₂ > 0` and `t ≥ 1` exclude `τ = 0`, where the Lean value `D 0` is not `D(0+) = 0`.
The conditions `16 ≤ d_n` and `ε_n ≤ 1/33` of the quantitative theorems hold eventually.
Proof: `ExactEntropyStatement.theorem1Lim` in `ExactEntropy/Theorem1Lim.lean`.
-/

open Matrix MeasureTheory Real Filter Topology

noncomputable section

namespace ExactEntropyStatement

/-- **Theorem 1 (qualitative).** `τ = o(d)`, `ε → 0`, `d → ∞` ⇒ `S_t − (log d − D(τ)) → 0` in
probability. -/
def Theorem1Lim : Prop :=
  ∀ (d : ℕ → ℕ) (B : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℂ) (t : ℕ → ℕ),
    (∀ n, ((B n)ᴴ * B n).trace.re = d n) → (∀ n, 0 < p (B n) 2) → (∀ n, 1 ≤ t n) →
    Tendsto (fun n => (d n : ℝ)) atTop atTop → Tendsto (fun n => ε (B n)) atTop (𝓝 0) →
    Tendsto (fun n => κ (B n) * t n / d n) atTop (𝓝 0) →
    ∀ δ > 0, Tendsto (fun n => (pathMeasure (t n)
        {V | δ ≤ |S (B n) (t n) V - (Real.log (d n) - D (κ (B n) * t n))|}).toReal) atTop (𝓝 0)

end ExactEntropyStatement
