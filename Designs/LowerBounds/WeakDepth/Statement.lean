import Designs.ApproxDesign.LawStatement
import Designs.ApproxDesign.VariantStatement
import Designs.Model.WeakStatement
import Designs.Model.TwoQueries.LightConeStatement

/-!
# Depth lower bound for weak `k`-designs: statements

Paper: "Weak unitary designs on bounded-degree graphs" (4 Dec 2026), Theorem 8.1 and the lower half of
Corollary 1.2; plan note `Notes/plans/30_11_brickwork_log_depth_lower_bound.md`. This file imports only Mathlib
(through `Designs/Model/WeakStatement.lean`, `Designs/Model/TwoQueries/LightConeStatement.lean` and the Statement files
they import). The proofs are in `Designs/LowerBounds/WeakDepth/Proof.lean`.

The weak upper bound `RelKDesign` (`Designs/Weak/Relative/HigherMoments/Criteria/Statement.lean`) gives error `ε` in
depth
`O(log(n/ε))` for brickwork. The statements here say that depth `Ω(log n)` is necessary for every error `ε < 1` (half norm; `ε < 2` in the full
diamond norm of the paper), for every schedule of two-site Haar gates in layers of pairwise disjoint gates
(`IsLayered`, any matchings, not necessarily repeating).

Errors are half norms, as everywhere in `StrongKDesign`: the paper's bound
`a_k(ν_t) ≥ 2 [1 − 2 exp(−n/(72 · 25^t)) − 1/(2^n + 1)]` (full norm, `q = 2`) reads
`1 − 2 exp(−n/(72 · 25^t)) − 1/(2^n + 1)` here. The statements are for general local dimension `q`; at `q = 2`
the exponent `weakLowerExp n q t` is `n/(72 · 25^t)` (`WeakDepthLowerQubit`).

The witness is the paper's test, with the sign statistic of the qubit case replaced by collisions so that it works
for every `q`: prepare `|0⟩` in two copies, apply `U ⊗ U`, measure both in the computational basis, and accept if
at least `m (1/q + γ/2)` of `m` chosen sites have equal outcomes, where the chosen sites have pairwise disjoint
lightcones and `γ = ((q − 1)/q) (q + 1)⁻¹ (2/(q² + 1))^t`.

## Main definitions

* `weakLowerExp n q t = n (q − 1)² / (2 q² (q + 1)² (q² + 1)^{2t})`.
* `weakLowerBound n q t = 1 − 2 exp(−weakLowerExp n q t) − 1/(q^n + 1)`.

## Main statements

* `WeakDepthLower`: every schedule of depth `t` has a two-copy parallel test (sector `(2, 0)`, no reference, two
  outcomes) with error at least `weakLowerBound n q t`.
* `WeakDepthLowerErr`: so for `k ≥ 2` a depth-`t` schedule is not a weak `ε`-approximate `k`-design
  (`ApproxDesign.IsWeakDesign`) for any `ε < weakLowerBound n q t`.
* `WeakDepthLowerQubit`: the same at `q = 2` with the paper's constants, `1 − 2 exp(−n/(72 · 25^t)) − 1/(2^n + 1)`.
* `WeakDepthNecessary`: the depth needed. If a depth-`t` schedule is a weak `ε`-approximate `k`-design with
  `k ≥ 2`, `ε < 1` and `2/(1 − ε) ≤ q^n + 1`, then
  `log n − log(2 q² (q + 1)² (q − 1)⁻² log(4/(1 − ε))) ≤ 2 t log(q² + 1)`; at `q = 2`,
  `t ≥ (log n − log(72 log(4/(1 − ε)))) / log 25`.

The last three are also proved with the weaker error against parallel queries, `WeakErrLe`, in place of `IsWeakDesign`:
`not_weakErrLe_of_isLayered`, `not_weakErrLe_of_isLayered_two` and `depthNecessary_of_weakErrLe` in the proof file.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsWeakDesign circuitLaw)

/-- The exponent `n (q − 1)² / (2 q² (q + 1)² (q² + 1)^{2t})`; at `q = 2` it is `n/(72 · 25^t)`. -/
def weakLowerExp (n q t : ℕ) : ℝ :=
  (n : ℝ) * ((q : ℝ) - 1) ^ 2 / (2 * (q : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 * ((q : ℝ) ^ 2 + 1) ^ (2 * t))

/-- The lower bound on the half-norm error: `1 − 2 exp(−weakLowerExp n q t) − 1/(q^n + 1)`. -/
def weakLowerBound (n q t : ℕ) : ℝ :=
  1 - 2 * Real.exp (-weakLowerExp n q t) - 1 / ((q : ℝ) ^ n + 1)

/-- **Theorem 8.1** (half norm, general `q`). Every schedule of depth `t` on `n` sites has a two-copy parallel test
without reference whose error is at least `weakLowerBound n q t`. -/
def WeakDepthLower : Prop :=
  ∀ (n q L t : ℕ) (S : Fin L → Edge n), 2 ≤ q → IsLayered S t →
    ∃ test : ParTest n q 2 0 Unit Bool, weakLowerBound n q t ≤ parErr (lawAvg (q := q) S) test

/-- **Theorem 8.1 for the weak error.** For `k ≥ 2` and `ε < weakLowerBound n q t`, no schedule of depth `t` is a
weak `ε`-approximate `k`-design. -/
def WeakDepthLowerErr : Prop :=
  ∀ (n q L t k : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ q → 2 ≤ k → IsLayered S t →
    ε < weakLowerBound n q t → ¬ IsWeakDesign (circuitLaw q S) k ε

/-- **Theorem 8.1, qubits, with the paper's constants** (half norm). -/
def WeakDepthLowerQubit : Prop :=
  ∀ (n L t k : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ k → IsLayered S t →
    ε < 1 - 2 * Real.exp (-((n : ℝ) / (72 * 25 ^ t))) - 1 / (2 ^ n + 1) →
      ¬ IsWeakDesign (circuitLaw 2 S) k ε

/-- **Depth needed** (Corollary 1.2, lower half, explicit). If a schedule of depth `t` on `n ≥ 1` sites is a weak
`ε`-approximate `k`-design with `ε < 1`, `k ≥ 2` and `2/(1 − ε) ≤ q^n + 1`, then
`log n − log(2 q² (q + 1)² (q − 1)⁻² log(4/(1 − ε))) ≤ 2 t log(q² + 1)`. -/
def WeakDepthNecessary : Prop :=
  ∀ (n q L t k : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ q → 2 ≤ k → 1 ≤ n → IsLayered S t → ε < 1 →
    2 / (1 - ε) ≤ (q : ℝ) ^ n + 1 → IsWeakDesign (circuitLaw q S) k ε →
      Real.log n - Real.log (2 * (q : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 * Real.log (4 / (1 - ε))) ≤
        2 * t * Real.log ((q : ℝ) ^ 2 + 1)

end StrongKDesign
