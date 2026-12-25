import StrongKDesign.Middle.PathGap
import StrongKDesign.StrongRelStatement

/-!
# Strong relative-error `k`-designs from one-dimensional brickwork: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface. The proofs are
in `Architectures/Brickwork/BrickworkRelDesign.lean`.

The circuit is brickwork on an open chain of `n` sites: `T` layers of independent Haar gates on `U(q²)`, alternating
between the edges `(i, i + 1)` with `i` even and those with `i` odd. The first layer may be of either kind. The schedule
is fixed, and the error averages over the gates only. Relative error is two-sided (`StrongRelLe`).

## Main definitions

* `chainLayer n r`: the edges `(i, i + 1)` of the chain with `i % 2 = r`.
* `chainBrickwork n s T`: `T` alternating layers; layer `t` consists of the edges with `i % 2 = (s + t) % 2`.
* `brickRate q = log ((q² + 1) / (2 q))`. Every layer after the first brings the moment operator closer to Haar by at
  least the factor `exp (− brickRate q) = 2 q / (q² + 1)` in operator norm. For qubits this is `4/5`.

## Main statements

* `BrickworkRelDesign`: `T ≥ 1 + (2 n k log q + log (1/ε)) / brickRate q` layers form a strong `k`-design with
  relative error `ε`. For qubits this is `1 + 6.3 n k + 4.5 log (1/ε)`.
* `BrickworkRelDesignAdaptive`: after the same number of layers, every outcome of every adaptive experiment with at most
  `k` queries `U, Uᵀ, U†, Ū` has a probability within a factor `1 ± ε` of its Haar value.
* `BrickworkRelOrder`: for `k ≥ 2` and `ε ≤ 1`, `T ≥ n / 2` is necessary. With `BrickworkRelDesign`, the depth is of
  order `n` for fixed `q`, `k` and `ε`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The edges `(i, i + 1)` of the open chain of `n` sites with `i % 2 = r`. -/
def chainLayer (n r : ℕ) : List (Edge n) :=
  ((List.finRange (n - 1)).filter fun i => i.1 % 2 = r).map (pathEdge n)

/-- Brickwork on the open chain: `T` layers in firing order; layer `t` consists of the edges `(i, i + 1)` with
`i % 2 = (s + t) % 2`. -/
def chainBrickwork (n s T : ℕ) : List (Edge n) :=
  (List.range T).flatMap fun t => chainLayer n ((s + t) % 2)

/-- The rate `log ((q² + 1) / (2 q))` of one brickwork layer. -/
def brickRate (q : ℕ) : ℝ := Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))

/-- **Strong relative-error `k`-designs from one-dimensional brickwork** in depth
`1 + (2 n k log q + log (1/ε)) / brickRate q`. -/
def BrickworkRelDesign : Prop :=
  ∀ (q k n s : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ n → 0 < ε →
    ∀ T : ℕ, 1 + (2 * n * k * Real.log q + Real.log (1 / ε)) / brickRate q ≤ T →
      StrongRelLe (circuitAvgC q (chainBrickwork n s T)) k ε

/-- **Adaptive experiments**: after the same number of layers every outcome probability is within a factor `1 ± ε` of
its Haar value. -/
def BrickworkRelDesignAdaptive : Prop :=
  ∀ (q k n s : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ n → 0 < ε →
    ∀ T : ℕ, 1 + (2 * n * k * Real.log q + Real.log (1 / ε)) / brickRate q ≤ T →
      StrongRelProbLe (lawAvg (q := q) (chainBrickwork n s T).get) k ε

/-- **Linear depth from both sides.** For `k ≥ 2` and `0 < ε ≤ 1`, `T` layers of brickwork form a strong `k`-design with
relative error `ε` only if `T ≥ n / 2`, and always if `T ≥ 1 + (2 n k log q + log (1/ε)) / brickRate q`. -/
def BrickworkRelOrder : Prop :=
  ∀ (q k n s : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 →
    (∀ T : ℕ, StrongRelLe (circuitAvgC q (chainBrickwork n s T)) k ε → (n : ℝ) / 2 ≤ T) ∧
      ∀ T : ℕ, 1 + (2 * n * k * Real.log q + Real.log (1 / ε)) / brickRate q ≤ T →
        StrongRelLe (circuitAvgC q (chainBrickwork n s T)) k ε

end StrongKDesign

end
