import Designs.Model.PathGapStatement
import Results.Definitions.DesignVariants
import Results.Definitions.Laws
import Results.Strong.Relative

/-!
# Two brickwork layers on traceless operators, and strong designs in depth `n k / log k`: statements

Let `X` be an operator on `j` copies of a chain of `n` sites of dimension `q`. It is called traceless if every contraction
of one row copy with one column copy vanishes. One brickwork layer averages `V^{⊗j} X (V^{⊗j})†` over independent Haar
gates on its edges. Theorem 19 of Li (arXiv 2612.28380) says that for qubits two consecutive layers shrink the
Hilbert–Schmidt norm of a traceless `X` at least by the factor `C (1 + j)^(-c)`, with constants that do not depend on `n`
or `j`. It follows that brickwork of depth of order `n k / log (1 + k) + log (1/ε)` is a strong `k`-design with relative
error `ε`.

This file has definitions only. It imports Mathlib, other statement files and files of `Results/`.

## The two layers

The edges of the open chain are `pathEdge n i = (i, i + 1)` for `i < n - 1`. `chainLayer n r` is the list of those with
`i % 2 = r`: `(0, 1), (2, 3), …` for `r = 0` and `(1, 2), (3, 4), …` for `r = 1`. Layer `t` of `chainBrickwork n s T`
(`t = 0, 1, …` in firing order) is `chainLayer n ((s + t) % 2)`. So for even `s` the circuit starts with the edges with
even `i`, and for odd `s` with those with odd `i`. For `n = 2` the layer `r = 1` has no gates.

## Main definitions

* `chainLayerTwirl q j n r`: the average over the gates of the layer `chainLayer n r`, on operators on `j` copies;
* `IsTracelessR X`: every contraction of one row copy with one column copy vanishes;
* `BrickworkDegreeDecay q C c`: the bound `C (1 + j)^(-c)` for the product of the two layers on traceless operators;
* `StrongRelOfDegreeDecay`: this bound implies that brickwork is a strong `k`-design with relative error `ε` in depth
  `1 + 5 n k log q (g + log C) / (c g log (1 + k)) + log (1/ε) / g`, where `g = log ((q² + 1) / (2 q))`;
* `Theorem19`: the bound holds for qubits, for some `C` and `c > 0`;
* `StrongRelBrickworkQubits`: qubit brickwork of depth `C (n k / log (1 + k) + log (1/ε))` is a strong `k`-design with
  relative error `ε`.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongRelativeDesign circuitLaw)

/-- The average over one brickwork layer on operators on `j` copies: the composition of the averages `edgeTwirlR` over the
edges `(i, i + 1)` with `i % 2 = r`. The edges are disjoint. For `r = 0` this is the layer of the edges
`(0, 1), (2, 3), …`, for `r = 1` that of `(1, 2), (3, 4), …`. -/
def chainLayerTwirl (q j n r : ℕ) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ :=
  (chainLayer n r).foldr (fun e Y => edgeTwirlR q j e Y) X

/-- Every contraction of one row copy `a` with one column copy `b` vanishes: `∑_x X(I[a ↦ x], J[b ↦ x]) = 0`. -/
def IsTracelessR {q j n : ℕ} (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) : Prop :=
  ∀ (a b : Fin j) (I J : Fin j → Reg n q), ∑ x, X (Function.update I a x) (Function.update J b x) = 0

/-- **Decay with the number of copies.** For every `n ≥ 2` and `j ≥ 1`, two consecutive brickwork layers, first the edges
`(i, i + 1)` with odd `i` and then those with even `i`, map every traceless operator `X` on `j` copies to an operator of
Hilbert–Schmidt norm at most `C (1 + j)^(-c) ‖X‖`. Here `tr (Xᴴ X)` is the squared norm. -/
def BrickworkDegreeDecay (q : ℕ) (C c : ℝ) : Prop :=
  ∀ n j : ℕ, 2 ≤ n → 1 ≤ j → ∀ X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ, IsTracelessR X →
    ((chainLayerTwirl q j n 0 (chainLayerTwirl q j n 1 X))ᴴ *
        chainLayerTwirl q j n 0 (chainLayerTwirl q j n 1 X)).trace.re ≤
      (C * (1 + (j : ℝ)) ^ (-c)) ^ 2 * (Xᴴ * X).trace.re

/-- **Strong relative-error `k`-designs from the decay with the number of copies.** If two brickwork layers have norm at
most `C (1 + j)^(-c)` on traceless operators on `j` copies, then brickwork with
`T ≥ 1 + 5 n k log q (g + log C) / (c g log (1 + k)) + log (1/ε) / g` layers is a strong `k`-design with relative error
`ε ≤ 1`, where `g = log ((q² + 1) / (2 q))`. The first layer can have either parity `s`. -/
def StrongRelOfDegreeDecay : Prop :=
  ∀ (q : ℕ) (C c : ℝ), 2 ≤ q → 1 ≤ C → 0 < c → BrickworkDegreeDecay q C c →
    ∀ (n k s T : ℕ) (ε : ℝ), 2 ≤ n → 1 ≤ k → 0 < ε → ε ≤ 1 →
      1 + 5 * (n * k * Real.log q) * (Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) + Real.log C) /
          (c * Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) * Real.log (1 + k)) +
        Real.log (1 / ε) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) ≤ T →
      IsStrongRelativeDesign (circuitLaw q (chainBrickwork n s T).get) k ε

/-- **Theorem 19 of Li (arXiv 2612.28380).** For qubits, two consecutive brickwork layers have norm at most
`C (1 + j)^(-c)` on traceless operators on `j` copies, with `C ≥ 1` and `c > 0` that do not depend on the number `n` of
sites or on `j`. -/
def Theorem19 : Prop :=
  ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ BrickworkDegreeDecay 2 C c

/-- **Strong relative-error `k`-designs from qubit brickwork in depth of order `n k / log (1 + k) + log (1/ε)`.** There
is a constant `C > 0` such that for all `n ≥ 2`, `k ≥ 1`, `0 < ε ≤ 1` and either parity `s` of the first layer,
`T ≥ C (n k / log (1 + k) + log (1/ε))` layers form a strong `k`-design with relative error `ε`. -/
def StrongRelBrickworkQubits : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n k s T : ℕ) (ε : ℝ), 2 ≤ n → 1 ≤ k → 0 < ε → ε ≤ 1 →
    C * (n * k / Real.log (1 + k) + Real.log (1 / ε)) ≤ T →
    IsStrongRelativeDesign (circuitLaw 2 (chainBrickwork n s T).get) k ε

end StrongKDesign

end
