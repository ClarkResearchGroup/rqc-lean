import Designs.Graphs.GridDStatement
import Results.Definitions.Laws

/-!
# Brickwork on a periodic `D`-dimensional grid, weak relative error of order two: the sharp depth (statement)

This file imports only Mathlib (through the Statement files it imports).

`TorusWeakRelSharp`: on the grid of even side `L` with periodic boundary, `D ≥ 2` and `n = L ^ D` sites, brickwork is a
weak 2-design with relative error `ε` at the depth `log (n/ε) / log (1/b)`, up to a factor `1 + o(1)`, and not earlier.

* The number `b` is a decay rate. Start from a finite set of sites of the infinite grid. In each layer, a gate with
  exactly one end in the set adds the other end or removes the one end, with the weight `q/(q² + 1)` each; the other
  gates do nothing. `setWeight` is the total weight of the nonempty sets after `T` layers, and `IsDecayRate` says that
  its maximum over the starting sets decays like `b ^ T`.
* No closed form of `b` is known. Proved here is `2/(q² + 1) ≤ b < 1`. For qubits in two dimensions the numerical value
  `b ≈ 0.403` gives the depth `1.10 log (n/ε)`; this is not part of the theorem.
* The boundary is periodic. On the open grid sets at the sides have a rate of their own. For `D = 2` it is small enough
  not to matter (`GridAdditive.Side.wt_side_le`), which is used for weak additive error on the open grid
  (`GridWeakAdditiveSharp`). For `D ≥ 3` this is not proved in Lean.
-/

open Filter Topology

noncomputable section

namespace StrongKDesign

open Real
open StrongDesign (Edge IsBrickOrder)
open ApproxDesign (IsRelativeDesign circuitLaw)

/-! ## The circuit -/

/-- The site `x` with its `i`-th coordinate increased by one modulo `L`. -/
def nextSite (L D : ℕ) (i : Fin D) (x : Fin (L ^ D)) : Fin (L ^ D) :=
  finFunctionFinEquiv (Function.update (finFunctionFinEquiv.symm x) i
    ⟨((finFunctionFinEquiv.symm x i).1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt (finFunctionFinEquiv.symm x i).2)⟩)

/-- The layer `(i, p)` on the periodic grid, `L` even: the gates `(x, x + e_i)` for all `x` whose `i`-th coordinate is
`p` modulo 2. -/
def torusLayer (L D : ℕ) (i : Fin D) (p : Fin 2) : List (Edge (L ^ D)) :=
  (List.finRange (L ^ D)).filterMap fun x =>
    if h : (finFunctionFinEquiv.symm x i).1 % 2 = p.1 ∧ x ≠ nextSite L D i x then some ⟨(x, nextSite L D i x), h.2⟩
    else none

/-- Brickwork of depth `T` on the periodic grid: the layers `σ 0, …, σ (T - 1)`. -/
def torusBrickwork (L D T : ℕ) (σ : ℕ → Fin D × Fin 2) : List (Edge (L ^ D)) :=
  (List.range T).flatMap fun t => torusLayer L D (σ t).1 (σ t).2

/-! ## The rate -/

/-- The site that shares a gate of the layer `(i, p)` with `x`, on the infinite grid. -/
def brickPartner {D : ℕ} (i : Fin D) (p : Fin 2) (x : Fin D → ℤ) : Fin D → ℤ :=
  Function.update x i (if x i % 2 = (p.1 : ℤ) then x i + 1 else x i - 1)

/-- One layer, in which `x` and `p x` are the ends of a gate. `C` is the set of sites of `A` with partner not in `A`.
For each of them both ends stay (`S` is the set of these) or both are removed, with the factor `c` each. -/
def layerStep {V : Type} [DecidableEq V] (c : ℝ) (p : V → V) (f : Finset V → ℝ) (A : Finset V) : ℝ :=
  let C := A.filter fun x => p x ∉ A
  c ^ C.card * ∑ S ∈ C.powerset, f ((A \ C) ∪ S ∪ S.image p)

/-- The total weight of the nonempty sets that are left of `A` after the layers `σ 0, …, σ (T - 1)`, with the factor
`q/(q² + 1)`. -/
def setWeight (q : ℕ) {D : ℕ} (σ : ℕ → Fin D × Fin 2) (T : ℕ) : Finset (Fin D → ℤ) → ℝ :=
  (List.range T).foldr (fun t => layerStep ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) (brickPartner (σ t).1 (σ t).2))
    fun A => if A = ∅ then 0 else 1

/-- `b` is the decay rate per layer of the largest weight that a finite set can keep. -/
def IsDecayRate (q : ℕ) {D : ℕ} (σ : ℕ → Fin D × Fin 2) (b : ℝ) : Prop :=
  Tendsto (fun T : ℕ => (⨆ A, setWeight q σ T A) ^ (1 / (T : ℝ))) atTop (𝓝 b)

/-! ## The theorem -/

/-- **The sharp depth of weak relative-error 2-designs from brickwork on the periodic grid.** The side `L` is even, the
dimension is `D ≥ 2`, and `σ` is any periodic order of the `2 D` layers in which the two layers of each direction follow
each other. With the decay rate `b`, depth `(1 + η) log (n/ε) / log (1/b)`, `n = L ^ D`, gives a weak 2-design with
relative error `ε`. For no `k ≥ 2` a depth below `(1 - η) log (n/ε) / log (1/b)` gives a weak `k`-design with relative
error `ε`. Both hold for every `η > 0` once `L` is large, for all `ε` with `log (1/ε) ≤ L ^ (1/3)`. How large `L`
must be is not explicit, and the value of `b` is not computed. -/
def TorusWeakRelSharp : Prop :=
  ∀ (q D : ℕ) (σ : ℕ → Fin D × Fin 2), 2 ≤ q → 2 ≤ D → IsBrickOrder D σ →
    (∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) →
    ∃ b : ℝ, IsDecayRate q σ b ∧ 2 / ((q : ℝ) ^ 2 + 1) ≤ b ∧ b < 1 ∧
      ∀ η : ℝ, 0 < η → ∃ L₀ : ℕ, ∀ (L T : ℕ) (ε : ℝ), L₀ ≤ L → Even L → 0 < ε → ε ≤ 1 → log (1 / ε) ^ 3 ≤ L →
        ((1 + η) * (log ((L : ℝ) ^ D / ε) / log (1 / b)) ≤ T →
          IsRelativeDesign (circuitLaw q (torusBrickwork L D T σ).get) 2 ε) ∧
        ∀ k : ℕ, 2 ≤ k → IsRelativeDesign (circuitLaw q (torusBrickwork L D T σ).get) k ε →
          (1 - η) * (log ((L : ℝ) ^ D / ε) / log (1 / b)) ≤ T

end StrongKDesign

end
