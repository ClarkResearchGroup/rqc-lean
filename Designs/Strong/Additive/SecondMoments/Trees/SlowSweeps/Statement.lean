import Designs.ApproxDesign.LawStatement
import Designs.Model.ErrorStatement
import Designs.Graphs.CompleteTreeStatement

/-!
# Statement: fixed sweeps of the `b`-ary qubit tree are slow for `b ≥ 17`

This file imports only Mathlib (through `Designs/Model/ErrorStatement.lean` and
`Designs/Graphs/CompleteTreeStatement.lean`) and is part of the audit surface. The proofs are in `Proof.lean`.

Qubits sit on the vertices of the complete `b`-ary tree of height `H` (`IsDaryTree b H`, `n` vertices, diameter `2H`).
A *sweep* is a list `B` of gates containing every tree edge exactly once, in any order and orientation; a proper edge
colouring with `χ` colours, fired colour by colour, is one such list, and it takes `χ` layers. The circuit repeats the
same `B`. A segment is any contiguous part of `B B ⋯ B`, so it may start and stop in the middle of a sweep.

* `TreeSlowWitness`: if `ℓ² + 20ℓ + 1 ≤ H`, then `2^ℓ` sweeps have `τ ≥ 1 − 4^{-ℓ} − ℓ (2 (5/6)^9)^ℓ`, the error of
  a two-query test (`2 (5/6)^9 < 0.388`).
* `TreeSlowSegment`: hence no segment of `2^ℓ` sweeps is a strong `k`-design, `k ≥ 2`, with error below that number.
* `TreeSlowDesign`: for fixed `b` and `ε < 1`, a segment of at most `exp(c √(log n))` sweeps of a tall enough tree is
  not a strong `ε`-approximate `k`-design. The constant `c` depends on `b` only.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign circuitLaw)

variable {n : ℕ}

/-- `B` is one sweep of the tree with parent map `par` and root `root`: it lists every tree edge `{x, par x}`
exactly once (in some order, each gate with some orientation). -/
def IsTreeSweep (root : Fin n) (par : Fin n → Fin n) (B : List (Edge n)) : Prop :=
  (B.map fun e => s(e.1.1, e.1.2)).Nodup ∧
    ∀ z : Sym2 (Fin n), z ∈ (B.map fun e => s(e.1.1, e.1.2)) ↔ ∃ x, x ≠ root ∧ z = s(x, par x)

/-- The bias `1 − 4^{-ℓ} − ℓ (2 (5/6)^9)^ℓ` of the witness after `2^ℓ` sweeps. -/
def treeSlowBias (ℓ : ℕ) : ℝ := 1 - (1 / 4) ^ ℓ - ℓ * (2 * (5 / 6) ^ 9) ^ ℓ

/-- On the `b`-ary qubit tree of height `H ≥ ℓ² + 20ℓ + 1`, `b ≥ 17`, `2^ℓ` sweeps have
`τ ≥ treeSlowBias ℓ`. -/
def TreeSlowWitness : Prop :=
  ∀ (n b H ℓ : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ), IsDaryTree b H root par ht →
    17 ≤ b → ℓ ^ 2 + 20 * ℓ + 1 ≤ H → ∀ B : List (Edge n), IsTreeSweep root par B →
    ∀ (L : ℕ) (S : Fin L → Edge n), List.ofFn S = (List.replicate (2 ^ ℓ) B).flatten →
      treeSlowBias ℓ ≤ tau (q := 2) S

/-- Under the same hypotheses no segment of `2^ℓ` sweeps is a strong `ε`-approximate `k`-design for
`ε < treeSlowBias ℓ`. -/
def TreeSlowSegment : Prop :=
  ∀ (n b H ℓ : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ), IsDaryTree b H root par ht →
    17 ≤ b → ℓ ^ 2 + 20 * ℓ + 1 ≤ H → ∀ B : List (Edge n), IsTreeSweep root par B →
    ∀ (L : ℕ) (S : Fin L → Edge n), List.ofFn S <:+: (List.replicate (2 ^ ℓ) B).flatten →
    ∀ (k : ℕ) (ε : ℝ), 2 ≤ k → ε < treeSlowBias ℓ → ¬ IsStrongDesign (circuitLaw 2 S) k ε

/-- **Fixed sweeps of the `b`-ary qubit tree, `b ≥ 17`, need more than `exp(c √(log n))` sweeps.** -/
def TreeSlowDesign : Prop :=
  ∀ b : ℕ, 17 ≤ b → ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, ε < 1 → ∃ H₀ : ℕ,
    ∀ (n H : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ), IsDaryTree b H root par ht → H₀ ≤ H →
    ∀ B : List (Edge n), IsTreeSweep root par B →
    ∀ (N L : ℕ) (S : Fin L → Edge n), List.ofFn S <:+: (List.replicate N B).flatten →
      (N : ℝ) ≤ Real.exp (c * Real.sqrt (Real.log n)) →
    ∀ k : ℕ, 2 ≤ k → ¬ IsStrongDesign (circuitLaw 2 S) k ε

end StrongKDesign

end
