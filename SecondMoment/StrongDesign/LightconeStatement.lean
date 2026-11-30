import StrongDesign.GridStatement

/-!
# Lightcone lower bound: statements

Note: `StrongDesign/note/lightcone_lower_bound_brief.md` (2026-11-30). This file imports only Mathlib and other
Statement files and is the audit surface; the proofs are in `StrongDesign/LightconeProof.lean`.

The depth theorems (`DepthStatement.lean`, `GridStatement.lean`, `UnifiedStatement.lean`) are upper bounds. This
file states the matching lower bound: if some site's lightcone misses a site, then `τ ≥ 1 − q^{−2} ≥ 3/4`, so some
two-query experiment has advantage at least `1 − q^{−2}`.

## Main definitions

* `lcStep e T`: `T` together with both sites of `e` if `e` meets `T`, else `T`.
* `lightcone S T`: the backward lightcone, `lcStep` over the gates in the order of `circuitKernel` (last gate
  first). A string supported in `T` is carried by `K_S` only to strings supported in `lightcone S T`.
  `lightcone (rev S) T` is the forward lightcone.
* `coneFor S Q₂`: the lightcone that matches `tauFor S Q₂` (`lightcone S` for last query `U†` or `Uᵀ`,
  `lightcone (rev S)` for `U` or `Ū`).
* `IsLayered S R`: `S` is the concatenation of `R` layers, each a list of pairwise disjoint gates (depth `R`).

## Main statements

* `LightconeLowerBound`: `lightcone S {y} ≠ univ ⇒ 1 − q^{−2} ≤ τ(S)`.
* `LightconeExperiment`: for a mixed pair, `coneFor S Q₂ {y} ≠ univ` gives an experiment with advantage
  `≥ 1 − q^{−2}`.
* `LightconeGraph`: gates on the edges of a graph `G`, depth `R < dist_G(y, x)` ⇒ `τ(S), τ(S^rev) ≥ 1 − q^{−2}`.
  On a `D`-dimensional grid of side `ℓ` (diameter `D(ℓ − 1)`) this says depth `Ω(n^{1/D})` is needed.
* `LightconeGrid`: on the `L × L` grid of `GridStatement.lean`, depth `R < 2(L − 1)` ⇒ the same.
* `LightconeLogDepth`: any architecture, depth `R` with `2^R < n` ⇒ the same (depth `≥ log₂ n` is needed).
-/

noncomputable section

namespace StrongDesign

variable {n : ℕ}

/-- One gate of the lightcone: if `e` meets `T`, add both sites of `e`. -/
def lcStep (e : Edge n) (T : Finset (Fin n)) : Finset (Fin n) :=
  if e.1.1 ∈ T ∨ e.1.2 ∈ T then insert e.1.1 (insert e.1.2 T) else T

/-- The backward lightcone of `T`: `lcStep` over the gates, last gate first (the order of `circuitKernel`). -/
def lightcone {L : ℕ} (S : Fin L → Edge n) (T : Finset (Fin n)) : Finset (Fin n) :=
  (List.ofFn S).foldr lcStep T

/-- The lightcone that matches `tauFor S Q₂`. -/
def coneFor {L : ℕ} (S : Fin L → Edge n) : Query → Finset (Fin n) → Finset (Fin n)
  | .adj => lightcone S
  | .trans => lightcone S
  | .fwd => lightcone (rev S)
  | .conj => lightcone (rev S)

/-- Two gates have no common site. -/
def GateDisjoint (e f : Edge n) : Prop := e.1.1 ≠ f.1.1 ∧ e.1.1 ≠ f.1.2 ∧ e.1.2 ≠ f.1.1 ∧ e.1.2 ≠ f.1.2

/-- `S` has depth `R`: it is the concatenation of `R` layers (in firing order), each of pairwise disjoint gates. -/
def IsLayered {L : ℕ} (S : Fin L → Edge n) (R : ℕ) : Prop :=
  ∃ layers : List (List (Edge n)), layers.length = R ∧ (∀ M ∈ layers, M.Pairwise GateDisjoint) ∧
    List.ofFn S = layers.flatten

/-- Lightcone lower bound: if the backward lightcone of some site misses a site, then `τ(S) ≥ 1 − q^{−2}`. -/
def LightconeLowerBound : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → ∀ (L : ℕ) (S : Fin L → Edge n) (y : Fin n),
    lightcone S {y} ≠ Finset.univ → 1 - 1 / (q : ℝ) ^ 2 ≤ tau (q := q) S

/-- For a mixed pair of queries, a lightcone (of the kind that matches `tauFor S Q₂`) that misses a site gives an
experiment with advantage at least `1 − q^{−2}`. -/
def LightconeExperiment : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → ∀ (L : ℕ) (S : Fin L → Edge n), EveryTouched S →
    ∀ Q₁ Q₂ : Query, Q₁.forward ≠ Q₂.forward → ∀ y : Fin n, coneFor S Q₂ {y} ≠ Finset.univ →
      ∃ x : Experiment n q (Reg n q), 1 - 1 / (q : ℝ) ^ 2 ≤ advantage S Q₁ Q₂ x

/-- Depth below the graph distance: gates on edges of `G`, depth `R < dist_G(y, x)` for some sites `y, x`. -/
def LightconeGraph : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) (L R : ℕ) (S : Fin L → Edge n), 2 ≤ q →
    (∀ k, G.Adj (S k).1.1 (S k).1.2) → IsLayered S R → ∀ y x : Fin n, R < G.dist y x →
      1 - 1 / (q : ℝ) ^ 2 ≤ tau (q := q) S ∧ 1 - 1 / (q : ℝ) ^ 2 ≤ tau (q := q) (rev S)

/-- The `L × L` grid (sites and edges of `GridStatement.lean`): depth `R < 2(L − 1)` is too shallow. -/
def LightconeGrid : Prop :=
  ∀ (L q M R : ℕ) [NeZero q] (S : Fin M → Edge (L * L)), 2 ≤ q →
    (∀ k, gridAdj L (S k).1.1 (S k).1.2) → IsLayered S R → R < 2 * (L - 1) →
      1 - 1 / (q : ℝ) ^ 2 ≤ tau (q := q) S ∧ 1 - 1 / (q : ℝ) ^ 2 ≤ tau (q := q) (rev S)

/-- Any architecture: depth `R` with `2^R < n` is too shallow. -/
def LightconeLogDepth : Prop :=
  ∀ (n q : ℕ) [NeZero q] (L R : ℕ) (S : Fin L → Edge n), 2 ≤ q → IsLayered S R → 2 ^ R < n →
    1 - 1 / (q : ℝ) ^ 2 ≤ tau (q := q) S ∧ 1 - 1 / (q : ℝ) ^ 2 ≤ tau (q := q) (rev S)

end StrongDesign
