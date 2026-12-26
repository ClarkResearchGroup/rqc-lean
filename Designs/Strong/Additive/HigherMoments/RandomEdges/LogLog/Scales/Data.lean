import Designs.Model.TwoQueries.WindowStatement
import Designs.Graphs.CutClassDefs
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.OneStep
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.StartBound

/-!
# The numerical input of the scale engine: definitions

The interface between the quantum half and the combinatorial half of the proof of `RandomEdgeMatchedLogLog`
(`Results/Strong/Additive/HigherMoments/RandomEdges/AnyGraph.lean`). No quantum object occurs here. The labels
(E1) to (E8) are defined by the docstrings of the fields of `DecayData`.

## Main definitions

* `DC`, `DC.Valid`: the constants of the inequalities and the conditions on them. They do not depend on the graph.
* `DecayData d G`: functions of time and of sets of sites (`H`, `D`, `P`), of edges (`jj`, `dd`) and of time (`y`)
  that satisfy (E1) to (E8) with the constants `d`, and one block for each edge of `G`.

## Intended meaning

For the state `ρ_t` after `t` gates on uniformly random edges, in a sector with both families of copies: `y t` is the
relative entropy from `ρ_t` to its global Haar twirl; `H t A` is the Bell defect `bellHq` on `A`; `D t A` is the
relative entropy to the independent twirl of `A`; `P t A` is `q^|A|` times the mean Bell weight of `A`; `jj t z` and
`dd t z` are the relative entropies `edgeDF` and `edgeDE` to the independent twirl and to the gate twirl of the
edge `z`. In a sector with one family of copies `H = D = P = 0` and `jj = dd = edgeDE`.

## What is proved from it

`engine_decay_explicit` (`LogLogPolynomialInK/Engine.lean`): for `DecayData d G` with `d.Valid` on a connected graph
with `n` sites, `E` edges and minimum cut at least `c`, and `0 < v ≤ 1`, one has `y N ≤ v` for every
`N ≥ C (X (1 + log (1 + log n)) + (E/c) (1 + log K + log (1/v)))`. Here `K` is a size cut-off of order
`1 + log n + log (1/v)` with `4 K ≤ n`, and `X` bounds `E/c` and `(E/κ) log |classes G κ|` for all `c ≤ κ ≤ E`.
The constants depend on `d` only.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset StrongDesign SetChain

variable {n : ℕ}

/-- The constants of the inequalities (E1) to (E8). They may depend on `q, k` only. -/
structure DC where
  /-- `λ`, twice the weight of each of the two moves across a boundary edge in (E1) and (E6). -/
  lam : ℝ
  /-- `1/q`, the decay per site of the entropy term in (E1) and of the boundary value in (E7). -/
  qi : ℝ
  /-- Coefficient of the entropy term in (E1). -/
  cS : ℝ
  /-- Coefficient of the local comparisons (E2) and (E5). -/
  cD : ℝ
  /-- Index bound per site for `D` and `y`. -/
  cI : ℝ
  /-- Coefficient in (E7). -/
  cH : ℝ
  /-- Upper bound on `jj` on edges. -/
  jmax : ℝ
  /-- Coefficient of the gate entropies in the block inequality (E3). -/
  a' : ℝ
  /-- Coefficient of the Bell defect in the block inequality (E3). -/
  h : ℝ
  /-- Coefficient of the initial Bell weights (E8). -/
  C₀ : ℝ
  /-- Growth rate per site of the initial Bell weights (E8). -/
  b₀ : ℝ
  /-- Maximal number of sites of a block. -/
  a : ℕ
  /-- Maximal number of blocks that contain a given edge. -/
  mult : ℕ

/-- The conditions on the constants. -/
structure DC.Valid (d : DC) : Prop where
  lam_pos : 0 < d.lam
  lam_lt : d.lam < 1
  qi_pos : 0 < d.qi
  qi_le : d.qi ≤ 1 / 2
  nonneg : 0 ≤ d.cS ∧ 0 < d.cD ∧ 0 ≤ d.cI ∧ 0 ≤ d.cH ∧ 0 ≤ d.jmax ∧ 1 ≤ d.a' ∧ 0 ≤ d.h ∧ 1 ≤ d.C₀
  b₀_ge : 1 ≤ d.b₀
  /-- Room for the weights: some `β > b₀` has `λ (β + 1/β) < 2`. -/
  room : ∃ β, d.b₀ < β ∧ d.lam * (β + 1 / β) < 2
  a_ge : 1 ≤ d.a
  mult_ge : 1 ≤ d.mult
  /-- The choice of the block scale. `countConst λ · mult · a` bounds the total load on one edge, so the source term
  of (E1), after (E2) and (E3), returns at most a quarter of the Bell defects of the blocks. -/
  small : countConst d.lam * d.mult * d.a * (d.cS * d.cD) * d.h ≤ 1 / 4

/-- The numerical input: (E1) to (E8) and the blocks. No quantum object occurs. -/
structure DecayData (d : DC) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] where
  /-- One block for each edge of `G`, the same at every time and every cut level. -/
  B : Blocks G d.a d.mult
  /-- The Bell defect of a set, scaled by `q^|A|`. -/
  H : ℕ → Finset (Fin n) → ℝ
  /-- The relative entropy to the independent twirl of a set. -/
  D : ℕ → Finset (Fin n) → ℝ
  /-- The Bell weight of a set, scaled by `q^|A|`. -/
  P : ℕ → Finset (Fin n) → ℝ
  /-- The relative entropy to the independent twirl of an edge. -/
  jj : ℕ → Sym2 (Fin n) → ℝ
  /-- The relative entropy to the gate twirl of an edge. -/
  dd : ℕ → Sym2 (Fin n) → ℝ
  /-- The relative entropy to the global Haar twirl. -/
  y : ℕ → ℝ
  H_nonneg : ∀ t A, 0 ≤ H t A
  D_nonneg : ∀ t A, 0 ≤ D t A
  jj_nonneg : ∀ t z, 0 ≤ jj t z
  dd_nonneg : ∀ t z, 0 ≤ dd t z
  y_nonneg : ∀ t, 0 ≤ y t
  H_empty : ∀ t, H t ∅ = 0
  /-- (E1): one gate, for the Bell defect. -/
  H_step : ∀ t (A : Finset (Fin n)), A.Nonempty → H (t + 1) A ≤ Qe G d.lam G.edgeFinset.card (H t) A +
    d.cS * ((A.card + 1) * d.qi ^ A.card) / G.edgeFinset.card * ∑ p ∈ bd G A, D t (insert p.2 A)
  /-- (E2): local comparison on a connected set of edges of `G`. -/
  D_local : ∀ t (Γ : Finset (Sym2 (Fin n))) (U S : Finset (Fin n)), (↑Γ : Set (Sym2 (Fin n))) ⊆ G.edgeSet →
    ConnOn Γ U → Γ.Nonempty → S ⊆ U → D t S ≤ d.cD * ∑ z ∈ Γ, jj t z
  /-- Index bound for `D`. -/
  D_index : ∀ t A, D t A ≤ d.cI * A.card
  /-- Index bound for `jj`. It is separate because `D = 0` in sectors with one family of copies. -/
  jj_le : ∀ t, ∀ z ∈ G.edgeFinset, jj t z ≤ d.jmax
  /-- (E3): the block inequality. -/
  block : ∀ t, ∀ g ∈ G.edgeFinset, jj t g ≤ d.a' * ∑ e ∈ B.Γ g, dd t e + d.h * H t (B.A g)
  /-- (E4): one gate, for the global relative entropy. -/
  y_step : ∀ t, y (t + 1) ≤ y t - 1 / G.edgeFinset.card * ∑ z ∈ G.edgeFinset, dd t z
  /-- Index bound for `y`. -/
  y_le : ∀ t, y t ≤ d.cI * n
  /-- (E5): comparison along a connected list of edges of `G` that reaches all sites. -/
  y_tree : ∀ t (L : List (Edge n)), IsWindow L → L.Nodup → (∀ e ∈ L, G.Adj e.1.1 e.1.2) →
    y t ≤ d.cD * (L.map fun e => jj t (edgeSym e)).sum
  /-- (E6): one gate, for the Bell weight. -/
  P_step : ∀ t (A : Finset (Fin n)), A.Nonempty → P (t + 1) A ≤ Qe G d.lam G.edgeFinset.card (P t) A
  /-- An inequality, since `P = 0` is allowed. -/
  P_empty : ∀ t, P t ∅ ≤ 1
  /-- (E7): the Bell defect is bounded by the Bell weight. -/
  H_le : ∀ t (A : Finset (Fin n)), A.Nonempty → H t A ≤ d.cH * (A.card + 1) * (P t A + d.qi ^ A.card)
  /-- (E8): the initial Bell weights. -/
  P_zero : ∀ A, P 0 A ≤ d.C₀ * d.b₀ ^ A.card

end StrongKDesign.ScaleChain

end
