import Designs.Graphs.ExpansionStatement
import Designs.Model.GraphWeightStatement
import Designs.Model.MinCutDefsStatement
import Results.Constants
import Results.Definitions.CoherentDesigns
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# Strong `k`-designs from random edges of a graph

Each gate acts on an edge of the connected graph `G` chosen uniformly at random. `E = reE G` is the number of edges
and `c` the edge connectivity.

If `T₂` gates give a strong 2-design with some error of at most `1/4`, the following numbers of gates give a coherent
`k`-design with the same error:

* `RandomEdgeMatchedLogLog`: `100 randomEdgeLogLogC q · k log²(2k) (1 + log (1 + log n)) T₂` gates, for every connected
  graph, where `randomEdgeLogLogC q = 10¹³ (1 + log q)⁴`.
* `RandomEdgeMatchedErrDivNConst`: `625 randomEdgePolyC q · k log²(2k) T₂` gates if the error is at most `1/(4n)`, where
  `randomEdgePolyC q = 2 · 10⁹ (1 + log q)²`.

More counts polynomial in `k`:

* `RandomEdgeSharpDesign`: `2 T₂ + randomEdgePolyC q (E/c) k log(2k) log(2nk/θ)` gates for error `θ`, if the 2-design has
  error at most `θ⁴/(160000 k⁶)`.
* `RandomEdgeMatchedLogPoly`: `25 randomEdgePolyC q · k log²(2k) (T₂ + (E/c) log n)` gates.
* `RandomEdgeMatchedDegAnyPoly`: `25 (16 D + 226) randomEdgePolyC q · k log²(2k) T₂` gates for maximum degree at most `D`.

With two counts of 2-designs:

* `RandomEdgeSharpLogLog`: `2 T₁ + randomEdgeLogLogC q · k log(2k) ((1 + log (1 + log n)) T₂ + (E/c) log(2k/θ))` gates for
  error `θ`, if `T₁` gates give a strong 2-design of error `θ⁴/(160000 k⁶)` and `T₂` gates one of error `1/4`.

Explicit counts:

* `RandomEdgeExpansionConstCasc`, `RandomEdgeExpansionDegConstCasc`: graphs with edge expansion at least `h`.
* `RandomEdgeDiamConstCasc`: maximum degree at most `q²`, in terms of the diameter.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsCoherentDesign IsStrongDesign randomEdgeLaw)

/-- The constant `10¹³ (1 + log q)⁴` of the statements with the factor `log log n`; it depends on `q` only. -/
def randomEdgeLogLogC (q : ℕ) : ℝ := 10 ^ 13 * (1 + Real.log q) ^ 4

/-- **From a 2-design to a `k`-design of the same error, factor `log log n`, for any connected graph.** Let `θ ≤ 1/4`.
If `T₂` uniformly random edges of the connected graph `G` form a strong `θ`-approximate 2-design, then every
`T ≥ 100 · 10¹³ (1 + log q)⁴ · k log²(2k) · (1 + log (1 + log n)) · T₂` of them form a coherent `θ`-approximate
`k`-design. -/
def RandomEdgeMatchedLogLog : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected →
      IsStrongDesign (randomEdgeLaw q (reW G) T₂) 2 θ →
      100 * randomEdgeLogLogC q * (k * Real.log (2 * k) ^ 2) * (1 + Real.log (1 + Real.log n)) * (T₂ : ℝ) ≤ T →
      IsCoherentDesign (randomEdgeLaw q (reW G) T) k θ

/-- **From a 2-design of small error to a `k`-design, polynomial in `k`.** Let `c` be the edge connectivity of the
connected graph `G` and `θ ≤ 1/4`. If `T₂` uniformly random edges of `G` form a strong 2-design with error
`θ⁴/(160000 k⁶)`, then every `T ≥ 2 T₂ + 2 · 10⁹ (1 + log q)² (E/c) k log(2k) log(2nk/θ)` of them form a coherent
`θ`-approximate `k`-design. -/
def RandomEdgeSharpDesign : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected → IsMinCut G c →
      IsStrongDesign (randomEdgeLaw q (reW G) T₂) 2 (θ ^ 4 / (160000 * (k : ℝ) ^ 6)) →
      2 * (T₂ : ℝ) + randomEdgePolyC q * ((reE G : ℝ) / c * rowA k n θ) ≤ T →
      IsCoherentDesign (randomEdgeLaw q (reW G) T) k θ

/-- **From a 2-design to a `k`-design of the same error, polynomial in `k`, with an additional term `(E/c) log n`.** Let
`c` be the edge connectivity of the connected graph `G` and `θ ≤ 1/4`. If `T₂` uniformly random edges of `G` form a
strong `θ`-approximate 2-design, then every `T ≥ 5 · 10¹⁰ (1 + log q)² · k log²(2k) · (T₂ + (E/c) log n)` of them form a
coherent `θ`-approximate `k`-design. -/
def RandomEdgeMatchedLogPoly : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected → IsMinCut G c →
      IsStrongDesign (randomEdgeLaw q (reW G) T₂) 2 θ →
      25 * randomEdgePolyC q * (k * Real.log (2 * k) ^ 2) * ((T₂ : ℝ) + (reE G : ℝ) / c * Real.log n) ≤ T →
      IsCoherentDesign (randomEdgeLaw q (reW G) T) k θ

/-- **From a 2-design to a `k`-design of the same error at bounded degree, polynomial in `k`.** For maximum degree at
most `D` and `θ ≤ 1/4`: if `T₂` uniformly random edges of `G` form a strong `θ`-approximate 2-design, then every
`T ≥ 5 · 10¹⁰ (1 + log q)² · (16 D + 226) · k log²(2k) · T₂` of them form a coherent `θ`-approximate `k`-design. -/
def RandomEdgeMatchedDegAnyPoly : Prop :=
  ∀ (q k D : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected → MaxDegLe G D →
      IsStrongDesign (randomEdgeLaw q (reW G) T₂) 2 θ →
      25 * randomEdgePolyC q * (16 * (D : ℝ) + 226) * (k * Real.log (2 * k) ^ 2) * (T₂ : ℝ) ≤ T →
      IsCoherentDesign (randomEdgeLaw q (reW G) T) k θ

/-- **From 2-designs to a `k`-design, factor `log log n` on a 2-design of constant error.** Let `c` be the edge
connectivity of the connected graph `G` and `θ ≤ 1/4`. If `T₁` uniformly random edges of `G` form a strong 2-design with
error `θ⁴/(160000 k⁶)` and `T₂` of them one with error `1/4`, then every
`T ≥ 2 T₁ + 10¹³ (1 + log q)⁴ · k log(2k) · ((1 + log (1 + log n)) T₂ + (E/c) log(2k/θ))` of them form a coherent
`θ`-approximate `k`-design. -/
def RandomEdgeSharpLogLog : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₁ T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected → IsMinCut G c →
      IsStrongDesign (randomEdgeLaw q (reW G) T₁) 2 (θ ^ 4 / (160000 * (k : ℝ) ^ 6)) →
      IsStrongDesign (randomEdgeLaw q (reW G) T₂) 2 (1 / 4) →
      2 * (T₁ : ℝ) + randomEdgeLogLogC q * (k * Real.log (2 * k) *
        ((1 + Real.log (1 + Real.log n)) * T₂ + (reE G : ℝ) / c * Real.log (2 * k / θ))) ≤ T →
      IsCoherentDesign (randomEdgeLaw q (reW G) T) k θ

/-- **From a 2-design to a `k`-design of error `θ/n`, constant factor.** Let `θ ≤ 1/4`. If `T₂` uniformly random edges
of the connected graph `G` form a strong `θ/n`-approximate 2-design, then every
`T ≥ 1.25 · 10¹² (1 + log q)² · k log²(2k) · T₂` of them form a coherent `θ/n`-approximate `k`-design. -/
def RandomEdgeMatchedErrDivNConst : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected →
      IsStrongDesign (randomEdgeLaw q (reW G) T₂) 2 (θ / n) →
      625 * randomEdgePolyC q * (k * Real.log (2 * k) ^ 2) * (T₂ : ℝ) ≤ T →
      IsCoherentDesign (randomEdgeLaw q (reW G) T) k (θ / n)

/-- **Random edges of a graph with edge expansion at least `h`**:
`T ≥ 4 · 10⁹ (1 + log q)² · (E/h) k log(2k) log(2nk/ε)` gates form a coherent `ε`-approximate `k`-design. -/
def RandomEdgeExpansionConstCasc : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n : ℕ) (h ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
      2 ≤ n → 0 < h → EdgeExpansionGe G h → 0 < ε → ε ≤ 1 →
      2 * randomEdgePolyC q * ((reE G : ℝ) / h * rowA k n ε) ≤ T →
      IsCoherentDesign (randomEdgeLaw q (reW G) T) k ε

/-- **Random edges of a graph with edge expansion at least `h` and maximum degree at most `d`**:
`T ≥ 2 · 10⁹ (1 + log q)² · (d/h) n k log(2k) log(2nk/ε)` gates form a coherent `ε`-approximate `k`-design. -/
def RandomEdgeExpansionDegConstCasc : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n d : ℕ) (h ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
      2 ≤ n → 0 < h → MaxDegLe G d → EdgeExpansionGe G h → 0 < ε → ε ≤ 1 →
      randomEdgePolyC q * ((d : ℝ) / h * (n * rowA k n ε)) ≤ T →
      IsCoherentDesign (randomEdgeLaw q (reW G) T) k ε

/-- **Random edges of a connected graph of maximum degree at most `q²`**:
`T ≥ 2 (1 + q²) (mcS q + 2 · 10⁹ (1 + log q)²) · k log(2k) · E (diam G + log (2k/ε))` gates form a coherent
`ε`-approximate `k`-design. -/
def RandomEdgeDiamConstCasc : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
      2 ≤ n → G.Connected → (∀ v, G.degree v ≤ q ^ 2) → 0 < ε → ε ≤ 1 →
      2 * (1 + (q : ℝ) ^ 2) * (mcS q + randomEdgePolyC q) * (k * Real.log (2 * k)) *
          ((reE G : ℝ) * (G.diam + Real.log (2 * k / ε))) ≤ T →
      IsCoherentDesign (randomEdgeLaw q (reW G) T) k ε

end StrongKDesign

end
