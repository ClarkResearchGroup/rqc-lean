import Designs.Graphs.ExpansionStatement
import Designs.Model.GraphWeightStatement
import Designs.Model.MinCutDefsStatement
import Results.Constants
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# Strong `k`-designs from random edges of a graph

Each gate acts on an edge of the connected graph `G` chosen uniformly at random. `E = reE G` is the number of edges
and `c` the edge connectivity.

If `T₂` gates give a strong 2-design with some error of at most `1/4`, the following numbers of gates give a strong
`k`-design with the same error:

* `RandomEdgeMatchedLogLog`: `C (1 + log (1 + log n)) T₂` gates, for every connected graph.
* `RandomEdgeMatchedLogConstCasc`: `50 middleC q k (T₂ + (E/c) log n)` gates.
* `RandomEdgeMatchedDegAnyConstCasc`: `50 (16 D + 226) middleC q k T₂` gates for maximum degree at most `D`.
* `RandomEdgeMatchedErrDivNConst`: `1250 middleC q k T₂` gates if the error is at most `1/(4n)`.

Explicit counts:

* `RandomEdgeExpansionConstCasc`, `RandomEdgeExpansionDegConstCasc`: graphs with edge expansion at least `h`.
* `RandomEdgeDiamConstCasc`: maximum degree at most `q²`, in terms of the diameter.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign randomEdgeLaw)

/-- **From a 2-design to a `k`-design, factor `log log n`, for any connected graph.** Let `θ ≤ 1/4`. If `T₂`
uniformly random edges of `G` form a strong `θ`-approximate 2-design, then `T ≥ C (1 + log (1 + log n)) T₂` of them form
a strong `θ`-approximate `k`-design, with `C` depending on `q` and `k` only. -/
def RandomEdgeMatchedLogLog : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected →
      IsStrongDesign (randomEdgeLaw q (reW G) T₂) 2 θ →
      C * (1 + Real.log (1 + Real.log n)) * T₂ ≤ T →
      IsStrongDesign (randomEdgeLaw q (reW G) T) k θ

/-- **From a 2-design to a `k`-design, with an additional term `(E/c) log n`.** Let `c` be the edge connectivity of
the connected graph `G` and `θ ≤ 1/4`. If `T₂` uniformly random edges of `G` form a strong `θ`-approximate 2-design,
then every `T ≥ 50 · middleC q k · (T₂ + (E/c) log n)` of them form a strong `θ`-approximate `k`-design. -/
def RandomEdgeMatchedLogConstCasc : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected → IsMinCut G c →
      IsStrongDesign (randomEdgeLaw q (reW G) T₂) 2 θ →
      50 * middleC q k * ((T₂ : ℝ) + (reE G : ℝ) / c * Real.log n) ≤ T →
      IsStrongDesign (randomEdgeLaw q (reW G) T) k θ

/-- **From a 2-design to a `k`-design at bounded degree.** For maximum degree at most `D` and `θ ≤ 1/4`: if
`T₂` uniformly random edges of `G` form a strong `θ`-approximate 2-design, then every
`T ≥ 50 · (16 D + 226) · middleC q k · T₂` of them form a strong `θ`-approximate `k`-design. -/
def RandomEdgeMatchedDegAnyConstCasc : Prop :=
  ∀ (q k D : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected → MaxDegLe G D →
      IsStrongDesign (randomEdgeLaw q (reW G) T₂) 2 θ → 50 * (16 * (D : ℝ) + 226) * middleC q k * (T₂ : ℝ) ≤ T →
      IsStrongDesign (randomEdgeLaw q (reW G) T) k θ

/-- **From a 2-design to a `k`-design of error `θ/n`, constant factor.** Let `θ ≤ 1/4`. If `T₂` uniformly random edges
of the connected graph `G` form a strong `θ/n`-approximate 2-design, then every `T ≥ 1250 · middleC q k · T₂` of them
form a strong `θ/n`-approximate `k`-design. -/
def RandomEdgeMatchedErrDivNConst : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected →
      IsStrongDesign (randomEdgeLaw q (reW G) T₂) 2 (θ / n) → 1250 * middleC q k * (T₂ : ℝ) ≤ T →
      IsStrongDesign (randomEdgeLaw q (reW G) T) k (θ / n)

/-- **Random edges of a graph with edge expansion at least `h`**: `T ≥ 350 · middleC q k · (E/h) log (n/ε)` gates form
a strong `ε`-approximate `k`-design. -/
def RandomEdgeExpansionConstCasc : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n : ℕ) (h ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
      2 ≤ n → 0 < h → EdgeExpansionGe G h → 0 < ε → ε ≤ 1 →
      350 * middleC q k * ((reE G : ℝ) / h * Real.log (n / ε)) ≤ T →
      IsStrongDesign (randomEdgeLaw q (reW G) T) k ε

/-- **Random edges of a graph with edge expansion at least `h` and maximum degree at most `d`**:
`T ≥ 350 · middleC q k · (d/h) n log (n/ε)` gates form a strong `ε`-approximate `k`-design. -/
def RandomEdgeExpansionDegConstCasc : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n d : ℕ) (h ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
      2 ≤ n → 0 < h → MaxDegLe G d → EdgeExpansionGe G h → 0 < ε → ε ≤ 1 →
      350 * middleC q k * ((d : ℝ) / h * (n * Real.log (n / ε))) ≤ T →
      IsStrongDesign (randomEdgeLaw q (reW G) T) k ε

/-- **Random edges of a connected graph of maximum degree at most `q²`**:
`T ≥ 6 (1 + q²) (mcS q + 1) · middleC q k · E (diam G + log (1/ε))` gates form a strong `ε`-approximate `k`-design. -/
def RandomEdgeDiamConstCasc : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
      2 ≤ n → G.Connected → (∀ v, G.degree v ≤ q ^ 2) → 0 < ε → ε ≤ 1 →
      6 * (1 + (q : ℝ) ^ 2) * (mcS q + 1) * middleC q k * ((reE G : ℝ) * (G.diam + Real.log (1 / ε))) ≤ T →
      IsStrongDesign (randomEdgeLaw q (reW G) T) k ε

end StrongKDesign

end
