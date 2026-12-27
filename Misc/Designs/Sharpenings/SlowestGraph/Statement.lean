import Designs.Model.GraphWeightStatement
import Misc.Designs.Sharpenings.BrickworkSpeedStatement
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# The slowest graph for strong additive 2-designs (statement)

This file imports only Mathlib (through the Statement files it imports).

Each gate acts on a uniformly random edge of a connected graph with `n` sites and `E` edges, and `q` is fixed.
`wallSpeed q = (q² - 1)/(q² + 1)`.

* `StrongAddLowDegree`: about `E ℓ / wallSpeed q` gates give a strong 2-design, where `ℓ` is the number of sites of
  degree less than `δ n`. Sites of high degree cost nothing to leading order.
* `SlowestGraph`: `(2/27) n³ / wallSpeed q` gates are enough on every connected graph, and on a lollipop whose path has
  `n/3` sites fewer gates are not enough, up to a factor `1 + o(1)`. Other graphs can be equally slow to leading order,
  for example a complete graph with two paths attached that have `n/3` sites together (paper proof only, not used here).
-/

noncomputable section

namespace StrongDesign

open ApproxDesign (IsStrongDesign randomEdgeLaw)
open StrongKDesign (reE reW)

/-- The lollipop on `n` sites: the sites `0, …, L - 1` form a path, the other sites form a complete graph, and the site
`L - 1` is joined to the site `L`. -/
def lollipop (n L : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => i.1 + 1 = j.1 ∨ (L ≤ i.1 ∧ L ≤ j.1)

instance lollipop_decAdj (n L : ℕ) : DecidableRel (lollipop n L).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧
    ((i.1 + 1 = j.1 ∨ (L ≤ i.1 ∧ L ≤ j.1)) ∨ (j.1 + 1 = i.1 ∨ (L ≤ j.1 ∧ L ≤ i.1)))))

/-- The sites of degree less than `d`. -/
def lowDegree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun x => ((Finset.univ.filter (G.Adj x)).card : ℝ) < d

/-- **Only sites of low degree cost time.** For fixed `q`, `ε` and `δ` and all large `n`: on a connected graph with `E`
edges, of which `ℓ` sites have degree less than `δ n`, `(ℓ / wallSpeed q + δ n) E` gates on random edges give a strong
2-design with error `ε`. How large `n` must be is not explicit. -/
def StrongAddLowDegree : Prop :=
  ∀ (q : ℕ) (ε δ : ℝ), 2 ≤ q → 0 < ε → 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → ∀ T : ℕ,
      (((lowDegree G (δ * n)).card : ℝ) / wallSpeed q + δ * n) * reE G ≤ T →
        IsStrongDesign (randomEdgeLaw q (reW G) T) 2 ε

/-- **The lollipop is the slowest graph to leading order.** For fixed `q` and all `ε, δ > 0`, once `n` is large:
`(1 + δ) (2/27) n³ / wallSpeed q` gates on random edges give a strong 2-design with error `ε` on every connected graph
with `n` sites; on the lollipop whose path has `⌊n/3⌋` sites, `(1 - δ) (2/27) n³ / wallSpeed q` gates do not give a
strong `k`-design with error `1 - ε`, for any `k ≥ 2`. How large `n` must be is not explicit. -/
def SlowestGraph : Prop :=
  ∀ (q : ℕ) (ε δ : ℝ), 2 ≤ q → 0 < ε → 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → ∀ T : ℕ,
      (1 + δ) * (2 / 27) * (n : ℝ) ^ 3 / wallSpeed q ≤ T → IsStrongDesign (randomEdgeLaw q (reW G) T) 2 ε) ∧
    ((lollipop n (n / 3)).Connected ∧ ∀ T : ℕ, (T : ℝ) ≤ (1 - δ) * (2 / 27) * (n : ℝ) ^ 3 / wallSpeed q →
      ∀ k : ℕ, 2 ≤ k → ¬ IsStrongDesign (randomEdgeLaw q (reW (lollipop n (n / 3))) T) k (1 - ε))

end StrongDesign

end
