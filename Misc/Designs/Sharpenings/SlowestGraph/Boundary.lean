import Designs.Graphs.EdgeWeight
import Misc.Designs.Sharpenings.SlowestGraph.Statement
import RqcLean.Graph.EdgeBoundary

/-!
# Sets with a small edge boundary, and the number of edges

* `card_bd_sdiff_le`, `card_sdiff_of_deg`: if two sets with at most `K` boundary edges differ at a site of degree `d`,
  one of the two differences has at least `d - 2 K` sites.
* `card_small_boundary_le`: a connected graph has at most `2 (n² + 1)^m` sets with at most `m` boundary edges.
* `two_mul_reE_le`: the number of edges in terms of the number of sites of low degree.
* `lollipop_connected`, `le_two_mul_reE_lollipop`.
-/

open Finset

noncomputable section

namespace StrongDesign.SlowestGraph

open StrongKDesign (reE reW)
open StrongKDesign.SetChain (bd nbr deg)

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem card_bd_sdiff_le (A A' : Finset (Fin n)) : (bd G (A \ A')).card ≤ (bd G A).card + (bd G A').card := by
  sorry

/-- Two sets with a small boundary that differ at a site of large degree differ at many sites. -/
theorem card_sdiff_of_deg {A A' : Finset (Fin n)} {K : ℕ} (hA : (bd G A).card ≤ K) (hA' : (bd G A').card ≤ K)
    {x : Fin n} (hx : ¬ (x ∈ A ↔ x ∈ A')) :
    deg G x ≤ (A \ A').card + 2 * K ∨ deg G x ≤ (A' \ A).card + 2 * K := by
  sorry

/-- The number of subsets with at most `m` elements. -/
theorem card_filter_card_le {β : Type*} [Fintype β] [DecidableEq β] (m : ℕ) :
    ((univ : Finset (Finset β)).filter fun s => s.card ≤ m).card ≤ (Fintype.card β + 1) ^ m := by
  sorry

theorem card_small_boundary_le (hG : G.Connected) (m : ℕ) :
    ((univ : Finset (Finset (Fin n))).filter fun D => (bd G D).card ≤ m).card ≤ 2 * (n ^ 2 + 1) ^ m := by
  sorry

/-- If `ℓ` sites have degree less than `d`, then `2 E ≤ (n - ℓ)² + 2 ℓ d`. -/
theorem two_mul_reE_le {d : ℝ} (hd : 0 ≤ d) :
    2 * (reE G : ℝ) ≤ ((n : ℝ) - (lowDegree G d).card) ^ 2 + 2 * (lowDegree G d).card * d := by
  sorry

theorem two_mul_reE_le_sq : 2 * (reE G : ℝ) ≤ (n : ℝ) ^ 2 := by
  sorry

theorem sq_mul_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : (y - x) ^ 2 * x ≤ 4 / 27 * y ^ 3 := by
  sorry

theorem lollipop_connected {n L : ℕ} (hn : 1 ≤ n) : (lollipop n L).Connected := by
  sorry

theorem le_two_mul_reE_lollipop {n L : ℕ} (hL : L ≤ n) :
    ((n : ℝ) - L) * ((n : ℝ) - L - 1) ≤ 2 * (reE (lollipop n L) : ℝ) := by
  sorry

end StrongDesign.SlowestGraph

end
