import PathGap.Slices
import RqcLean.Matrix.Projections.Chain

/-!
# The gap of the path from the three-site bound

## Main result

* **`chainTheorem`**: if the three-site bound holds at order `t`, then the path Hamiltonian on `n ≥ 2` sites and `t`
  copies has gap at least `1 − 2 overlap(q) cos (π / n)`. The hypothesis is proved for `q ≥ 3` in `PathGap/Main.lean`
  (`threeSiteTheorem`).

The edge twirls form a chain of `n − 1` Hilbert–Schmidt projections. Twirls over edges without a common site commute
(`edgeTwirlL_comm`), the operators fixed by all of them are fixed by the global twirl (`globalTwirlL_of_edge_fixed`),
and neighbours satisfy the three-site bound (`neighbour_of_threeSiteBound`). The bound is then that of
`Rqc.hsGap_chain_cos`.
-/

open Matrix Rqc

noncomputable section

namespace PathGap

theorem overlap_nonneg (q : ℕ) : 0 ≤ overlap q := by
  unfold overlap
  positivity

/-- **The three-site bound gives the gap `1 − 2 overlap(q) cos (π / n)` for every length `n ≥ 2`.** -/
theorem chainTheorem : ChainTheorem := by
  intro q t hq h3 n hn X
  have h := hsGap_chain_cos (E := fun i : Fin (n - 1) => edgeTwirlL q t i) (F := globalTwirlL q t n)
    (fun i => isHSProjection_edgeTwirlL q t i) (isHSProjection_globalTwirlL q t n)
    (fun _ hX => globalTwirlL_of_edge_fixed hq hn hX) (fun _ _ hij => edgeTwirlL_comm q t hij) (overlap_nonneg q)
    (neighbour_of_threeSiteBound h3) X
  have hN : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
  rw [hN] at h
  exact h

end PathGap

end
