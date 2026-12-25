import PathGap.Layer
import PathGap.Main
import RqcLean.Matrix.Projections.TwoLayers
import RqcLean.Matrix.Projections.EvenOddChain

/-!
# The norm of the brickwork layer operator

Let `E_even` and `E_odd` be the layer twirls on `n` sites and `t` copies, and `G` the global twirl.

## Main results

* **`brickworkChainTheorem`**: for `q ≥ 2` the three-site bound at order `t` gives
  `‖E_even E_odd − G‖ ≤ 2 overlap(q) cos (π / n)` for every `n ≥ 2`;
* `pathGapAt_of_brickworkBound`: `‖E_even E_odd − G‖ ≤ c` implies that the path Hamiltonian has gap at least `1 − c`;
* **`brickworkTheorem`**: for `q ≥ 3`, `t ≥ 2`, `n ≥ 2` the norm is equal to `2 overlap(q) cos (π / n)`.

The upper bound is `Rqc.hsRe_even_odd_sub_le` for the `n − 1` edge twirls. The lower bound follows from
`pathGapAt_of_brickworkBound`, since the gap of the path Hamiltonian is at most `1 − 2 overlap(q) cos (π / n)`
(`sharpTheorem`).
-/

open Matrix Rqc

noncomputable section

namespace PathGap

/-- **The three-site bound gives `‖E_even E_odd − G‖ ≤ 2 overlap(q) cos (π / n)` for every length `n ≥ 2`.** -/
theorem brickworkChainTheorem : BrickworkChainTheorem := by
  intro q t hq h3 n hn X
  have h := hsRe_even_odd_sub_le (N := n - 1) (by omega) (E := fun i => edgeTwirlL q t i)
    (A := layerTwirlL q t n 0) (B := layerTwirlL q t n 1) (F := globalTwirlL q t n)
    (fun i => isHSProjection_edgeTwirlL q t i) (isHSProjection_layerTwirlL q t n 0)
    (isHSProjection_layerTwirlL q t n 1) (isHSProjection_globalTwirlL q t n)
    (fun Y => by rw [layerTwirlL_apply]; exact layerTwirl_eq_self_iff)
    (fun Y => by rw [layerTwirlL_apply]; exact layerTwirl_eq_self_iff)
    (fun Y => by rw [layerTwirlL_apply, layerTwirlL_apply]; exact globalTwirl_eq_self_iff_layers hq hn)
    (fun _ _ hij => edgeTwirlL_comm q t hij) (overlap_nonneg q) (neighbour_of_threeSiteBound h3) X
  have hN : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
  rw [hN, layerTwirlL_apply, layerTwirlL_apply] at h
  exact h

/-- If `‖E_even E_odd − G‖ ≤ c` with `c ≥ 0`, then the path Hamiltonian has gap at least `1 − c`. -/
theorem pathGapAt_of_brickworkBound {q t n : ℕ} {c : ℝ} (hc : 0 ≤ c) (h : BrickworkBound q t n c) :
    PathGapAt q t n (1 - c) := by
  intro X
  refine hsGap_of_layer_norm (e := fun i : Fin (n - 1) => i.1 % 2 = 0) (E := fun i => edgeTwirlL q t i)
    (A := layerTwirlL q t n 0) (B := layerTwirlL q t n 1) (F := globalTwirlL q t n)
    (fun i => isHSProjection_edgeTwirlL q t i) (isHSProjection_layerTwirlL q t n 0)
    (isHSProjection_layerTwirlL q t n 1) (isHSProjection_globalTwirlL q t n)
    (fun i j hi hj => edgeTwirlL_comm_of_parity q t (hi.trans hj.symm))
    (fun i j hi hj => edgeTwirlL_comm_of_parity q t (by omega)) (fun Y hY => ?_) (fun Y hY => ?_) (fun Y hY => ?_)
    hc (fun Y => ?_) X
  · rw [layerTwirlL_apply]
    exact layerTwirl_eq_self_iff.2 hY
  · rw [layerTwirlL_apply]
    exact layerTwirl_eq_self_iff.2 fun i hi => hY i (by omega)
  · have hp : ∀ p, layerTwirlL q t n p Y = Y := fun p => by
      have h' := layerTwirl_globalTwirl q t n p Y
      rw [← layerTwirlL_apply] at h'
      exact (congrArg _ hY).symm.trans (h'.trans hY)
    exact ⟨hp 0, hp 1⟩
  · rw [layerTwirlL_apply, layerTwirlL_apply]
    exact h Y

/-- **The norm of the brickwork layer operator is `2 overlap(q) cos (π / n)`** for `q ≥ 3`, `t ≥ 2`, `n ≥ 2`. -/
theorem brickworkTheorem : BrickworkTheorem := by
  intro q t n hq ht hn
  refine ⟨⟨?_, brickworkChainTheorem q t (by omega) (threeSiteTheorem q t hq) n hn⟩, fun c hc => ?_⟩
  · have h := two_mul_cos_path_nonneg (N := n - 1) (by omega) (overlap_nonneg q)
    rwa [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel] at h
  · have h := sharpTheorem q t n (by omega) ht hn _ (pathGapAt_of_brickworkBound hc.1 hc.2)
    linarith only [h]

end PathGap

end
