import PathGap.BrickworkStatement
import PathGap.Region
import RqcLean.Matrix.Projections.CommutingFamilies

/-!
# The layer twirls are Hilbert–Schmidt projections

`layerTwirl q t n p` of `PathGap/BrickworkStatement.lean` composes the edge twirls over the edges `(i, i + 1)` with
`i % 2 = p`. Two such edges have no common site, so their twirls commute and the composition is again an orthogonal
projection. Its range is the intersection of the ranges of the edge twirls in the layer.

## Main results

* `layerTwirlL`, `layerTwirlL_apply`: the layer twirl as a linear map, the composition `Rqc.listComp` of the edge
  twirls of the layer;
* `edgeTwirlL_comm_of_parity`: the twirls over two edges of the same parity commute;
* `isHSProjection_layerTwirlL`: the layer twirl is a Hilbert–Schmidt projection;
* `layerTwirl_eq_self_iff`: it fixes `X` iff every edge twirl of the layer fixes `X`;
* `globalTwirl_eq_self_iff_layers`: for `q ≥ 2`, `n ≥ 2` the global twirl fixes `X` iff both layer twirls do;
* `layerTwirl_globalTwirl`, `globalTwirl_layerTwirl`: composing a layer twirl with the global twirl, in either order,
  gives the global twirl.
-/

open Matrix Rqc

noncomputable section

namespace PathGap

/-! ## The layer twirl -/

variable {n q : ℕ}

/-- The layer twirl as a linear map: the composition of the edge twirls over the edges `(i, i + 1)` with
`i % 2 = p`. -/
def layerTwirlL (q t n p : ℕ) : Op n q t →ₗ[ℂ] Op n q t :=
  listComp (edgeTwirlL q t) ((List.finRange (n - 1)).filter fun i => i.1 % 2 = p)

theorem layerTwirlL_apply (q t n p : ℕ) (X : Op n q t) : layerTwirlL q t n p X = layerTwirl q t n p X :=
  listComp_apply _ _ X

/-- The twirls over two edges of the same parity commute. -/
theorem edgeTwirlL_comm_of_parity (q t : ℕ) {i j : Fin (n - 1)} (hij : i.1 % 2 = j.1 % 2) (X : Op n q t) :
    edgeTwirlL q t i (edgeTwirlL q t j X) = edgeTwirlL q t j (edgeTwirlL q t i X) := by
  rcases lt_trichotomy i.1 j.1 with h | h | h
  · exact edgeTwirlL_comm q t (by omega) X
  · rw [Fin.ext h]
  · exact (edgeTwirlL_comm q t (by omega) X).symm

theorem mem_layer {p : ℕ} {i : Fin (n - 1)} :
    i ∈ (List.finRange (n - 1)).filter (fun i => i.1 % 2 = p) ↔ i.1 % 2 = p := by
  simp

theorem edgeTwirlL_comm_of_mem_layer (q t p : ℕ) :
    ∀ i ∈ (List.finRange (n - 1)).filter (fun i => i.1 % 2 = p),
      ∀ j ∈ (List.finRange (n - 1)).filter (fun i => i.1 % 2 = p), ∀ X : Op n q t,
        edgeTwirlL q t i (edgeTwirlL q t j X) = edgeTwirlL q t j (edgeTwirlL q t i X) :=
  fun _ hi _ hj X => edgeTwirlL_comm_of_parity q t ((mem_layer.1 hi).trans (mem_layer.1 hj).symm) X

/-- The layer twirl is a Hilbert–Schmidt projection. -/
theorem isHSProjection_layerTwirlL (q t n p : ℕ) : IsHSProjection (layerTwirlL q t n p) :=
  isHSProjection_listComp (fun i _ => isHSProjection_edgeTwirlL q t i) (edgeTwirlL_comm_of_mem_layer q t p)

/-- The layer twirl fixes `X` iff every edge twirl of the layer does. -/
theorem layerTwirl_eq_self_iff {t p : ℕ} {X : Op n q t} :
    layerTwirl q t n p X = X ↔ ∀ i : Fin (n - 1), i.1 % 2 = p → edgeTwirl q t i X = X := by
  rw [← layerTwirlL_apply, layerTwirlL, listComp_eq_self_iff (fun i _ => isHSProjection_edgeTwirlL q t i)
    (edgeTwirlL_comm_of_mem_layer q t p)]
  exact forall_congr' fun i => imp_congr mem_layer Iff.rfl

/-! ## The layer twirls and the global twirl -/

/-- The layer twirl fixes the range of the global twirl. -/
theorem layerTwirl_globalTwirl (q t n p : ℕ) (X : Op n q t) :
    layerTwirl q t n p (globalTwirl q t n X) = globalTwirl q t n X :=
  layerTwirl_eq_self_iff.2 fun i _ => edgeTwirl_globalTwirl q t i X

/-- The global twirl absorbs a layer twirl applied before it. -/
theorem globalTwirl_layerTwirl (q t n p : ℕ) (X : Op n q t) :
    globalTwirl q t n (layerTwirl q t n p X) = globalTwirl q t n X := by
  rw [← layerTwirlL_apply]
  refine (isHSProjection_layerTwirlL q t n p).comp_eq_of_comp_eq (isHSProjection_globalTwirlL q t n) (fun Y => ?_) X
  rw [layerTwirlL_apply]
  exact layerTwirl_globalTwirl q t n p Y

/-- For `q ≥ 2` and `n ≥ 2` the global twirl fixes `X` iff both layer twirls do. -/
theorem globalTwirl_eq_self_iff_layers (hq : 2 ≤ q) (hn : 2 ≤ n) {t : ℕ} {X : Op n q t} :
    globalTwirl q t n X = X ↔ layerTwirl q t n 0 X = X ∧ layerTwirl q t n 1 X = X := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hp : ∀ p, layerTwirl q t n p X = X := fun p => by
      have h' := layerTwirl_globalTwirl q t n p X
      rwa [h] at h'
    exact ⟨hp 0, hp 1⟩
  · refine globalTwirlL_of_edge_fixed hq hn fun i => ?_
    rcases Nat.mod_two_eq_zero_or_one i.1 with hi | hi
    · exact layerTwirl_eq_self_iff.1 h.1 i hi
    · exact layerTwirl_eq_self_iff.1 h.2 i hi

end PathGap

end
