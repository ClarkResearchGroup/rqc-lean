import Designs.KCopies.Step2GatesToRegion.PathGapValue
import Designs.Strong.Additive.HigherMoments.Criteria.SwapRouting
import Designs.Weak.Relative.HigherMoments.Merging.WindowGap
import RqcLean.Matrix.Projections.AlmostOrthogonal

/-!
# Two facts about the twirls over pairs of sites

* **`norm_sq_regionOp_brickwork_le`**: brickwork on four qubits `y, x, z, w`:
  `‖P_{x,z} P_{x,y} P_{z,w} - P_{x,y,z,w}‖² ≤ 8/25` for every number of copies, from
  `PathGap.Qubit.brickworkBound_two_four`.
* **`norm_regionOp_exchange`**: `‖P_{x,z} P_{x,y} v‖ = ‖P_{y,z} P_{x,y} v‖`, because the twirl over `{x, y}` absorbs the
  exchange of the two sites.

`hsN_regionCE_le_of_regionTwirl₃` transfers a norm bound for the product of three twirls from a short register to any
sites. `prodSqLe_regionOp_brickwork` is the brickwork bound with the two layers in the opposite order.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n q : ℕ} (t t' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-! ## Brickwork on four qubits -/

/-- **Transfer of a norm bound** for the product of three twirls from the sites of `s` alone to the register. -/
theorem hsN_regionCE_le_of_regionTwirl₃ {b : ℕ} (s : Fin b ↪ Fin n) {S T R : Finset (Fin b)} {c : ℝ}
    (h : ∀ Y : PathGap.Op b q (t + t'),
      hsRe (PathGap.regionTwirl q (t + t') S (PathGap.regionTwirl q (t + t') T (PathGap.regionTwirl q (t + t') R Y)) -
          PathGap.regionTwirl q (t + t') Finset.univ Y)
        (PathGap.regionTwirl q (t + t') S (PathGap.regionTwirl q (t + t') T (PathGap.regionTwirl q (t + t') R Y)) -
          PathGap.regionTwirl q (t + t') Finset.univ Y) ≤ c * hsRe Y Y)
    (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    hsRe (regionCE t t' α (S.map s) (regionCE t t' α (T.map s) (regionCE t t' α (R.map s) X)) -
          regionCE t t' α (Finset.univ.map s) X)
        (regionCE t t' α (S.map s) (regionCE t t' α (T.map s) (regionCE t t' α (R.map s) X)) -
          regionCE t t' α (Finset.univ.map s) X) ≤ c * hsRe X X := by
  rw [← sum_hsRe_sliceMap s t t' α, ← sum_hsRe_sliceMap s t t' α X, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [map_sub, sliceMap_regionCE, sliceMap_regionCE, sliceMap_regionCE, sliceMap_regionCE]
  exact h _

/-- The brickwork bound on four qubits for the twirls `regionTwirl`: `‖E_{0,1} E_{2,3} E_{1,2} - E‖² ≤ 8/25`. -/
theorem hsN_regionTwirl_four_le (r : ℕ) (Y : PathGap.Op 4 2 r) :
    hsRe (PathGap.regionTwirl 2 r {0, 1} (PathGap.regionTwirl 2 r {2, 3} (PathGap.regionTwirl 2 r {1, 2} Y)) -
        PathGap.regionTwirl 2 r Finset.univ Y)
      (PathGap.regionTwirl 2 r {0, 1} (PathGap.regionTwirl 2 r {2, 3} (PathGap.regionTwirl 2 r {1, 2} Y)) -
        PathGap.regionTwirl 2 r Finset.univ Y) ≤ 8 / 25 * hsRe Y Y := by
  have h := PathGap.Qubit.brickworkBound_two_four r Y
  have e0 : PathGap.edgeSites (n := 4) 0 = {0, 1} := by decide
  have e1 : PathGap.edgeSites (n := 4) 1 = {1, 2} := by decide
  have e2 : PathGap.edgeSites (n := 4) 2 = {2, 3} := by decide
  have l0 : ∀ Z : PathGap.Op 4 2 r, PathGap.layerTwirl 2 r 4 0 Z =
      PathGap.edgeTwirl 2 r 0 (PathGap.edgeTwirl 2 r 2 Z) := fun Z => by
    have : ((List.finRange (4 - 1)).filter fun i => i.1 % 2 = 0) = [0, 2] := by decide
    unfold PathGap.layerTwirl
    rw [this]
    rfl
  have l1 : ∀ Z : PathGap.Op 4 2 r, PathGap.layerTwirl 2 r 4 1 Z = PathGap.edgeTwirl 2 r 1 Z := fun Z => by
    have : ((List.finRange (4 - 1)).filter fun i => i.1 % 2 = 1) = [1] := by decide
    unfold PathGap.layerTwirl
    rw [this]
    rfl
  have hc : (4 / 5 * Real.cos (Real.pi / (4 : ℕ))) ^ 2 = 8 / 25 := by
    rw [Nat.cast_ofNat, Real.cos_pi_div_four, mul_pow, div_pow √2, Real.sq_sqrt zero_le_two]
    norm_num
  rw [hc, l0, l1, ← PathGap.edgeTwirlL_apply, ← PathGap.edgeTwirlL_apply, ← PathGap.edgeTwirlL_apply,
    ← PathGap.globalTwirlL_apply, PathGap.edgeTwirlL_eq_regionTwirl, PathGap.edgeTwirlL_eq_regionTwirl,
    PathGap.edgeTwirlL_eq_regionTwirl, PathGap.globalTwirlL_eq_regionTwirl, e0, e1, e2] at h
  exact h

/-- **Brickwork on four qubits, the layer `{x, z}` first**: `‖P_{x,y} P_{z,w} P_{x,z} - P_{x,y,z,w}‖² ≤ 8/25`. -/
theorem prodSqLe_regionOp_brickwork {x y z w : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hxw : x ≠ w)
    (hyw : y ≠ w) (hzw : z ≠ w) :
    ProdSqLe (regionOp (q := 2) t t' α {x, y} ∘ₗ regionOp t t' α {z, w}) (regionOp t t' α {x, z})
      (regionOp t t' α {x, y, z, w}) (8 / 25) := by
  let s := fourEmb hxy.symm hyz hyw hxz hxw hzw
  have h1 : ({0, 1} : Finset (Fin 4)).map s = {x, y} := by
    rw [Finset.map_insert, Finset.map_singleton]; exact Finset.pair_comm y x
  have h2 : ({2, 3} : Finset (Fin 4)).map s = {z, w} := by
    rw [Finset.map_insert, Finset.map_singleton]; rfl
  have h3 : ({1, 2} : Finset (Fin 4)).map s = {x, z} := by
    rw [Finset.map_insert, Finset.map_singleton]; rfl
  have hu : (Finset.univ : Finset (Fin 4)).map s = {x, y, z, w} := by
    have : (Finset.univ : Finset (Fin 4)) = {1, 0, 2, 3} := by decide
    rw [this, Finset.map_insert, Finset.map_insert, Finset.map_insert, Finset.map_singleton]; rfl
  intro v
  obtain ⟨X, rfl⟩ := vecE.surjective v
  have key := hsN_regionCE_le_of_regionTwirl₃ t t' α s (hsN_regionTwirl_four_le (t + t')) X
  rw [h1, h2, h3, hu] at key
  rw [LinearMap.comp_apply, regionOp_vecE, regionOp_vecE, regionOp_vecE, regionOp_vecE, ← map_sub, norm_sq_vecE,
    norm_sq_vecE]
  exact key

/-- **Brickwork on four qubits**, in every sector and on any four sites. -/
theorem norm_sq_regionOp_brickwork_le {x y z w : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hxw : x ≠ w)
    (hyw : y ≠ w) (hzw : z ≠ w) (v : EuclideanSpace ℂ ((PReg n 2 t t' × α) × (PReg n 2 t t' × α))) :
    ‖regionOp t t' α {x, z} (regionOp t t' α {x, y} (regionOp t t' α {z, w} v)) - regionOp t t' α {x, y, z, w} v‖ ^ 2 ≤
      8 / 25 * ‖v‖ ^ 2 := by
  have hP := regionProj_regionOp (n := n) (q := 2) t t' α le_rfl
  have hd : Disjoint ({x, y} : Finset (Fin n)) {z, w} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton,
      not_or]
    exact ⟨⟨hxz, hxw⟩, hyz, hyw⟩
  exact (prodSqLe_regionOp_brickwork t t' α hxy hxz hyz hxw hyw hzw).symm (by norm_num)
    (symProj_comp_of_comm (hP.proj _) (hP.proj _) (hP.comm hd)) (hP.proj _) (hP.proj _) v

/-! ## The exchange of two sites -/

/-- Conjugation by a unitary keeps the Hilbert–Schmidt norm. -/
theorem norm_vecE_cjι {ι : Type*} [Fintype ι] [DecidableEq ι] (U : UG ι) (X : Matrix ι ι ℂ) :
    ‖vecE (cjι U X)‖ = ‖vecE X‖ := by
  have h : (cjι U X)ᴴ * cjι U X = cjι U (Xᴴ * X) :=
    calc (cjι U X)ᴴ * cjι U X
        = (U : Matrix ι ι ℂ) * Xᴴ * ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) * X * (U : Matrix ι ι ℂ)ᴴ := by
          simp only [cjι, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = cjι U (Xᴴ * X) := by
          rw [conjTranspose_mul_self_of_mem_unitaryGroup U.2, Matrix.mul_one]
          simp only [cjι, Matrix.mul_assoc]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vecE, norm_sq_vecE]
  unfold hsRe
  rw [h, trace_cjι]

/-- **The exchange of two sites**: after the gate `{x, y}` a gate `{x, z}` and a gate `{y, z}` give the same norm. -/
theorem norm_regionOp_exchange {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (v : EuclideanSpace ℂ ((PReg n q t t' × α) × (PReg n q t t' × α))) :
    ‖regionOp t t' α {x, z} (regionOp t t' α {x, y} v)‖ = ‖regionOp t t' α {y, z} (regionOp t t' α {x, y} v)‖ := by
  obtain ⟨X, rfl⟩ := vecE.surjective v
  let e : Edge n := ⟨(x, y), hxy⟩
  let f : Edge n := ⟨(y, z), hyz⟩
  have hf : permEdge (Equiv.swap e.1.1 e.1.2) f = ⟨(x, z), hxz⟩ :=
    Subtype.ext (Prod.ext (Equiv.swap_apply_right x y) (Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm))
  have h1 : regionCE (q := q) t t' α {x, y} = gateCE t t' α e := (gateCE_eq_regionCE_pair α t t' e).symm
  have h2 : regionCE (q := q) t t' α {y, z} = gateCE t t' α f := (gateCE_eq_regionCE_pair α t t' f).symm
  have h3 : regionCE (q := q) t t' α {x, z} = gateCE t t' α (permEdge (Equiv.swap e.1.1 e.1.2) f) := by
    rw [hf]
    exact (gateCE_eq_regionCE_pair α t t' ⟨(x, z), hxz⟩).symm
  rw [regionOp_vecE, regionOp_vecE, regionOp_vecE, h1, h2, h3, gateCE_permEdge, cjι_star_swapW_gateCE, norm_vecE_cjι]

end StrongKDesign

end
