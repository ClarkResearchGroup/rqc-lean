import RqcLean.Haar.GroupTwirl
import RqcLean.Haar.TensorPower
import PathGap.Statement

/-!
# The edge and global twirls are Hilbert–Schmidt projections

`edgeTwirl q t i` and `globalTwirl q t n` of `PathGap/Statement.lean` are twirls over unitary representations: of
`u ↦ (gateAt i u)^{⊗t}` and of `U ↦ U^{⊗t}`.

## Main results

* `gateAt_mul`, `gateAt_one`, `conjTranspose_gateAt`, `continuous_gateAt`, `gateRep i`: `u ↦ gateAt i u` is a continuous
  homomorphism of unitary groups;
* `edgeTwirlL`, `globalTwirlL`: the twirls as linear maps (`edgeTwirlL_apply`, `globalTwirlL_apply`);
* **`isHSProjection_edgeTwirlL`**, **`isHSProjection_globalTwirlL`**;
* `edgeTwirl_globalTwirl`, `globalTwirl_edgeTwirl`: both compositions of an edge twirl with the global twirl are the
  global twirl.
-/

open Matrix MeasureTheory Rqc

noncomputable section

namespace PathGap

/-! ## Gates -/

variable {n q : ℕ} (i : Fin (n - 1))

theorem siteL_ne_siteR : siteL i ≠ siteR i := by
  simp [siteL, siteR, Fin.ext_iff]

/-- The basis state `x` with the values on the sites `i, i + 1` replaced by `a`. -/
def updEdge (x : Reg n q) (a : Fin q × Fin q) : Reg n q :=
  Function.update (Function.update x (siteL i) a.1) (siteR i) a.2

@[simp] theorem updEdge_siteL (x : Reg n q) (a : Fin q × Fin q) : updEdge i x a (siteL i) = a.1 := by
  simp [updEdge, siteL_ne_siteR i]

@[simp] theorem updEdge_siteR (x : Reg n q) (a : Fin q × Fin q) : updEdge i x a (siteR i) = a.2 := by
  simp [updEdge]

theorem updEdge_off (x : Reg n q) (a : Fin q × Fin q) {k : Fin n} (hL : k ≠ siteL i) (hR : k ≠ siteR i) :
    updEdge i x a k = x k := by
  simp [updEdge, hL, hR]

theorem updEdge_eq {x y : Reg n q} (h : ∀ k, k ≠ siteL i → k ≠ siteR i → x k = y k) :
    updEdge i x (y (siteL i), y (siteR i)) = y := by
  funext k
  by_cases hL : k = siteL i
  · subst hL; simp
  by_cases hR : k = siteR i
  · subst hR; simp
  rw [updEdge_off i x _ hL hR, h k hL hR]

/-- A sum over the basis states that agree with `x` off the edge is a sum over the values on the edge. -/
theorem sum_agree_off_edge (x : Reg n q) (g : Reg n q → ℂ) :
    ∑ z, (if ∀ k, k ≠ siteL i → k ≠ siteR i → x k = z k then g z else 0) = ∑ a, g (updEdge i x a) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun z => (z (siteL i), z (siteR i))) (updEdge i x) (by simp) ?_ ?_ (by simp) ?_
  · intro a _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro k hL hR
    rw [updEdge_off i x a hL hR]
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    exact updEdge_eq i hz
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [updEdge_eq i hz]

theorem gateAt_mul (A B : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    gateAt (n := n) i (A * B) = gateAt i A * gateAt i B := by
  ext x y
  have h : ∀ a, (∀ k, k ≠ siteL i → k ≠ siteR i → updEdge i x a k = y k) ↔
      (∀ k, k ≠ siteL i → k ≠ siteR i → x k = y k) := fun a =>
    forall_congr' fun k => imp_congr_right fun hL => imp_congr_right fun hR => by rw [updEdge_off i x a hL hR]
  rw [Matrix.mul_apply]
  simp only [gateAt, Matrix.of_apply, ite_mul, zero_mul]
  rw [sum_agree_off_edge i x]
  simp only [h, updEdge_siteL, updEdge_siteR, mul_ite, mul_zero]
  rw [Finset.sum_ite_irrel, Finset.sum_const_zero, Matrix.mul_apply]

theorem gateAt_one : gateAt i (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) = (1 : Matrix (Reg n q) (Reg n q) ℂ) := by
  ext x y
  simp only [gateAt, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases h : ∀ k, k ≠ siteL i → k ≠ siteR i → x k = y k
    · have h2 : ¬ (x (siteL i), x (siteR i)) = (y (siteL i), y (siteR i)) := fun h2 => hxy (by
        rw [← updEdge_eq i h, ← h2, updEdge_eq i fun _ _ _ => rfl])
      simp [h2, hxy]
    · simp [h, hxy]

theorem conjTranspose_gateAt (A : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    (gateAt (n := n) i A)ᴴ = gateAt i Aᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, gateAt, Matrix.of_apply, eq_comm (a := y _), apply_ite star, star_zero]

theorem gateAt_mem_unitaryGroup (u : UG (Fin q × Fin q)) :
    gateAt (n := n) i (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) ∈ Matrix.unitaryGroup (Reg n q) ℂ := by
  rw [mem_unitaryGroup_iff_conjTranspose_mul, conjTranspose_gateAt, ← gateAt_mul,
    conjTranspose_mul_self_of_mem_unitaryGroup u.2, gateAt_one]

theorem continuous_gateAt :
    Continuous fun u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ => gateAt (n := n) i u := by
  refine continuous_matrix fun x y => ?_
  simp only [gateAt, Matrix.of_apply]
  exact Continuous.if_const _ (continuous_id.matrix_elem _ _) continuous_const

/-- `u ↦ gateAt i u` as a continuous homomorphism of unitary groups. -/
def gateRep : UG (Fin q × Fin q) →ₜ* UG (Reg n q) where
  toFun u := ⟨gateAt i (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ), gateAt_mem_unitaryGroup i u⟩
  map_one' := Subtype.ext (gateAt_one i)
  map_mul' u v := Subtype.ext (gateAt_mul i (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) v)
  continuous_toFun := ((continuous_gateAt i).comp continuous_subtype_val).subtype_mk _

@[simp] theorem coe_gateRep (u : UG (Fin q × Fin q)) :
    (gateRep i u : Matrix (Reg n q) (Reg n q) ℂ) = gateAt i (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) := rfl

/-! ## The twirls as linear maps -/

/-- The edge twirl as a linear map: the twirl over `u ↦ (gateAt i u)^{⊗t}`. -/
def edgeTwirlL (q t : ℕ) {n : ℕ} (i : Fin (n - 1)) : Op n q t →ₗ[ℂ] Op n q t :=
  groupTwirl (haarι (Fin q × Fin q)) ((tpowRepι t (Reg n q)).comp (gateRep i))

/-- The global twirl as a linear map: the twirl over `U ↦ U^{⊗t}`. -/
def globalTwirlL (q t n : ℕ) : Op n q t →ₗ[ℂ] Op n q t :=
  groupTwirl (haarι (Reg n q)) (tpowRepι t (Reg n q))

theorem edgeTwirlL_apply (q t : ℕ) {n : ℕ} (i : Fin (n - 1)) (X : Op n q t) :
    edgeTwirlL q t i X = edgeTwirl q t i X := rfl

theorem globalTwirlL_apply (q t n : ℕ) (X : Op n q t) : globalTwirlL q t n X = globalTwirl q t n X := rfl

theorem isHSProjection_edgeTwirlL (q t : ℕ) {n : ℕ} (i : Fin (n - 1)) : IsHSProjection (edgeTwirlL q t i) :=
  isHSProjection_groupTwirl _ _

theorem isHSProjection_globalTwirlL (q t n : ℕ) : IsHSProjection (globalTwirlL q t n) := isHSProjection_groupTwirl _ _

/-- The edge twirl fixes the range of the global twirl. -/
theorem edgeTwirl_globalTwirl (q t : ℕ) {n : ℕ} (i : Fin (n - 1)) (X : Op n q t) :
    edgeTwirl q t i (globalTwirl q t n X) = globalTwirl q t n X := by
  have h : InRepCommutant ((tpowRepι t (Reg n q)).comp (gateRep i)) (globalTwirlL q t n X) := fun u =>
    inRepCommutant_groupTwirl (haarι (Reg n q)) (tpowRepι t (Reg n q)) X (gateRep i u)
  rw [← globalTwirlL_apply, ← edgeTwirlL_apply]
  exact groupTwirl_of_inRepCommutant (haarι (Fin q × Fin q)) h

/-- The global twirl absorbs the edge twirl. -/
theorem globalTwirl_edgeTwirl (q t : ℕ) {n : ℕ} (i : Fin (n - 1)) (X : Op n q t) :
    globalTwirl q t n (edgeTwirl q t i X) = globalTwirl q t n X :=
  (isHSProjection_edgeTwirlL q t i).comp_eq_of_comp_eq (isHSProjection_globalTwirlL q t n)
    (edgeTwirl_globalTwirl q t i) X

end PathGap

end
