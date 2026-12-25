import Designs.KCopies.Step4PairsAreRare.TwoSiteTwirl

/-!
# One gate moves a pair projection across the boundary of a region

`Ω_{ij,A} = latPair α A i j` is the pair projection of the copies `i`, `j` on the sites `A`, and `E_e = gateCE e` the
twirl of one Haar gate on the edge `e`. Write `c₋ = 1/(q² + 1)`, `c₊ = q²/(q² + 1)`.

If `e` has one endpoint `x ∈ A` and the other `y ∉ A`, then `E_e(Ω_{ij,A}) = c₋ Ω_{ij,A∖{x}} + c₊ Ω_{ij,A∪{y}}`.
Proof: `Ω_{ij,A} = Ω_{ij,A∖{x}} Ω_{ij,{x}}` (`latPair_mul_of_disjoint`); the first factor avoids `x` and `y`, so it
commutes with the gates and passes through `E_e` (`gateCE_latPair_mul`); and
`E_e(Ω_{ij,{x}}) = c₋ 1 + c₊ Ω_{ij,{x,y}}` (`gateCE_latPair_singleton`, the `U ⊗ Ū` twirl of two sites).

## Main results

* `gateCE_latPair_cross`, `gateCE_latPair_cross'`: this identity, for the two orientations of the edge (`2 ≤ q`).
* `gateCE_latPair_of_subset`: `E_e` fixes `Ω_{ij,A}` if both endpoints of `e` are in `A` (`2 ≤ q`).
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc hiding Reg UG embedGate

variable {n q r r' : ℕ}

/-! ## Edges that cross the boundary of `A` -/

section Cross

variable (α : Type) [Fintype α] [DecidableEq α]

/-- **Crossing identity for one pair projector.** For an edge `e = (x, y)` with `x ∈ A`, `y ∉ A`:
`E_e(Ω_{ij,A}) = (q² + 1)⁻¹ Ω_{ij,A∖{x}} + q²/(q² + 1) Ω_{ij,A∪{y}}`. -/
theorem gateCE_latPair_cross (hq : 2 ≤ q) (e : Edge n) {A : Finset (Fin n)} (hx : e.1.1 ∈ A) (hy : e.1.2 ∉ A)
    (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    gateCE (q := q) (r + 1) (r' + 1) α e (latPair α A i j) =
      ((q : ℂ) ^ 2 + 1)⁻¹ • latPair α (A.erase e.1.1) i j +
        ((q : ℂ) ^ 2 / ((q : ℂ) ^ 2 + 1)) • latPair α (insert e.1.2 A) i j := by
  have hq1 : 1 ≤ q := by omega
  have hxA : e.1.1 ∉ A.erase e.1.1 := Finset.notMem_erase _ _
  have hyA : e.1.2 ∉ A.erase e.1.1 := fun h => hy (Finset.mem_of_mem_erase h)
  have hsplit : latPair (q := q) α A i j = latPair α (A.erase e.1.1) i j * latPair α {e.1.1} i j := by
    rw [latPair_mul_of_disjoint hq1 (Finset.disjoint_singleton_right.2 hxA), Finset.union_comm,
      Finset.singleton_union, Finset.insert_erase hx]
  have hdis : Disjoint (A.erase e.1.1) {e.1.1, e.1.2} := by
    rw [Finset.disjoint_right]
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hxA
    · exact hyA
  have hunion : A.erase e.1.1 ∪ {e.1.1, e.1.2} = insert e.1.2 A := by
    ext t
    by_cases h : t = e.1.1
    · subst h
      simp [hx]
    · simp [h]
  rw [hsplit, gateCE_latPair_mul α hq1 e hxA hyA, gateCE_latPair_singleton α hq e, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, latPair_mul_of_disjoint hq1 hdis, hunion]

/-- The crossing identity for the other orientation of the edge: `y = e.1.2 ∈ A`, `x = e.1.1 ∉ A`. -/
theorem gateCE_latPair_cross' (hq : 2 ≤ q) (e : Edge n) {A : Finset (Fin n)} (hy : e.1.2 ∈ A) (hx : e.1.1 ∉ A)
    (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    gateCE (q := q) (r + 1) (r' + 1) α e (latPair α A i j) =
      ((q : ℂ) ^ 2 + 1)⁻¹ • latPair α (A.erase e.1.2) i j +
        ((q : ℂ) ^ 2 / ((q : ℂ) ^ 2 + 1)) • latPair α (insert e.1.1 A) i j := by
  rw [← gateCE_revEdge]
  exact gateCE_latPair_cross α hq (revEdge e) hy hx i j

/-- A combination `P⁻¹ Σ_{ij} (a X_{ij} + b Y_{ij}) = a (P⁻¹ Σ X) + b (P⁻¹ Σ Y)`. -/
theorem smul_sum_sum_add {ι κ M : Type*} [Fintype ι] [Fintype κ] [AddCommGroup M] [Module ℂ M] (c a b : ℂ)
    (X Y : ι → κ → M) :
    c • ∑ i, ∑ j, (a • X i j + b • Y i j) = a • (c • ∑ i, ∑ j, X i j) + b • (c • ∑ i, ∑ j, Y i j) := by
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, smul_add]
  rw [smul_comm c a, smul_comm c b]

end Cross

/-! ## Edges inside `A` -/

section NoCross

variable (α : Type) [Fintype α] [DecidableEq α]

/-- `E_e(Ω_{ij,A}) = Ω_{ij,A}` when both endpoints of `e` lie in `A`. -/
theorem gateCE_latPair_of_subset (hq : 2 ≤ q) (e : Edge n) {A : Finset (Fin n)} (hx : e.1.1 ∈ A) (hy : e.1.2 ∈ A)
    (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    gateCE (q := q) (r + 1) (r' + 1) α e (latPair α A i j) = latPair α A i j := by
  have hq1 : 1 ≤ q := by omega
  have hsub : ({e.1.1, e.1.2} : Finset (Fin n)) ⊆ A := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hx
    · exact hy
  have hxC : e.1.1 ∉ A \ {e.1.1, e.1.2} := by simp
  have hyC : e.1.2 ∉ A \ {e.1.1, e.1.2} := by simp
  have hsplit : latPair (q := q) α A i j = latPair α (A \ {e.1.1, e.1.2}) i j * latPair α {e.1.1, e.1.2} i j := by
    rw [latPair_mul_of_disjoint hq1 Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub]
  rw [hsplit, gateCE_latPair_mul α hq1 e hxC hyC, gateCE_latPair_pair α hq e]

end NoCross

end StrongKDesign

end
