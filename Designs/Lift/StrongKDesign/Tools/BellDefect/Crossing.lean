import StrongKDesign.Tools.BellDefect.GateReduce
import StrongKDesign.Graph.Cells.CellTwirl
import StrongKDesign.Middle.SweepBrickwork

/-!
# The Bell defect `K_A` and the crossing identity for one gate twirl

Sector `(r + 1, r' + 1)`, register `PReg n q (r + 1) (r' + 1) × α`. For a set `A` of sites write
`Ω_{ij,A} = latPair α A i j` (the projector onto the normalized maximally entangled vector of the forward copy `i`
and the conjugate copy `j` on the sites of `A`, identity elsewhere), `P = (r + 1)(r' + 1)` and

* `u_A = q^{−2|A|}` (`bellU`),
* `K_A = P⁻¹ Σ_{ij} Ω_{ij,A}` (`bellK`),
* `W_A = K_A + R u_A · 1` (`bellW`, a real parameter `R`).

`E_e = gateCE e` is the twirl of one Haar gate on the edge `e` (the same unitary on all copies, conjugated on the
conjugate copies), `F_A = latIndepCE A` the independent twirl of `A`. Write `c₋ = 1/(q² + 1)`, `c₊ = q²/(q² + 1)`.

**Crossing identity.** If `e` has one endpoint `x ∈ A` and the other `y ∉ A`, then
`E_e(Ω_{ij,A}) = c₋ Ω_{ij,A∖{x}} + c₊ Ω_{ij,A∪{y}}`. Proof: `Ω_{ij,A} = Ω_{ij,A∖{x}} Ω_{ij,{x}}`
(`latPair_mul_of_disjoint`); the first factor avoids `x` and `y`, so it commutes with the gates and passes through
`E_e` (`gateCE_latPair_mul`); and `E_e(Ω_{ij,{x}}) = c₋ 1 + c₊ Ω_{ij,{x,y}}` (`gateCE_latPair_singleton`, the
`U ⊗ Ū` twirl of two sites). Since `c₋ u_{A∖{x}} + c₊ u_{A∪{y}} = u_A`, the same identity holds for `K_A` and `W_A`.

## Main definitions

* `bellU q A`, `bellK α A`, `bellW α R A`.

## Main results

* **`gateCE_latPair_cross`**, `gateCE_latPair_cross'` (the two orientations of the edge),
  **`gateCE_bellK_cross`**, `gateCE_bellK_cross'`, **`gateCE_bellW_cross`**, `gateCE_bellW_cross'`: the crossing
  identity (fact 1), for `2 ≤ q`;
* **`latIndepCE_bellK`**: `F_A(K_A) = u_A · 1` (fact 2), for `1 ≤ q`;
* `gateCE_latPair_of_subset`, **`gateCE_bellK_of_mem`**, **`gateCE_bellK_of_not_mem`**, `gateCE_bellW_of_mem`,
  `gateCE_bellW_of_not_mem`: `E_e(K_A) = K_A` and `E_e(W_A) = W_A` when both endpoints of `e` are in `A`
  (`2 ≤ q`) or both are outside `A` (`1 ≤ q`) (fact 4).
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc hiding Reg UG embedGate

variable {n q r r' : ℕ}

/-! ## Definitions -/

section Defs

/-- `u_A = q^{−2|A|}`. -/
def bellU (q : ℕ) (A : Finset (Fin n)) : ℝ := (((q : ℝ) ^ A.card) ^ 2)⁻¹

variable (α : Type) [Fintype α] [DecidableEq α]

/-- **The Bell defect** `K_A = ((r + 1)(r' + 1))⁻¹ Σ_{ij} Ω_{ij,A}`. -/
def bellK (A : Finset (Fin n)) :
    Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ :=
  ((((r + 1) * (r' + 1) : ℕ) : ℂ))⁻¹ • ∑ i, ∑ j, latPair α A i j

/-- `W_A = K_A + R u_A · 1`. -/
def bellW (R : ℝ) (A : Finset (Fin n)) :
    Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ :=
  bellK α A + ((R * bellU q A : ℝ) : ℂ) • 1

end Defs

/-! ## The crossing identity -/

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

/-- **Crossing identity for the Bell defect** (fact 1): for `e = (x, y)` with `x ∈ A`, `y ∉ A`,
`E_e(K_A) = (q² + 1)⁻¹ K_{A∖{x}} + q²/(q² + 1) K_{A∪{y}}`. -/
theorem gateCE_bellK_cross (hq : 2 ≤ q) (e : Edge n) {A : Finset (Fin n)} (hx : e.1.1 ∈ A) (hy : e.1.2 ∉ A) :
    gateCE (q := q) (r + 1) (r' + 1) α e (bellK α A) =
      ((q : ℂ) ^ 2 + 1)⁻¹ • bellK α (A.erase e.1.1) + ((q : ℂ) ^ 2 / ((q : ℂ) ^ 2 + 1)) • bellK α (insert e.1.2 A) := by
  simp only [bellK, map_smul, map_sum, gateCE_latPair_cross α hq e hx hy]
  exact smul_sum_sum_add _ _ _ _ _

/-- `gateCE_bellK_cross` for the other orientation of the edge. -/
theorem gateCE_bellK_cross' (hq : 2 ≤ q) (e : Edge n) {A : Finset (Fin n)} (hy : e.1.2 ∈ A) (hx : e.1.1 ∉ A) :
    gateCE (q := q) (r + 1) (r' + 1) α e (bellK α A) =
      ((q : ℂ) ^ 2 + 1)⁻¹ • bellK α (A.erase e.1.2) + ((q : ℂ) ^ 2 / ((q : ℂ) ^ 2 + 1)) • bellK α (insert e.1.1 A) := by
  rw [← gateCE_revEdge]
  exact gateCE_bellK_cross α hq (revEdge e) hy hx

/-- `c₋ u_{A∖{x}} + c₊ u_{A∪{y}} = u_A` for `x ∈ A`, `y ∉ A`. -/
theorem bellU_cross (hq : 1 ≤ q) {A : Finset (Fin n)} {x y : Fin n} (hx : x ∈ A) (hy : y ∉ A) :
    ((q : ℂ) ^ 2 + 1)⁻¹ * (bellU q (A.erase x) : ℂ) + ((q : ℂ) ^ 2 / ((q : ℂ) ^ 2 + 1)) * (bellU q (insert y A) : ℂ) =
      (bellU q A : ℂ) := by
  have hA : A.card = (A.erase x).card + 1 := (Finset.card_erase_add_one hx).symm
  have hI : (insert y A).card = (A.erase x).card + 2 := by
    rw [Finset.card_insert_of_notMem hy, hA]
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hq1 : (q : ℂ) ^ 2 + 1 ≠ 0 := by
    have : ((q ^ 2 + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show q ^ 2 + 1 ≠ 0 by omega)
    exact_mod_cast this
  simp only [bellU]
  push_cast
  rw [hA, hI]
  field_simp
  ring

/-- **Crossing identity for `W_A`** (fact 1): for `e = (x, y)` with `x ∈ A`, `y ∉ A`,
`E_e(W_A) = (q² + 1)⁻¹ W_{A∖{x}} + q²/(q² + 1) W_{A∪{y}}`. -/
theorem gateCE_bellW_cross (hq : 2 ≤ q) (e : Edge n) {A : Finset (Fin n)} (hx : e.1.1 ∈ A) (hy : e.1.2 ∉ A)
    (R : ℝ) :
    gateCE (q := q) (r + 1) (r' + 1) α e (bellW α R A) =
      ((q : ℂ) ^ 2 + 1)⁻¹ • bellW α R (A.erase e.1.1) +
        ((q : ℂ) ^ 2 / ((q : ℂ) ^ 2 + 1)) • bellW α R (insert e.1.2 A) := by
  have hu := bellU_cross (show 1 ≤ q by omega) hx hy
  have hR : ((R * bellU q A : ℝ) : ℂ) = ((q : ℂ) ^ 2 + 1)⁻¹ * ((R * bellU q (A.erase e.1.1) : ℝ) : ℂ) +
      ((q : ℂ) ^ 2 / ((q : ℂ) ^ 2 + 1)) * ((R * bellU q (insert e.1.2 A) : ℝ) : ℂ) := by
    push_cast
    rw [← hu]
    ring
  simp only [bellW, map_add, map_smul, gateCE_bellK_cross α hq e hx hy, (isCondExp_gateCE _ _ α e).map_one, hR]
  module

/-- `gateCE_bellW_cross` for the other orientation of the edge. -/
theorem gateCE_bellW_cross' (hq : 2 ≤ q) (e : Edge n) {A : Finset (Fin n)} (hy : e.1.2 ∈ A) (hx : e.1.1 ∉ A)
    (R : ℝ) :
    gateCE (q := q) (r + 1) (r' + 1) α e (bellW α R A) =
      ((q : ℂ) ^ 2 + 1)⁻¹ • bellW α R (A.erase e.1.2) +
        ((q : ℂ) ^ 2 / ((q : ℂ) ^ 2 + 1)) • bellW α R (insert e.1.1 A) := by
  rw [← gateCE_revEdge]
  exact gateCE_bellW_cross α hq (revEdge e) hy hx R

end Cross

/-! ## The independent twirl of `K_A` -/

section Indep

variable (α : Type) [Fintype α] [DecidableEq α]

/-- **`F_A(K_A) = u_A · 1`** (fact 2). -/
theorem latIndepCE_bellK (hq : 1 ≤ q) (A : Finset (Fin n)) :
    latIndepCE (q := q) (r + 1) (r' + 1) α A (bellK α A) = (bellU q A : ℂ) • 1 := by
  have hP : ((((r + 1) * (r' + 1) : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (show (r + 1) * (r' + 1) ≠ 0 by positivity)
  rw [bellK, map_smul, latIndepCE_sum_latPair hq A, smul_smul, bellU]
  congr 1
  push_cast
  field_simp

end Indep

/-! ## Edges that do not cross the boundary of `A` -/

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

/-- **`E_e(K_A) = K_A` when both endpoints of `e` lie in `A`** (fact 4). -/
theorem gateCE_bellK_of_mem (hq : 2 ≤ q) (e : Edge n) {A : Finset (Fin n)} (hx : e.1.1 ∈ A) (hy : e.1.2 ∈ A) :
    gateCE (q := q) (r + 1) (r' + 1) α e (bellK α A) = bellK α A := by
  simp only [bellK, map_smul, map_sum, gateCE_latPair_of_subset α hq e hx hy]

/-- **`E_e(K_A) = K_A` when both endpoints of `e` lie outside `A`** (fact 4). -/
theorem gateCE_bellK_of_not_mem (hq : 1 ≤ q) (e : Edge n) {A : Finset (Fin n)} (hx : e.1.1 ∉ A)
    (hy : e.1.2 ∉ A) :
    gateCE (q := q) (r + 1) (r' + 1) α e (bellK α A) = bellK α A := by
  simp only [bellK, map_smul, map_sum, gateCE_latPair_of_not_mem α hq e hx hy]

/-- `E_e(W_A) = W_A` when both endpoints of `e` lie in `A`. -/
theorem gateCE_bellW_of_mem (hq : 2 ≤ q) (e : Edge n) {A : Finset (Fin n)} (hx : e.1.1 ∈ A) (hy : e.1.2 ∈ A)
    (R : ℝ) : gateCE (q := q) (r + 1) (r' + 1) α e (bellW α R A) = bellW α R A := by
  rw [bellW, map_add, map_smul, gateCE_bellK_of_mem α hq e hx hy, (isCondExp_gateCE _ _ α e).map_one]

/-- `E_e(W_A) = W_A` when both endpoints of `e` lie outside `A`. -/
theorem gateCE_bellW_of_not_mem (hq : 1 ≤ q) (e : Edge n) {A : Finset (Fin n)} (hx : e.1.1 ∉ A)
    (hy : e.1.2 ∉ A) (R : ℝ) : gateCE (q := q) (r + 1) (r' + 1) α e (bellW α R A) = bellW α R A := by
  rw [bellW, map_add, map_smul, gateCE_bellK_of_not_mem α hq e hx hy, (isCondExp_gateCE _ _ α e).map_one]

end NoCross

end StrongKDesign

end
