import Designs.KCopies.Step2GatesToRegion.VirtualPairs

/-!
# The relative entropy to the gate twirl of a pair of positions of a virtual order

For a virtual order `v : Fin n ≃ Fin n` of the sites (`Designs/Graphs/VirtualPath.lean`) and two positions `i`, `j`
given as natural numbers, `posDrelN v ρ i j` is `D(ρ‖E_{(v i, v j)} ρ)`, the relative entropy of `ρ` to its
twirl over a Haar gate on the pair of sites at the positions `i` and `j`. It is `0` when `i = j` or when a
position is `≥ n`, so it is a total function of `i j : ℕ` and statements can name positions such as
`N + (b + 1) * m - 1` without a proof that they are `< n`.

## Main results

* `posEdgeN`: the pair of sites at two distinct positions `< n`, as an edge.
* `posDrelN`, `posDrelN_of_lt`, `posDrelN_of_not`, `posDrelN_self`, `posDrelN_of_le_left`,
  `posDrelN_of_le_right`: the definition and its values in and out of range.
* `posDrelN_nonneg`: `0 ≤ posDrelN v ρ i j` for a positive definite `ρ` of trace `1`.
* `vEdge_eq_posEdgeN`, **`vEdgeDrel_eq_posDrelN`**: `vEdgeDrel v ρ j = posDrelN v ρ j (j + 1)` for every `j`
  (both sides are `0` when `j + 1 ≥ n`).
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The pair of sites at the distinct positions `i`, `j < n` of the order `v`. -/
def posEdgeN (v : Fin n ≃ Fin n) {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) : Edge n :=
  ⟨(v ⟨i, hi⟩, v ⟨j, hj⟩), fun e => hij (congrArg Fin.val (v.injective e))⟩

/-- The virtual pair at position `j` is the pair of the positions `j`, `j + 1`. -/
theorem vEdge_eq_posEdgeN (v : Fin n ≃ Fin n) (j : ℕ) (hj : j + 1 < n) :
    vEdge v j hj = posEdgeN v (Nat.lt_of_succ_lt hj) hj (Nat.ne_of_lt (Nat.lt_succ_self j)) :=
  Subtype.ext rfl

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- `D(ρ‖E_{(v i, v j)} ρ)` for two positions given as natural numbers; zero if `i = j` or a position is
`≥ n`. -/
def posDrelN (v : Fin n ≃ Fin n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    (i j : ℕ) : ℝ :=
  if h : i < n ∧ j < n ∧ i ≠ j then
    Rqc.Drel ρ (gateCE p p' α (posEdgeN v h.1 h.2.1 h.2.2) ρ)
  else 0

/-- The value at two distinct positions `< n`. -/
theorem posDrelN_of_lt (v : Fin n ≃ Fin n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    posDrelN p p' α v ρ i j = Rqc.Drel ρ (gateCE p p' α (posEdgeN v hi hj hij) ρ) := by
  rw [posDrelN, dite_eq_left ⟨hi, hj, hij⟩]

/-- The value is `0` unless the positions are distinct and `< n`. -/
theorem posDrelN_of_not (v : Fin n ≃ Fin n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    {i j : ℕ} (h : ¬(i < n ∧ j < n ∧ i ≠ j)) : posDrelN p p' α v ρ i j = 0 := by
  rw [posDrelN, dite_eq_right h]

theorem posDrelN_self (v : Fin n ≃ Fin n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    (i : ℕ) : posDrelN p p' α v ρ i i = 0 :=
  posDrelN_of_not p p' α v ρ fun h => h.2.2 rfl

theorem posDrelN_of_le_left (v : Fin n ≃ Fin n)
    (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) {i : ℕ} (hi : n ≤ i) (j : ℕ) :
    posDrelN p p' α v ρ i j = 0 :=
  posDrelN_of_not p p' α v ρ fun h => Nat.not_lt.mpr hi h.1

theorem posDrelN_of_le_right (v : Fin n ≃ Fin n)
    (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (i : ℕ) {j : ℕ} (hj : n ≤ j) :
    posDrelN p p' α v ρ i j = 0 :=
  posDrelN_of_not p p' α v ρ fun h => Nat.not_lt.mpr hj h.2.1

theorem posDrelN_nonneg (v : Fin n ≃ Fin n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1)
    (i j : ℕ) : 0 ≤ posDrelN p p' α v ρ i j := by
  by_cases h : i < n ∧ j < n ∧ i ≠ j
  · rw [posDrelN_of_lt p p' α v ρ h.1 h.2.1 h.2.2]
    have hE := isCondExp_gateCE (q := q) p p' α (posEdgeN v h.1 h.2.1 h.2.2)
    exact Rqc.Drel_nonneg hρ.posSemidef (hE.posDef hρ) htr (by rw [hE.trace]; exact htr)
  · rw [posDrelN_of_not p p' α v ρ h]

/-- The relative entropy of the virtual pair `j` is that of the positions `j`, `j + 1`, for every `j`. -/
theorem vEdgeDrel_eq_posDrelN (v : Fin n ≃ Fin n)
    (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (j : ℕ) :
    vEdgeDrel p p' α v ρ j = posDrelN p p' α v ρ j (j + 1) := by
  by_cases h : j + 1 < n
  · rw [vEdgeDrel, dite_eq_left h, vEdge_eq_posEdgeN v j h, posDrelN_of_lt]
  · rw [vEdgeDrel, dite_eq_right h, posDrelN_of_le_right p p' α v ρ j (Nat.not_lt.mp h)]

end StrongKDesign
