import Designs.KCopies.Step4PairsAreRare.TwoSiteTwirl
import Designs.KCopies.Pairs.IndependentPairs
import Designs.KCopies.Averages.GateRules
import Designs.KCopies.Step4PairsAreRare.OneGate
import Designs.KCopies.Step6DefectShrinks.HellingerDefect

/-!
# One gate twirl on `K_A`, `W_A` and on the two defects

Sector `(r + 1, r' + 1)`, register `PReg n q (r + 1) (r' + 1) × α`. For a set `A` of sites write
`Ω_{ij,A} = latPair α A i j` (the projector onto the normalized maximally entangled vector of the forward copy `i`
and the conjugate copy `j` on the sites of `A`, identity elsewhere), `P = (r + 1)(r' + 1)` and

* `u_A = q^{−2|A|}` (`bellU`),
* `K_A = P⁻¹ Σ_{ij} Ω_{ij,A}` (`bellK`),
* `W_A = K_A + R u_A · 1` (`bellW`, a real parameter `R`),

all three defined in `Designs/KCopies/Pairs/PairWeightOperator.lean`.

`E_e = gateCE e` is the twirl of one Haar gate on the edge `e` (the same unitary on all copies, conjugated on the
conjugate copies), `F_A = latIndepCE A` the independent twirl of `A`. Write `c₋ = 1/(q² + 1)`, `c₊ = q²/(q² + 1)`.

**Crossing identity** (for `Ω_{ij,A}`: `Designs/KCopies/Step4PairsAreRare/OneGate.lean`). If `e` has one
endpoint `x ∈ A` and the other `y ∉ A`, then `E_e(Ω_{ij,A}) = c₋ Ω_{ij,A∖{x}} + c₊ Ω_{ij,A∪{y}}`. Proof:
`Ω_{ij,A} = Ω_{ij,A∖{x}} Ω_{ij,{x}}` (`latPair_mul_of_disjoint`); the first factor avoids `x` and `y`, so it commutes
with the gates and passes through `E_e` (`gateCE_latPair_mul`); and `E_e(Ω_{ij,{x}}) = c₋ 1 + c₊ Ω_{ij,{x,y}}`
(`gateCE_latPair_singleton`, the `U ⊗ Ū` twirl of two sites). Since `c₋ u_{A∖{x}} + c₊ u_{A∪{y}} = u_A`, the same
identity holds for `K_A` and `W_A`.

## Main results

* **`gateCE_bellK_cross`**, `gateCE_bellK_cross'`, **`gateCE_bellW_cross`**, `gateCE_bellW_cross'` (the two
  orientations of the edge): the crossing identity (fact 1), for `2 ≤ q`;
* **`gateCE_bellK_of_mem`**, **`gateCE_bellK_of_not_mem`**, `gateCE_bellW_of_mem`,
  `gateCE_bellW_of_not_mem`: `E_e(K_A) = K_A` and `E_e(W_A) = W_A` when both endpoints of `e` are in `A`
  (`2 ≤ q`) or both are outside `A` (`1 ≤ q`) (fact 4);
* **`bellH_gateCE_le`**, **`bellG_gateCE_le`**: for such an edge and `2 ≤ q`, `h_A(E_e ρ) ≤ h_A(ρ)` for the
  Bell-weighted defect (`Designs/KCopies/Step5OneUnitaryOrTwo/Defect.lean`) and `g_A(E_e ρ) ≤ g_A(ρ)` for the Hellinger
  defect (`HellingerDefect.lean`).
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc hiding Reg UG embedGate

variable {n q r r' : ℕ}

/-! ## The crossing identity -/

section Cross

variable (α : Type) [Fintype α] [DecidableEq α]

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

/-! ## Edges that do not cross the boundary of `A` -/

section NoCross

variable (α : Type) [Fintype α] [DecidableEq α]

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

/-! ## Gates that do not cross the boundary do not increase the defects -/

section DefectH

open scoped ComplexOrder

variable (α : Type) [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

variable {α}

/-- **(3) A gate that does not cross `∂A` does not increase the defect**: if both endpoints of `e` lie in `A`, or
both lie outside `A`, then `h_A(E_e ρ) ≤ h_A(ρ)`. -/
theorem bellH_gateCE_le (hq : 2 ≤ q) {R : ℝ} (hR : 0 ≤ R) (e : Edge n) {A : Finset (Fin n)}
    (he : (e.1.1 ∈ A ∧ e.1.2 ∈ A) ∨ (e.1.1 ∉ A ∧ e.1.2 ∉ A)) {ρ : LatM} (hρ : ρ.PosDef) :
    bellH α R A (gateCE (r + 1) (r' + 1) α e ρ) ≤ bellH α R A ρ := by
  have hq1 : 1 ≤ q := by omega
  have hW : gateCE (q := q) (r + 1) (r' + 1) α e (bellW α R A) = bellW α R A := by
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact gateCE_bellW_of_mem α hq e h1 h2 R
    · exact gateCE_bellW_of_not_mem α hq1 e h1 h2 R
  have hadm : ∀ τ : LatM, τ ∈ bellAdm α A →
      latIndepCE (r + 1) (r' + 1) α A (gateCE (r + 1) (r' + 1) α e τ) = gateCE (r + 1) (r' + 1) α e τ := by
    intro τ hτ
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hfix : gateCE (r + 1) (r' + 1) α e τ = τ := by
        rw [← regionCE_of_mem_bellAdm hτ]
        exact gateCE_regionCE _ _ α e h1 h2 τ
      rw [hfix, hτ.2]
    · have hd : Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) A := by
        rw [Finset.disjoint_left]
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact h1
        · exact h2
      rw [← gateCE_latIndepCE_comm _ _ α e hd, hτ.2]
  exact bellH_groupTwirl_le _ _ hq1 hR hW hadm hρ

end DefectH

section DefectG

open scoped ComplexOrder

variable (α : Type) [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

variable {α}

/-- **`g_A(E_e ρ) ≤ g_A(ρ)`** for an edge `e` with both endpoints in `A` or both outside `A`. -/
theorem bellG_gateCE_le (hq : 2 ≤ q) (e : Edge n) {A : Finset (Fin n)}
    (he : (e.1.1 ∈ A ∧ e.1.2 ∈ A) ∨ (e.1.1 ∉ A ∧ e.1.2 ∉ A)) {ρ : LatM} (hρ : ρ.PosDef) :
    bellG α A (gateCE (r + 1) (r' + 1) α e ρ) ≤ bellG α A ρ := by
  have hq1 : 1 ≤ q := by omega
  have hK : gateCE (q := q) (r + 1) (r' + 1) α e (bellK α A) = bellK α A := by
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact gateCE_bellK_of_mem α hq e h1 h2
    · exact gateCE_bellK_of_not_mem α hq1 e h1 h2
  have hF : ∀ X : LatM, latIndepCE (r + 1) (r' + 1) α A (gateCE (r + 1) (r' + 1) α e X) =
      gateCE (r + 1) (r' + 1) α e (latIndepCE (r + 1) (r' + 1) α A X) := by
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hfix : ∀ X : LatM, gateCE (r + 1) (r' + 1) α e (latIndepCE (r + 1) (r' + 1) α A X) =
          latIndepCE (r + 1) (r' + 1) α A X := fun X => by
        rw [← regionCE_latIndepCE (q := q) (r + 1) (r' + 1) α A X]
        exact gateCE_regionCE _ _ α e h1 h2 _
      intro X
      rw [hfix, (isCondExp_gateCE (q := q) (r + 1) (r' + 1) α e).comp_eq_of_comp_eq
        (isCondExp_latIndepCE (r + 1) (r' + 1) α A) hfix X]
    · have hd : Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) A := by
        rw [Finset.disjoint_left]
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact h1
        · exact h2
      intro X
      exact (gateCE_latIndepCE_comm _ _ α e hd X).symm
  exact bellG_groupTwirl_le _ _ hq1 hK hF hρ

end DefectG

end StrongKDesign

end
