import Designs.Weak.Relative.HigherMoments.OneCopy.GroupStates
import RqcLean.Haar.Weingarten.LieActionCopies
import RqcLean.Haar.Weingarten.SiteCasimir
import RqcLean.Haar.Weingarten.SiteRegions

/-!
# The Casimir operator of a region, on copies with a reference

Shared by the parts C and D of the plan. The unitaries of the register act on operators on `t` copies and a reference
by conjugation with `U^{⊗t} ⊗ 1`. For a set `S` of sites, `regionV q t α S` is the Casimir operator of this action for
the unitaries on `S`, divided by the dimension `q^|S|`. It is a nonnegative operator on the Hilbert space of
operators; it vanishes on the range of the average over `S`, it is at least the degree on `S`, and at most twice the
square of the degree. In contrast to the projections to low degree it can be compared before and after a gate that
leaves `S`.

`copiesAction` (`RqcLean/Haar/Weingarten/LieActionCopies.lean`) is the same action without a reference.

## Main definitions and results

* `refAction n q t α`: the action as a `LieAction`; `regionV q t α S`; `regionVLow q t α S τ`: the spectral projection
  to `regionV ≤ τ`.
* `commute_regionV`, `commute_regionV_regionCE`, `commute_regionVLow_regionCE`: nested or disjoint regions commute.
* `regionVLow_zero`: the range of the average over `S` is the kernel of `regionV S`.
* `regionLow_mul_regionVLow`, `regionVLow_mul_regionLow`: comparison with the degree in both directions.
* `regionV_le_of_subset`: monotone in the region, up to a power of the dimension that is added.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc (hsCLM vecE splitReg)

variable {n : ℕ} (q t : ℕ) (α : Type) [Fintype α] [DecidableEq α]

/-- The space of operators on `t` copies and a reference, with the Hilbert–Schmidt inner product. -/
abbrev OpSpace (n q t : ℕ) (α : Type) [Fintype α] : Type :=
  EuclideanSpace ℂ ((PReg n q t 0 × α) × (PReg n q t 0 × α))

/-- The infinitesimal action of `M` on `t` copies, tensored with the identity on the reference. -/
def copyLie (M : Matrix (Reg n q) (Reg n q) ℂ) : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ :=
  ((lieActι t M).submatrix Prod.fst Prod.fst : Matrix (PReg n q t 0) (PReg n q t 0) ℂ) ⊗ₖ (1 : Matrix α α ℂ)

/-- `X ↦ [M, X]`, where `M` acts infinitesimally on the `t` copies. -/
def copyComm (M : Matrix (Reg n q) (Reg n q) ℂ) :
    Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ →ₗ[ℂ] Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ :=
  LinearMap.mulLeft ℂ (copyLie q t α M) - LinearMap.mulRight ℂ (copyLie q t α M)

variable (n) in
/-- **The action on operators on `t` copies and a reference.** A matrix acts by the commutator with `copyLie`, a unitary
`U` by conjugation with `parRepA t 0 α U`. -/
def refAction : LieAction (Reg n q) (OpSpace n q t α) where
  rho :=
    { toFun := fun M => hsCLM (copyComm q t α M)
      map_add' := by sorry
      map_smul' := by sorry }
  map_lie := by sorry
  map_conjTranspose := by sorry
  map_one := by sorry
  R :=
    { toFun := fun g => ⟨hsCLM (mulConjL (parRepA t 0 α g : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ)),
        hsCLM_mulConjL_mem_unitary (parRepA t 0 α g).2⟩
      map_one' := by sorry
      map_mul' := by sorry }
  continuous_R := continuous_hsCLM_mulConjL (continuous_subtype_val.comp (parRepA t 0 α).continuous_toFun)
  R_conj := by sorry
  rho_eq_zero_of_fixed := by sorry

/-- The Casimir operator of the unitaries on the sites in `S`, divided by the dimension of `S`. -/
def regionV (S : Finset (Fin n)) : OpSpace n q t α →L[ℂ] OpSpace n q t α := (refAction n q t α).V (splitReg S q)

/-- The spectral projection of `regionV` to the eigenvalues at most `τ`. -/
def regionVLow (S : Finset (Fin n)) (τ : ℝ) : OpSpace n q t α →L[ℂ] OpSpace n q t α :=
  cfc (fun x : ℝ => if x ≤ τ then (1 : ℝ) else 0) (regionV q t α S)

variable {q t α}

/-- The squared norm of an operator is the squared norm of the vector. -/
theorem norm_vecE_sq (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : ‖vecE X‖ ^ 2 = hsN X :=
  Rqc.norm_sq_vecE X

/-! ## The operator and its spectral projections -/

theorem regionV_nonneg (S : Finset (Fin n)) : 0 ≤ regionV q t α S := (refAction n q t α).V_nonneg _

theorem isStarProjection_regionVLow (S : Finset (Fin n)) (τ : ℝ) : IsStarProjection (regionVLow q t α S τ) := by
  sorry

/-- Larger thresholds give larger projections. -/
theorem regionVLow_mul_regionVLow (S : Finset (Fin n)) {τ τ' : ℝ} (h : τ ≤ τ') :
    regionVLow q t α S τ * regionVLow q t α S τ' = regionVLow q t α S τ := by
  sorry

theorem commute_regionV {S T : Finset (Fin n)} (h : S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) :
    Commute (regionV q t α S) (regionV q t α T) := by
  sorry

/-- The projections of nested or disjoint regions commute. -/
theorem commute_regionVLow {S T : Finset (Fin n)} (h : S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) (τ τ' : ℝ) :
    Commute (regionVLow q t α S τ) (regionVLow q t α T τ') := by
  sorry

/-- The Casimir operator of `S` commutes with the average over a nested or disjoint region, in particular with the gates
inside `S` or outside `S` (`gateCE_eq_regionCE_pair`). -/
theorem commute_regionV_regionCE {S A : Finset (Fin n)} (h : A ⊆ S ∨ S ⊆ A ∨ Disjoint A S) :
    Commute (regionV q t α S) (hsCLM (regionCE t 0 α A)) := by
  sorry

theorem commute_regionVLow_regionCE {S A : Finset (Fin n)} (h : A ⊆ S ∨ S ⊆ A ∨ Disjoint A S) (τ : ℝ) :
    Commute (regionVLow q t α S τ) (hsCLM (regionCE t 0 α A)) := by
  sorry

/-! ## Comparison with averages, with the degree, and with larger regions -/

/-- The kernel of `regionV S` is the range of the average over `S`. -/
theorem regionVLow_zero (hq : 1 ≤ q) (S : Finset (Fin n)) :
    regionVLow q t α S 0 = hsCLM (regionCE t 0 α S) := by
  sorry

/-- An operator with `regionV S < s + 1` has degree at most `s` on `S`. -/
theorem regionLow_mul_regionVLow (hq : 1 ≤ q) (S : Finset (Fin n)) {s : ℕ} {τ : ℝ} (h : τ < s + 1) :
    hsCLM (regionLow s t S α) * regionVLow q t α S τ = regionVLow q t α S τ := by
  sorry

/-- An operator of degree at most `s` on `S` has `regionV S ≤ 2 s²`. -/
theorem regionVLow_mul_regionLow (hq : 1 ≤ q) (S : Finset (Fin n)) (s : ℕ) :
    regionVLow q t α S (2 * (s : ℝ) ^ 2) * hsCLM (regionLow s t S α) = hsCLM (regionLow s t S α) := by
  sorry

/-- **Growth with the region.** If `S ⊆ T`, then `regionV S ≤ q^(2 |T \ S|) regionV T`. -/
theorem regionV_le_of_subset (hq : 1 ≤ q) {S T : Finset (Fin n)} (h : S ⊆ T) :
    regionV q t α S ≤ ((q : ℝ) ^ (2 * (T \ S).card)) • regionV q t α T := by
  sorry

/-- **The degree of a smaller region is not larger**: if `S ⊆ T` and `regionV T ≤ τ`, then `regionV S ≤ 2 (1 + τ)²`. -/
theorem regionVLow_of_subset (hq : 1 ≤ q) {S T : Finset (Fin n)} (h : S ⊆ T) {τ : ℝ} (hτ : 0 ≤ τ) :
    regionVLow q t α S (2 * (1 + τ) ^ 2) * regionVLow q t α T τ = regionVLow q t α T τ := by
  sorry

end StrongKDesign

end
