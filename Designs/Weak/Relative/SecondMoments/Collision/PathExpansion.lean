import Designs.Weak.Relative.SecondMoments.Collision.Defs

/-!
# Expansion of a unit state along a path

The units of a partition are listed in some order. A colouring of the units has maximal runs of equal colour, `runs`.
`exists_path_expansion`: a unit state minus the Haar density is a combination of the products `blockProd (runs ..)` over
the colourings that are not constant, and a colouring with `k` runs has a coefficient of size at most `2 K^(k-1)`,
`K = (1 + q⁻²)/(1 - q⁻¹)²`.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ} {q : ℝ}

/-- The maximal runs of equal colour, each run with the union of its blocks. -/
def runs : List (Bool × Finset (Fin n)) → List (Bool × Finset (Fin n))
  | [] => []
  | p :: L => match runs L with
    | [] => [p]
    | p' :: L' => if p.1 = p'.1 then (p.1, p.2 ∪ p'.2) :: L' else p :: p' :: L'

/-- The units of the list `U` with the colours `A`. -/
def coloured (U : List (Finset (Fin n))) (A : Fin U.length → Bool) : List (Bool × Finset (Fin n)) :=
  List.ofFn fun i => (A i, U.get i)

/-- The cost per cut in the expansion. -/
def cutCost (q : ℝ) : ℝ := (1 + q⁻¹ ^ 2) / (1 - q⁻¹) ^ 2

theorem exists_path_expansion (hq : 2 ≤ q) (P : Finpartition (univ : Finset (Fin n))) (ζ : Finset (Fin n) → Bool)
    (U : List (Finset (Fin n))) (hU : U.Nodup) (hP : ∀ R, R ∈ U ↔ R ∈ P.parts) (a : Config n)
    (ha : parity a = ∏ R ∈ P.parts, spin (ζ R)) :
    ∃ h : (Fin U.length → Bool) → ℝ, (∀ A, |h A| ≤ 2 * cutCost q ^ ((runs (coloured U A)).length - 1)) ∧
      ∀ x, unitState q P ζ x - haarDensity q a x =
        ∑ A with ∃ i j, A i ≠ A j, h A * blockProd q (runs (coloured U A)) x := by sorry

end BlockEquilibration.Collision

end
