import Designs.Weak.Relative.SecondMoments.Collision.PathExpansion

/-!
# The sum over the colourings of a path of units

Step 4 of the plan. The units `U` are listed in some order and `s i` is a site of the unit `i`. The colourings `A` are
compared with the set `E` through the sites `s i`, and every run of `A` must contain a site where `A` agrees with the set
`B`. The sum is controlled by the number of places where the membership of `s i` in `E` changes, and by the units on
which `E` is not constant or differs from `B` somewhere.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ}

/-- Every run of the colouring has a site where it agrees with `B`. -/
def Agrees (B : Finset (Fin n)) (L : List (Bool × Finset (Fin n))) : Prop := ∀ p ∈ L, ∃ i ∈ p.2, (i ∈ B ↔ p.1 = true)

/-- The number of sites of `R` whose membership in `E` is not the colour `c`. -/
def misfits (E R : Finset (Fin n)) (c : Bool) : ℕ := (R.filter fun i => ¬(i ∈ E ↔ c = true)).card

/-- The factor of a unit `R` with chosen site `s`. -/
def unitFactor (x Y : ℝ) (E B R : Finset (Fin n)) (s : Fin n) : ℝ :=
  if ∀ i ∈ R, (i ∈ E ↔ s ∈ E) ∧ (i ∈ E ↔ i ∈ B) then 1
  else x ^ misfits E R (decide (s ∈ E)) + Y * x ^ misfits E R (!decide (s ∈ E))

open Classical in
theorem path_sum_le {x K : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hK : 1 ≤ K) (E B : Finset (Fin n))
    (U : List (Finset (Fin n))) (s : Fin U.length → Fin n) (hs : ∀ i, s i ∈ U.get i) :
    ∑ A : Fin U.length → Bool with (∃ i j, A i ≠ A j) ∧ Agrees B (runs (coloured U A)),
        K ^ (runs (coloured U A)).length * x ^ ∑ i, misfits E (U.get i) (A i) ≤
      K * (K * (1 + K ^ 2 / (1 - x) ^ 2) ^ 2) ^ cuts (List.ofFn s) E *
        ∏ i, unitFactor x (K ^ 2 / (1 - x) ^ 2) E B (U.get i) (s i) := by sorry

end BlockEquilibration.Collision

end
