import Designs.Weak.Relative.SecondMoments.Collision.PathSum

/-!
# Average over the chosen sites and over the units

Step 5 of the plan. For a mixture of unit states in which single sites are rare, the total weight of the colourings,
averaged over a uniformly random site in every unit and over the mixture, is at most `K R^(cuts F E) y^|E Δ B|` for every
set `E`, with `2 u y < 1`. The constants depend on `q` only.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ}

/-- A choice of one site in every part. -/
abbrev Choice (P : Finpartition (univ : Finset (Fin n))) : Type := ∀ R : P.parts, (R : Finset (Fin n))

/-- The parts in the order in which their chosen sites occur in `F`. -/
def unitList (F : List (Fin n)) (P : Finpartition (univ : Finset (Fin n))) (s : Choice P) : List (Finset (Fin n)) :=
  F.filterMap fun i => if h : ∃ R : P.parts, (s R : Fin n) = i then some (h.choose : Finset (Fin n)) else none

open Classical in
/-- The weight of all colourings of the units of `P` at the set `B`, averaged over the choice of the sites. -/
def colourWeight (q K : ℝ) (F : List (Fin n)) (P : Finpartition (univ : Finset (Fin n))) (B : Finset (Fin n)) : ℝ :=
  (Fintype.card (Choice P) : ℝ)⁻¹ * ∑ s : Choice P,
    ∑ A : Fin (unitList F P s).length → Bool with (∃ i j, A i ≠ A j) ∧ Agrees B (runs (coloured (unitList F P s) A)),
      K ^ (runs (coloured (unitList F P s) A)).length * q⁻¹ ^ ∑ i, misfits B ((unitList F P s).get i) (A i)

/-- **Average.** `c`, `η`, `y`, `R` depend on `q` and `K` only. -/
theorem exists_average_bound {q K : ℝ} (hq : 2 ≤ q) (hK : 1 ≤ K) :
    ∃ (c : ℕ) (η y R : ℝ), 2 ≤ c ∧ 0 < η ∧ 1 ≤ y ∧ 2 * moveRate q * y < 1 ∧ 1 ≤ R ∧
      ∀ (n : ℕ) (F : List (Fin n)), 2 ≤ n → IsOrder F →
      ∀ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (P : Ω → Finpartition (univ : Finset (Fin n))),
        (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω, ∀ R ∈ (P ω).parts, R.card = 1 ∨ c ≤ R.card ∨ R = univ) →
        (∀ Z : Finset (Fin n), ∑ ω with ∀ z ∈ Z, {z} ∈ (P ω).parts, w ω ≤ η ^ Z.card) →
        ∀ E B : Finset (Fin n), Transient B →
          ∑ ω, w ω * colourWeight q K F (P ω) B ≤ K * R ^ cuts F E * y ^ (symmDiff E B).card := by sorry

end BlockEquilibration.Collision

end
