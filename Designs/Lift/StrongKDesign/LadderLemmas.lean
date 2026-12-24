import StrongKDesign.Recursion
import StrongKDesign.Hyp
import StrongKDesign.LadderStatement
import StrongKDesign.MiddleConst

/-!
# The accuracy ladder in closed form, and segments as gate lists

General lemmas of the strong `k`-design interval induction, used by every architecture. The ladder
`ladder κ ε j` (`StrongKDesign/Recursion.lean`) has the closed form `κ (ε/κ)^(2^j)` (`ladder_eq`), so the constants of
`StrongKDesign/LadderStatement.lean` are `kEpsTwo κ ε k = ladder κ ε (k − 2)` and
`kTheta κ ε k = ladder κ ε (k − 3) / 2`.

## Main results

* `ladder_eq`, `kEpsTwo_eq`, `kTheta_eq`: the closed form of the ladder.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## Segments as gate lists -/

section Segments

variable {n q : ℕ}

theorem mErrLe_mono {a : ℕ} {S : Fin a → Edge n} {ε ε' : ℝ} (h : MErrLe (q := q) S ε) (hε : ε ≤ ε') :
    MErrLe (q := q) S ε' :=
  ⟨fun α Ω _ _ _ t => (h.1 α Ω t).trans hε, fun α Ω _ _ _ t => (h.2 α Ω t).trans hε⟩

end Segments

/-! ## The accuracy ladder -/

/-- The closed form of the accuracy ladder: `ladder κ ε j = κ (ε/κ)^(2^j)`. -/
theorem ladder_eq {κ : ℝ} (hκ : κ ≠ 0) (ε : ℝ) (j : ℕ) : ladder κ ε j = κ * (ε / κ) ^ 2 ^ j := by
  induction j with
  | zero => simp only [ladder_zero, pow_zero, pow_one]; field_simp
  | succ j ih =>
    rw [ladder_succ, ih, pow_succ 2 j, pow_mul]
    field_simp

theorem kEpsTwo_eq {κ : ℝ} (hκ : κ ≠ 0) (ε : ℝ) (k : ℕ) : kEpsTwo κ ε k = ladder κ ε (k - 2) :=
  (ladder_eq hκ ε _).symm

theorem kTheta_eq {κ : ℝ} (hκ : κ ≠ 0) (ε : ℝ) (k : ℕ) : kTheta κ ε k = ladder κ ε (k - 3) / 2 := by
  rw [kTheta, ladder_eq hκ]

theorem kTheta_pos {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (k : ℕ) : 0 < kTheta κ ε k := by
  unfold kTheta
  have : 0 < ε / κ := div_pos hε hκ
  positivity

end StrongKDesign

end
