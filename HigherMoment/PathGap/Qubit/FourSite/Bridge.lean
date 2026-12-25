import PathGap.Qubit.FourSite.Statement
import PathGap.Region

/-!
# The twirls of the four-qubit statement as linear maps

* `setTwirl_eq_regionTwirl`: `setTwirl q t S` is `regionTwirl q t S`;
* `fourSiteBound_iff`: `FourSiteBound t` in terms of `regionTwirl` and the Hilbert–Schmidt norm.
-/

open Matrix Rqc

noncomputable section

namespace PathGap

variable {n q : ℕ}

theorem setGate_eq_embedGate (S : Finset (Fin n)) (u : Matrix (↥S → Fin q) (↥S → Fin q) ℂ) :
    setGate S u = embedGate S u := by
  ext x y
  rw [embedGate_apply', mul_ite, mul_one, mul_zero]
  rfl

theorem setTwirl_eq_regionTwirl (q t : ℕ) (S : Finset (Fin n)) (X : Op n q t) :
    setTwirl q t S X = regionTwirl q t S X := by
  unfold setTwirl
  simp only [setGate_eq_embedGate]
  rfl

theorem edgeTwirl_eq_setTwirl (q t : ℕ) (i : Fin (n - 1)) (X : Op n q t) :
    edgeTwirl q t i X = setTwirl q t (edgeSites i) X := by
  rw [setTwirl_eq_regionTwirl, ← edgeTwirlL_eq_regionTwirl, edgeTwirlL_apply]

theorem globalTwirl_eq_setTwirl (q t : ℕ) (X : Op n q t) : globalTwirl q t n X = setTwirl q t Finset.univ X := by
  rw [setTwirl_eq_regionTwirl, ← globalTwirlL_eq_regionTwirl, globalTwirlL_apply]

/-- The four-qubit bound for the linear maps `regionTwirl`. -/
theorem fourSiteBound_iff (t : ℕ) : FourSiteBound t ↔ ∀ X : Op 4 2 t,
    ‖vecE (regionTwirl 2 t {0, 1} (regionTwirl 2 t {1, 2, 3} X) - regionTwirl 2 t Finset.univ X)‖ ^ 2 ≤
      4 / 21 * ‖vecE X‖ ^ 2 := by
  simp only [FourSiteBound, norm_sq_vecE, hsRe, setTwirl_eq_regionTwirl, globalTwirl_eq_setTwirl]

end PathGap

end
