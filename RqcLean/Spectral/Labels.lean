import RqcLean.Spectral.Alternant

/-!
# Labels `δ + μ` of the spherical functions

Labels are real vectors `α : Fin d → ℝ` (see `RqcLean.Spectral.Alternant`), `δ = staircase d`.

* `emLabel d n m = δ + n e_m` (`m` 1-indexed), `emLabel_eq_shift : emLabel d n m = shift (staircase d) n ⟨m-1,_⟩`;
* `partLabel d μ = δ + μ` for a partition `μ` given as a list (padded by zeros).
-/

open Rqc.Spherical Finset

namespace Rqc

/-! ## Labels -/

/-- the paper's label `δ + n e_m`, `m` 1-indexed (`1 ≤ m ≤ d`) -/
def emLabel (d : ℕ) (n : ℝ) (m : ℕ) : Fin d → ℝ :=
  fun j => staircase d j + if (j : ℕ) + 1 = m then n else 0

/-- `δ + μ` for a partition `μ` given as a list (padded by zeros) -/
def partLabel (d : ℕ) (μ : List ℕ) : Fin d → ℝ :=
  fun j => staircase d j + (μ.getD j 0 : ℝ)

theorem emLabel_eq_shift (d : ℕ) (n : ℝ) (m : ℕ) (hm : 1 ≤ m) (hmd : m ≤ d) :
    emLabel d n m = shift (staircase d) n ⟨m - 1, by omega⟩ := by
  funext j
  simp only [emLabel, shift, Fin.ext_iff]
  congr 1
  apply if_congr _ rfl rfl
  omega

theorem emLabel_apply (d : ℕ) (n : ℝ) (m : ℕ) (j : Fin d) :
    emLabel d n m j = staircase d j + if (j : ℕ) + 1 = m then n else 0 := rfl

end Rqc
