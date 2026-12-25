import StrongKDesign.RandomEdge.Chan
import StrongKDesign.Middle.PathFactor
import StrongKDesign.RandomEdge.PackingDefs
import StrongKDesign.Middle.SweepBrickwork
import StrongKDesign.Middle.PathGapSanity

/-!
# Edge counts and constants for i.i.d. random edges

Notation: `E_e = gateCE e`. The static inequalities derived from the tree factorization, and the weak designs with explicit
constants that follow from them, are in `Misc/Designs/StrongKDesign/RandomEdge/Assembly.lean`.

## Main results

* `gateCE_edgeSwap`: `E_{swap e} = E_e`.
* `sum_getElem_eq_sum_count`: `Σ_{i < |B|} f(B_i) = Σ_e count_B(e) f(e)`.
* `pfCpath_pos`, `arbK4_pos`: the constants are positive.
* `randEdgeCpath_eq`: the Statement-file constant `randEdgeCpath` is `pfCpath`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Edge orientation and edge counts -/

theorem edgeSwap_edgeSwap (e : Edge n) : edgeSwap (edgeSwap e) = e := rfl

/-- The gate twirl does not depend on the orientation of the edge. -/
theorem gateCE_edgeSwap (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (e : Edge n) :
    gateCE (q := q) p p' α (edgeSwap e) = gateCE p p' α e :=
  gateCE_eq_of_edgeSym_eq p p' α (by simp [edgeSym, edgeSwap, Sym2.eq_swap])

/-- `Σ_{i < |B|} f(B_i) = Σ_e count_B(e) f(e)`. -/
theorem sum_getElem_eq_sum_count (B : List (Edge n)) (f : Edge n → ℝ) :
    ∑ i : Fin B.length, f B[i] = ∑ e : Edge n, (B.count e : ℝ) * f e := by
  induction B with
  | nil => simp
  | cons a B ih =>
    show ∑ i : Fin (B.length + 1), f (a :: B)[i] = _
    rw [Fin.sum_univ_succ]
    change f a + ∑ i : Fin B.length, f B[i] = _
    rw [ih]
    simp only [List.count_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    simp [beq_iff_eq, ← Subtype.ext_iff]

/-! ## Positivity of the constants -/

theorem pfCpath_pos (hq : 1 ≤ q) {k : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) : 0 < pfCpath q k Δ :=
  mul_pos (lt_of_lt_of_le (by norm_num) (pfKleaf_ge_four hq hΔ)) (by unfold pfGamma; positivity)

theorem arbK4_pos (q k : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) : 0 < arbK4 q k Δ := by
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold arbK4
  have : 0 ≤ (2 * Real.log 4 + 16 * (k : ℝ) * Real.log q) / Δ := by positivity
  linarith

/-! ## The Statement-file constant -/

theorem randEdgeCpath_eq (q k : ℕ) (Δ : ℝ) : randEdgeCpath q k Δ = pfCpath q k Δ := rfl

end StrongKDesign
