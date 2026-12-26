import PathGap.Sector.QuarticWeights
import PathGap.Sector.GramDefs

/-!
# The fourth-order bounds

Let `v` be a unit vector in a representation of the matrices on `ℂ^α ⊗ ℂ^β`, `a = |α|`, `n = |β| ≥ 4`, that is
killed by the matrices `B ⊗ 1` and `1 ⊗ Y` and is an eigenvector of the Casimir operator with eigenvalue `L`. The two
weights `tS = R.weightS v` and `tA = R.weightA v` of its second moments satisfy `tS + tA ≤ boundOne a n L` and
`(n/4 − 1) tS + (n/4 + 1) tA ≤ (n/4) boundOne a n L − a L`, with `boundOne a n L = L² + (3/2) a n L`.

* `quartic_arith`: the scalar inequalities;
* `quarticBounds`: the theorem.
-/

open Matrix Kronecker

noncomputable section

namespace PathGap

/-- The scalar inequalities behind the fourth-order bounds. Here `S` is the total of the second moments, `D` the
expectation of the swap and `u` the squared norm of the doubly antisymmetric part. -/
theorem quartic_arith {a n L S D u tS tA : ℝ} (hn : 4 ≤ n) (hu : 0 ≤ u)
    (hS : u = (L ^ 2 - S) / 2 + 3 / 4 * (a * n) * L) (hD : a * L - n / 2 * u ≤ D)
    (h₁ : tS ≤ (S + 1 * D) / 2) (h₂ : tA ≤ (S + -1 * D) / 2) :
    tS + tA ≤ boundOne a n L ∧
      (n / 4 - 1) * tS + (n / 4 + 1) * tA ≤ n / 4 * boundOne a n L - a * L := by
  have hSe : S = L ^ 2 + 3 / 2 * (a * n) * L - 2 * u := by linarith
  have k₁ := mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ n / 4 - 1)
  have k₂ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ n / 4 + 1)
  have k₃ : (n / 4 - 1) * ((S + 1 * D) / 2) + (n / 4 + 1) * ((S + -1 * D) / 2)
      = n / 4 * (L ^ 2 + 3 / 2 * (a * n) * L) - n / 2 * u - D := by
    rw [hSe]; ring
  rw [boundOne]
  constructor <;> linarith

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The fourth-order bounds for the weights `R.weightS v` (symmetric) and `R.weightA v` (antisymmetric). The hypotheses
are: `v` is a unit vector (`hv`), it is killed by the matrices `B ⊗ 1` (`hA`) and `1 ⊗ Y` (`hB`), it is an eigenvector
of the Casimir operator with eigenvalue `L` (`hL`), and `|β| ≥ 4` (`hβ`). -/
theorem quarticBounds (hβ : 4 ≤ Fintype.card β) (R : LieRep (α × β) W) {v : W} {L : ℝ}
    (hv : ‖v‖ = 1) (hA : ∀ B : Matrix α α ℂ, R.ρ (B ⊗ₖ (1 : Matrix β β ℂ)) v = 0)
    (hB : ∀ Y : Matrix β β ℂ, R.ρ ((1 : Matrix α α ℂ) ⊗ₖ Y) v = 0) (hL : R.casimir v = (L : ℂ) • v) :
    QuarticBounds (Fintype.card α) (Fintype.card β) L (R.weightS v) (R.weightA v) := by
  rw [← R.weight_one, ← R.weight_neg_one]
  have h := R.unitFamily hv hA hB hL
  have hn : (4 : ℝ) ≤ Fintype.card β := by exact_mod_cast hβ
  have : Nonempty β := Fintype.card_pos_iff.1 (by omega)
  have hu : 0 ≤ sum8 (fun a b c e j k l m => ‖quad R.unit v a b c e j k l m‖ ^ 2) := by
    unfold sum8
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => Finset.sum_nonneg
      fun e _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
      Finset.sum_nonneg fun m _ => sq_nonneg _
  obtain ⟨b1, b2⟩ := quartic_arith hn hu h.sum_sq_quad h.swap_ge_quad
    (R.weight_le h hB (ε := 1) (Or.inl rfl) (by omega)) (R.weight_le h hB (ε := -1) (Or.inr rfl) (by omega))
  exact ⟨b1, b2⟩

end PathGap

end
