import StrongKDesign.RandomEdge.AllToAllStatement

/-!
# The uniform weight on ordered pairs

* `sum_unifW`: the uniform weights `unifW n e = 1/(n(n − 1))` sum to `1` over the ordered pairs of distinct sites.
* `chan_card_edge`: the number of ordered pairs is `n(n − 1)`.

The averaged channel of i.i.d. gates drawn from any weight is in `StrongKDesign/RandomEdge/Chan.lean`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

private theorem chan_card_edge (n : ℕ) : Fintype.card (Edge n) = n * (n - 1) := by
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter (fun e : Fin n × Fin n => e.1 ≠ e.2)) = (Finset.univ : Finset (Fin n)).offDiag := by
    ext ⟨a, b⟩; simp [Finset.mem_offDiag]
  rw [this, Finset.offDiag_card]
  simp [Nat.mul_sub]

theorem sum_unifW (hn : 2 ≤ n) : ∑ e : Edge n, unifW n e = 1 := by
  unfold unifW
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  rw [Finset.sum_const, Finset.card_univ, chan_card_edge, nsmul_eq_mul]
  have : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * (n - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; simp
  rw [this]
  field_simp

end StrongKDesign
