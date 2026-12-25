import Designs.Strong.Relative.Matchings.Count
import Results.Strong.Relative

/-!
# Strong relative-error `k`-designs from random matchings, for many sites

`exists_matchingRelDesign_moment` (`Count.lean`) in the form of `Results/Strong/Relative.lean`, and the values of the moment
`m_k = ∫ |tr u|^k du` of a two-site gate, on which the number of layers depends.

## Main results

* **`matchingRelDesign : MatchingRelDesign`**;
* `gateTraceMoment_two`, `gateTraceMoment_le_pow`, `gateTraceMoment_le_factorial`: `m_2 = 1`, `m_k ≤ q^(2 (k − 2))` and
  `m_k ≤ √(⌊k/2⌋! ⌈k/2⌉!)`;
* `moment_count_le`: `k log q + (1/2) log m_k ≤ 2 (k − 1) log q`.
-/

noncomputable section

namespace StrongKDesign

open ApproxDesign (IsStrongRelativeDesign scheduleLaw)

/-- **Strong relative-error `k`-designs from random matchings, for many sites.** -/
theorem matchingRelDesign : MatchingRelDesign := fun _ _ hq hr hr1 => exists_matchingRelDesign_moment hq hr hr1

/-! ## The moment of a two-site gate -/

/-- `m_2 = 1`. -/
theorem gateTraceMoment_two {q : ℕ} (hq : 1 ≤ q) : gateTraceMoment q 2 = 1 := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  exact integral_norm_trace_sq (Fin q × Fin q)

/-- `m_k ≤ q^(2 (k − 2))` for `k ≥ 2`. -/
theorem gateTraceMoment_le_pow {q k : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k) :
    gateTraceMoment q k ≤ (q : ℝ) ^ (2 * (k - 2)) := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  refine (integral_norm_trace_pow_le_card (Fin q × Fin q) hk).trans (le_of_eq ?_)
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq, ← pow_mul]

/-- `m_k ≤ √(⌊k/2⌋! ⌈k/2⌉!)`, for every `q`. -/
theorem gateTraceMoment_le_factorial (q k : ℕ) :
    gateTraceMoment q k ≤ √((k / 2).factorial * ((k + 1) / 2).factorial) :=
  integral_norm_trace_pow_le_factorial (Fin q × Fin q) k

/-- `m_k ≥ 1` for `k ≥ 2`. -/
theorem one_le_gateTraceMoment {q k : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k) : 1 ≤ gateTraceMoment q k := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  exact one_le_integral_norm_trace_pow (Fin q × Fin q) hk

/-- The count of `MatchingRelDesign` per site: `k log q + (1/2) log m_k ≤ 2 (k − 1) log q` for `k ≥ 2`. -/
theorem moment_count_le {q k : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k) :
    k * Real.log q + 1 / 2 * Real.log (gateTraceMoment q k) ≤ 2 * ((k : ℝ) - 1) * Real.log q := by
  have h := Real.log_le_log (one_pos.trans_le (one_le_gateTraceMoment hq hk)) (gateTraceMoment_le_pow hq hk)
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_sub hk] at h
  push_cast at h
  linarith only [h]

end StrongKDesign

end
