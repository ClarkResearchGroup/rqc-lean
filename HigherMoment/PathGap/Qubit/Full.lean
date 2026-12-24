import PathGap.Qubit.FiniteForms.SevenEight
import PathGap.Qubit.FourMoments
import PathGap.Qubit.Main
import PathGap.Qubit.PairDataFive
import PathGap.Qubit.PairDataFour
import PathGap.Qubit.PairDataSix
import PathGap.Qubit.ShortChains
import PathGap.Qubit.ThreeSite
import PathGap.Qubit.ThreeSiteWitness

/-!
# Qubits: the brickwork norm and the gap of the path Hamiltonian at every order and every length

The results are due to Z. Dong and X. Fan, arXiv:2609.40164.

## Main results

* **`qubitBrickworkTheorem`**: for `q = 2`, `t ≥ 2` and `n ≥ 2`, the smallest `c ≥ 0` with `‖E_even E_odd − G‖ ≤ c` is
  `qubitCos n t`, that is `(4/5) cos (π / n)`, except that it is `1/2` for `n = 3` and `t ≥ 4`;
* **`qubitGapTheorem`**: for `q = 2`, `t ≥ 2` and `n ≥ 2`, the gap of the path Hamiltonian is `1 − qubitCos n t`;
* **`qubitPathGapTheorem`**: `pathGap 2 k = 1/5` for every `k ≥ 2`;
* `brickworkBound_two_cos`: the upper bound `(4/5) cos (π / n)` on the norm for every `t` and every `n ≥ 2` other
  than `3`.

## Proof

The upper bound is proved separately for `n = 2` (`brickworkBound_two`), `n = 3` (`brickworkBound_three_half`),
`n = 4, 5, 6` (comparison of pairs, `ShortChains.lean` with the certificates of `PairDataFour.lean`,
`PairDataFive.lean` and `PairDataSix.lean`), `n = 7, 8` (`FiniteForms/SevenEight.lean`), `9 ≤ n ≤ 15`
(`FiniteForms/MidChains.lean`) and `n ≥ 16` (`Main.lean`). The lower bound is `sharpTheorem`, and for `n = 3`, `t ≥ 4`
it is `half_le_of_brickworkBound_three`.
-/

noncomputable section

namespace PathGap.Qubit

/-- **The upper bound for four sites.** -/
theorem brickworkBound_two_four (t : ℕ) : BrickworkBound 2 t 4 (4 / 5 * Real.cos (Real.pi / (4 : ℕ))) :=
  brickworkBound_four_of_certificates (fun _ hC => pairDefect_ge hC) pairCertificate_four_252 pairCertificate_four_234

/-- **The upper bound for every length other than three**: for qubits, `‖E_even E_odd − G‖ ≤ (4/5) cos (π / n)` at
every order `t`. -/
theorem brickworkBound_two_cos {n : ℕ} (hn : 2 ≤ n) (h3 : n ≠ 3) (t : ℕ) :
    BrickworkBound 2 t n (4 / 5 * Real.cos (Real.pi / n)) := by
  rcases Nat.lt_or_ge n 9 with h9 | h9
  · interval_cases n
    · rw [Nat.cast_ofNat, Real.cos_pi_div_two, mul_zero]
      exact brickworkBound_two t
    · exact absurd rfl h3
    · exact brickworkBound_two_four t
    · exact brickworkBound_five_of_certificate pairCertificate_five t
    · exact brickworkBound_six_of_certificate pairCertificate_six t
    · exact brickworkBound_two_seven t
    · exact brickworkBound_two_eight t
  · rcases Nat.lt_or_ge n 16 with h16 | h16
    · exact brickworkBound_two_mid h9 (by omega) t
    · exact brickworkBound_two_large h16 t

/-- **The brickwork norm for qubits** (arXiv:2609.40164): for `t ≥ 2` and `n ≥ 2` the smallest `c ≥ 0` with
`‖E_even E_odd − G‖ ≤ c` is `qubitCos n t`. -/
theorem qubitBrickworkTheorem : QubitBrickworkTheorem := by
  intro t n ht hn
  rcases Nat.lt_or_ge t 4 with h4 | h4
  · exact qubitBrickwork_low ht (by omega) hn
  · by_cases h3 : n = 3
    · subst h3
      rw [qubitCos_three h4]
      exact ⟨⟨by norm_num, brickworkBound_three_half t⟩, fun c hc => half_le_of_brickworkBound_three h4 hc.1 hc.2⟩
    · rw [qubitCos, ite_eq_right fun h => h3 h.1]
      exact qubitBrickworkLarge_of_bound ht hn (brickworkBound_two_cos hn h3 t)

/-- **The gap of the path Hamiltonian for qubits** (arXiv:2609.40164): for `t ≥ 2` and `n ≥ 2` it is
`1 − qubitCos n t`. -/
theorem qubitGapTheorem : QubitGapTheorem := qubitGapTheorem_of_brickwork qubitBrickworkTheorem

/-- **The path gap for qubits** (arXiv:2609.40164): `pathGap 2 k = 1/5` for every `k ≥ 2`. -/
theorem qubitPathGapTheorem : QubitPathGapTheorem := qubitPathGapTheorem_of_brickwork qubitBrickworkTheorem

end PathGap.Qubit

end
