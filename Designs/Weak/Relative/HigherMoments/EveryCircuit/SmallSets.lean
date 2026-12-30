import Designs.Weak.Relative.HigherMoments.EveryCircuit.OperatorPowers
import Designs.Weak.Relative.HigherMoments.OneCopy.LogSubadditive

/-!
# A region and a small set that meets it

`OneCopy/LogSubadditive.lean` compares the Casimir operator of a region `U` with that of `U` and one more site `y`, on
operators for which that of an edge `{x, y}`, `x ∈ U`, is small. This file replaces the edge by any set `S` with at most
`m` sites that meets `U`. The constants depend on `q` and `m`. The proof for every fixed circuit uses `m = 3`.

## Main results

* **`exists_region_small_neg_le`** (E): `(L + V_U)^(-r) ≤ C (L + V_(U ∪ S))^(-r) (1 + V_S)^(b r)` for `0 ≤ r ≤ 1/512`.
* **`exists_region_small_pos_le`**: `(L + V_(U ∪ S))^r (1 + V_S)^(-b r) ≤ C (L + V_U)^r` for `0 ≤ r ≤ 1/512`.

**Proof idea.** Induction on the number of sites of `S` outside `U`. Fix `x ∈ U ∩ S` and let `y ∈ S \ U`. By
`shiftRpow_edge_le`, `(L + V_U)^(-2 r₀) ≤ 20 (L + V_(U ∪ y))^(-2 r₀) k^m` with `r₀ = 1/1024`, `m = 2 q⁴ + 2` and
`k = 1 + V_{x,y}`. As `k` commutes with `V_(U ∪ y)`, the power `k^m` can be put on both sides as `k^(m/2)`; insert the
bound for `U ∪ y` in the middle. The operators `V_(U ∪ S)`, `V_S` and `k` commute, and `k ≤ q^(2 |S|) (1 + V_S)`
(`regionV_le_of_subset`). This gives the first inequality for `r = 1/512`. The two factors on the right commute, so the
operator monotonicity of powers with exponent in `[0, 1]` gives smaller `r`, and inverses give the second inequality.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (hsCLM shiftRpow)

/-- **(E), negative powers.** -/
theorem exists_region_small_neg_le {q : ℕ} (hq : 2 ≤ q) {L : ℝ} (hL : 1 ≤ L)
    (hb : GateAverageBound q (1 / 10) L 0 1) (m : ℕ) : ∃ C b : ℝ, 1 ≤ C ∧ 1 ≤ b ∧ ∀ {n t : ℕ} (α : Type) [Fintype α]
      [DecidableEq α] {U S : Finset (Fin n)}, (S ∩ U).Nonempty → S.card ≤ m → ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 512 →
        shiftRpow L (regionV q t α U) (-r) ≤
          C • (shiftRpow L (regionV q t α (U ∪ S)) (-r) * shiftRpow 1 (regionV q t α S) (b * r)) := by
  sorry

/-- **(E), positive powers.** -/
theorem exists_region_small_pos_le {q : ℕ} (hq : 2 ≤ q) {L : ℝ} (hL : 1 ≤ L)
    (hb : GateAverageBound q (1 / 10) L 0 1) (m : ℕ) : ∃ C b : ℝ, 1 ≤ C ∧ 1 ≤ b ∧ ∀ {n t : ℕ} (α : Type) [Fintype α]
      [DecidableEq α] {U S : Finset (Fin n)}, (S ∩ U).Nonempty → S.card ≤ m → ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 512 →
        shiftRpow L (regionV q t α (U ∪ S)) r * shiftRpow 1 (regionV q t α S) (-(b * r)) ≤
          C • shiftRpow L (regionV q t α U) r := by
  sorry

end StrongKDesign

end
