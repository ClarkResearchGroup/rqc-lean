import Designs.Weak.Relative.HigherMoments.EveryCircuit.OperatorPowers
import Designs.Weak.Relative.HigherMoments.OneCopy.AveragedBlock

/-!
# A part of an averaged block sees what the whole block sees

Let `O` and `R` be disjoint averaged blocks and `S` a nonempty part of `O`, for example one site. The Casimir operator
of `S ∪ R`, between two copies of the averages over `O` and `R`, is that of `O ∪ R` times a number in `[1/2, 1]`. So a
comparison of a large averaged block with `R` may be replaced by a comparison of one of its sites with `R`, and back,
at the price of a constant that depends on the local dimension `q` only.

## Main definitions and results

* `blockAvg q t α A`: the average over the unitaries on `A`, as an operator on the Hilbert space of operators.
* **`blockAvg_mul_regionV_mul`** (Lemma 1, an identity).
* **`exists_site_shiftRpow_le`**: the consequence for powers of both signs.
* **`exists_forget_le`** (Lemma 2, forgetting): `(L + V_(O ∪ R))^r p ≤ C (L + V_(S ∪ R))^r p'` for both signs of `r`,
  where `p` averages over `O` and `R`, and `p'` over `O \ S`, `S` and `R`.
* **`exists_start_le`**: a comparison of parts `S ⊆ B`, `S' ⊆ B'` of two averaged blocks may be used after the averages
  are weakened to `B \ S`, `S`, `B' \ S'`, `S'`. This puts both ends of a comparison on single sites.
* `exists_moment_le`: `ln (L + V_(S ∪ R)) - ln (L + V_(O ∪ R))` has bounded exponential moments of both signs.

**Proof ideas.** *Lemma 1.* For `Y` fixed by both averages, `(h, k) ↦ ⟨Y, pairB h k Y⟩` is an invariant bilinear form on
matrices on `O`, so it is `a tr h tr k + b tr (h k)` (`exists_bilin_eq_trace`). The Casimir operators of `R`, `S ∪ R`
and `O ∪ R` are values of it (`casOn_refl_eq_pairB`, `casOn_blockHat`, `cas_eq_sum_pairB`), and `V_R Y = 0` gives
`b = - a q^|O|`. *Powers.* For `r ≥ 0` concavity (`Rqc.conj_shiftRpow_le_of_conj_le`), for `r < 0` the bound for an
averaged block (`averaged_block_le`) and `Rqc.conj_shiftRpow_le_of_le`. *Lemma 2* is `Rqc.shiftRpow_mul_proj_le`.
*Start.* Lemma 1 for powers twice, for `O = B` and for `O = B'`, bounds the left side by `(L + V_(B ∪ B'))^r`; then
Lemma 2 twice.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (hsCLM shiftRpow)

variable {n : ℕ}

/-- The average over the unitaries on the set `A`, as an operator on the Hilbert space of operators. -/
abbrev blockAvg (q t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (A : Finset (Fin n)) :
    OpSpace n q t α →L[ℂ] OpSpace n q t α := hsCLM (regionCE t 0 α A)

/-- **Lemma 1: one site of an averaged block sees what the block sees.** -/
theorem blockAvg_mul_regionV_mul {q : ℕ} (hq : 2 ≤ q) {t : ℕ} (α : Type) [Fintype α] [DecidableEq α]
    {O S R : Finset (Fin n)} (hS : S ⊆ O) (hS0 : S.Nonempty) (hR : Disjoint O R) :
    blockAvg q t α O * blockAvg q t α R * regionV q t α (S ∪ R) * (blockAvg q t α O * blockAvg q t α R) =
      ((1 - ((q : ℝ) ^ (2 * S.card))⁻¹) / (1 - ((q : ℝ) ^ (2 * O.card))⁻¹)) •
        (regionV q t α (O ∪ R) * (blockAvg q t α O * blockAvg q t α R)) := by
  sorry

/-- **Lemma 1 for powers of both signs.** For `r ≥ 0` the constant `1` is enough. -/
theorem exists_site_shiftRpow_le {q : ℕ} (hq : 2 ≤ q) {L : ℝ} (hL : 1 ≤ L)
    (hb : GateAverageBound q (1 / 10) L 0 1) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α]
      {O S R : Finset (Fin n)}, S ⊆ O → S.Nonempty → Disjoint O R → ∀ r : ℝ, |r| ≤ 1 / 1024 →
        blockAvg q t α O * blockAvg q t α R * shiftRpow L (regionV q t α (S ∪ R)) r *
            (blockAvg q t α O * blockAvg q t α R) ≤
          C • (shiftRpow L (regionV q t α (O ∪ R)) r * (blockAvg q t α O * blockAvg q t α R)) := by
  sorry

/-- **Lemma 2: all of an averaged block except the part `S` may be forgotten**, for powers of both signs. -/
theorem exists_forget_le {q : ℕ} (hq : 2 ≤ q) {L : ℝ} (hL : 1 ≤ L)
    (hb : GateAverageBound q (1 / 10) L 0 1) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α]
      {O S R : Finset (Fin n)}, S ⊆ O → S.Nonempty → Disjoint O R → ∀ r : ℝ, |r| ≤ 1 / 1024 →
        shiftRpow L (regionV q t α (O ∪ R)) r * (blockAvg q t α O * blockAvg q t α R) ≤
          C • (shiftRpow L (regionV q t α (S ∪ R)) r *
            (blockAvg q t α (O \ S) * blockAvg q t α S * blockAvg q t α R)) := by
  sorry

/-- **Start.** Both ends of a comparison of two averaged blocks are put on parts of the blocks, for example on single
sites. The averages on the left are those over the whole blocks. -/
theorem exists_start_le {q : ℕ} (hq : 2 ≤ q) {L : ℝ} (hL : 1 ≤ L)
    (hb : GateAverageBound q (1 / 10) L 0 1) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α]
      {B B' S S' : Finset (Fin n)}, S ⊆ B → S.Nonempty → S' ⊆ B' → S'.Nonempty → Disjoint B B' →
      ∀ r : ℝ, |r| ≤ 1 / 1024 →
        blockAvg q t α B * blockAvg q t α B' * shiftRpow L (regionV q t α (S ∪ S')) r *
            (blockAvg q t α B * blockAvg q t α B') ≤
          C • (shiftRpow L (regionV q t α (S ∪ S')) r * (blockAvg q t α (B \ S) * blockAvg q t α S *
            (blockAvg q t α (B' \ S') * blockAvg q t α S'))) := by
  sorry

/-- **Exponential moments.** On the range of the averages over `O` and `R`, the logarithm of the quotient of
`L + V_(S ∪ R)` and `L + V_(O ∪ R)` has bounded exponential moments of both signs. -/
theorem exists_moment_le {q : ℕ} (hq : 2 ≤ q) {L : ℝ} (hL : 1 ≤ L)
    (hb : GateAverageBound q (1 / 10) L 0 1) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α]
      {O S R : Finset (Fin n)}, S ⊆ O → S.Nonempty → Disjoint O R → ∀ r : ℝ, |r| ≤ 1 / 1024 →
        blockAvg q t α O * blockAvg q t α R *
            (shiftRpow L (regionV q t α (S ∪ R)) r * shiftRpow L (regionV q t α (O ∪ R)) (-r)) *
            (blockAvg q t α O * blockAvg q t α R) ≤
          C • (blockAvg q t α O * blockAvg q t α R) := by
  sorry

end StrongKDesign

end
