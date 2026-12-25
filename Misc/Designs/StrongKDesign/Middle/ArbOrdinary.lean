import Designs.Strong.Additive.HigherMoments.Criteria.Ordinary
import Designs.Graphs.ReverseSweeps
import Designs.Strong.Additive.HigherMoments.Criteria.ReversedCircuit

/-!
# The ordinary-sector recursion for arbitrary `g`-sweeps and the assembly skeleton: superseded part

The part of `Designs/Strong/Additive/HigherMoments/Criteria/Ordinary.lean` that the main line does not use.

## Main declarations

* **`middleGSweep_of_partsG`** (generic rate `A θ`) and `middleGSweep_of_parts`:
  `MiddleGSweep n q k g (Narb n q k g Δ) (etaArb n q k)` from the per-window bounds and the mixed-sector bound.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k g : ℕ} {Δ θ : ℝ}

/-! ## Assembly -/

/-- **`MiddleGSweep` from its parts, generic rate.** For a rate `A θ` (depending on `θ`, nonnegative when
`2 ≤ q`): the per-window bounds of the ordinary sectors on a large system (`hlarge`: rate `2 A θ`, gluing error
`tmin/16`), of all sectors on a small system (`hsmall`: rate `A θ`), and the entropy bound of the mixed sectors after
`NarbG (A θ)` windows (`hmixed`) give `MiddleGSweep n q k g (fun θ => NarbG (A θ) n q k θ) (etaArb n q k)`. -/
theorem middleGSweep_of_partsG (A : ℝ → ℝ) (hA : 2 ≤ q → ∀ θ, 0 ≤ A θ)
    (hlarge : 2 ≤ n → 2 ≤ q → 1 ≤ k → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → 2 * arbEll n q k θ ≤ n →
      ∀ p p', (p = 0 ∨ p' = 0) → p + p' ≤ k →
      WinBound n q g p p' (2 * A θ) (midTmin k θ / 16))
    (hsmall : 2 ≤ n → 2 ≤ q → 1 ≤ k → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → n < 2 * arbEll n q k θ →
      ∀ p p', p + p' ≤ k → WinBound n q g p p' (A θ) 0)
    (hmixed : 2 ≤ n → 2 ≤ q → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → 2 * arbEll n q k θ ≤ n →
      ∀ (a : ℕ) (W : Fin a → Edge n), MErrLe (q := q) W (etaArb n q k θ) →
      ∀ (S : SweepSeq n g) (s : ℕ), NarbG (A θ) n q k θ ≤ s →
      ∀ p p', 1 ≤ p → 1 ≤ p' → p + p' ≤ k → EntropyLe n q p p' (List.ofFn W ++ S.list s) θ) :
    MiddleGSweep n q k g (fun θ => NarbG (A θ) n q k θ) (etaArb n q k) := by
  refine middleGSweep_of_entropy _ _ fun hn hq _ θ hθ hθ2 l hl a W hW p p' hpk => ?_
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · subst hk0
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ p' = 0 := by omega
    exact secLe_zero_zero (by omega) _ (by positivity)
  have hR : 1 ≤ NarbG (A θ) n q k θ :=
    (one_le_arbNordG (hA hq θ) hq hk hn hθ hθ2).trans arbNordG_le_NarbG
  obtain ⟨x, S, rfl⟩ := exists_sweepSeq hR hl
  have hl' : List.ofFn W ++ (x ++ S.list (NarbG (A θ) n q k θ)) =
      List.ofFn (cat W x.get) ++ S.list (NarbG (A θ) n q k θ) := by
    rw [show List.ofFn (cat W x.get) = List.ofFn W ++ List.ofFn x.get from List.ofFn_fin_append W x.get,
      List.ofFn_get, List.append_assoc]
  rw [hl']
  have hW' : MErrLe (q := q) (cat W x.get) (etaArb n q k θ) := mErrLe_cat_right W x.get hW
  have hT : midTmin k θ ≤ 2 * θ ^ 2 := midTmin_le_midT hθ
  have ht := midTmin_pos (k := k) hθ
  by_cases hn' : 2 * arbEll n q k θ ≤ n
  · by_cases hs : p = 0 ∨ p' = 0
    · exact (secLe_ordinary_arbG (hA hq θ) hq hk hn hθ hθ2 hpk (hlarge hn hq hk θ hθ hθ2 hn' p p' hs hpk)
        _ S arbNordG_le_NarbG).mono hT
    · exact hmixed hn hq θ hθ hθ2 hn' _ (cat W x.get) hW' S _ le_rfl p p' (by omega) (by omega) hpk
  · exact (secLe_small_arbG (hA hq θ) hq hk hn hθ hθ2 hpk (hsmall hn hq hk θ hθ hθ2 (by omega) p p' hpk)
      _ S arbNordG_le_NarbG).mono (by linarith)

/-- **`MiddleGSweep` from its parts.** The per-window bounds of the ordinary sectors on a large system
(`hlarge`: rate `2 a0`, gluing error `tmin/16`), of all sectors on a small system (`hsmall`: rate `a0`), and the
entropy bound of the mixed sectors after `Narb` windows (`hmixed`) give
`MiddleGSweep n q k g (Narb n q k g Δ) (etaArb n q k)`. -/
theorem middleGSweep_of_parts (hΔ : 0 < Δ)
    (hlarge : 2 ≤ n → 2 ≤ q → 1 ≤ k → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → 2 * arbEll n q k θ ≤ n →
      ∀ p p', (p = 0 ∨ p' = 0) → p + p' ≤ k →
      WinBound n q g p p' (2 * arbA0 n q k g Δ θ) (midTmin k θ / 16))
    (hsmall : 2 ≤ n → 2 ≤ q → 1 ≤ k → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → n < 2 * arbEll n q k θ →
      ∀ p p', p + p' ≤ k → WinBound n q g p p' (arbA0 n q k g Δ θ) 0)
    (hmixed : 2 ≤ n → 2 ≤ q → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → 2 * arbEll n q k θ ≤ n →
      ∀ (a : ℕ) (W : Fin a → Edge n), MErrLe (q := q) W (etaArb n q k θ) →
      ∀ (S : SweepSeq n g) (s : ℕ), Narb n q k g Δ θ ≤ s →
      ∀ p p', 1 ≤ p → 1 ≤ p' → p + p' ≤ k → EntropyLe n q p p' (List.ofFn W ++ S.list s) θ) :
    MiddleGSweep n q k g (Narb n q k g Δ) (etaArb n q k) :=
  middleGSweep_of_partsG (fun θ => arbA0 n q k g Δ θ)
    (fun hq _ => arbA0_nonneg hq hΔ)
    hlarge hsmall hmixed

end StrongKDesign
