import Designs.Weak.Relative.HigherMoments.Merging.CappedCuts
import Designs.Weak.Relative.HigherMoments.Merging.LevelRecursion
import Results.Weak.Relative.HigherMoments

/-!
# The norm bound for channels that contract at different rates on different scales

## Main results

* **`hsN_partCE_singlesP_le_of_rates`**: the norm bound with the factor `1 + ε / 3` at the partition into single
  sites, for any sequence of channels with the gain `r l` for partitions with at least `2 R l` blocks (`RateScales`).
* **`hsN_partCE_singlesP_le_of_rate`**: the same for a single rate `r`, with `6 · 10⁵ log(q) relCount k n ε / r` steps.

**Proof idea.** On at least `2 R l` blocks a step lowers the exponent by `r l · nBlocks P / 58`, for the potential
`potPhi`, and `restCap m B P` is at most `m` times the number of blocks, with `m = capLen q k ≤ 5 log (2k)`. So the step
has the gains `g e = ρ e / (58 m)` in the sense of `LevelGain`, where `ρ e` is the largest of the rates `r l` with
`l = 0` or `2 R l · m ≤ 2^e`. `start_of_levelGain` gives the bound `exp (100 log(q) k + potPhi P)`, and
`singlesP_le_of_start` gives the partition into single sites. For `k⁸ > qⁿ` or `n ≤ 3` the bound `q^(2 n k)` is used in
place of the recursion. For a single rate `start_of_capGain` takes the place of `start_of_levelGain`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- **The norm bound for several rates.** Let `Ψ 0, Ψ 1, …` be channels that act in the same way on every number of
copies, such that each of the first `N` steps improves exponential bounds at the rate `r l` for partitions with at least
`2 R l` blocks, for all scales `l ≤ J`. If
`N ≥ 10⁶ log(q) (k min(L, n) / r 0 + L (J + 1) X + log (1/ε) / r 0)` with `L = log (2k)`, then for every `t ≤ k` and
every positive semidefinite `Y` the squared norm of `Ψ N Y` after the twirls of all single sites is at most `1 + ε / 3`
times the squared norm of `Y` after the global Haar twirl. -/
theorem hsN_partCE_singlesP_le_of_rates {k J N : ℕ} {R : ℕ → ℕ} {r : ℕ → ℝ} {X : ℝ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hn : 1 ≤ n) (hR : RateScales n J R r X) {Ψ : ℕ → CopyMaps n q} (hΨ : ∀ j, DropChan (Ψ j))
    (hstep : ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
      ∀ j < N, ∀ l ≤ J, StepGain (r l) (2 * R l) (fun P => hsN (partCE t α P (Ψ j t α Y)))
        fun P => hsN (partCE t α P (Ψ (j + 1) t α Y)))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hN : 10 ^ 6 * Real.log q * (k * min (Real.log (2 * k)) n / r 0 + Real.log (2 * k) * ((J + 1) * X) +
      Real.log (1 / ε) / r 0) ≤ N)
    {t : ℕ} (ht : t ≤ k) (α : Type) [Fintype α] [DecidableEq α]
    {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hY : Y.PosSemidef) :
    hsN (partCE t α (singlesP n) (Ψ N t α Y)) ≤ (1 + ε / 3) * hsN (haarCE t 0 α Y) := by
  sorry

/-- **The norm bound for a single rate.** Let `Ψ 0, Ψ 1, …` be channels that act in the same way on every number of
copies, such that each of the first `N` steps improves exponential bounds at the rate `r` for partitions with at least
two blocks. If `N ≥ 6 · 10⁵ log(q) relCount k n ε / r`, then for every `t ≤ k` and every positive semidefinite `Y` the
squared norm of `Ψ N Y` after the twirls of all single sites is at most `1 + ε / 3` times the squared norm of `Y` after
the global Haar twirl. -/
theorem hsN_partCE_singlesP_le_of_rate {k N : ℕ} {r : ℝ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 1 ≤ n) (hr : 0 < r)
    (hr1 : r ≤ 1) {Ψ : ℕ → CopyMaps n q} (hΨ : ∀ j, DropChan (Ψ j))
    (hstep : ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
      ∀ j < N, StepGain r 2 (fun P => hsN (partCE t α P (Ψ j t α Y))) fun P => hsN (partCE t α P (Ψ (j + 1) t α Y)))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hN : 6 * 10 ^ 5 * Real.log q * relCount k n ε / r ≤ N) {t : ℕ} (ht : t ≤ k)
    (α : Type) [Fintype α] [DecidableEq α] {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hY : Y.PosSemidef) :
    hsN (partCE t α (singlesP n) (Ψ N t α Y)) ≤ (1 + ε / 3) * hsN (haarCE t 0 α Y) := by
  sorry

end StrongKDesign

end
