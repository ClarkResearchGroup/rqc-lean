import Designs.Weak.Relative.HigherMoments.Steps.Channel

/-!
# The condition on a run of steps

Consequences of `IsCrossingRun` (`Designs/Model/StepScheduleStatement.lean`), the condition that the selected gates of
a run have total weight at most `1` at every site and at least `max c (h · cutCap k A)` across `A`.

## Main definitions

* `crossWt w J A Q`: the total weight in the run `J` of the gates across `A` with no end in `Q`.
* `crossMin w J A = min_Q (|Q| + crossWt w J A Q)`.

## Main results

* `IsCrossingRun.le_crossMin`: in a crossing run `crossMin w J A ≥ max c (h · cutCap k A)`.
* `IsCrossingRun.transport`: the condition does not depend on the order or the names of the steps.
* `IsCrossingRun.le_one`, `IsCrossingRun.le_two`, `IsCrossingRun.max_half`: `c ≤ 1`, `h ≤ 2`, and `c` can be replaced by
  `max c (h / 2)`.
* `IsCrossingRun.le_siteLoad`: the run has a gate at every site with total weight at least `c`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n k : ℕ} {ι κ : Type*} {c h : ℝ} {w : ι → Edge n → ℝ} {J : Finset ι}

/-- The total weight in the run `J` of the gates with exactly one end in `A` and no end in `Q`. -/
def crossWt (w : ι → Edge n → ℝ) (J : Finset ι) (A Q : Finset (Fin n)) : ℝ :=
  ∑ i ∈ J, ∑ e with IsConflict A e ∧ e.1.1 ∉ Q ∧ e.1.2 ∉ Q, w i e

/-- The minimum over the sets `Q` of sites of `|Q|` plus the weight of the gates across `A` with no end in `Q`. -/
def crossMin (w : ι → Edge n → ℝ) (J : Finset ι) (A : Finset (Fin n)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun Q : Finset (Fin n) => (Q.card : ℝ) + crossWt w J A Q

/-- For every set `Q` the selected gates across `A` have an end in `Q`, with total weight at most `|Q|`, or no end in
`Q`. -/
theorem IsCrossingRun.le_crossMin (hJ : IsCrossingRun k c h w J) {A : Finset (Fin n)} (hA : A.Nonempty)
    (hA' : A ≠ Finset.univ) : max c (h * cutCap k A) ≤ crossMin w J A := by
  sorry

/-- **The condition does not depend on the order or the names of the steps**, and more steps can be added. -/
theorem IsCrossingRun.transport (hJ : IsCrossingRun k c h w J) {w' : κ → Edge n → ℝ} (h0 : ∀ i e, 0 ≤ w' i e)
    {J' : Finset κ} (φ : ι → κ) (hφ : Set.InjOn φ J) (hφJ : ∀ i ∈ J, φ i ∈ J') (hw : ∀ i ∈ J, w' (φ i) = w i) :
    IsCrossingRun k c h w' J' := by
  sorry

/-- `c ≤ 1`, from the gates at a single site. -/
theorem IsCrossingRun.le_one (hJ : IsCrossingRun k c h w J) (hn : 2 ≤ n) : c ≤ 1 := by
  sorry

/-- `h ≤ 2`, from the gates at a single site and `cutCap k A ≥ 1/2`. -/
theorem IsCrossingRun.le_two (hJ : IsCrossingRun k c h w J) (hn : 2 ≤ n) (hk : 1 ≤ k) (hh : 0 ≤ h) : h ≤ 2 := by
  sorry

/-- The larger one of `c` and `h / 2` can be used in place of `c`. -/
theorem IsCrossingRun.max_half (hJ : IsCrossingRun k c h w J) (hk : 1 ≤ k) (hh : 0 ≤ h) :
    IsCrossingRun k (max c (h / 2)) h w J := by
  sorry

/-- The total weight of the gates of the run at every site is at least `c`. -/
theorem IsCrossingRun.le_siteLoad (hJ : IsCrossingRun k c h w J) (hn : 2 ≤ n) (x : Fin n) :
    c ≤ ∑ i ∈ J, siteLoad (w i) x := by
  sorry

end StrongKDesign

end
