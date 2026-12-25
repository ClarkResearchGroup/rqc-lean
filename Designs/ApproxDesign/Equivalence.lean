import Designs.ApproxDesign.Basic

/-!
# The operational definitions agree with the usual ones: elementary part

* `strongIffTV`: a strong design is a bound on the total variation distance of the outcome distributions.
* `relativeIffPosterior`: a relative-error design is a bound on Bob's posterior probability of "`ν`".
* `relativeSuccess`: relative error `ε` lets Bob be right with probability at most `1/2 + ε/4`.

All three rest on the formula for Bob's success probability (`Experiment.successProb_eq`) and on the fact that his best
guess is right with probability `1/2 + TV/2` (`Experiment.successProb_le_tv`, `Experiment.exists_successProb_eq_tv`).

Also: both definitions are monotone in `ε` (`IsStrongDesign.mono`, `IsRelativeDesign.mono`), and Haar measure satisfies
them with `ε = 0` (`isStrongDesign_haar`, `isRelativeDesign_haar`).
-/

open MeasureTheory

noncomputable section

namespace ApproxDesign

open StrongDesign (UG haar tv)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ} {ν : Measure (UG ι)} {ε ε' : ℝ}

/-! ## The best guess between two distributions -/

/-- For `f` with sum zero, the sum of `f` over any set is at most half of its `ℓ¹` norm. -/
theorem sum_ite_le_half_abs {Ω : Type} [Fintype Ω] (f : Ω → ℝ) (hf : ∑ o, f o = 0) (guess : Ω → Bool) :
    ∑ o, (if guess o then f o else 0) ≤ 1 / 2 * ∑ o, |f o| := by
  have h : ∑ o, (if guess o then f o else 0) ≤ ∑ o, 1 / 2 * (f o + |f o|) := by
    refine Finset.sum_le_sum fun o _ => ?_
    split_ifs
    · linarith [le_abs_self (f o)]
    · linarith [neg_abs_le (f o)]
  rwa [← Finset.mul_sum, Finset.sum_add_distrib, hf, zero_add] at h

/-- The set where `f` is nonnegative attains the bound of `sum_ite_le_half_abs`. -/
theorem sum_ite_nonneg_eq_half_abs {Ω : Type} [Fintype Ω] (f : Ω → ℝ) (hf : ∑ o, f o = 0) :
    ∑ o, (if decide (0 ≤ f o) then f o else 0) = 1 / 2 * ∑ o, |f o| := by
  have h : ∑ o, (if decide (0 ≤ f o) then f o else 0) = ∑ o, 1 / 2 * (f o + |f o|) := by
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases ho : 0 ≤ f o
    · simp only [ho, decide_true, ite_true, abs_of_nonneg ho]; ring
    · simp [ho, abs_of_neg (not_le.mp ho)]
  rw [h, ← Finset.mul_sum, Finset.sum_add_distrib, hf, zero_add]

namespace Experiment

theorem sum_prob_sub (x : Experiment ι t) (ν : Measure (UG ι)) [IsProbabilityMeasure ν] :
    ∑ o, (x.prob ν o - x.prob (haar ι) o) = 0 := by
  rw [Finset.sum_sub_distrib, sum_prob, sum_prob, sub_self]

/-- Bob is right with probability `1/2` plus half of what the outcomes on which he says "`ν`" gain under `ν`. -/
theorem successProb_eq (x : Experiment ι t) (ν : Measure (UG ι)) (guess : x.Outcome → Bool) :
    x.successProb ν guess =
      1 / 2 + 1 / 2 * ∑ o, if guess o then x.prob ν o - x.prob (haar ι) o else 0 := by
  have h : ∑ o, (if guess o then x.prob ν o else x.prob (haar ι) o) =
      ∑ o, (x.prob (haar ι) o + if guess o then x.prob ν o - x.prob (haar ι) o else 0) :=
    Finset.sum_congr rfl fun o _ => by split_ifs <;> ring
  rw [successProb, h, Finset.sum_add_distrib, sum_prob, mul_add, mul_one]

/-- No guess beats `1/2 + TV/2`. -/
theorem successProb_le_tv (x : Experiment ι t) (ν : Measure (UG ι)) [IsProbabilityMeasure ν]
    (guess : x.Outcome → Bool) : x.successProb ν guess ≤ 1 / 2 + tv (x.prob ν) (x.prob (haar ι)) / 2 := by
  have h := sum_ite_le_half_abs _ (x.sum_prob_sub ν) guess
  rw [successProb_eq, tv]
  linarith

/-- The best guess, which says "`ν`" on the outcomes that are at least as likely under `ν` as under Haar, is right with
probability exactly `1/2 + TV/2`. -/
theorem exists_successProb_eq_tv (x : Experiment ι t) (ν : Measure (UG ι)) [IsProbabilityMeasure ν] :
    ∃ guess, x.successProb ν guess = 1 / 2 + tv (x.prob ν) (x.prob (haar ι)) / 2 := by
  refine ⟨fun o => decide (0 ≤ x.prob ν o - x.prob (haar ι) o), ?_⟩
  rw [successProb_eq, sum_ite_nonneg_eq_half_abs _ (x.sum_prob_sub ν), tv]
  ring

end Experiment

/-! ## The equivalences -/

theorem strongIffTV : StrongIffTV := by
  intro ι _ _ ν _ t ε
  refine ⟨fun h x => ?_, fun h => ⟨inferInstance, fun x guess => ?_⟩⟩
  · obtain ⟨guess, hg⟩ := x.exists_successProb_eq_tv ν
    linarith [h.2 x guess]
  · linarith [x.successProb_le_tv ν guess, h x]

/-- For probabilities `a, b` that are not both zero, `|a - b| ≤ ε b` is a bound on the posterior `a / (a + b)`. -/
theorem abs_sub_le_iff_posterior {a b : ℝ} (hab : 0 < a + b) (h0 : 0 ≤ ε) (h2 : ε < 2) :
    |a - b| ≤ ε * b ↔ (1 - ε) / (2 - ε) ≤ a / (a + b) ∧ a / (a + b) ≤ (1 + ε) / (2 + ε) := by
  rw [abs_le, div_le_div_iff₀ (by linarith) hab, div_le_div_iff₀ hab (by linarith)]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem relativeIffPosterior : RelativeIffPosterior := by
  intro ι _ _ ν _ t ε h0 h2
  refine ⟨fun h x hx o ho => (abs_sub_le_iff_posterior ho h0 h2).1 (h.2 x hx o),
    fun h => ⟨inferInstance, fun x hx o => ?_⟩⟩
  have ha := x.prob_nonneg ν o
  have hb := x.prob_nonneg (haar ι) o
  rcases (add_nonneg ha hb).eq_or_lt with hab | hab
  · have ha0 : x.prob ν o = 0 := by linarith
    have hb0 : x.prob (haar ι) o = 0 := by linarith
    simp [ha0, hb0]
  · exact (abs_sub_le_iff_posterior hab h0 h2).2 (h x hx o hab)

theorem relativeSuccess : RelativeSuccess := by
  intro ι _ _ ν t ε h x hx guess
  have := h.1
  have hsum : ∑ o, |x.prob ν o - x.prob (haar ι) o| ≤ ε := by
    simpa [← Finset.mul_sum, x.sum_prob] using Finset.sum_le_sum fun o (_ : o ∈ Finset.univ) => h.2 x hx o
  have hs := x.successProb_le_tv ν guess
  rw [tv] at hs
  linarith

/-! ## Monotonicity in `ε`, and Haar measure -/

theorem IsStrongDesign.mono (h : IsStrongDesign ν t ε) (hε : ε ≤ ε') : IsStrongDesign ν t ε' :=
  ⟨h.1, fun x guess => (h.2 x guess).trans (by linarith)⟩

theorem IsRelativeDesign.mono (h : IsRelativeDesign ν t ε) (hε : ε ≤ ε') : IsRelativeDesign ν t ε' :=
  ⟨h.1, fun x hx o => (h.2 x hx o).trans (mul_le_mul_of_nonneg_right hε (x.prob_nonneg _ o))⟩

variable (ι t)

/-- Haar measure is an exact strong design: Bob can only guess. -/
theorem isStrongDesign_haar : IsStrongDesign (haar ι) t 0 :=
  (strongIffTV ι (haar ι) t 0).2 fun x => by simp [tv]

/-- Haar measure is an exact relative-error design. -/
theorem isRelativeDesign_haar : IsRelativeDesign (haar ι) t 0 :=
  ⟨inferInstance, fun x _ o => by simp⟩

end ApproxDesign
