import Designs.TwoCopies.Criteria.RandomEdgeLyapunov
import RqcLean.Probability.IIDTail

/-!
# The path of the voter chain under random gates

* `path step s ω t`: the state of a chain driven by the word `ω` after `t` letters.
* `wordProb_ratio_le`: a maximal inequality for a multiplicative functional, uniform in the start and end times.
* `letterLaw`, `gateStep`: a letter is an edge with a coin; `notAbs_eq_wordProb` rewrites the probability that the
  annealed voter chain is not absorbed as a probability over words.
-/

open Finset Rqc

noncomputable section

namespace StrongDesign.SlowestGraph

section Chain

variable {S α : Type*} [Fintype α] (step : S → α → S)

/-- The state after the first `t` letters of `ω`, started from `s`. For `t > T` it is the final state. -/
def path : {T : ℕ} → S → (Fin T → α) → ℕ → S
  | 0, s, _, _ => s
  | _ + 1, s, _, 0 => s
  | _ + 1, s, ω, t + 1 => path (step s (ω 0)) (Fin.tail ω) t

omit [Fintype α] in
theorem path_zero {T : ℕ} (s : S) (ω : Fin T → α) : path step s ω 0 = s := by
  sorry

omit [Fintype α] in
theorem path_last {T : ℕ} (s : S) (ω : Fin T → α) : path step s ω T = wordRun step s ω := by
  sorry

omit [Fintype α] in
theorem path_step {T : ℕ} (s : S) (ω : Fin T → α) (t : ℕ) (ht : t < T) :
    path step s ω (t + 1) = step (path step s ω t) (ω ⟨t, ht⟩) := by
  sorry

/-- **Maximal inequality, uniform in both times.** Let `f, g > 0` with `g s * E f(step s ·) ≤ f s`. Then
`(∏_{a ≤ i < b} g(s_i)) f(s_b) ≥ M f(s_a)` for some `a ≤ b ≤ T` has probability at most `(T + 1) / M`. -/
theorem wordProb_ratio_le {π : α → ℝ} (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) {f g : S → ℝ}
    (hf : ∀ s, 0 < f s) (hg : ∀ s, 0 < g s) (h : ∀ s, g s * ∑ x, π x * f (step s x) ≤ f s) {M : ℝ} (hM : 0 < M)
    (T : ℕ) (s : S) :
    wordProb π T {ω | ∃ a b : ℕ, a ≤ b ∧ b ≤ T ∧
      M * f (path step s ω a) ≤ (∏ i ∈ Ico a b, g (path step s ω i)) * f (path step s ω b)} ≤ (T + 1) / M := by
  sorry

end Chain

variable {n : ℕ}

/-- The law of a random gate: the edge `e` with probability `w e` and an independent coin with parameter `coefP q`. -/
def letterLaw (q : ℕ) (w : Edge n → ℝ) (x : Edge n × Bool) : ℝ :=
  w x.1 * if x.2 then coefP q else 1 - coefP q

/-- One gate of the voter chain. -/
def gateStep (A : Finset (Fin n)) (x : Edge n × Bool) : Finset (Fin n) := Coins.step A x.1 x.2

theorem letterLaw_nonneg (q : ℕ) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (x : Edge n × Bool) : 0 ≤ letterLaw q w x := by
  sorry

theorem sum_letterLaw (q : ℕ) {w : Edge n → ℝ} (h1 : ∑ e, w e = 1) : ∑ x, letterLaw q w x = 1 := by
  sorry

/-- The mean of `F` after one gate, edge by edge. -/
theorem sum_letterLaw_mul (q : ℕ) (w : Edge n → ℝ) (A : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    ∑ x, letterLaw q w x * F (gateStep A x) =
      ∑ e, w e * (coefP q * F (Coins.step A e true) + (1 - coefP q) * F (Coins.step A e false)) := by
  sorry

theorem wordEx_wordRun (q : ℕ) (w : Edge n → ℝ) (T : ℕ) (A : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    wordEx (letterLaw q w) T (fun ω => F (wordRun gateStep A ω)) = ∑ D, (annVoter q w ^ T) A D * F D := by
  sorry

/-- The probability that the voter chain from `A` is not absorbed after `T` gates. -/
theorem notAbs_eq_wordProb (q : ℕ) (w : Edge n → ℝ) (T : ℕ) (A : Finset (Fin n)) :
    ∑ D, (annVoter q w ^ T) A D * Coins.notAbs D =
      wordProb (letterLaw q w) T {ω | ∀ t ≤ T, ¬ Absorbed (path gateStep A ω t)} := by
  sorry

/-- The probability that the voter chain is not absorbed does not increase with the number of gates. -/
theorem notAbs_antitone (q : ℕ) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (A : Finset (Fin n)) :
    Antitone fun T : ℕ => ∑ D, (annVoter q w ^ T) A D * Coins.notAbs D := by
  sorry

end StrongDesign.SlowestGraph

end
