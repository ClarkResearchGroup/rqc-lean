import Designs.Weak.Relative.HigherMoments.EveryCircuit.Links
import Designs.Weak.Relative.HigherMoments.EveryCircuit.StepBoundsProof

/-!
# One window: the averaged state agrees along a tree of pairs of sites

Let `W` be a window, that is, a gate list that connects all sites, and `P` a partition of the sites into averaged
blocks. There are pairs of sites in different blocks, called links, that connect all blocks and can be divided into a
bounded number of classes, such that after the window the two blocks of each link agree on average: the product over the
links `{x, y}` of a class of `(L + V_{x,y})^τ` costs a constant factor for each block. Links of one class have no common
block. The links depend on the window and on the partition only, and all constants depend on `q` only. There is no
condition on the window besides connectedness: gates can be repeated, and their order and number are arbitrary.

## Main definitions and results

* `OneWindowBound q L a τ C m`: the statement for all windows and partitions, with at most `m` classes. Links are
  defined in `Instructions.lean` (`LinkFamily`), their product in `Reading.lean` (`linkWeight`).
* `oneWindowBound_of_stepBounds`: it follows from the operator inequalities for one step, with `a = 1` and `m = 5`.
  These inequalities are proved in `StepBoundsProof.lean` (`stepBounds`), with explicit constants.
* **`oneWindowBound`** (Proposition B), with the constants `windowL q`, `windowA q = 1`, `windowTau q`, `windowC q` and
  `windowClasses q = 5`.

The hypothesis `FineBound potPhi t a b Y` says that the squared norm of `Y` after the averages over the blocks of a
partition `P'` is at most `exp (b + a potPhi P')`, for every partition `P'`. So the conclusion replaces the operator
inequality `W* E_P (linkWeight) E_P W ≤ ∑ᵢ wᵢ E_(Pᵢ)` with `∑ᵢ wᵢ exp (a potPhi Pᵢ) ≤ exp (C N)`, and this is the only
form in which it is used.

The links are pairs of single sites and not pairs of blocks. On a state that is averaged over the blocks a site sees
what its block sees (`OneSite.lean`), and the growth of a union of blocks along a link needs only the two sites
(`exists_mean_regionLog_le`).
-/

open Matrix
open scoped InnerProductSpace

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (shiftRpow vecE)

variable {n : ℕ}

/-- **The bound for one window.** For every window `W` and every partition `P` there are links in at most `m` classes
such that the mean value of the product of each class in the state after the window and the averages over the blocks
costs at most `exp (C N)`, where `N` is the number of blocks. -/
def OneWindowBound (q : ℕ) (L a τ C : ℝ) (m : ℕ) : Prop :=
  ∀ {n : ℕ} (W : List (Edge n)), IsWindow W → ∀ P : List (Finset (Fin n)), ValidP P →
    ∃ Λ : List (List (Edge n)), Λ.length ≤ m ∧ LinkFamily P Λ ∧
      ∀ c ∈ Λ, ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α]
        (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (b : ℝ), FineBound potPhi t a b Y →
          (⟪vecE (partCE t α P (chanList t 0 α W Y)),
            linkWeight q t α L τ c (vecE (partCE t α P (chanList t 0 α W Y)))⟫_ℂ).re ≤ Real.exp (b + C * nBlocks P)

/-- **From the operator inequalities for one step to the bound for one window.** The threads of each class can be
finished with a bounded number of events for each block (`exists_links`), and each event has a bounded cost
(`reading_le`). -/
theorem oneWindowBound_of_stepBounds {q : ℕ} (hq : 2 ≤ q) {L C c b s₀ : ℝ} (h : StepBounds q L C c b s₀) :
    OneWindowBound q L 1 (readTau C c b s₀) (1 + 24 * readCost L C) 5 := by
  intro n W hW P hP
  obtain ⟨Λ, hΛ5, hΛ, hread⟩ := exists_links hW hP
  refine ⟨Λ, hΛ5, hΛ, fun d hd t α _ _ Y u hY => ?_⟩
  obtain ⟨W', T, k, f, hWW, hT, hrun, hk⟩ := hread d hd
  refine (reading_le hq h hP hΛ hd hT hWW hrun t α Y u hY).trans (Real.exp_le_exp.2 ?_)
  have h1 := potPhi_le P
  have h2 : ((k + (threadSites T).length : ℕ) : ℝ) ≤ 24 * nBlocks P := by exact_mod_cast hk
  have h3 := mul_le_mul_of_nonneg_left h2 h.readCost_nonneg
  linarith only [h1, h3]

/-! ### The constants -/

/-- The number that is added to the Casimir operators: the constant of the bound for the average over one gate. -/
def windowL (q : ℕ) : ℝ := gateL q

/-- The weight of the potential in the hypothesis on the state before the window. -/
def windowA (_q : ℕ) : ℝ := 1

/-- The exponent of the links. -/
def windowTau (q : ℕ) : ℝ := readTau (stepC q) (stepc q) (stepB q) stepS

/-- The price of one block. -/
def windowC (q : ℕ) : ℝ := 1 + 24 * readCost (gateL q) (stepC q)

/-- The number of classes of links. -/
def windowClasses (_q : ℕ) : ℕ := 5

/-- **Proposition B: the bound holds for every window**, with constants that depend on `q` only. -/
theorem oneWindowBound {q : ℕ} (hq : 2 ≤ q) : 1 ≤ windowL q ∧ GateAverageBound q (1 / 10) (windowL q) 0 1 ∧
    0 < windowA q ∧ windowA q ≤ 1 ∧ 0 < windowTau q ∧ windowTau q ≤ 1 ∧ 0 ≤ windowC q ∧
      OneWindowBound q (windowL q) (windowA q) (windowTau q) (windowC q) (windowClasses q) := by
  have h := stepBounds hq (one_le_gateL (one_le_two.trans hq)) (gateAverageBound_gateL hq)
  exact ⟨h.one_le_L, gateAverageBound_gateL hq, one_pos, le_rfl, h.readTau_pos, h.readTau_le,
    by linarith only [h.readCost_nonneg, show windowC q = 1 + 24 * readCost (gateL q) (stepC q) from rfl],
    oneWindowBound_of_stepBounds hq h⟩

end StrongKDesign

end
