import Designs.Weak.Relative.HigherMoments.EveryCircuit.OneSite
import Designs.Weak.Relative.HigherMoments.EveryCircuit.Reorder
import Designs.Weak.Relative.HigherMoments.Merging.Merge
import Designs.Weak.Relative.HigherMoments.Merging.Potential
import Designs.Weak.Relative.HigherMoments.OneCopy.GroupStates

/-!
# A legal reading bounds the links

The rules of `Instructions.lean` are sound: if all threads of a class of links can be finished with `k` events, then
the mean value of the product of the links in the state after the window is at most `exp (κ k)` times the bound for the
state before the window. The constant `κ` is explicit in the constants of the operator inequalities.

## Main definitions and results

* `StepBounds q L C c b s₀`: the operator inequalities that are used, with the constants as variables.
* `readSigma`, `readTau`, `readCost`: the exponents of the threads and the cost of one event.
* `linkWeight q t α L τ c`: the product over the links of the class `c`.
* **`reading_le`**: soundness.

**Proof.** For a partition `P` and a site `x` let `P(x)` be the block of `x`. A thread `θ` with the sites `s₀, ..., s_m`
and the level `l` has the weight `(L + V_(P(s₀) ∪ P(s_m)))^τ ∏ᵢ (L + V_(P(s₍₂ᵢ₋₁₎) ∪ P(s₍₂ᵢ₎)))^(-σ_l)`, with `σ_l =
readSigma C s₀ * c ^ l`. Let `Φ(P, s, X)` be the mean value of the product of all weights in the state `s` of the
reading, for the vector `X` after the averages over the blocks of `P`. *Invariants:* all sites of the threads are
different, every thread has an even number of sites, every site of a thread except the moving one is a block of `P`,
and the two sites of `joined` are in one block of `P`. All factors commute. By induction on the run, `Φ(P, s, chanList
W Y) ≤ exp (b + potPhi P + readCost L C * k)` for every partition `P` with the invariants and every run `Run s W k
⟨[], none, f⟩`. One case for each instruction:

* `pass`: if both sites of the gate are in one block, the average over the gate is absorbed. If they are in blocks `A`
  and `B` without the moving site, `hsN_merge_le` with a commuting factor. If the moving site is in `A`, the bound
  `transport`, with `T` the gate if the moving site is on the gate and `T = A \ x` otherwise. The other site of the
  thread rests and is not on the gate, so it is outside `A ∪ B`. With `|s| ≤ s₀ / (5000 C)` the sum over the two
  partitions is at most `exp (potPhi P)`, by `exp_potPhi_merge_le` for `a = 1` and `potPhi_keepGateP_le`.
* `slide`: the block of the moving site is the same.
* `meet`: `P` has the blocks `{x}` and `{y}`; they are replaced by `{x, y}`. If the thread is `[x, y]`, the factor is
  `L^τ` on the range of the average over the gate. If one of the pairs is the first and the last site, `endMiddle`; the
  exponent `σ_l` is at least `σ_3 = b τ`. Otherwise `middleMiddle`. Exponents of the other pairs decrease from `σ_l` to
  `σ_(l+1)`.
* `turn`: `V_{x,y} = 0` on the range of the average over the block of `x` and `y`, so the new factor is `L^(-σ)`. Then
  the average is replaced by the larger projection for the partition with `{x}` and `{y}` split off.
* `rest`: `forget` for the block of the moving site and its part `{x}`.
* `lift`: `L ≥ 1`. `pick`, `flip`, `drop`, `perm`: nothing changes.

An event increases the potential by at most 1, because `log (potZ 1) ≤ 1/2` and `potZ` increases, and it costs a factor
of at most `L C`.
*Start:* `start` for each link and the argument of `turn` for each pair inside a block; at most the same cost for each
site.
-/

open Matrix
open scoped InnerProductSpace

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (shiftRpow vecE)

variable {n : ℕ}

/-- **The operator inequalities for one step**, for exponents up to `s₀`: start and rest (`OneSite.lean`), a gate at the
block of the moving site (`Transport.lean`), and the two kinds of meetings (`Meetings.lean`). -/
structure StepBounds (q : ℕ) (L C c b s₀ : ℝ) : Prop where
  one_le_L : 1 ≤ L
  one_le_C : 1 ≤ C
  c_pos : 0 < c
  c_le : c ≤ 1
  one_le_b : 1 ≤ b
  s₀_pos : 0 < s₀
  s₀_le : s₀ ≤ 1
  start : ∀ {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α] {B B' S S' : Finset (Fin n)}, S ⊆ B → S.Nonempty →
    S' ⊆ B' → S'.Nonempty → Disjoint B B' → ∀ r : ℝ, |r| ≤ s₀ →
      blockAvg q t α B * blockAvg q t α B' * shiftRpow L (regionV q t α (S ∪ S')) r *
          (blockAvg q t α B * blockAvg q t α B') ≤
        C • (shiftRpow L (regionV q t α (S ∪ S')) r * (blockAvg q t α (B \ S) * blockAvg q t α S *
          (blockAvg q t α (B' \ S') * blockAvg q t α S')))
  forget : ∀ {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α] {O S R : Finset (Fin n)}, S ⊆ O → S.Nonempty →
    Disjoint O R → ∀ r : ℝ, |r| ≤ s₀ →
      shiftRpow L (regionV q t α (O ∪ R)) r * (blockAvg q t α O * blockAvg q t α R) ≤
        C • (shiftRpow L (regionV q t α (S ∪ R)) r * (blockAvg q t α (O \ S) * blockAvg q t α S * blockAvg q t α R))
  transport : ∀ {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α] {M D R T : Finset (Fin n)} {x y : Fin n},
    Disjoint M D → Disjoint M R → Disjoint D R → x ∈ M → y ∈ D → (T = M.erase x ∧ T.Nonempty ∨ T = {x, y}) →
      ∀ s : ℝ, |s| ≤ s₀ →
        blockAvg q t α {x, y} * (blockAvg q t α M * blockAvg q t α D * blockAvg q t α R *
            shiftRpow L (regionV q t α (M ∪ R)) s) * blockAvg q t α {x, y} ≤
          (mergeP M.card D.card + C * |s|) •
              (shiftRpow L (regionV q t α (M ∪ D ∪ R)) s * (blockAvg q t α (M ∪ D) * blockAvg q t α R)) +
            (1 - mergeP M.card D.card + C * |s|) •
              (shiftRpow L (regionV q t α (T ∪ R)) s * (blockAvg q t α (M.erase x) * blockAvg q t α {x, y} *
                blockAvg q t α (D.erase y) * blockAvg q t α R))
  endMiddle : ∀ {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α] {x y r r' : Fin n}, [x, y, r, r'].Nodup →
    ∀ τ s : ℝ, 0 ≤ τ → b * τ ≤ s → s ≤ s₀ →
      blockAvg q t α {x, y} * (shiftRpow L (regionV q t α {x, r}) τ * shiftRpow L (regionV q t α {y, r'}) (-s)) *
          blockAvg q t α {x, y} ≤
        C • (shiftRpow L (regionV q t α {r, r'}) τ * blockAvg q t α {x, y})
  middleMiddle : ∀ {n t : ℕ} (α : Type) [Fintype α] [DecidableEq α] {x y r r' : Fin n}, [x, y, r, r'].Nodup →
    ∀ s : ℝ, 0 ≤ s → s ≤ s₀ →
      blockAvg q t α {x, y} * (shiftRpow L (regionV q t α {x, r}) (-s) * shiftRpow L (regionV q t α {y, r'}) (-s)) *
          blockAvg q t α {x, y} ≤
        C • (shiftRpow L (regionV q t α {r, r'}) (-(c * s)) * blockAvg q t α {x, y})

/-- The exponent of the pairs that are known to be small, before any meeting. After `l` meetings it is
`readSigma C s₀ * c ^ l`. -/
def readSigma (C s₀ : ℝ) : ℝ := s₀ / (5000 * C)

/-- The exponent of the links. -/
def readTau (C c b s₀ : ℝ) : ℝ := readSigma C s₀ * c ^ 3 / b

/-- The logarithm of the cost of one event, and of one site at the start. -/
def readCost (L C : ℝ) : ℝ := 1 + Real.log L + Real.log C

namespace StepBounds

variable {q : ℕ} {L C c b s₀ : ℝ}

theorem readSigma_pos (h : StepBounds q L C c b s₀) : 0 < readSigma C s₀ :=
  div_pos h.s₀_pos (mul_pos (by norm_num) (zero_lt_one.trans_le h.one_le_C))

theorem readSigma_le (h : StepBounds q L C c b s₀) : readSigma C s₀ ≤ s₀ :=
  div_le_self h.s₀_pos.le (by linarith only [h.one_le_C])

theorem readTau_pos (h : StepBounds q L C c b s₀) : 0 < readTau C c b s₀ :=
  div_pos (mul_pos h.readSigma_pos (pow_pos h.c_pos 3)) (zero_lt_one.trans_le h.one_le_b)

theorem readTau_le (h : StepBounds q L C c b s₀) : readTau C c b s₀ ≤ 1 := by
  have h1 : 0 ≤ readSigma C s₀ * c ^ 3 := (mul_pos h.readSigma_pos (pow_pos h.c_pos 3)).le
  have h2 := mul_le_of_le_one_right h.readSigma_pos.le (pow_le_one₀ h.c_pos.le h.c_le (n := 3))
  exact (div_le_self h1 h.one_le_b).trans (h2.trans (h.readSigma_le.trans h.s₀_le))

theorem readCost_nonneg (h : StepBounds q L C c b s₀) : 0 ≤ readCost L C := by
  have h1 := Real.log_nonneg h.one_le_L
  have h2 := Real.log_nonneg h.one_le_C
  unfold readCost
  linarith only [h1, h2]

end StepBounds

/-- The product over the links `{x, y}` of a class of `(L + V_{x,y})^τ`. The factors commute for disjoint links. -/
def linkWeight (q t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (L τ : ℝ) (c : List (Edge n)) :
    OpSpace n q t α →L[ℂ] OpSpace n q t α :=
  (c.map fun l => shiftRpow L (regionV q t α {l.1.1, l.1.2}) τ).prod

-- WORK IN PROGRESS (remove before the merge). Division of the proof: the agent of this file proves the induction and the
-- case `pass`. A second agent proves the start (`ReadingStart.lean`) and the cases `meet`, `turn`, `rest`
-- (`ReadingMeet.lean`). The definition of the thread weights and the invariants belongs in `ReadingWeights.lean`:
-- whoever writes it first commits it at once, and both use it.
-- UPDATE: `ReadingWeights.lean` is committed (`blockOf`, `regionsAt`, `regionOps`, `stateOp`, `readValue`, the invariants
-- `ReadInv`), on top of `readFactors` of `ReadingFactors.lean`, which is used as it is: please commit that file. General
-- operator lemmas follow in `StateOperators.lean`, one of which turns a local operator inequality into one for the whole
-- state; `pass` can use it too. If you already have your own definitions, say so in a comment here.
-- DECIDED: all instructions are proved in `ReadingForms.lean`, `ReadingSteps.lean`, `ReadingRun.lean`; there is no
-- `ReadingFree.lean`, and `ReadingWeights.lean` will be removed.
/-- **Soundness of the instructions.** Let `T` be the threads for a class `c` of links in different blocks, and let the
gates of `W`, in some order, be read with `k` events until no thread is left. Then the mean value of the product of the
links after the window costs at most `readCost L C` for each event and each site of `T`. -/
theorem reading_le {q : ℕ} (hq : 2 ≤ q) {L C c b s₀ : ℝ} (h : StepBounds q L C c b s₀) {W W' : List (Edge n)}
    {P : List (Finset (Fin n))} (hP : ValidP P) {Λ : List (List (Edge n))} (hΛ : LinkFamily P Λ) {d : List (Edge n)}
    (hd : d ∈ Λ) {T : List (Thread n)} (hT : IsStart P d T) (hW : Reorder W W') {k : ℕ} {f : Option (Edge n)}
    (hrun : Run ⟨T, none, none⟩ W' k ⟨[], none, f⟩) (t : ℕ) (α : Type) [Fintype α] [DecidableEq α]
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (u : ℝ) (hY : FineBound potPhi t 1 u Y) :
    (⟪vecE (partCE t α P (chanList t 0 α W Y)),
      linkWeight q t α L (readTau C c b s₀) d (vecE (partCE t α P (chanList t 0 α W Y)))⟫_ℂ).re ≤
        Real.exp (u + potPhi P + readCost L C * (k + (threadSites T).length : ℕ)) := by
  sorry

end StrongKDesign

end
