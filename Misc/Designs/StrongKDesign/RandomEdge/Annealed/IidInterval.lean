import Misc.Designs.StrongKDesign.RandomEdge.Annealed.Chan
import Misc.Designs.StrongKDesign.Sandwich.Assembly3
import Designs.Model.Windows
import Designs.Model.RandomEdgeUniform
import Misc.Designs.StrongKDesign.Recursion
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.LadderLemmas

/-!
# The interval layout for i.i.d. uniformly random gates

The analogue of `Misc/Designs/StrongKDesign/Interval.lean` (and of `interval_ladder_noOS`, `NoOS.lean`) for the circuit
of `T` i.i.d. uniformly random gates, whose law is `iidLaw n q T`. A block of `ℓ` i.i.d. gates has law `iidLaw n q ℓ`,
the concatenation of blocks of lengths `ℓ₁, ℓ₂` is the block of length `ℓ₁ + ℓ₂`, and the law is its own inverse. So the
layout is described by block lengths alone: the blocks `L₀ M₁ L₂ … L_{2k−4}` have lengths `ℓ 0, ℓ 1, …`, and a run of
`j` consecutive blocks from block `i` has `runLen ℓ i j = Σ_{t < j} ℓ (i + t)` gates. The step from level `r − 1` to
`r` is the hypothesis `hlev : IidLevel n q` (`Annealed/Chan.lean`), the i.i.d. form of `sErrLe_level`.

## Main definitions

## Main results

* `iid_interval_sErrLe`: the induction, for an arbitrary sequence of accuracies;
* `sErrLe_iidLaw_of_blocks`: with the ladder `ε_{r−1} = ε_r²/κ`, `κ ≥ 136`: if every block of at least `TL` gates
  has strong 2-error at most `kEpsTwo κ ε k` and every block of at least `TL + TM` gates has `a→_k ≤ kTheta κ ε k`,
  then `T ≥ (k − 1) TL + (k − 2) TM` gates have strong `k`-error at most `ε`.
-/

open Matrix

noncomputable section

namespace StrongKDesign

section

open StrongDesign

variable {n q k : ℕ}

/-! ## Run lengths -/

/-- The number of gates of the `j` consecutive blocks `i, …, i + j − 1` of lengths `ℓ`. -/
def runLen (ℓ : ℕ → ℕ) (i j : ℕ) : ℕ := ∑ t ∈ Finset.range j, ℓ (i + t)

theorem runLen_add (ℓ : ℕ → ℕ) (i j l : ℕ) : runLen ℓ i (j + l) = runLen ℓ i j + runLen ℓ (i + j) l := by
  unfold runLen
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc]

theorem runLen_one (ℓ : ℕ → ℕ) (i : ℕ) : runLen ℓ i 1 = ℓ i := by
  simp [runLen]

theorem runLen_two (ℓ : ℕ → ℕ) (i : ℕ) : runLen ℓ i 2 = ℓ i + ℓ (i + 1) := by
  simp [runLen, Finset.sum_range_succ]

end

open StrongDesign

variable {n q k : ℕ}

/-! ## The induction -/

/-- The i.i.d. interval layout, for arbitrary accuracies `e m` (the accuracy of runs of `2m + 1` blocks, i.e. of
level `r = m + 2`). The blocks `0, …, N − 1` are used. -/
theorem iid_interval_sErrLe (hlev : IidLevel n q) (hn : 2 ≤ n) {N : ℕ} (ℓ : ℕ → ℕ) (e : ℕ → ℝ) (θ : ℝ)
    (hL : ∀ i, 2 * i < N → SErrLe (iidLaw n q (ℓ (2 * i))) 2 (e 0))
    (hW : ∀ i, 2 * i + 2 < N → AFwdLe (iidLaw n q (ℓ (2 * i) + ℓ (2 * i + 1))) k θ)
    (hW' : ∀ i, 2 * i + 2 < N → AFwdLe (iidLaw n q (ℓ (2 * i + 1) + ℓ (2 * i + 2))) k θ)
    (he : ∀ m, m + 3 ≤ k → θ + 2 * e m + 4 * Real.sqrt (2 * e m) ≤ e (m + 1)) :
    ∀ m, m + 2 ≤ k → ∀ i, 2 * i + 2 * m + 1 ≤ N →
      SErrLe (iidLaw n q (runLen ℓ (2 * i) (2 * m + 1))) (m + 2) (e m) := by
  intro m
  induction m with
  | zero =>
    intro _ i hi
    rw [show 2 * 0 + 1 = 1 from rfl, runLen_one]
    exact hL i (by omega)
  | succ m ih =>
    intro hm i hi
    have hm' : m + 2 ≤ k := by omega
    have hk1 : m + 3 - 1 = m + 2 := by omega
    have h₁ : runLen ℓ (2 * i) (2 * (m + 1) + 1) =
        (ℓ (2 * i) + ℓ (2 * i + 1)) + runLen ℓ (2 * (i + 1)) (2 * m + 1) := by
      rw [show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by ring, runLen_add, runLen_two,
        show 2 * i + 2 = 2 * (i + 1) by ring]
    have h₂ : runLen ℓ (2 * i) (2 * (m + 1) + 1) =
        runLen ℓ (2 * i) (2 * m + 1) + (ℓ (2 * (i + m) + 1) + ℓ (2 * (i + m) + 2)) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, runLen_add, runLen_two,
        show 2 * i + (2 * m + 1) = 2 * (i + m) + 1 by ring]
    have hstep := hlev hn (m + 3) (by omega) (e m) θ (runLen ℓ (2 * (i + 1)) (2 * m + 1))
      (ℓ (2 * i) + ℓ (2 * i + 1)) (runLen ℓ (2 * i) (2 * m + 1)) (ℓ (2 * (i + m) + 1) + ℓ (2 * (i + m) + 2))
      (h₁.symm.trans h₂) (by rw [hk1]; exact ih hm' (i + 1) (by omega)) (aFwdLe_mono_k (hW i (by omega)) hm)
      (by rw [hk1]; exact ih hm' i (by omega)) (aFwdLe_mono_k (hW' (i + m) (by omega)) hm)
    rw [h₁]
    exact sErrLe_mono hstep (he m hm)

/-! ## With the accuracy ladder -/

/-- The i.i.d. interval layout with the ladder `ε_{r−1} = ε_r²/κ`, `κ ≥ 136`, on the `2k − 3` blocks
`runLen ℓ 0 (2k − 3)`. Each `L` block (even index) has strong 2-error at most `ε_2 = ladder κ ε (k − 2)`; each pair
`L M` and each pair `M L` has `a→_k ≤ θ = ladder κ ε (k − 3) / 2`. -/
private theorem iid_interval_ladder (hlev : IidLevel n q) (hn : 2 ≤ n) (hk : 2 ≤ k) {κ ε : ℝ} (hκ : 136 ≤ κ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (ℓ : ℕ → ℕ)
    (hL : ∀ i, 2 * i < 2 * k - 3 → SErrLe (iidLaw n q (ℓ (2 * i))) 2 (ladder κ ε (k - 2)))
    (hW : ∀ i, 2 * i + 2 < 2 * k - 3 →
      AFwdLe (iidLaw n q (ℓ (2 * i) + ℓ (2 * i + 1))) k (ladder κ ε (k - 3) / 2))
    (hW' : ∀ i, 2 * i + 2 < 2 * k - 3 →
      AFwdLe (iidLaw n q (ℓ (2 * i + 1) + ℓ (2 * i + 2))) k (ladder κ ε (k - 3) / 2)) :
    SErrLe (iidLaw n q (runLen ℓ 0 (2 * k - 3))) k ε := by
  have hκ1 : (1 : ℝ) ≤ κ := by linarith
  have h := iid_interval_sErrLe (k := k) (N := 2 * k - 3) hlev hn ℓ (fun m => ladder κ ε (k - 2 - m))
    (ladder κ ε (k - 3) / 2) (by simpa using hL) hW hW' ?_ (k - 2) (by omega) 0 (by omega)
  · rw [show 2 * 0 = 0 from rfl, show 2 * (k - 2) + 1 = 2 * k - 3 by omega,
      show k - 2 + 2 = k by omega, show k - 2 - (k - 2) = 0 by omega, ladder_zero] at h
    exact h
  · intro m hm
    have hj : k - 2 - m = (k - 2 - (m + 1)) + 1 := by omega
    show _ ≤ ladder κ ε (k - 2 - (m + 1))
    rw [hj, ladder_succ]
    refine ladder_step_le_of_le hκ (ladder_nonneg (by linarith) hε0 _) (ladder_le_one hκ1 hε0 hε1 _) ?_
    have := ladder_antitone hκ1 hε0 hε1 (show k - 2 - (m + 1) ≤ k - 3 by omega)
    linarith

/-- The alternating block lengths: `TL` at even, `TM` at odd indices. -/
private def iidBase (TL TM : ℕ) (j : ℕ) : ℕ := if j % 2 = 0 then TL else TM

private theorem sum_iidBase (TL TM m : ℕ) :
    ∑ t ∈ Finset.range (2 * m + 1), iidBase TL TM t = (m + 1) * TL + m * TM := by
  induction m with
  | zero => simp [iidBase]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    have h2 : (2 * m + 1 + 1) % 2 = 0 := by omega
    simp only [iidBase, h1, h2, one_ne_zero, ↓reduceIte]
    ring

/-- **The i.i.d. interval layout, counted in gates.** If every block of at least `TL` i.i.d. gates has strong
2-error at most `kEpsTwo κ ε k` and every block of at least `TL + TM` gates has `a→_k ≤ kTheta κ ε k`, then
`T ≥ (k − 1) TL + (k − 2) TM` i.i.d. gates have strong `k`-error at most `ε`. The blocks are `L` blocks of `TL`
gates and `M` blocks of `TM` gates, with the surplus `T − (k − 1) TL − (k − 2) TM` in the last `L` block. -/
theorem sErrLe_iidLaw_of_blocks (hlev : IidLevel n q) (hn : 2 ≤ n) (hk : 3 ≤ k) {κ ε : ℝ} (hκ : 136 ≤ κ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {TL TM T : ℕ}
    (hL : ∀ m, TL ≤ m → SErrLe (iidLaw n q m) 2 (kEpsTwo κ ε k))
    (hMid : ∀ m, TL + TM ≤ m → AFwdLe (iidLaw n q m) k (kTheta κ ε k))
    (hT : (k - 1) * TL + (k - 2) * TM ≤ T) :
    SErrLe (iidLaw n q T) k ε := by
  have hκ0 : κ ≠ 0 := by intro h; rw [h] at hκ; norm_num at hκ
  set r := T - ((k - 1) * TL + (k - 2) * TM) with hr
  let ℓ : ℕ → ℕ := fun j => iidBase TL TM j + if j = 2 * k - 4 then r else 0
  have hev : ∀ j, j % 2 = 0 → TL ≤ ℓ j := fun j hj => by
    simp only [ℓ, iidBase, hj, ↓reduceIte]; omega
  have hod : ∀ j, j % 2 = 1 → TM ≤ ℓ j := fun j hj => by
    simp only [ℓ, iidBase, hj, one_ne_zero, ↓reduceIte]; omega
  have hlen : runLen ℓ 0 (2 * k - 3) = T := by
    unfold runLen
    simp only [Nat.zero_add, ℓ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
    have hc : 2 * k - 4 < 2 * (k - 2) + 1 := by omega
    rw [show 2 * k - 3 = 2 * (k - 2) + 1 by omega, sum_iidBase, show k - 2 + 1 = k - 1 by omega]
    simp only [hc, ↓reduceIte]
    omega
  have h := iid_interval_ladder (k := k) hlev hn (by omega) hκ hε0.le hε1 ℓ
    (fun i _ => by
      rw [← kEpsTwo_eq hκ0]; exact hL _ (hev _ (by omega)))
    (fun i _ => by
      rw [← kTheta_eq hκ0]; exact hMid _ (Nat.add_le_add (hev _ (by omega)) (hod _ (by omega))))
    (fun i _ => by
      rw [← kTheta_eq hκ0]
      exact hMid _ (by rw [Nat.add_comm TL]; exact Nat.add_le_add (hod _ (by omega)) (hev _ (by omega))))
  rwa [hlen] at h

end StrongKDesign
