import Misc.Designs.StrongKDesign.WeakStatement
import Misc.Designs.StrongKDesign.MiddleArbFree
import Misc.Designs.StrongKDesign.Middle.PathGapPos
import Misc.Designs.StrongKDesign.Brickwork.Middle.Cor45
import Misc.Designs.StrongKDesign.Middle.ArbStatic
import Misc.Designs.StrongKDesign.Middle.SectorInduction
import Misc.Designs.StrongKDesign.MiddleConstStatement

/-!
# Weak additive-error `k`-designs from `g`-sweeps and from brickwork: proofs

Proofs of the Statement Props of `Misc/Designs/StrongKDesign/WeakStatement.lean` (plan `Notes/plans/WEAK_K_DESIGN_PLAN.md`,
milestone M0). A weak `k`-design needs only the sectors `(p, 0)`, `p ≤ k`. These are ordinary sectors, so the
ordinary-sector part of the strong middle theorem applies directly, and no mixed-sector induction is needed.
* `g`-sweeps: the schedule is a prefix followed by a `SweepSeq` (`exists_sweepSeq`); the per-window bounds
  `winBound_large` (with the gluing bound `Drel_haarCE_le_sum_blocksV_arbEll` along the virtual path of each window,
  `vPath_exists`) and `winBound_small` feed `secLe_ordinary_arb` and `secLe_small_arb`.
* brickwork: `secLe_ordinary` (large system) and `Drel_brickState_le_small` (small system), both after `midNord`
  sweeps.
In both cases the entropy `D(Φρ‖EΦρ)` ends below `midTmin k ε ≤ 2ε²`, and quantum Pinsker
(`parErrLe_lawAvg_of_Drel`) gives the parallel error `≤ ε`.

## Main results

* `weakGSweep_explicit`, `weakGSweepGap : WeakGSweepGap`.
* `weakBrickwork_explicit`, `weakBrickworkSweepsGap : WeakBrickworkSweepsGap`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- An entropy bound `≤ 2ε²` after the gate list `l` (in `SecLe` form) is the hypothesis `EntropyLe` of the
Pinsker step. -/
theorem entropyLe_of_secLe {n q p p' : ℕ} {l : List (Edge n)} {ε : ℝ} (h : SecLe n q p p' l (2 * ε ^ 2)) :
    EntropyLe n q p p' l ε :=
  fun α _ _ ρ hρ hpd => h α ρ hρ hpd

/-- **Weak `k`-designs from `g`-sweeps, explicit form.** Given a lower bound `Δ > 0` on the path gap, a schedule on
`n ≥ 2` sites with `arbNord n q k g Δ ε` windows that are `g`-sweeps has weak `k`-error at most `ε`. -/
theorem weakGSweep_explicit {n q k g M : ℕ} {Δ ε : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 ≤ n)
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (S : Fin M → Edge n)
    (hS : HasWindows S (arbNord n q k g Δ ε) (IsGSweep g)) : WeakErrLe (lawAvg (q := q) S) k ε := by
  intro p hpk
  refine parErrLe_lawAvg_of_Drel S p 0 hε.le (entropyLe_of_secLe ?_)
  have hT : midTmin k ε ≤ 2 * ε ^ 2 := midTmin_le_midT hε
  have ht := midTmin_pos (k := k) hε
  obtain ⟨x, Sq, hx⟩ := exists_sweepSeq (one_le_arbNord hq hk hn hε hε2 hΔ) hS
  rw [hx]
  have hVP : ∀ B : List (Edge n), IsWindow B → Nonempty (VPath B) := fun _ hB => vPath_exists hn hB
  by_cases hn' : 2 * arbEll n q k ε ≤ n
  · have hwin : WinBound n q g p 0 (2 * arbA0 n q k g Δ ε) (midTmin k ε / 16) :=
      winBound_large hVP hq hk hn hε hε2 hΔ hgap hn' (by omega)
        (fun v α _ _ _ hρ htr => Drel_haarCE_le_sum_blocksV_arbEll v hq hk hn hε hε2 hn' p 0 (Or.inr rfl)
          (by omega) α hρ htr)
    exact (secLe_ordinary_arb hq hk hn hε hε2 hΔ (by omega) hwin x Sq le_rfl).mono hT
  · have hwin : WinBound n q g p 0 (arbA0 n q k g Δ ε) 0 :=
      winBound_small hVP hq hk hn hε hε2 hΔ hgap (by omega) (by omega)
    exact (secLe_small_arb hq hk hn hε hε2 hΔ (by omega) hwin x Sq le_rfl).mono (by linarith)

/-- **Weak `k`-designs from `g`-sweeps.** -/
theorem weakGSweepGap : WeakGSweepGap := by
  intro n q k g M S ε hn hq hk hε hε2 hS
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  exact weakGSweep_explicit hgap (pathGapGe_pathGap q k) hn hq hk hε hε2 S hS

/-- **Weak `k`-designs from `D`-dimensional brickwork, explicit form.** Given a lower bound `Δ > 0` on the path gap,
brickwork of `s ≥ midNord L D q k Δ ε` sweeps in a brick order has weak `k`-error at most `ε`. -/
theorem weakBrickwork_explicit {L D q k s M : ℕ} {Δ ε : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hD : 1 ≤ D)
    (hL : 2 ≤ L) (hq : 2 ≤ q) (hk : 1 ≤ k) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ) (S : Fin M → Edge (L ^ D)) (hS : List.ofFn S = brickwork L D (2 * D * s) σ)
    (hN : midNord L D q k Δ ε ≤ s) : WeakErrLe (lawAvg (q := q) S) k ε := by
  intro p hpk
  refine parErrLe_lawAvg_of_Drel S p 0 hε.le (entropyLe_of_secLe ?_)
  have hT : midTmin k ε ≤ 2 * ε ^ 2 := midTmin_le_midT hε
  have ht := midTmin_pos (k := k) hε
  rw [hS]
  by_cases hn : 2 * midEll L D q k ε ≤ L ^ D
  · have h := secLe_ordinary hq hk hL hD hε hε2 hΔ hgap hn (p := p) (p' := 0) (Or.inr rfl) (by omega) hσ [] hN
    rw [List.nil_append] at h
    exact h.mono hT
  · intro α _ _ ρ hρ hpd
    have h := Drel_brickState_le_small p 0 α hq hk hL hD hε hε2 hΔ hgap (by omega) (by omega) hσ hN hpd hρ.2
    exact h.trans (by linarith)

/-- **Weak `k`-designs from `D`-dimensional brickwork.** -/
theorem weakBrickworkSweepsGap : WeakBrickworkSweepsGap := by
  intro L D q k s M σ S ε hD hL hq hk hε hε2 hσ hS hN
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  exact weakBrickwork_explicit hgap (pathGapGe_pathGap q k) hD hL hq hk hε hε2 hσ S hS hN

end StrongKDesign
