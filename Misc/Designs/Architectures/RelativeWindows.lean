import Designs.Weak.Relative.SecondMoments.Architectures
import Misc.Designs.Architectures.RelativeWindowsStatement
import Designs.TwoCopies.ConflictCounts.FixedSchedule
import Designs.Operational.Relative
import Designs.Operational.RelativeForms

/-!
# Relative error for fixed schedules through the crossing rate: proofs

Proofs of `Misc/Designs/Architectures/RelativeWindowsStatement.lean`, from `relativeDesignBlocks` and the crossing rate `1` of a
connected window.

## Main results

* `relativeDesignWindows`, `relativeDesignBrickwork`.
* `isRelativeTwoDesign_iff_weakRelLe`: `X.IsRelativeTwoDesign q ε` is weak relative error of order 2 for the law of `X`.
-/

open Finset Real

noncomputable section

namespace StrongDesign

open RandomSchedule StrongKDesign

variable {n q : ℕ}

/-- `IsRelativeTwoDesign` is weak relative error of order `2` for the law of the random circuit. -/
theorem isRelativeTwoDesign_iff_weakRelLe (hq : 1 ≤ q) (X : RandomSchedule n) (ε : ℝ) :
    X.IsRelativeTwoDesign q ε ↔ WeakRelLe (randLaw q X) 2 ε :=
  moment_iff_weakRelLe hq X ε

private theorem sum_concat_fixed (Ls : List (List (Edge n))) (F : List (Edge n) → ℂ) :
    ∑ ω, ((concat (Ls.map RandomSchedule.fixed)).prob ω : ℂ) * F ((concat (Ls.map RandomSchedule.fixed)).sched ω) =
      F Ls.flatten := by
  induction Ls generalizing F with
  | nil =>
    change ∑ _ω : Unit, ((1 : ℝ) : ℂ) * F [] = _
    simp
  | cons L Ls ih =>
    change ∑ ω : Unit × (concat (Ls.map RandomSchedule.fixed)).Ω,
      ((1 * (concat (Ls.map RandomSchedule.fixed)).prob ω.2 : ℝ) : ℂ) *
        F (L ++ (concat (Ls.map RandomSchedule.fixed)).sched ω.2) = _
    rw [Fintype.sum_prod_type]
    simp only [one_mul, univ_unique, sum_const, card_singleton, one_smul]
    exact ih fun S => F (L ++ S)

/-- The two-copy channel of a fixed schedule is that of its pieces, seen as deterministic blocks. -/
private theorem moment_concat_fixed (Ls : List (List (Edge n))) {R : Type} [Fintype R] [DecidableEq R]
    (ρ : TwoCopyOp n q R) :
    (concat (Ls.map RandomSchedule.fixed)).moment ρ = (RandomSchedule.fixed Ls.flatten).moment ρ := by
  ext a b
  have h := sum_concat_fixed Ls fun S => ∫ g, twoCopyConj (circuit S.get g) ρ a b ∂ gateMeasure q S.length
  refine h.trans ?_
  change _ = ∑ _ω : Unit, ((1 : ℝ) : ℂ) *
    ∫ g, twoCopyConj (circuit Ls.flatten.get g) ρ a b ∂ gateMeasure q Ls.flatten.length
  simp

theorem relativeDesignWindows : RelativeDesignWindows := by
  intro n q M R _ S ε hq hn hε hε1 hW hR
  obtain ⟨W, Bw, hP, hS⟩ := hW
  have hflat : List.ofFn S = (W 0 :: (List.ofFn fun k : Fin R => [Bw k, W k.succ]).flatten).flatten := by
    rw [hS, List.flatten_cons, List.flatten_flatten, List.map_ofFn]
    congr 2
    exact congrArg List.ofFn (funext fun k => by simp)
  have hcount : R ≤ countBlocks (fun B : RandomSchedule n => 1 ≤ B.crossingRate)
      ((W 0 :: (List.ofFn fun k : Fin R => [Bw k, W k.succ]).flatten).map RandomSchedule.fixed) := by
    refine (FixedSchedule.le_countBlocks_windows (P := fun B => 1 ≤ B.crossingRate) R Bw (fun k => W k.succ)
      fun k => (crossingRateConnected n _ hn fun _ _ => hP k).ge).trans ?_
    classical
    unfold countBlocks
    rw [List.map_cons, List.countP_cons]
    exact Nat.le_add_right _ _
  have h := (isRelativeTwoDesign_iff_weakRelLe (q := q) (by omega) _ ε).2
    ((isRelativeDesign_scheduleLaw_iff (by omega) _ 2 ε).1
      (relativeDesignBlocks n q hq hn 1 ε _ R one_pos hε hε1 hcount (by rwa [div_one])))
  rw [hflat]
  refine ⟨fun A _ _ ρ hρ => ?_, fun A _ _ ρ hρ => ?_⟩
  · rw [← moment_concat_fixed]
    exact h.1 A ρ hρ
  · rw [← moment_concat_fixed]
    exact h.2 A ρ hρ

theorem relativeDesignBrickwork : RelativeDesignBrickwork := by
  intro L D q T M _ σ S ε hD hL hq hε hε1 hσ hS hT
  have hn : 2 ≤ L ^ D := hL.trans (le_self_pow (by omega) (by omega))
  refine relativeDesignWindows (L ^ D) q M (T / (2 * D)) S ε hq hn hε hε1
    (hasWindows_mono (fun B hB => GridD.isWindow_of_gridD (by omega) hB)
      (GridDBrick.hasWindows_brickwork hσ hS)) ?_
  have h1 : T < 2 * D * (T / (2 * D) + 1) := Nat.lt_mul_div_succ T (by omega)
  have h2 : (T : ℝ) < 2 * D * (((T / (2 * D) : ℕ) : ℝ) + 1) := by exact_mod_cast h1
  have hD' : (0 : ℝ) < 2 * D := by exact_mod_cast (by omega : 0 < 2 * D)
  have h3 := lt_of_mul_lt_mul_left (hT.trans_lt h2) hD'.le
  rw [Nat.cast_pow]
  linarith only [h3]

end StrongDesign
