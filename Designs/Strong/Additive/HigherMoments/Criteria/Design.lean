import Designs.KCopies.TwoHalves.Layout
import Designs.Model.ChoiAdaptive
import Designs.Model.Compose
import Designs.Model.ErrorStatement
import Designs.Model.MiddleStatement
import Designs.Model.TwoCopies
import Designs.Model.Windows
import Designs.Operational.Strong
import Designs.Operational.TwoQuery
import Designs.Strong.Additive.HigherMoments.Criteria.Middle
import Designs.Strong.Additive.HigherMoments.Criteria.Statement
import Results.Strong.Additive.HigherMoments.Criteria
import RqcLean.Channel.Index

/-!
# Strong `k`-designs for general fixed circuits: proofs

Proofs of `MiddleGSweepGapP` (`Statement.lean`) and of `WindowsKDesign`
(`Results/Strong/Additive/HigherMoments/Criteria.lean`). The middle theorem is `middleGSweep_pathGapP`
(`Middle.lean`), whose count is `NarbP` and whose seed accuracy is `etaArbP`.

## Main results

* `middleGSweepGapP : MiddleGSweepGapP`.
* **`windowsKDesign : WindowsKDesign`**: two halves, each a 2-design and a middle part, joined by `cascadeLift`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **`MiddleGSweepGapP`** (`Statement.lean`): `middleGSweep_pathGapP`. -/
theorem middleGSweepGapP : MiddleGSweepGapP := fun _ _ _ _ hq hk =>
  middleGSweep_pathGapP hq hk

/-- **`WindowsKDesign`** (`Results/Strong/Additive/HigherMoments/Criteria.lean`). The windows are dealt out in order as
seed, middle, middle, seed. The middle theorem `middleGSweepGapP` bounds the first half for the forward law and the
second half for the inverse law, and `cascadeLift` joins the halves. -/
theorem windowsKDesign : WindowsKDesign := by
  intro n q k g P R₂ ε R M S hn hq hg hk hε0 hε1 hK2 hP hS hR
  change 2 * ⌈R₂ (etaArbP n q k (headlineTheta ε k))⌉₊ +
    2 * NarbP n q k g (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) (headlineTheta ε k) ≤ R at hR
  have hθ0 : 0 < headlineTheta ε k := headlineTheta_pos hε0
  have hθ1 : headlineTheta ε k ≤ 1 / 2 := headlineTheta_le_half hε0 hε1
  have hmid := middleGSweepGapP n q k g hq hk hn hq hg (headlineTheta ε k) hθ0 hθ1
  have hη0 : 0 < etaArbP n q k (headlineTheta ε k) :=
    etaArb_pos hq (by omega) hn hθ0
  have hη1 : etaArbP n q k (headlineTheta ε k) ≤ 1 :=
    etaArb_le_one hq (by omega) hn hθ0 hθ1
  set s := ⌈R₂ (etaArbP n q k (headlineTheta ε k))⌉₊ with hs
  set N := NarbP n q k g (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) (headlineTheta ε k) with hN
  have hS' : HasWindowsL (List.ofFn S) (s + (N + (N + (s + (R - (2 * s + 2 * N)))))) P := by
    rw [show s + (N + (N + (s + (R - (2 * s + 2 * N))))) = R by omega]
    exact hS
  obtain ⟨l₁, m₁, hl, h₁, hm₁⟩ := hasWindowsL_split _ _ _ hS'
  obtain ⟨l₂, m₂, rfl, h₂, hm₂⟩ := hasWindowsL_split _ _ _ hm₁
  obtain ⟨l₃, m₃, rfl, h₃, hm₃⟩ := hasWindowsL_split _ _ _ hm₂
  obtain ⟨l₄, z, rfl, h₄, -⟩ := hasWindowsL_split _ _ _ hm₃
  have hseed : ∀ w : List (Edge n), HasWindowsL w s P →
      MErrLe (q := q) w.get (etaArbP n q k (headlineTheta ε k)) := fun w hw =>
    mErrLe_of_sErrLe_two ((ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe w.get 2 _).1
      (hK2 _ hη0 hη1 s _ w.get ((hasWindows_get_iff _ _ _).2 hw) (Nat.le_ceil _)))
  have hwin : ∀ w : List (Edge n), HasWindowsL w N P → HasWindows w.get N (IsGSweep g) := fun w hw =>
    (hasWindows_get_iff _ _ _).2 (hasWindowsL_mono hw hP)
  have hA := (hmid _ _ l₁.get l₂.get (hseed _ h₁) (hwin _ h₂)).1
  have hB := (hmid _ _ l₄.get l₃.get (hseed _ h₄) (hwin _ h₃)).2
  have h := cascadeLift n q k _ _ (cat l₁.get l₂.get) (cat l₃.get l₄.get) _ _ hA hB
  rw [headline_error hε0] at h
  have h' := sErrLe_cat_sandwich ([] : List (Edge n)).get _ z.get h
  have e : List.ofFn S =
      List.ofFn (cat (cat ([] : List (Edge n)).get (cat (cat l₁.get l₂.get) (cat l₃.get l₄.get))) z.get) := by
    simp only [cat, List.ofFn_fin_append, List.ofFn_get]
    rw [hl]
    simp only [List.nil_append, List.append_assoc]
  refine (ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe S k ε).2 ?_
  rw [headline_lawAvg_congr e]
  exact h'

end StrongKDesign

end
