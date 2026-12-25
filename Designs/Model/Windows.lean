import Designs.Model.WindowsStatement
import Designs.Model.TwoCopies
import Designs.Model.MiddleStatement
import Mathlib.Basic.Real.Basic
import Designs.Constants.Basic

/-!
# Windows of a gate list

`HasWindows S R P` (`R` disjoint consecutive windows of type `P` in the schedule `S`) for gate lists, and the splitting
of a list with many windows into lists with prescribed numbers of windows. `windowsKDesign`
(`Designs/Strong/Additive/HigherMoments/Criteria/Design.lean`) deals out the windows of a circuit in this way. The
proofs of `ArbBlocksK` and `ArbWindowsK` are in `Misc/Designs/StrongKDesign/ArbProof.lean` and
`Misc/Designs/StrongKDesign/NoOS.lean`.

## Main definitions

* `HasWindowsL l R P`: `HasWindows` for a gate list (`HasWindows S R P` is `HasWindowsL (List.ofFn S) R P`).

## Main results

* `hasWindowsL_succ`: a list with `R + 1` windows is `x ++ B ++ y` with `P B` and `y` having `R` windows.
* `hasWindowsL_prepend`, `hasWindowsL_append`: gates before the first or after the last window do not matter.
* `hasWindowsL_split`: `a + b` windows split into a prefix with `a` windows and a suffix with `b` windows.
* `hasWindowsL_mono`, `hasWindows_mono`: a weaker window type.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Windows of a gate list -/

/-- `l = W₀ B₁ W₁ ⋯ B_R W_R` with every `B_k` satisfying `P`. -/
def HasWindowsL (l : List (Edge n)) (R : ℕ) (P : List (Edge n) → Prop) : Prop :=
  ∃ (W : Fin (R + 1) → List (Edge n)) (Bw : Fin R → List (Edge n)), (∀ k, P (Bw k)) ∧
    l = W 0 ++ (List.ofFn fun k : Fin R => Bw k ++ W k.succ).flatten

theorem hasWindows_iff {L : ℕ} (S : Fin L → Edge n) (R : ℕ) (P : List (Edge n) → Prop) :
    HasWindows S R P ↔ HasWindowsL (List.ofFn S) R P := Iff.rfl

theorem hasWindows_get_iff (l : List (Edge n)) (R : ℕ) (P : List (Edge n) → Prop) :
    HasWindows l.get R P ↔ HasWindowsL l R P := by
  rw [hasWindows_iff, List.ofFn_get]

theorem hasWindowsL_zero (l : List (Edge n)) (P : List (Edge n) → Prop) : HasWindowsL l 0 P :=
  ⟨fun _ => l, Fin.elim0, fun k => k.elim0, by simp⟩

theorem hasWindowsL_succ {l : List (Edge n)} {R : ℕ} {P : List (Edge n) → Prop} :
    HasWindowsL l (R + 1) P ↔ ∃ x B y, P B ∧ HasWindowsL y R P ∧ l = x ++ (B ++ y) := by
  constructor
  · rintro ⟨W, Bw, hP, rfl⟩
    refine ⟨W 0, Bw 0, W (Fin.succ 0) ++ (List.ofFn fun k : Fin R => Bw k.succ ++ W k.succ.succ).flatten, hP 0,
      ⟨fun k => W k.succ, fun k => Bw k.succ, fun k => hP _, rfl⟩, ?_⟩
    rw [List.ofFn_succ, List.flatten_cons]
    simp only [List.append_assoc]
  · rintro ⟨x, B, y, hB, ⟨W, Bw, hP, rfl⟩, rfl⟩
    refine ⟨Fin.cons x W, Fin.cons B Bw, fun k => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) k
      · simpa using hB
      · simpa using hP j
    · rw [List.ofFn_succ, List.flatten_cons]
      simp only [Fin.cons_zero, Fin.cons_succ, List.append_assoc]

theorem hasWindowsL_mono {l : List (Edge n)} {R : ℕ} {P P' : List (Edge n) → Prop} (h : HasWindowsL l R P)
    (hP : ∀ B, P B → P' B) : HasWindowsL l R P' := by
  obtain ⟨W, Bw, hB, hl⟩ := h
  exact ⟨W, Bw, fun k => hP _ (hB k), hl⟩

theorem hasWindows_mono {L R : ℕ} {S : Fin L → Edge n} {P P' : List (Edge n) → Prop} (h : HasWindows S R P)
    (hP : ∀ B, P B → P' B) : HasWindows S R P' :=
  hasWindowsL_mono h hP

theorem hasWindowsL_prepend {l : List (Edge n)} {R : ℕ} {P : List (Edge n) → Prop} (x : List (Edge n))
    (h : HasWindowsL l R P) : HasWindowsL (x ++ l) R P := by
  cases R with
  | zero => exact hasWindowsL_zero _ _
  | succ R =>
    obtain ⟨x', B, y, hB, hy, rfl⟩ := hasWindowsL_succ.1 h
    exact hasWindowsL_succ.2 ⟨x ++ x', B, y, hB, hy, by simp only [List.append_assoc]⟩

/-- Gates after the last window do not matter. -/
theorem hasWindowsL_append {R : ℕ} {P : List (Edge n) → Prop} :
    ∀ {l : List (Edge n)}, HasWindowsL l R P → ∀ z : List (Edge n), HasWindowsL (l ++ z) R P := by
  induction R with
  | zero => exact fun _ _ => hasWindowsL_zero _ _
  | succ R ih =>
    intro l h z
    obtain ⟨x, B, y, hB, hy, rfl⟩ := hasWindowsL_succ.1 h
    exact hasWindowsL_succ.2 ⟨x, B, y ++ z, hB, ih hy z, by simp only [List.append_assoc]⟩

theorem hasWindowsL_split {P : List (Edge n) → Prop} (a b : ℕ) :
    ∀ l : List (Edge n), HasWindowsL l (a + b) P →
      ∃ l₁ l₂, l = l₁ ++ l₂ ∧ HasWindowsL l₁ a P ∧ HasWindowsL l₂ b P := by
  induction a with
  | zero =>
    intro l h
    exact ⟨[], l, rfl, hasWindowsL_zero _ _, by simpa using h⟩
  | succ a ih =>
    intro l h
    rw [show a + 1 + b = (a + b) + 1 by omega] at h
    obtain ⟨x, B, y, hB, hy, rfl⟩ := hasWindowsL_succ.1 h
    obtain ⟨y₁, y₂, rfl, h₁, h₂⟩ := ih y hy
    exact ⟨x ++ (B ++ y₁), y₂, by simp only [List.append_assoc],
      hasWindowsL_succ.2 ⟨x, B, y₁, hB, h₁, rfl⟩, h₂⟩

end StrongKDesign
