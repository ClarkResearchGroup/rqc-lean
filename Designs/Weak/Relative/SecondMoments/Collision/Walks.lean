import Designs.Weak.Relative.SecondMoments.Collision.Defs

/-!
# Cuts of transient sets, and one step on coefficients

* `Walks.one_le_cuts`: a set that is neither empty nor the set of all sites has at least one cut along any order of the
  sites.
* `Walks.step_le`: one step with `StepBound`, applied to a function that is bounded by a multiple of `y^|E Δ B|` on
  transient sets.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ}

namespace Walks

/-! ## Cuts of transient sets -/

theorem cuts_cons_cons (A : Finset (Fin n)) (a c : Fin n) (F : List (Fin n)) :
    cuts (a :: c :: F) A = (if a ∈ A ↔ c ∈ A then 0 else 1) + cuts (c :: F) A := rfl

theorem iff_of_cuts_eq_zero (A : Finset (Fin n)) (F : List (Fin n)) :
    ∀ a : Fin n, cuts (a :: F) A = 0 → ∀ b ∈ F, (a ∈ A ↔ b ∈ A) := by
  induction F with
  | nil =>
    intro a _ b hb
    cases hb
  | cons c F ih =>
    intro a h b hb
    rw [cuts_cons_cons] at h
    have h1 : a ∈ A ↔ c ∈ A := by
      by_contra hne
      rw [ite_eq_right hne] at h
      omega
    rw [ite_eq_left h1, Nat.zero_add] at h
    rcases List.mem_cons.1 hb with h3 | h3
    · rw [h3]
      exact h1
    · exact h1.trans (ih c h b h3)

theorem one_le_cuts {F : List (Fin n)} (hF : IsOrder F) {A : Finset (Fin n)} (hA : Transient A) : 1 ≤ cuts F A := by
  by_contra hlt
  have h0 : cuts F A = 0 := by omega
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hA.1
  cases F with
  | nil =>
    have h1 : x ∈ ([] : List (Fin n)) := hF.2 x
    cases h1
  | cons a F =>
    have key : ∀ b : Fin n, a ∈ A ↔ b ∈ A := by
      intro b
      rcases List.mem_cons.1 (hF.2 b) with h | h
      · rw [h]
      · exact iff_of_cuts_eq_zero A F a h0 b h
    exact hA.2 (Finset.eq_univ_iff_forall.2 fun b => (key b).1 ((key x).2 hx))

theorem eq_of_not_transient {A : Finset (Fin n)} (h : ¬Transient A) : A = ∅ ∨ A = univ := by
  by_cases h1 : A = ∅
  · exact Or.inl h1
  · by_cases h2 : A = univ
    · exact Or.inr h2
    · exact absurd ⟨h1, h2⟩ h

/-! ## One step -/

variable {F : List (Fin n)} {m : ℕ} {T : (Finset (Fin n) → ℝ) → Finset (Fin n) → ℝ}

/-- One step on a function that is bounded by a multiple of `y^|E Δ B|` on transient sets. -/
theorem step_le {y : ℝ} {κ : ℕ → ℝ} (hT : StepBound F y κ T) (hsmul : ∀ (c : ℝ) f, T (c • f) = c • T f)
    {g : Finset (Fin n) → ℝ} {c : ℝ} (hc : 0 ≤ c) {E A : Finset (Fin n)} (hm : 1 ≤ m) (hA : Transient A)
    (hcut : m ≤ cuts F A) (hg : ∀ B, g B ≤ if Transient B then c * y ^ (symmDiff E B).card else 0) :
    T g A ≤ c * (κ m * y ^ (symmDiff E A).card) := by
  have h1 : g ≤ c • (fun B : Finset (Fin n) => if Transient B then y ^ (symmDiff E B).card else 0) := by
    intro B
    have h := hg B
    change g B ≤ c * (if Transient B then y ^ (symmDiff E B).card else 0)
    by_cases hB : Transient B
    · rw [ite_eq_left hB] at h ⊢
      exact h
    · rw [ite_eq_right hB] at h ⊢
      rw [mul_zero]
      exact h
  have h2 : T g A ≤ T (c • (fun B : Finset (Fin n) => if Transient B then y ^ (symmDiff E B).card else 0)) A :=
    hT.1 h1 A
  have h3 : T (c • (fun B : Finset (Fin n) => if Transient B then y ^ (symmDiff E B).card else 0)) A =
      c * T (fun B : Finset (Fin n) => if Transient B then y ^ (symmDiff E B).card else 0) A :=
    congrFun (hsmul c _) A
  rw [h3] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left (hT.2 E A m hm hA hcut) hc)

end Walks

end BlockEquilibration.Collision

end
