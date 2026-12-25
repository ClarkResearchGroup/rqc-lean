import Designs.TwoCopies.ConnectedBlocks.SetPartitions

/-!
# Random-cluster expansion (Step 3 of the sketch)

`clusterW s ζ` is the sum of `∏_{a ∈ T} ζ_a` over unions `T` of classes of `s`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The partition into components of the open edges. -/
def connS {m : ℕ} (h : Fin m → V × V) (ω : Fin m → Bool) : Setoid V :=
  ⨆ i, if ω i then pairS (h i).1 (h i).2 else ⊥

/-- `T` is a union of classes of `s`. -/
def Sat (s : Setoid V) (T : Finset V) : Prop := s ≤ Setoid.ker (· ∈ T)

open Classical in
/-- The sum over unions of classes. -/
def clusterW (s : Setoid V) (ζ : V → ℝ) : ℝ :=
  ∑ T : Finset V, if Sat s T then ∏ a ∈ T, ζ a else 0

/-- Bond weight, with open weight `1 - η` and closed weight `η`. -/
def bondWeight {m : ℕ} (η : ℝ) (ω : Fin m → Bool) : ℝ := ∏ i, if ω i then 1 - η else η

omit [Fintype V] [DecidableEq V] in
private theorem sat_iff (s : Setoid V) (T : Finset V) :
    Sat s T ↔ ∀ x y, s x y → (x ∈ T ↔ y ∈ T) := by
  unfold Sat
  rw [Setoid.le_def]
  constructor
  · intro h x y hxy
    exact eq_iff_iff.mp (Setoid.ker_def.mp (h hxy))
  · intro h x y hxy
    exact Setoid.ker_def.mpr (propext (h x y hxy))

omit [Fintype V] [DecidableEq V] in
private theorem pairS_le_ker (a b : V) (T : Finset V) :
    pairS a b ≤ Setoid.ker (· ∈ T) ↔ (a ∈ T ↔ b ∈ T) := by
  rw [pairS_le, Setoid.ker_def]
  exact eq_iff_iff

omit [Fintype V] [DecidableEq V] in
private theorem sat_sup_pairS (s : Setoid V) (a b : V) (T : Finset V) :
    Sat (s ⊔ pairS a b) T ↔ Sat s T ∧ (a ∈ T ↔ b ∈ T) := by
  unfold Sat
  rw [sup_le_iff, pairS_le_ker]

omit [Fintype V] [DecidableEq V] in
private theorem sat_connS {m : ℕ} (h : Fin m → V × V) (ω : Fin m → Bool) (T : Finset V) :
    Sat (connS h ω) T ↔ ∀ i, ω i = true → ((h i).1 ∈ T ↔ (h i).2 ∈ T) := by
  unfold Sat connS
  rw [iSup_le_iff]
  refine forall_congr' fun i => ?_
  by_cases hi : ω i = true
  · simp only [hi, ite_true, true_implies, pairS_le_ker]
  · simp [hi]

omit [Fintype V] [DecidableEq V] in
theorem connS_mono {m : ℕ} (h : Fin m → V × V) : Monotone (connS h) := by
  intro ω ω' hle
  refine iSup_mono fun i => ?_
  by_cases hi : ω i = true
  · have hi' : ω' i = true := by
      have : (ω i : Bool) ≤ ω' i := hle i
      rw [hi] at this
      revert this
      cases ω' i <;> decide
    simp [hi, hi']
  · simp [hi]

omit [Fintype V] [DecidableEq V] in
theorem connS_update {m : ℕ} (h : Fin m → V × V) (ω : Fin m → Bool) (i : Fin m) :
    connS h (Function.update ω i true) = connS h ω ⊔ pairS (h i).1 (h i).2 := by
  apply le_antisymm
  · refine iSup_le fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp
    · rw [Function.update_of_ne hj]
      exact le_sup_of_le_left
        (le_iSup (fun j => if ω j then pairS (h j).1 (h j).2 else ⊥) j)
  · refine sup_le (connS_mono h ?_) ?_
    · intro j
      by_cases hj : j = i
      · subst hj
        simp
      · rw [Function.update_of_ne hj]
    · refine le_iSup_of_le i ?_
      simp

omit [Fintype V] in
open Classical in
private theorem prod_factor {m : ℕ} (η : ℝ) (h : Fin m → V × V) (T : Finset V) :
    (∏ i, if ¬ ((h i).1 ∈ T ↔ (h i).2 ∈ T) then η else 1) =
      ∑ ω, bondWeight η ω * if Sat (connS h ω) T then 1 else 0 := by
  have hfac : ∀ i : Fin m, (if ¬ ((h i).1 ∈ T ↔ (h i).2 ∈ T) then η else 1) =
      ∑ b ∈ (Finset.univ : Finset Bool),
        if b then (1 - η) * (if ((h i).1 ∈ T ↔ (h i).2 ∈ T) then 1 else 0) else η := by
    intro i
    by_cases hi : ((h i).1 ∈ T ↔ (h i).2 ∈ T) <;> simp [hi]
  simp_rw [hfac]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hsplit : ∀ i : Fin m,
      (if ω i then (1 - η) * (if ((h i).1 ∈ T ↔ (h i).2 ∈ T) then (1 : ℝ) else 0) else η) =
        (if ω i then 1 - η else η) *
          (if ω i = true → ((h i).1 ∈ T ↔ (h i).2 ∈ T) then 1 else 0) := by
    intro i
    by_cases hω : ω i = true <;> simp [hω]
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_zero]
  unfold bondWeight
  simp only [sat_connS, Finset.mem_univ, true_implies, Finset.prod_const_one]

/-- Equation (fk) of the sketch. -/
theorem fk_expansion {m : ℕ} (η : ℝ) (h : Fin m → V × V) (ζ : V → ℝ) :
    ∑ T : Finset V, (∏ i, if ¬ ((h i).1 ∈ T ↔ (h i).2 ∈ T) then η else 1) * ∏ a ∈ T, ζ a =
      ∑ ω, bondWeight η ω * clusterW (connS h ω) ζ := by
  classical
  simp_rw [prod_factor, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  unfold clusterW
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hT : Sat (connS h ω) T <;> simp [hT]

omit [Fintype V] in
private theorem sat_symmDiff {s : Setoid V} {T U : Finset V} (hT : Sat s T) (hU : Sat s U) :
    Sat s (symmDiff T U) := by
  rw [sat_iff] at hT hU ⊢
  intro x y hxy
  have h1 := hT x y hxy
  have h2 := hU x y hxy
  simp only [Finset.mem_symmDiff]
  tauto

private theorem prod_symmDiff {ζ : V → ℝ} (hζ : ∀ a, ζ a = 1 ∨ ζ a = -1) (T U : Finset V) :
    ∏ a ∈ symmDiff T U, ζ a = (∏ a ∈ T, ζ a) * ∏ a ∈ U, ζ a := by
  have key : ∀ S : Finset V, ∏ a ∈ S, ζ a = ∏ a, if a ∈ S then ζ a else 1 := by
    intro S
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [key, key T, key U, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  have hsq : ζ a * ζ a = 1 := by
    rcases hζ a with h | h <;> simp [h]
  by_cases h1 : a ∈ T <;> by_cases h2 : a ∈ U <;> simp [Finset.mem_symmDiff, h1, h2, hsq]

theorem clusterW_nonneg (s : Setoid V) {ζ : V → ℝ} (hζ : ∀ a, ζ a = 1 ∨ ζ a = -1) :
    0 ≤ clusterW s ζ := by
  classical
  by_cases hall : ∀ T, Sat s T → ∏ a ∈ T, ζ a = 1
  · refine Finset.sum_nonneg fun T _ => ?_
    split_ifs with hT
    · rw [hall T hT]
      exact zero_le_one
    · exact le_rfl
  · push Not at hall
    obtain ⟨U, hU, hne⟩ := hall
    have hinv : Function.Involutive (fun T : Finset V => symmDiff T U) := fun T =>
      symmDiff_symmDiff_cancel_right U T
    have hcomp : clusterW s ζ = (∏ a ∈ U, ζ a) * clusterW s ζ := by
      unfold clusterW
      rw [Finset.mul_sum]
      refine ((Equiv.sum_comp hinv.toPerm _).symm).trans (Finset.sum_congr rfl fun T _ => ?_)
      have hsat : Sat s (symmDiff T U) ↔ Sat s T := by
        refine ⟨fun h => ?_, fun h => sat_symmDiff h hU⟩
        have := sat_symmDiff h hU
        rwa [symmDiff_symmDiff_cancel_right] at this
      simp only [Function.Involutive.coe_toPerm, hsat]
      split_ifs with hT
      · rw [prod_symmDiff hζ, mul_comm]
      · simp
    have hmul : (1 - ∏ a ∈ U, ζ a) * clusterW s ζ = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact absurd (by linarith) hne
    · exact h0.ge

/-- Opening an edge costs at most a factor `2`; this is the content of the case list in Step 4. -/
theorem clusterW_le_two_mul (s : Setoid V) {ζ : V → ℝ} (hζ : ∀ a, ζ a = 1 ∨ ζ a = -1) (a b : V) :
    clusterW s ζ ≤ 2 * clusterW (s ⊔ pairS a b) ζ := by
  classical
  set ζ' : V → ℝ := fun x => (if x = a then -1 else 1) * ((if x = b then -1 else 1) * ζ x) with hζ'
  have hζ'pm : ∀ x, ζ' x = 1 ∨ ζ' x = -1 := by
    intro x
    simp only [hζ']
    rcases hζ x with h | h <;> split_ifs <;> simp [h]
  have hprod : ∀ T : Finset V, ∏ x ∈ T, ζ' x =
      (if a ∈ T then -1 else 1) * ((if b ∈ T then -1 else 1) * ∏ x ∈ T, ζ x) := by
    intro T
    simp only [hζ', Finset.prod_mul_distrib, Finset.prod_ite_eq']
  have hdiff : 2 * clusterW (s ⊔ pairS a b) ζ - clusterW s ζ = clusterW s ζ' := by
    unfold clusterW
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [sat_sup_pairS, hprod]
    by_cases hT : Sat s T <;> by_cases h1 : a ∈ T <;> by_cases h2 : b ∈ T <;>
      simp [hT, h1, h2] <;> ring
  linarith [clusterW_nonneg s hζ'pm]

end BlockEquilibration
