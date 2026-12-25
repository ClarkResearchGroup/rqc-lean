import Designs.TwoCopies.VoterReduction.Coins
import Designs.Graphs.Brickwork
import Designs.Weak.Relative.HigherMoments.Merging.Potential

/-!
# Relative-error `k`-designs: iteration over the windows

Let `F 0, F 1, …` be real functions of a partition `P` of the sites with the bounds `F j P ≤ κ ^ (blocks − 1)` and
`F 0 P ≤ κ ^ (2 N₁)`. Suppose that each of the first `N` steps improves exponential bounds in the potential `Φ = potPhi`
(`StepGain`) at the rate `r l` for partitions with at least `2 R l` blocks, for scales `l = 0, …, J` from `R 0 = 1` to
`R (J + 1) = n` (`RateScales`). This file shows that `F N` at the partition into single sites is at most `1 + ε` as soon
as `N ≥ C ((1 + log κ) (J + 1) X₁ + (J + 1) X₂ + log (1 / ε) / r 0)`, where `X₂` bounds all `(1 + log R (l + 1)) / r l`,
and `X₁` does the same with `R (J + 1) = N₁`. The constant `C` is absolute. With a single scale of rate `r` this is
`r N ≥ C ((1 + log κ) (1 + log N₁) + log n + log (1 / ε))`. A real function `K l P` of a gate word `l` that satisfies
the merge recursion `MergeRec` gives such a sequence with a single scale and `r = 1`: one step appends one window to the
word.

## Main results

* `window_claim`: a bound `K l P ≤ exp (b + a Φ(P))` for all partitions improves, after further gates `W`, by a factor
  `exp (−a / 1000)` for every block of `P` that is in conflict with a gate of `W`.
* `StepGain`: one step improves every exponential bound by a factor `exp (−r a / 1000)` per nonempty block, for
  partitions with at least `M` blocks.
* `StepGain.affine`: this property is stable under `F ↦ x F + y` with `x ≥ 0`.
* `MergeRec.stepGain`: appending one window to the gate word is such a step, with `r = 1` and `M = 2`.
* **`exists_step_count_scales`**: the bound `F N (singlesP n) ≤ 1 + ε` for a system of scales.
* `exists_step_count`: the same for a single scale of rate `r`.
* `exists_window_count`: the bound `K l (singlesP n) ≤ 1 + ε` for words with many windows.

## Proof idea

`window_claim` is an induction over the gates of `W`, last gate first. A gate inside a block changes nothing. A gate
that joins two blocks uses up at most two blocks in conflict, and the average decrease of the potential
(`exp_potPhi_merge_le`) pays for both. A window is in conflict with every nonempty block of a partition that
has at least two of them, so each window gains a factor `exp (−a m / 1000)`, where `m` is the number of nonempty blocks.

The iteration uses only `StepGain` and the two start bounds, and has two phases. In the first,
`F j P ≤ exp (b + a Φ(P))` with fixed `a`, and at the scale `l` the term `b` shrinks by a factor `1 − r l g₁` per step,
from `2 N₁ log κ` down to `2 R l log κ`: either `m` is large and the step gains enough, or `m` is small and the bound
`κ ^ (blocks − 1)` is already better. Here `g₁` is of the order `1 / (1 + log κ)`. The scales are used from the last to
the first, and in the end `b = 2 log κ`. Then `F` is replaced by `(F − 1) / C₃ + 1 ≤ exp (a Φ(P))`, with `C₃` of the
order `κ ^ 2`. In the second phase the weight `a` shrinks by a factor `1 − r l g₂` per step, with an absolute constant
`g₂`, because `Φ(P)` is at most `20 m`. Here the scales are used from the first to the last. The scale `0` makes `a` of
the order `ε / (C₃ (J + 1) R 1)`, so `log κ` enters the number of steps only as a summand. Each further scale `l`
replaces `R l` by `R (l + 1)`. Partitions with fewer than `2 R l` blocks have no gain at the rate `r l`, but they keep
their earlier bound, which costs a term `ε / (J + 1)` in the exponent per scale.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## Partitions and conflicts -/

/-- The potential does not depend on the order of the blocks. -/
theorem iter_potPhi_perm {n : ℕ} {P P' : List (Finset (Fin n))} (h : P.Perm P') :
    potPhi P = potPhi P' := by
  unfold potPhi
  rw [(h.map _).sum_eq]

/-- Two blocks of a valid partition with a common site are equal. -/
theorem iter_eq_of_mem {n : ℕ} {P : List (Finset (Fin n))} (hP : ValidP P) {A B : Finset (Fin n)} (hA : A ∈ P)
    (hB : B ∈ P) {x : Fin n} (hxA : x ∈ A) (hxB : x ∈ B) : A = B := by
  by_contra hne
  have hs : Std.Symm (Disjoint : Finset (Fin n) → Finset (Fin n) → Prop) := ⟨fun _ _ h => h.symm⟩
  exact Finset.disjoint_left.1 (hP.1.forall hA hB hne) hxA hxB

/-- A gate with both ends in one block is in conflict with no block of the partition. -/
theorem iter_not_conflict_inside {n : ℕ} {P : List (Finset (Fin n))} (hP : ValidP P) {A C : Finset (Fin n)}
    {e : Edge n} (hA : A ∈ P) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ A) (hC : C ∈ P) : ¬ IsConflict C e := by
  rintro (⟨h, h'⟩ | ⟨h', h⟩)
  · exact h' (iter_eq_of_mem hP hA hC h₁ h ▸ h₂)
  · exact h' (iter_eq_of_mem hP hA hC h₂ h ▸ h₁)

/-- The two blocks that contain the ends of a gate are the only ones in conflict with it. -/
theorem iter_not_conflict_other {n : ℕ} {P : List (Finset (Fin n))} (hP : ValidP P) {A B C : Finset (Fin n)}
    {e : Edge n} (hA : A ∈ P) (hB : B ∈ P) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B) (hC : C ∈ P) (hCA : C ≠ A)
    (hCB : C ≠ B) : ¬ IsConflict C e := by
  rintro (⟨h, -⟩ | ⟨-, h⟩)
  · exact hCA (iter_eq_of_mem hP hC hA h h₁)
  · exact hCB (iter_eq_of_mem hP hC hB h h₂)

/-! ## The claim for one window -/

/-- One gate that joins the blocks `A` and `B`: bounds on the two new partitions with `u'` counted blocks give the bound
on the old one with `u ≤ u' + 2` counted blocks. -/
theorem iter_merge_step {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 200000) {e : Edge n} {A B : Finset (Fin n)}
    {R : List (Finset (Fin n))} (hP : ValidP (A :: B :: R)) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B) {x y z u u' : ℝ}
    (hz : z ≤ mergeP A.card B.card * x + (1 - mergeP A.card B.card) * y)
    (hx : x ≤ Real.exp (b + a * potPhi ((A ∪ B) :: R) - a / 1000 * u'))
    (hy : y ≤ Real.exp (b + a * potPhi (splitP e A B R) - a / 1000 * u'))
    (hu : u ≤ u' + 2) :
    z ≤ Real.exp (b + a * potPhi (A :: B :: R) - a / 1000 * u) := by
  have hm := exp_potPhi_merge_le hP h₁ h₂ ha ha'
  obtain ⟨hc, hc'⟩ := mergeP_mem A.card B.card
  rw [← sub_nonneg] at hc'
  have hs : 0 ≤ a / 1000 := by positivity
  generalize mergeP A.card B.card = c at *
  rw [show ∀ w : ℝ, b + w - a / 1000 * u' = (b - a / 1000 * u') + w from fun w => by ring, Real.exp_add] at hx hy
  have hE := Real.exp_pos (b - a / 1000 * u')
  calc z ≤ c * x + (1 - c) * y := hz
    _ ≤ c * (Real.exp (b - a / 1000 * u') * Real.exp (a * potPhi ((A ∪ B) :: R))) +
        (1 - c) * (Real.exp (b - a / 1000 * u') * Real.exp (a * potPhi (splitP e A B R))) :=
      add_le_add (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hy hc')
    _ = Real.exp (b - a / 1000 * u') * (c * Real.exp (a * potPhi ((A ∪ B) :: R)) +
        (1 - c) * Real.exp (a * potPhi (splitP e A B R))) := by ring
    _ ≤ Real.exp (b - a / 1000 * u') * Real.exp (a * potPhi (A :: B :: R) - a / 500) :=
      mul_le_mul_of_nonneg_left hm hE.le
    _ = Real.exp (b + a * potPhi (A :: B :: R) - a / 1000 * (u' + 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left hu hs])

/-- If `K l P ≤ exp (b + a Φ(P))` for all partitions, then after further gates `W` the bound improves by the factor
`exp (−a / 1000)` for every nonempty block of `P` that is in conflict with some gate of `W`. -/
theorem window_claim {n : ℕ} {K : List (Edge n) → List (Finset (Fin n)) → ℝ} (hK : MergeRec K) {a b : ℝ} (ha : 0 ≤ a)
    (ha' : a ≤ 1 / 200000) (l : List (Edge n))
    (hl : ∀ P, ValidP P → K l P ≤ Real.exp (b + a * potPhi P)) (W : List (Edge n)) :
    ∀ P, ValidP P → ∀ U : Finset (Finset (Fin n)), (∀ A ∈ U, A ∈ P ∧ A.Nonempty ∧ ∃ e ∈ W, IsConflict A e) →
      K (l ++ W) P ≤ Real.exp (b + a * potPhi P - a / 1000 * U.card) := by
  induction W using List.reverseRecOn with
  | nil =>
    intro P hP U hU
    have hU0 : U = ∅ := Finset.eq_empty_of_forall_notMem fun A hA => by
      obtain ⟨-, -, e, he, -⟩ := hU A hA
      exact absurd he List.not_mem_nil
    subst hU0
    simpa using hl P hP
  | append_singleton W e ih =>
    intro P hP U hU
    rw [← List.append_assoc]
    obtain ⟨A, hA, h₁⟩ := hP.2 e.1.1
    obtain ⟨B, hB, h₂⟩ := hP.2 e.1.2
    by_cases hAB : A = B
    · subst hAB
      refine (hK.inside _ P e A hP hA h₁ h₂).trans (ih P hP U fun C hC => ?_)
      obtain ⟨hCP, hne, f, hf, hcf⟩ := hU C hC
      refine ⟨hCP, hne, f, ?_, hcf⟩
      rcases List.mem_append.1 hf with hf | hf
      · exact hf
      · rw [List.mem_singleton.1 hf] at hcf
        exact absurd hcf (iter_not_conflict_inside hP hA h₁ h₂ hCP)
    · have hperm : P.Perm (A :: B :: (P.erase A).erase B) :=
        (List.perm_cons_erase hA).trans
          ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hAB)).2 hB)).cons A)
      generalize (P.erase A).erase B = R at hperm
      have hP' := hP.perm hperm
      rw [hK.perm _ _ _ hP hperm, iter_potPhi_perm hperm]
      have hU' : ∀ C ∈ (U.erase A).erase B, C ∈ R ∧ C.Nonempty ∧ ∃ f ∈ W, IsConflict C f := by
        intro C hC
        obtain ⟨hCB, hC⟩ := Finset.mem_erase.1 hC
        obtain ⟨hCA, hC⟩ := Finset.mem_erase.1 hC
        obtain ⟨hCP, hne, f, hf, hcf⟩ := hU C hC
        refine ⟨?_, hne, f, ?_, hcf⟩
        · simpa [hCA, hCB] using hperm.mem_iff.1 hCP
        · rcases List.mem_append.1 hf with hf | hf
          · exact hf
          · rw [List.mem_singleton.1 hf] at hcf
            exact absurd hcf (iter_not_conflict_other hP hA hB h₁ h₂ hCP hCA hCB)
      refine iter_merge_step ha ha' hP' h₁ h₂ (hK.merge _ e A B R hP' h₁ h₂)
        (ih _ hP'.merge ((U.erase A).erase B) fun C hC => ?_)
        (ih _ (hP'.split h₁ h₂) ((U.erase A).erase B) fun C hC => ?_) ?_
      · exact ⟨List.mem_cons_of_mem _ (hU' C hC).1, (hU' C hC).2⟩
      · refine ⟨?_, (hU' C hC).2⟩
        simp only [splitP, List.mem_cons, (hU' C hC).1, or_true]
      · have h3 := Finset.pred_card_le_card_erase (s := U) (a := A)
        have h4 := Finset.pred_card_le_card_erase (s := U.erase A) (a := B)
        exact_mod_cast (by omega : U.card ≤ ((U.erase A).erase B).card + 2)

/-- The merge recursion is stable under `K ↦ a K + b` with `a ≥ 0`. -/
theorem MergeRec.affine {n : ℕ} {K : List (Edge n) → List (Finset (Fin n)) → ℝ}
    (hK : MergeRec K) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : MergeRec fun l P => a * K l P + b where
  perm l P P' hP h := by simp only [hK.perm l P P' hP h]
  inside l P e A hP hA h₁ h₂ := by
    have := mul_le_mul_of_nonneg_left (hK.inside l P e A hP hA h₁ h₂) ha
    linarith
  merge l e A B R hP h₁ h₂ := by
    have := mul_le_mul_of_nonneg_left (hK.merge l e A B R hP h₁ h₂) ha
    linarith [mul_add a (mergeP A.card B.card * K l ((A ∪ B) :: R))
      ((1 - mergeP A.card B.card) * K l (splitP e A B R))]

/-- One window improves the bound `K l P ≤ exp (b + a Φ(P))` by the factor `exp (−a / 1000)` for every
nonempty block of `P`, if there are at least two. -/
theorem iter_window_step {n : ℕ} {K : List (Edge n) → List (Finset (Fin n)) → ℝ} (hK : MergeRec K) {a b : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 200000) {l W : List (Edge n)}
    (hl : ∀ P, ValidP P → K l P ≤ Real.exp (b + a * potPhi P)) (hW : HasWindowsL W 1 IsWindow)
    {P : List (Finset (Fin n))} (hP : ValidP P) (h₂ : 2 ≤ nBlocks P) :
    K (l ++ W) P ≤ Real.exp (b + a * potPhi P - a / 1000 * nBlocks P) := by
  obtain ⟨x, B, y, hB, -, rfl⟩ := hasWindowsL_succ.1 hW
  rw [← hP.card_blocks]
  refine window_claim hK ha ha' l hl _ P hP _ fun A hA => ?_
  obtain ⟨hA, hne⟩ := Finset.mem_filter.1 hA
  have hA := List.mem_toFinset.1 hA
  have hne := Finset.nonempty_iff_ne_empty.2 hne
  obtain ⟨e, he, hc⟩ := Coins.exists_conflict_of_isWindow hB (hP.not_absorbed h₂ hA hne)
  exact ⟨hA, hne, e, by simp [he], hc⟩

/-! ## Steps that improve an exponential bound -/

/-- `f'` improves exponential bounds on `f` at the rate `r` for partitions with at least `M` nonempty blocks: whenever
`x f + y ≤ exp (b + a Φ)` on all partitions, with `x ≥ 0` and small `a ≥ 0`, the same bound holds for `f'` with the
additional factor `exp (−r a / 1000)` for every nonempty block, if there are at least `M`. Here `Φ = potPhi`. -/
def StepGain {n : ℕ} (r : ℝ) (M : ℕ) (f f' : List (Finset (Fin n)) → ℝ) : Prop :=
  ∀ x y a b : ℝ, 0 ≤ x → 0 ≤ a → a ≤ 1 / 200000 →
    (∀ P, ValidP P → x * f P + y ≤ Real.exp (b + a * potPhi P)) →
    ∀ P, ValidP P → M ≤ nBlocks P →
      x * f' P + y ≤ Real.exp (b + a * potPhi P - r * (a / 1000) * nBlocks P)

/-- The gain of a step is stable under `f ↦ x f + y` with `x ≥ 0`. -/
theorem StepGain.affine {n : ℕ} {r : ℝ} {M : ℕ} {f f' : List (Finset (Fin n)) → ℝ}
    (h : StepGain r M f f') {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    StepGain r M (fun P => x * f P + y) fun P => x * f' P + y := by
  intro x' y' a b hx' ha ha' hf P hP h₂
  have e : ∀ z : ℝ, x' * (x * z + y) + y' = x' * x * z + (x' * y + y') := fun z => by ring
  simp only [e] at hf ⊢
  exact h _ _ a b (mul_nonneg hx' hx) ha ha' hf P hP h₂

/-- For a function with the merge recursion, appending one window to the gate word is a step with gain at rate `1`. -/
theorem MergeRec.stepGain {n : ℕ} {K : List (Edge n) → List (Finset (Fin n)) → ℝ} (hK : MergeRec K) (l : List (Edge n))
    {W : List (Edge n)} (hW : HasWindowsL W 1 IsWindow) : StepGain 1 2 (K l) (K (l ++ W)) := by
  intro x y a b hx ha ha' hl P hP h₂
  rw [one_mul]
  exact iter_window_step (hK.affine hx y) ha ha' hl hW hP h₂

/-! ## The first phase -/

/-- The potential of a partition is nonnegative. -/
theorem iter_potPhi_nonneg {n : ℕ} (P : List (Finset (Fin n))) : 0 ≤ potPhi P :=
  (Nat.cast_nonneg _).trans (nBlocks_le_potPhi P)

/-- The start bound as an exponential. -/
theorem iter_start_le {κ : ℝ} (hκ : 1 ≤ κ) (m : ℕ) : κ ^ (m - 1) ≤ Real.exp (m * Real.log κ) := by
  rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
  exact pow_le_pow_right₀ hκ (Nat.sub_le _ _)

/-- First phase, one step: with fixed weight `a`, the additive term `β` in the exponent shrinks by the factor `1 − c`,
but not below `M log κ`, if the step has a gain for partitions with at least `M` blocks. -/
theorem iter_phase_one_step {n : ℕ} {κ : ℝ} (hκ : 1 ≤ κ) {r : ℝ} {M : ℕ} {f f' : List (Finset (Fin n)) → ℝ}
    (h0 : ∀ P, ValidP P → f' P ≤ κ ^ (nBlocks P - 1))
    (hF : StepGain r M f f') {a c β : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 200000)
    (hc0 : 0 < c) (hc : c ≤ 1 / 2) (hcs : c * (2000 * (Real.log κ + 1)) = r * a) (hβ : 0 ≤ β)
    (h : ∀ P, ValidP P → f P ≤ Real.exp (β + a * potPhi P)) :
    ∀ P, ValidP P → f' P ≤ Real.exp (max ((1 - c) * β) (M * Real.log κ) + a * potPhi P) := by
  intro P hP
  have hκ0 := Real.log_nonneg hκ
  have hΦ := mul_nonneg ha (iter_potPhi_nonneg P)
  have hN : (0 : ℝ) ≤ nBlocks P := Nat.cast_nonneg _
  have hm₁ := le_max_left ((1 - c) * β) (M * Real.log κ)
  have hm₂ := le_max_right ((1 - c) * β) (M * Real.log κ)
  by_cases hM : M ≤ nBlocks P
  · by_cases hm : β ≤ 2 * (Real.log κ + 1) * nBlocks P
    · have h3 := hF 1 0 a β zero_le_one ha ha' (by simpa using h) P hP hM
      rw [one_mul, add_zero] at h3
      refine h3.trans (Real.exp_le_exp.2 ?_)
      have h4 : r * (a / 1000) * nBlocks P = c * (2 * (Real.log κ + 1) * nBlocks P) := by
        linear_combination (-(nBlocks P : ℝ) / 1000) * hcs
      linarith [mul_le_mul_of_nonneg_left hm hc0.le]
    · refine (h0 P hP).trans ((iter_start_le hκ _).trans (Real.exp_le_exp.2 ?_))
      have h4 := mul_le_mul_of_nonneg_right hc hβ
      linarith
  · refine (h0 P hP).trans ((iter_start_le hκ _).trans (Real.exp_le_exp.2 ?_))
    have h4 : (nBlocks P : ℝ) ≤ M := by exact_mod_cast (not_le.1 hM).le
    linarith [mul_le_mul_of_nonneg_right h4 hκ0]

/-- First phase, `m` steps with the same rate: the additive term decreases from `β` to `B ≥ M log κ`, if
`(1 − c) ^ m β ≤ B`. -/
theorem iter_phase_one {n : ℕ} {κ : ℝ} (hκ : 1 ≤ κ) {r : ℝ} {M : ℕ} {F : ℕ → List (Finset (Fin n)) → ℝ} {s m : ℕ}
    (h0 : ∀ j P, ValidP P → F j P ≤ κ ^ (nBlocks P - 1))
    (hF : ∀ j, s ≤ j → j < s + m → StepGain r M (F j) (F (j + 1))) {a c β B : ℝ} (ha : 0 ≤ a)
    (ha' : a ≤ 1 / 200000) (hc0 : 0 < c) (hc : c ≤ 1 / 2)
    (hcs : c * (2000 * (Real.log κ + 1)) = r * a) (hB : M * Real.log κ ≤ B)
    (hm : (1 - c) ^ m * β ≤ B) (h : ∀ P, ValidP P → F s P ≤ Real.exp (β + a * potPhi P)) :
    ∀ P, ValidP P → F (s + m) P ≤ Real.exp (B + a * potPhi P) := by
  have hB0 : 0 ≤ B := (mul_nonneg (Nat.cast_nonneg M) (Real.log_nonneg hκ)).trans hB
  suffices H : ∀ i ≤ m, ∀ P, ValidP P →
      F (s + i) P ≤ Real.exp (max ((1 - c) ^ i * β) B + a * potPhi P) by
    intro P hP
    have := H m le_rfl P hP
    rwa [max_eq_right hm] at this
  intro i
  induction i with
  | zero =>
    intro _ P hP
    refine (h P hP).trans (Real.exp_le_exp.2 ?_)
    rw [pow_zero, one_mul]
    linarith [le_max_left β B]
  | succ i ih =>
    intro hi P hP
    refine (iter_phase_one_step hκ (h0 _) (hF (s + i) (by omega) (by omega)) ha ha' hc0 hc hcs
      (hB0.trans (le_max_right _ _)) (ih (by omega)) P hP).trans (Real.exp_le_exp.2 (add_le_add ?_ le_rfl))
    refine max_le ?_ (hB.trans (le_max_right _ _))
    rcases le_total ((1 - c) ^ i * β) B with h1 | h1
    · rw [max_eq_right h1]
      exact (mul_le_of_le_one_left hB0 (by linarith)).trans (le_max_right _ _)
    · rw [max_eq_left h1, ← mul_assoc, ← pow_succ']
      exact le_max_left _ _

/-- Change of normalisation between the phases: if `1 < x₀ ≤ x` and `k ≤ B x`, then `C₃⁻¹ k + (1 − C₃⁻¹) ≤ x` with
`C₃ = B x₀ / (x₀ − 1)`. -/
theorem iter_renorm {B x₀ x k : ℝ} (hB : 0 < B) (hx₀ : 1 < x₀) (hx : x₀ ≤ x) (hk : k ≤ B * x) :
    (B * x₀ / (x₀ - 1))⁻¹ * k + (1 - (B * x₀ / (x₀ - 1))⁻¹) ≤ x := by
  have h1 : 0 < x₀ - 1 := by linarith
  have hC : 0 < B * x₀ / (x₀ - 1) := by positivity
  have h2 : B * x ≤ B * x₀ / (x₀ - 1) * (x - 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1]
    have := mul_le_mul_of_nonneg_left hx hB.le
    linarith [mul_sub (B * x) x₀ 1, mul_sub (B * x₀) x 1, mul_right_comm B x x₀]
  have h3 : (B * x₀ / (x₀ - 1))⁻¹ * (k - 1) ≤ x - 1 := by
    rw [inv_mul_le_iff₀ hC]
    linarith
  linarith

/-! ## The second phase -/

/-- Second phase: without additive term, the weight of the potential shrinks by the factor `1 − c` per step, if the
steps have a gain for all partitions with at least two blocks. -/
theorem iter_phase_two {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} {F : ℕ → List (Finset (Fin n)) → ℝ} {N : ℕ} (h0 : ∀ j P, ValidP P → nBlocks P = 1 → F j P ≤ 1)
    (hF : ∀ j < N, StepGain r 2 (F j) (F (j + 1))) {a c : ℝ} (ha : 0 ≤ a)
    (ha' : a ≤ 1 / 200000) (hc0 : 0 ≤ c) (hc : c ≤ 1)
    (hcs : c * 20000 = r)
    (h1 : ∀ P, ValidP P → F 0 P ≤ Real.exp (a * potPhi P)) :
    ∀ j ≤ N, ∀ P, ValidP P → F j P ≤ Real.exp (a * (1 - c) ^ j * potPhi P) := by
  intro j
  induction j with
  | zero => simpa using h1
  | succ j ih =>
    intro hj P hP
    have hr0 : 0 ≤ (1 - c) ^ j := pow_nonneg (by linarith) _
    have hr1 : (1 - c) ^ j ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hΦ := iter_potPhi_nonneg P
    have hs : 0 ≤ a * (1 - c) ^ j := mul_nonneg ha hr0
    have hs' : a * (1 - c) ^ j ≤ 1 / 200000 := (mul_le_of_le_one_right ha hr1).trans ha'
    have ih' := ih (by omega)
    rw [show a * (1 - c) ^ (j + 1) = a * (1 - c) ^ j * (1 - c) by ring]
    generalize a * (1 - c) ^ j = s at *
    by_cases h₂ : 2 ≤ nBlocks P
    · have h3 := hF j (by omega) 1 0 s 0 zero_le_one hs hs' (by simpa using ih') P hP h₂
      rw [one_mul, add_zero, zero_add] at h3
      refine h3.trans (Real.exp_le_exp.2 ?_)
      have h4 : r * (s / 1000) * nBlocks P = s * c * (20 * nBlocks P) := by
        linear_combination (-(s * nBlocks P) / 1000) * hcs
      linarith [mul_le_mul_of_nonneg_left (potPhi_le P) (mul_nonneg hs hc0)]
    · have := hP.one_le_nBlocks hn
      exact (h0 _ P hP (by omega)).trans
        (Real.one_le_exp (mul_nonneg (mul_nonneg hs (by linarith)) hΦ))

/-- Second phase at a larger rate `r`, which holds only for partitions with at least `M` blocks: the weight of the
potential shrinks by the factor `1 − c` per step, at the cost of an additive term `20 a M` in the exponent. The
partitions with fewer blocks keep the bound from the start. -/
theorem iter_phase_two_large {n : ℕ} (hn : 1 ≤ n)
    {r₀ r : ℝ} {M : ℕ} {F : ℕ → List (Finset (Fin n)) → ℝ} {s m : ℕ}
    (h0 : ∀ j P, ValidP P → nBlocks P = 1 → F j P ≤ 1) (hr₀ : 0 ≤ r₀)
    (hF₀ : ∀ j, s ≤ j → j < s + m → StepGain r₀ 2 (F j) (F (j + 1)))
    (hF : ∀ j, s ≤ j → j < s + m → StepGain r M (F j) (F (j + 1))) {a b c : ℝ} (ha : 0 ≤ a)
    (ha' : a ≤ 1 / 200000) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hc : c ≤ 1)
    (hcs : c * 20000 = r)
    (h1 : ∀ P, ValidP P → F s P ≤ Real.exp (b + a * potPhi P)) :
    ∀ i ≤ m, ∀ P, ValidP P → F (s + i) P ≤ Real.exp (b + a * potPhi P) ∧
      F (s + i) P ≤ Real.exp (b + a * (20 * M) + a * (1 - c) ^ i * potPhi P) := by
  have hM0 : 0 ≤ a * (20 * M) := by positivity
  intro i
  induction i with
  | zero =>
    intro _ P hP
    refine ⟨h1 P hP, (h1 P hP).trans (Real.exp_le_exp.2 ?_)⟩
    rw [pow_zero, mul_one]
    linarith
  | succ i ih =>
    intro hi P hP
    have hΦ := iter_potPhi_nonneg P
    have hN : (0 : ℝ) ≤ nBlocks P := Nat.cast_nonneg _
    have hfirst : F (s + (i + 1)) P ≤ Real.exp (b + a * potPhi P) := by
      by_cases h₂ : 2 ≤ nBlocks P
      · have h3 := hF₀ (s + i) (by omega) (by omega) 1 0 a b zero_le_one ha ha'
          (fun P hP => by simpa using (ih (by omega) P hP).1) P hP h₂
        rw [one_mul, add_zero] at h3
        refine h3.trans (Real.exp_le_exp.2 ?_)
        have : 0 ≤ r₀ * (a / 1000) * nBlocks P := by positivity
        linarith
      · have := hP.one_le_nBlocks hn
        exact (h0 _ P hP (by omega)).trans (Real.one_le_exp (by positivity))
    refine ⟨hfirst, ?_⟩
    have hr0 : 0 ≤ (1 - c) ^ i := pow_nonneg (by linarith) _
    have hr1 : (1 - c) ^ i ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hs : 0 ≤ a * (1 - c) ^ i := mul_nonneg ha hr0
    have hs' : a * (1 - c) ^ i ≤ 1 / 200000 := (mul_le_of_le_one_right ha hr1).trans ha'
    rw [show a * (1 - c) ^ (i + 1) = a * (1 - c) ^ i * (1 - c) by ring]
    by_cases hM : M ≤ nBlocks P
    · have h3 := hF (s + i) (by omega) (by omega) 1 0 _ (b + a * (20 * M)) zero_le_one hs hs'
        (fun P hP => by simpa using (ih (by omega) P hP).2) P hP hM
      rw [one_mul, add_zero] at h3
      refine h3.trans (Real.exp_le_exp.2 ?_)
      generalize a * (1 - c) ^ i = z at *
      have h4 : r * (z / 1000) * nBlocks P = z * c * (20 * nBlocks P) := by
        linear_combination (-(z * nBlocks P) / 1000) * hcs
      linarith [mul_le_mul_of_nonneg_left (potPhi_le P) (mul_nonneg hs hc0)]
    · refine hfirst.trans (Real.exp_le_exp.2 ?_)
      have h4 : (nBlocks P : ℝ) ≤ M := by exact_mod_cast (not_le.1 hM).le
      have h5 := mul_le_mul_of_nonneg_left ((potPhi_le P).trans
        (mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 20))) ha
      have h6 : 0 ≤ a * (1 - c) ^ i * (1 - c) * potPhi P :=
        mul_nonneg (mul_nonneg hs (by linarith)) hΦ
      linarith

/-! ## The number of steps -/

/-- `N ≥ L / c` factors `1 − c` give a factor at most `exp (−L)`. -/
theorem iter_pow_le {c L : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {N : ℕ} (hN : L / c ≤ N) :
    (1 - c) ^ N ≤ Real.exp (-L) := by
  calc (1 - c) ^ N ≤ Real.exp (-c) ^ N :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-c)]) _
    _ = Real.exp (-(N * c)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.2 (neg_le_neg ((div_le_iff₀ hc).1 hN))

/-- Scales `0, …, J` for the iteration. At the scale `l ≤ J` the steps have the rate `r l` for all partitions with at
least `2 R l` blocks. The numbers `R` go from `R 0 = 1` to `R (J + 1) = n`, and at each scale `X` bounds the time
`(1 + log R (l + 1)) / r l` in which the rate `r l` takes `R (l + 1)` blocks to one. -/
structure RateScales (n J : ℕ) (R : ℕ → ℕ) (r : ℕ → ℝ) (X : ℝ) : Prop where
  first : R 0 = 1
  last : R (J + 1) = n
  one_le : ∀ l, 1 ≤ R l
  rate_pos : ∀ l ≤ J, 0 < r l
  rate_le : ∀ l ≤ J, r l ≤ 1
  rate_ge : ∀ l ≤ J, r 0 ≤ r l
  log_le : ∀ l ≤ J, 1 + Real.log (R (l + 1)) ≤ X * r l

/-- A single scale with the rate `r`. -/
theorem RateScales.single {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    RateScales n 0 (fun l => if l = 0 then 1 else n) (fun _ => r) ((1 + Real.log n) / r) where
  first := by simp
  last := by simp
  one_le l := by split_ifs <;> omega
  rate_pos _ _ := hr
  rate_le _ _ := hr1
  rate_ge _ _ := le_rfl
  log_le l _ := by
    rw [div_mul_cancel₀ _ hr.ne']
    simp

/-- The time bound of a system of scales is at least `1`. -/
theorem RateScales.one_le_X {n J : ℕ} {R : ℕ → ℕ} {r : ℕ → ℝ} {X : ℝ} (h : RateScales n J R r X) : 1 ≤ X := by
  have h1 := h.log_le 0 (Nat.zero_le _)
  have h2 : 0 ≤ Real.log (R (0 + 1)) := Real.log_natCast_nonneg _
  have h3 := h.rate_pos 0 (Nat.zero_le _)
  have h4 := h.rate_le 0 (Nat.zero_le _)
  by_contra hX
  have : X * r 0 ≤ 1 * r 0 := mul_le_mul_of_nonneg_right (not_le.1 hX).le h3.le
  have h5 : X * r 0 = 1 := by linarith
  have h6 : r 0 = 1 := by linarith
  rw [h6] at h5
  linarith

/-- At every scale `m ≥ X / g` steps with the shrink rate `r l g` give the factor `1 / R (l + 1)`. -/
theorem RateScales.pow_mul_le {n J : ℕ} {R : ℕ → ℕ} {r : ℕ → ℝ} {X : ℝ} (h : RateScales n J R r X) {l : ℕ} (hl : l ≤ J)
    {g : ℝ} (hg : 0 < g) (hg1 : r l * g ≤ 1) {m : ℕ} (hm : X / g ≤ m) :
    (1 - r l * g) ^ m * R (l + 1) ≤ 1 := by
  have hr := h.rate_pos l hl
  have hR : (0 : ℝ) < R (l + 1) := by exact_mod_cast h.one_le _
  have h1 : Real.log (R (l + 1)) / (r l * g) ≤ m := by
    rw [div_le_iff₀ (mul_pos hr hg)]
    have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hg).1 hm) hr.le
    have h4 := h.log_le l hl
    linarith
  have h2 := iter_pow_le (mul_pos hr hg) hg1 h1
  rw [Real.exp_neg, Real.exp_log hR] at h2
  calc _ ≤ (R (l + 1) : ℝ)⁻¹ * R (l + 1) := mul_le_mul_of_nonneg_right h2 hR.le
    _ = 1 := inv_mul_cancel₀ hR.ne'

/-- The first phase over all scales, from the last to the first: if `f = F 0` is at most `κ ^ (2 N₁)`, then after `m`
steps at each scale the additive term is at most `2 log κ`. -/
theorem iter_phase_one_scales {n N₁ : ℕ} {κ : ℝ} (hκ : 1 ≤ κ) {J : ℕ} {R : ℕ → ℕ} {r : ℕ → ℝ} {X : ℝ}
    (hR : RateScales N₁ J R r X) {F : ℕ → List (Finset (Fin n)) → ℝ} {m : ℕ}
    (h0 : ∀ j P, ValidP P → F j P ≤ κ ^ (nBlocks P - 1)) (h00 : ∀ P, ValidP P → F 0 P ≤ κ ^ (2 * N₁))
    (hF : ∀ j < (J + 1) * m, ∀ l ≤ J, StepGain (r l) (2 * R l) (F j) (F (j + 1))) {a g : ℝ} (ha : 0 ≤ a)
    (ha' : a ≤ 1 / 200000) (hg0 : 0 < g) (hg1 : g ≤ 1 / 2) (hcs : g * (2000 * (Real.log κ + 1)) = a)
    (hm : X / g ≤ m) :
    ∀ i l, i + l = J + 1 → ∀ P, ValidP P →
      F (i * m) P ≤ Real.exp (((2 * R l : ℕ) : ℝ) * Real.log κ + a * potPhi P) := by
  have hκ0 := Real.log_nonneg hκ
  intro i
  induction i with
  | zero =>
    intro l hl P hP
    obtain rfl : l = J + 1 := by omega
    rw [zero_mul, hR.last]
    refine (h00 P hP).trans ?_
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (one_pos.trans_le hκ)]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg ha (iter_potPhi_nonneg P)))
  | succ i ih =>
    intro l hl P hP
    have hlJ : l ≤ J := by omega
    have hr := hR.rate_pos l hlJ
    have hr1 := hR.rate_le l hlJ
    have hc : r l * g ≤ 1 / 2 := (mul_le_of_le_one_left hg0.le hr1).trans hg1
    have hi : i * m + m ≤ (J + 1) * m := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right m (by omega)
    rw [Nat.succ_mul]
    refine iter_phase_one hκ h0 (fun j _ hj => hF j (by omega) l hlJ) ha ha' (mul_pos hr hg0) hc
      (by rw [mul_assoc, hcs]) le_rfl ?_ (ih (l + 1) (by omega)) P hP
    have h1 := hR.pow_mul_le hlJ hg0 (hc.trans (by norm_num)) hm
    have h2 : (1 : ℝ) ≤ R l := by exact_mod_cast hR.one_le l
    push_cast
    calc (1 - r l * g) ^ m * (2 * R (l + 1) * Real.log κ)
        = (1 - r l * g) ^ m * R (l + 1) * (2 * Real.log κ) := by ring
      _ ≤ 1 * (2 * Real.log κ) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ ≤ R l * (2 * Real.log κ) := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = _ := by ring

/-- The second phase over the scales `1, …, J`: with the weight `η / (40 R (l + 1))` at the scale `l`, each
scale takes `m` steps and adds `η` to the exponent. -/
theorem iter_phase_two_scales {n : ℕ} (hn : 1 ≤ n)
    {J : ℕ} {R : ℕ → ℕ} {r : ℕ → ℝ} {X : ℝ} (hR : RateScales n J R r X)
    {F : ℕ → List (Finset (Fin n)) → ℝ} {s m : ℕ} (h0 : ∀ j P, ValidP P → nBlocks P = 1 → F j P ≤ 1)
    (hF : ∀ j, s ≤ j → j < s + J * m → ∀ l ≤ J, StepGain (r l) (2 * R l) (F j) (F (j + 1))) {η g : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 200000) (hg0 : 0 < g) (hg1 : g ≤ 1) (hcs : g * 20000 = 1) (hm : X / g ≤ m)
    (h1 : ∀ P, ValidP P → F s P ≤ Real.exp (η / (40 * R 1) * potPhi P)) :
    ∀ i ≤ J, ∀ P, ValidP P →
      F (s + i * m) P ≤ Real.exp (i * η + η / (40 * R (i + 1)) * potPhi P) := by
  have hRp : ∀ l, (1 : ℝ) ≤ R l := fun l => by exact_mod_cast hR.one_le l
  intro i
  induction i with
  | zero => simpa using h1
  | succ i ih =>
    intro hi P hP
    have hr := hR.rate_pos (i + 1) hi
    have hc : r (i + 1) * g ≤ 1 := (mul_le_of_le_one_left hg0.le (hR.rate_le _ hi)).trans hg1
    have hstep : s + i * m + m ≤ s + J * m := by
      have := Nat.mul_le_mul_right m hi
      rw [Nat.succ_mul] at this
      omega
    have hden : (0 : ℝ) < 40 * R (i + 1) := by have := hRp (i + 1); positivity
    have ha : 0 ≤ η / (40 * R (i + 1)) := div_nonneg hη hden.le
    have haη : η / (40 * R (i + 1)) ≤ η := by
      refine div_le_self hη ?_
      linarith only [hRp (i + 1)]
    have h2 := (iter_phase_two_large hn (s := s + i * m) (m := m) h0
      (hR.rate_pos 0 (Nat.zero_le _)).le
      (fun j hj hj' => by simpa only [hR.first, mul_one] using hF j (by omega) (by omega) 0 (Nat.zero_le _))
      (fun j hj hj' => hF j (by omega) (by omega) (i + 1) hi) ha
      (haη.trans hη') (mul_nonneg (Nat.cast_nonneg i) hη)
      (mul_pos hr hg0).le hc (by rw [mul_assoc, hcs, mul_one]) (ih (by omega)) m le_rfl P hP).2
    rw [Nat.succ_mul, ← add_assoc]
    refine h2.trans (Real.exp_le_exp.2 (add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right ?_
      (iter_potPhi_nonneg P))))
    · have := (hRp (i + 1)).trans_lt' one_pos
      push_cast
      field_simp
      ring
    · have h3 := hR.pow_mul_le hi hg0 hc hm
      have h4 : (0 : ℝ) < R (i + 1 + 1) := one_pos.trans_le (hRp _)
      have h5 : η / (40 * R (i + 1)) ≤ η / 40 := by
        refine div_le_div_of_nonneg_left hη (by positivity) ?_
        exact le_mul_of_one_le_right (by positivity) (hRp _)
      have h6 : 0 ≤ (1 - r (i + 1) * g) ^ m := pow_nonneg (by linarith) _
      calc _ ≤ η / 40 * (1 - r (i + 1) * g) ^ m := mul_le_mul_of_nonneg_right h5 h6
        _ ≤ η / 40 * (R (i + 1 + 1) : ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rwa [← one_div, le_div_iff₀ h4]
        _ = _ := by rw [div_mul_eq_div_div _ (40 : ℝ), ← div_eq_mul_inv]

/-- The logarithm of `A (J + 1) R / ε`, with the four quantities separated. -/
theorem iter_log_le_sum {A ε : ℝ} {J R : ℕ} (hA : 1 ≤ A) (hR : 1 ≤ R) (hε : 0 < ε) :
    Real.log (A * (J + 1) * R / ε) ≤ Real.log A + J + Real.log R + Real.log (1 / ε) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have h1 : Real.log (J + 1) ≤ J := by linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < J + 1)]
  rw [mul_div_assoc, div_eq_mul_one_div (R : ℝ) ε, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  linarith

/-- The logarithm of `A (J + 1) R / ε`, compared with a time bound `X` for the rate `ρ`. -/
theorem iter_log_le {A X ρ ε : ℝ} {J R : ℕ} (hA : 1 ≤ A) (hR : 1 ≤ R) (hρ : 0 < ρ) (hε : 0 < ε)
    (hX : 1 + Real.log R ≤ X * ρ) :
    Real.log (A * (J + 1) * R / ε) ≤ ρ * ((Real.log A + 1) * ((J + 1) * X) + Real.log (1 / ε) / ρ) := by
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hlA := Real.log_nonneg hA
  have hlR : 0 ≤ Real.log R := Real.log_natCast_nonneg R
  refine (iter_log_le_sum hA hR hε).trans ?_
  rw [mul_add, mul_div_cancel₀ _ hρ.ne']
  have h2 : Real.log A + J + Real.log R ≤ (Real.log A + 1) * (J + 1) * (1 + Real.log R) := by
    nlinarith only [mul_nonneg hlA hJ0, mul_nonneg hlA hlR, mul_nonneg hJ0 hlR, mul_nonneg (mul_nonneg hlA hJ0) hlR,
      hlA, hJ0, hlR]
  have h3 := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ (Real.log A + 1) * (J + 1))
  linarith

/-- **The number of steps for a system of scales.** There is an absolute constant `C` with the following property. Let
`F 0, …, F N` be functions of partitions with `F j P ≤ κ ^ (blocks − 1)` and `F 0 P ≤ κ ^ (2 N₁)`, such that each step
improves exponential bounds at the rate `r l` for partitions with at least `2 R l` blocks, for all scales `l ≤ J`. Let
`X₁` and `X₂` be time bounds for these scales with the last number `N₁` and `n`. Then `F N` is at most `1 + ε` at the
partition into single sites, if `N ≥ C ((1 + log κ) (J + 1) X₁ + (J + 1) X₂ + log (1 / ε) / r 0)`. -/
theorem exists_step_count_scales :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ : ℝ) (n N₁ J : ℕ) (R₁ R₂ : ℕ → ℕ) (r : ℕ → ℝ) (X₁ X₂ : ℝ), 1 ≤ κ → 1 ≤ n →
      RateScales N₁ J R₁ r X₁ → RateScales n J R₂ r X₂ → (∀ l ≤ J, R₁ l = R₂ l) →
      ∀ (F : ℕ → List (Finset (Fin n)) → ℝ) (N : ℕ), (∀ j P, ValidP P → F j P ≤ κ ^ (nBlocks P - 1)) →
      (∀ P, ValidP P → F 0 P ≤ κ ^ (2 * N₁)) →
      (∀ j < N, ∀ l ≤ J, StepGain (r l) (2 * R₂ l) (F j) (F (j + 1))) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      C * ((1 + Real.log κ) * ((J + 1) * X₁) + (J + 1) * X₂ + Real.log (1 / ε) / r 0) ≤ N →
      F N (singlesP n) ≤ 1 + ε := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, x₀ = Real.exp (1 / 200000) := ⟨_, rfl⟩
  have hx₀1 : 1 < x₀ := by rw [hx₀]; exact Real.one_lt_exp_iff.2 (by norm_num)
  obtain ⟨D, hD⟩ : ∃ D, D = x₀ / (x₀ - 1) := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by rw [hD, one_le_div (by linarith only [hx₀1])]; linarith only []
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = Real.log (80 * D) := ⟨_, rfl⟩
  have hc₀0 : 0 ≤ c₀ := by rw [hc₀]; exact Real.log_nonneg (by linarith only [hD1])
  refine ⟨500000000 + 20000 * c₀, by positivity, ?_⟩
  intro κ n N₁ J R₁ R₂ r X₁ X₂ hκ hn hR₁ hR₂ hR F N h0 h00 hF ε hε hε1 hN
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log κ := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; exact Real.log_nonneg hκ
  rw [← hL] at hN
  have hX₁ := hR₁.one_le_X
  have hX₂ := hR₂.one_le_X
  have hX₁0 : 0 ≤ X₁ := zero_le_one.trans hX₁
  have hX₂0 : 0 ≤ X₂ := zero_le_one.trans hX₂
  have hr0 := hR₂.rate_pos 0 (Nat.zero_le _)
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hle : 0 ≤ Real.log (1 / ε) / r 0 := div_nonneg (Real.log_nonneg (by rwa [one_le_div hε])) hr0.le
  have hB1 : 1 ≤ Real.exp (2 * L) := Real.one_le_exp (by positivity)
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = Real.exp (2 * L) * D := ⟨_, rfl⟩
  have hC : 1 ≤ C₃ := by rw [hC₃]; exact one_le_mul_of_one_le_of_one_le hB1 hD1
  have hC0 : 0 < C₃ := one_pos.trans_le hC
  have hCi : 0 ≤ C₃⁻¹ := (inv_pos.2 hC0).le
  -- the division of the steps
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℕ, m₁ = ⌈400000000 * (1 + L) * X₁⌉₊ := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m₂ : ℕ, m₂ = ⌈20000 * X₂⌉₊ := ⟨_, rfl⟩
  have hm₁l : 400000000 * (1 + L) * X₁ ≤ m₁ := by rw [hm₁]; exact Nat.le_ceil _
  have hm₁u : (m₁ : ℝ) ≤ 400000000 * (1 + L) * X₁ + 1 := by
    rw [hm₁]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hm₂l : 20000 * X₂ ≤ m₂ := by rw [hm₂]; exact Nat.le_ceil _
  have hm₂u : (m₂ : ℝ) ≤ 20000 * X₂ + 1 := by rw [hm₂]; exact (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨T, hT⟩ : ∃ T, T = 20000 * (2 * ((1 + L) * ((J + 1) * X₁)) + (c₀ + 1) * ((J + 1) * X₂) +
      Real.log (1 / ε) / r 0) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hsplit : (((J + 1) * m₁ + J * m₂ : ℕ) : ℝ) + T ≤ N := by
    refine le_trans ?_ hN
    have h1 : ((J : ℝ) + 1) * m₁ ≤ (J + 1) * (400000000 * (1 + L) * X₁ + 1) :=
      mul_le_mul_of_nonneg_left hm₁u (by positivity)
    have h2 : (J : ℝ) * m₂ ≤ (J + 1) * (20000 * X₂ + 1) :=
      mul_le_mul (by linarith only []) hm₂u (Nat.cast_nonneg _) (by positivity)
    have h3 : (J : ℝ) + 1 ≤ (J + 1) * ((1 + L) * X₁) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le (by linarith only [hL0]) hX₁)
    have h4 : (J : ℝ) + 1 ≤ (J + 1) * X₂ := le_mul_of_one_le_right (by positivity) hX₂
    have h5 : 0 ≤ c₀ * ((1 + L) * ((J + 1) * X₁)) := by positivity
    have h6 := mul_nonneg hc₀0 hle
    have h7 : 0 ≤ (1 + L) * ((J + 1) * X₁) := by positivity
    have h8 : 0 ≤ (J + 1) * X₂ := by positivity
    rw [hT]
    push_cast
    linarith only [h1, h2, h3, h4, h5, h6, h7, h8, hle]
  obtain ⟨m₀, rfl⟩ : ∃ m₀, N = (J + 1) * m₁ + J * m₂ + m₀ := by
    refine Nat.exists_eq_add_of_le ?_
    exact_mod_cast (by linarith only [hsplit, hT0] : (((J + 1) * m₁ + J * m₂ : ℕ) : ℝ) ≤ N)
  have hm0 : T ≤ m₀ := by
    push_cast at hsplit
    linarith only [hsplit]
  have hsum : (J + 1) * m₁ + J * m₂ + m₀ = (J + 1) * m₁ + m₀ + J * m₂ := by ring
  rw [hsum] at hF ⊢
  -- the first phase
  have hK0 : 0 < 400000000 * (1 + L) := by positivity
  have h1 := iter_phase_one_scales (a := 1 / 200000) (g := 1 / (400000000 * (1 + L))) (m := m₁) hκ hR₁ h0 h00
    (fun j hj l hl => by rw [hR l hl]; exact hF j (by omega) l hl) (by norm_num) le_rfl (by positivity)
    (by rw [div_le_iff₀ hK0]; linarith only [hL0]) (by rw [← hL]; field_simp; ring)
    (by rw [div_div_eq_mul_div, div_one, mul_comm]; exact hm₁l) (J + 1) 0 rfl
  rw [hR₁.first, ← hL] at h1
  -- the change of normalisation
  obtain ⟨G, hG⟩ : ∃ G : ℕ → List (Finset (Fin n)) → ℝ, G = fun j P => C₃⁻¹ * F j P + (1 - C₃⁻¹) := ⟨_, rfl⟩
  have hG1 : ∀ j P, ValidP P → nBlocks P = 1 → G j P ≤ 1 := by
    intro j P hP h1
    have h2 := h0 j P hP
    rw [h1, Nat.sub_self, pow_zero] at h2
    rw [hG]
    linarith [mul_le_mul_of_nonneg_left h2 hCi]
  have hGF : ∀ j < (J + 1) * m₁ + m₀ + J * m₂, ∀ l ≤ J, StepGain (r l) (2 * R₂ l) (G j) (G (j + 1)) := by
    intro j hj l hl
    rw [hG]
    exact (hF j hj l hl).affine hCi _
  have hG2 : ∀ P, ValidP P → G ((J + 1) * m₁) P ≤ Real.exp (1 / 200000 * potPhi P) := by
    intro P hP
    by_cases h₂ : 2 ≤ nBlocks P
    · have h3 := h1 P hP
      rw [Real.exp_add] at h3
      have h5 : 1 ≤ potPhi P := by
        have h6 : (2 : ℝ) ≤ nBlocks P := by exact_mod_cast h₂
        linarith only [h6, nBlocks_le_potPhi P]
      have e : C₃ = Real.exp (2 * L) * x₀ / (x₀ - 1) := by rw [hC₃, hD, mul_div_assoc]
      rw [hG]
      simp only [e]
      refine iter_renorm (Real.exp_pos _) hx₀1 ?_ (h3.trans_eq ?_)
      · rw [hx₀]
        exact Real.exp_le_exp.2 (by linarith only [h5])
      · norm_num
    · have := hP.one_le_nBlocks hn
      exact (hG1 _ P hP (by omega)).trans
        (Real.one_le_exp (mul_nonneg (by norm_num) (iter_potPhi_nonneg P)))
  -- the second phase at the scale `0`
  obtain ⟨e₁, he₁⟩ : ∃ e₁, e₁ = 1 / 200000 * ε / (2 * C₃) / (J + 1) := ⟨_, rfl⟩
  have he₁0 : 0 < e₁ := by rw [he₁]; positivity
  have he₁J : (J + 1) * e₁ = 1 / 200000 * ε / (2 * C₃) := by rw [he₁]; field_simp
  have he₁a : e₁ ≤ 1 / 200000 := by
    have h3 : 1 / 200000 * ε / (2 * C₃) ≤ 1 / 200000 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hC, hε1]
    linarith only [h3, he₁J, mul_nonneg hJ0 he₁0.le]
  have hR1 : (0 : ℝ) < R₂ 1 := by exact_mod_cast hR₂.one_le 1
  have hc₂ : r 0 * (1 / 20000) ≤ 1 := by linarith only [hR₂.rate_le 0 (Nat.zero_le _)]
  have hc₂0 : 0 < r 0 * (1 / 20000) := by positivity
  have h3 := iter_phase_two (F := fun j => G ((J + 1) * m₁ + j)) (N := m₀) hn (fun j => hG1 _)
    (fun j hj => by
      simpa only [hR₂.first, mul_one, add_assoc] using hGF ((J + 1) * m₁ + j) (by omega) 0 (Nat.zero_le _))
    (by norm_num) le_rfl hc₂0.le hc₂ (by ring) hG2 m₀ le_rfl
  have h4 : 1 / 200000 * (1 - r 0 * (1 / 20000)) ^ m₀ ≤ e₁ / (40 * R₂ 1) := by
    have hA1 : 1 ≤ 80 * C₃ := by linarith only [hC]
    have hlA : Real.log (80 * C₃) = 2 * L + c₀ := by
      rw [hC₃, mul_left_comm, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, hc₀]
    have h5 := iter_log_le_sum (J := J) hA1 (hR₂.one_le 1) hε
    rw [hlA] at h5
    have u1 : 1 ≤ X₁ * r 0 :=
      (le_add_of_nonneg_right (Real.log_natCast_nonneg _)).trans (hR₁.log_le 0 (Nat.zero_le _))
    have u2 := hR₂.log_le 0 (Nat.zero_le _)
    have hlR : 0 ≤ Real.log (R₂ (0 + 1)) := Real.log_natCast_nonneg _
    have h6 : Real.log (80 * C₃ * (J + 1) * R₂ 1 / ε) / (r 0 * (1 / 20000)) ≤ m₀ := by
      rw [div_le_iff₀ hc₂0]
      have v1 : 2 * L ≤ 2 * ((1 + L) * (J + 1)) * (X₁ * r 0) := by
        have w1 : 2 * L ≤ 2 * ((1 + L) * (J + 1)) := by linarith only [mul_nonneg hL0 hJ0, hJ0]
        exact w1.trans (le_mul_of_one_le_right (by positivity) u1)
      have v2 : c₀ + J + Real.log (R₂ (0 + 1)) ≤ (c₀ + 1) * (J + 1) * (X₂ * r 0) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left u2 (by positivity))
        linarith only [mul_nonneg hc₀0 hJ0, mul_nonneg hc₀0 hlR, mul_nonneg hJ0 hlR,
          mul_nonneg (mul_nonneg hc₀0 hJ0) hlR, hc₀0, hJ0, hlR]
      have v3 := mul_le_mul_of_nonneg_right hm0 hc₂0.le
      have v4 : T * (r 0 * (1 / 20000)) = 2 * ((1 + L) * (J + 1)) * (X₁ * r 0) +
          (c₀ + 1) * (J + 1) * (X₂ * r 0) + Real.log (1 / ε) := by
        rw [hT]
        field_simp
      rw [zero_add] at v2
      linarith only [h5, v1, v2, v3, v4]
    have h7 := iter_pow_le hc₂0 hc₂ h6
    rw [Real.exp_neg, Real.exp_log (by positivity)] at h7
    refine (mul_le_mul_of_nonneg_left h7 (by norm_num)).trans (le_of_eq ?_)
    rw [he₁]
    field_simp
    ring
  -- the second phase at the other scales
  have h5 := iter_phase_two_scales (s := (J + 1) * m₁ + m₀) (m := m₂) (g := 1 / 20000) hn hR₂ hG1
    (fun j _ hj => hGF j hj) he₁0.le he₁a (by norm_num) (by norm_num) (by norm_num)
    (by rw [div_div_eq_mul_div, div_one, mul_comm]; exact hm₂l)
    (fun P hP => (h3 P hP).trans (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right h4 (iter_potPhi_nonneg P)))) J le_rfl _ (validP_singlesP n)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h7 : J * e₁ + e₁ / (40 * R₂ (J + 1)) * potPhi (singlesP n) ≤ ε / (2 * C₃) := by
    rw [hR₂.last, potPhi_singlesP]
    have h9 : e₁ / (40 * n) * n = e₁ / 40 := by field_simp
    have h10 : 1 / 200000 * ε / (2 * C₃) ≤ ε / (2 * C₃) :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_left hε.le (by norm_num)) (by positivity)
    linarith only [h9, h10, he₁J, he₁0]
  have h8 := h5.trans (Real.exp_le_exp.2 h7)
  have h9 : ε / (2 * C₃) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith only [hε1, hC]
  have h10 := Real.abs_exp_sub_one_le (x := ε / (2 * C₃)) (by rwa [abs_of_pos (by positivity)])
  rw [abs_of_pos (a := ε / (2 * C₃)) (by positivity)] at h10
  have h11 := (le_abs_self _).trans h10
  rw [hG] at h8
  have h12 : C₃⁻¹ * (F ((J + 1) * m₁ + m₀ + J * m₂) (singlesP n) - 1) ≤ 2 * (ε / (2 * C₃)) := by linarith
  rw [inv_mul_le_iff₀ hC0] at h12
  have h13 : C₃ * (2 * (ε / (2 * C₃))) = ε := by field_simp
  linarith only [h12, h13]

/-- For `n ≥ 2` and `0 < ε ≤ 1` the sum `1 + log n + log (1 / ε)` is at most `3 log (n / ε)`. -/
theorem iter_log_div_le {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 + Real.log n + Real.log (1 / ε) ≤ 3 * Real.log (n / ε) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 / 2 ≤ Real.log n := by linarith [Real.log_le_log (by norm_num) hn2, Real.log_two_gt_d9]
  have h2 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  rw [div_eq_mul_one_div (n : ℝ) ε, Real.log_mul (by positivity) (by positivity)]
  linarith

/-- **The number of steps with a single rate.** There is an absolute constant `C` such that a sequence of functions of
partitions with the bounds `κ ^ (blocks − 1)` and `F 0 ≤ κ ^ (2 N₁)`, in which each of the first `N` steps improves
exponential bounds at the rate `r ≤ 1`, is at most `1 + ε` at the partition into single sites, if
`r N ≥ C ((1 + log κ) (1 + log N₁) + log n + log (1 / ε))`. This is the case of a single scale of
`exists_step_count_scales`. -/
theorem exists_step_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ : ℝ) (n N₁ : ℕ) (r : ℝ), 1 ≤ κ → 1 ≤ n → 1 ≤ N₁ → 0 < r → r ≤ 1 →
      ∀ (F : ℕ → List (Finset (Fin n)) → ℝ) (N : ℕ), (∀ j P, ValidP P → F j P ≤ κ ^ (nBlocks P - 1)) →
      (∀ P, ValidP P → F 0 P ≤ κ ^ (2 * N₁)) → (∀ j < N, StepGain r 2 (F j) (F (j + 1))) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      C * ((1 + Real.log κ) * (1 + Real.log N₁) + Real.log n + Real.log (1 / ε)) ≤ r * N →
      F N (singlesP n) ≤ 1 + ε := by
  obtain ⟨C, hC, H⟩ := exists_step_count_scales
  refine ⟨2 * C, by positivity, fun κ n N₁ r hκ hn hN₁ hr hr1 F N h0 h00 hF ε hε hε1 hN => ?_⟩
  refine H κ n N₁ 0 _ _ _ _ _ hκ hn (RateScales.single hN₁ hr hr1) (RateScales.single hn hr hr1) (fun l hl => ?_) F N
    h0 h00 (fun j hj l hl => ?_) ε hε hε1 ?_
  · obtain rfl : l = 0 := by omega
    rfl
  · obtain rfl : l = 0 := by omega
    simpa using hF j hj
  · have h1 : 1 ≤ (1 + Real.log κ) * (1 + Real.log N₁) :=
      one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (Real.log_nonneg hκ))
        (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
    have h2 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
    have h3 : 0 ≤ Real.log n := Real.log_natCast_nonneg _
    have e : C * ((1 + Real.log κ) * (((0 : ℕ) + 1) * ((1 + Real.log N₁) / r)) +
        ((0 : ℕ) + 1) * ((1 + Real.log n) / r) + Real.log (1 / ε) / r) =
        C * ((1 + Real.log κ) * (1 + Real.log N₁) + (1 + Real.log n) + Real.log (1 / ε)) / r := by
      push_cast
      ring
    rw [e, div_le_iff₀ hr, mul_comm (N : ℝ) r]
    refine le_trans ?_ hN
    have h4 := mul_le_mul_of_nonneg_left
      (show (1 + Real.log κ) * (1 + Real.log N₁) + (1 + Real.log n) + Real.log (1 / ε) ≤
        2 * ((1 + Real.log κ) * (1 + Real.log N₁) + Real.log n + Real.log (1 / ε)) by linarith only [h1, h2, h3]) hC.le
    linarith only [h4]

/-! ## Gate words with many windows -/

/-- A gate word with `N` windows is built up from a prefix in `N` steps, each of which appends a word with one
window. -/
theorem exists_window_prefixes {n : ℕ} {Q : List (Edge n) → Prop} (N : ℕ) :
    ∀ l : List (Edge n), HasWindowsL l N Q →
      ∃ u : ℕ → List (Edge n), u N = l ∧ ∀ j < N, ∃ W, HasWindowsL W 1 Q ∧ u (j + 1) = u j ++ W := by
  induction N with
  | zero => exact fun l _ => ⟨fun _ => l, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ N ih =>
    intro l hl
    obtain ⟨l₁, W, rfl, h₁, hW⟩ := hasWindowsL_split N 1 l hl
    obtain ⟨u, rfl, hu⟩ := ih l₁ h₁
    refine ⟨Function.update u (N + 1) (u N ++ W), Function.update_self .., fun j hj => ?_⟩
    rw [Function.update_of_ne (by omega : j ≠ N + 1)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · rw [Function.update_of_ne (by omega : j + 1 ≠ N + 1)]
      exact hu j h
    · exact ⟨W, hW, Function.update_self ..⟩

/-- **The number of windows.** There is an absolute constant `C` such that every function `K` with the merge recursion
and the bounds `κ ^ (blocks − 1)` and `κ ^ (2 N₁)` is at most `1 + ε` at the partition into single sites, for every gate
word with at least `C ((1 + log κ) (1 + log N₁) + log n + log (1 / ε))` disjoint windows. -/
theorem exists_window_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ : ℝ) (n N₁ : ℕ), 1 ≤ κ → 1 ≤ n → 1 ≤ N₁ →
      ∀ K : List (Edge n) → List (Finset (Fin n)) → ℝ, MergeRec K →
      (∀ l P, ValidP P → K l P ≤ κ ^ (nBlocks P - 1)) → (∀ l P, ValidP P → K l P ≤ κ ^ (2 * N₁)) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (l : List (Edge n)) (N : ℕ), HasWindowsL l N IsWindow →
      C * ((1 + Real.log κ) * (1 + Real.log N₁) + Real.log n + Real.log (1 / ε)) ≤ N →
      K l (singlesP n) ≤ 1 + ε := by
  obtain ⟨C, hC, H⟩ := exists_step_count
  refine ⟨C, hC, fun κ n N₁ hκ hn hN₁ K hK h0 h00 ε hε hε1 l N hl hN => ?_⟩
  obtain ⟨u, rfl, hu⟩ := exists_window_prefixes N l hl
  refine H κ n N₁ 1 hκ hn hN₁ one_pos le_rfl (fun j => K (u j)) N (fun j => h0 (u j)) (h00 (u 0)) (fun j hj => ?_) ε hε
    hε1 (by rwa [one_mul])
  obtain ⟨W, hW, h⟩ := hu j hj
  simpa only [h] using hK.stepGain (u j) hW

end StrongKDesign

end
