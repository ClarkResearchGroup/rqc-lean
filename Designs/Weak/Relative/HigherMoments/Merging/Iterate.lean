import Designs.TwoCopies.VoterReduction.Coins
import Designs.Graphs.Brickwork
import Designs.Weak.Relative.HigherMoments.Merging.Potential

/-!
# Relative-error `k`-designs: iteration over the windows

Let `F 0, F 1, …` be real functions of a partition `P` of the sites that are at most `1` on partitions with one block,
and let `F 0 P ≤ exp (B + Φ(P) / 200000)` with the potential `Φ = potPhi`. Suppose that each of the first `N` steps
improves exponential bounds in the potential (`StepGain`) at the rate `r l` for partitions with at least `2 R l`
blocks, for scales `l = 0, …, J` from `R 0 = 1` to `R (J + 1) = n` (`RateScales`). This file shows that `F N` at the
partition into single sites is at most `1 + ε` as soon as `N ≥ 1100000 (B / r 0 + (J + 1) X + log (1 / ε) / r 0)`,
where `X` bounds all `(1 + log R (l + 1)) / r l`. The start bound itself is proved in `Merging/CopyRecursion.lean`. A
real function `K l P` of a gate word `l` that satisfies the merge recursion `MergeRec` gives a sequence with a single
scale and `r = 1`: one step appends one window to the word.

## Main results

* `window_claim`: a bound `K l P ≤ exp (b + a Φ(P))` for all partitions improves, after further gates `W`, by a factor
  `exp (−a / 1000)` for every block of `P` that is in conflict with a gate of `W`.
* `StepGain`: one step improves every exponential bound by a factor `exp (−r a / 1000)` per nonempty block, for
  partitions with at least `M` blocks.
* `StepGain.affine`: this property is stable under `F ↦ x F + y` with `x ≥ 0`.
* `MergeRec.stepGain`: appending one window to the gate word is such a step, with `r = 1` and `M = 2`.
* **`singlesP_le_of_start`**: the bound `F N (singlesP n) ≤ 1 + ε` for a system of scales.
* `exists_window_prefixes`: a gate word with `N` windows is built up in `N` steps with one window each.

## Proof idea

`window_claim` is an induction over the gates of `W`, last gate first. A gate inside a block changes nothing. A gate
that joins two blocks uses up at most two blocks in conflict, and the average decrease of the potential
(`exp_potPhi_merge_le`) pays for both. A window is in conflict with every nonempty block of a partition that
has at least two of them, so each window gains a factor `exp (−a m / 1000)`, where `m` is the number of nonempty blocks.

The iteration uses only `StepGain`, the bound `1` on partitions with one block and the start bound. First `F` is
replaced by `(F − 1) / C₃ + 1 ≤ exp (a Φ(P))` with `a = 1 / 200000` and `C₃` of the order `exp B`. Then the weight `a`
shrinks by a factor `1 − r l g` per step, with an absolute constant `g`, because `Φ(P)` is at most `20 m`. The scales
are used from the first to the last. The scale `0` makes `a` of the order `ε / (C₃ (J + 1) R 1)`, so `B` enters the
number of steps only as the summand `B / r 0`. Each further scale `l` replaces `R l` by `R (l + 1)`. Partitions with
fewer than `2 R l` blocks have no gain at the rate `r l`, but they keep their earlier bound, which costs a term
`ε / (J + 1)` in the exponent per scale.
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

/-! ## The change of normalisation -/

/-- The potential of a partition is nonnegative. -/
theorem iter_potPhi_nonneg {n : ℕ} (P : List (Finset (Fin n))) : 0 ≤ potPhi P :=
  (Nat.cast_nonneg _).trans (nBlocks_le_potPhi P)

/-- Change of normalisation: if `1 < x₀ ≤ x` and `k ≤ B x`, then `C₃⁻¹ k + (1 − C₃⁻¹) ≤ x` with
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

/-! ## The decrease of the weight -/

/-- Without additive term, the weight of the potential shrinks by the factor `1 − c` per step, if the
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

/-- The same at a larger rate `r`, which holds only for partitions with at least `M` blocks: the weight of the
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

/-- The decrease of the weight over the scales `1, …, J`: with the weight `η / (40 R (l + 1))` at the scale `l`, each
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

/-- **The number of steps for a system of scales.** Let `F 0, …, F N` be functions of partitions that are at most `1`
on partitions with one block, with `F 0 P ≤ exp (B + Φ(P) / 200000)`, such that each step improves exponential bounds
at the rate `r l` for partitions with at least `2 R l` blocks, for all scales `l ≤ J`. Let `X` be the time bound for
these scales. Then `F N` is at most `1 + ε` at the partition into single sites, if
`N ≥ 1100000 (B / r 0 + (J + 1) X + log (1 / ε) / r 0)`. -/
theorem singlesP_le_of_start {n J : ℕ} {R : ℕ → ℕ} {r : ℕ → ℝ} {X : ℝ} (hn : 1 ≤ n) (hR : RateScales n J R r X)
    {F : ℕ → List (Finset (Fin n)) → ℝ} {N : ℕ} (h1 : ∀ j P, ValidP P → nBlocks P = 1 → F j P ≤ 1) {B : ℝ}
    (hB : 0 ≤ B) (h0 : ∀ P, ValidP P → F 0 P ≤ Real.exp (B + 1 / 200000 * potPhi P))
    (hF : ∀ j < N, ∀ l ≤ J, StepGain (r l) (2 * R l) (F j) (F (j + 1))) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hN : 1100000 * (B / r 0 + (J + 1) * X + Real.log (1 / ε) / r 0) ≤ N) : F N (singlesP n) ≤ 1 + ε := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, x₀ = Real.exp (1 / 200000) := ⟨_, rfl⟩
  have hx₀1 : 1 < x₀ := by rw [hx₀]; exact Real.one_lt_exp_iff.2 (by norm_num)
  obtain ⟨D, hD⟩ : ∃ D, D = x₀ / (x₀ - 1) := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by rw [hD, one_le_div (by linarith only [hx₀1])]; linarith only []
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = Real.log (80 * D) := ⟨_, rfl⟩
  have hc₀0 : 0 ≤ c₀ := by rw [hc₀]; exact Real.log_nonneg (by linarith only [hD1])
  have hc₀50 : c₀ ≤ 50 := by
    have h1 : D ≤ 200001 := by
      rw [hD, div_le_iff₀ (by linarith only [hx₀1])]
      linarith only [hx₀ ▸ Real.add_one_le_exp (1 / 200000 : ℝ)]
    have h2 := Real.log_le_log (by linarith only [hD1]) (by linarith only [h1] : 80 * D ≤ 2 ^ 24)
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith only [hc₀, h2, Real.log_two_lt_d9]
  have hX := hR.one_le_X
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hr0 := hR.rate_pos 0 (Nat.zero_le _)
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hle : 0 ≤ Real.log (1 / ε) / r 0 := div_nonneg (Real.log_nonneg (by rwa [one_le_div hε])) hr0.le
  have hBr : 0 ≤ B / r 0 := div_nonneg hB hr0.le
  have hJX : 0 ≤ ((J : ℝ) + 1) * X := mul_nonneg (by linarith only [hJ0]) hX0
  have hcJX : 0 ≤ (c₀ + 1) * (((J : ℝ) + 1) * X) := mul_nonneg (by linarith only [hc₀0]) hJX
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = Real.exp B * D := ⟨_, rfl⟩
  have hC : 1 ≤ C₃ := by rw [hC₃]; exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB) hD1
  have hC0 : 0 < C₃ := one_pos.trans_le hC
  have hCi : 0 ≤ C₃⁻¹ := (inv_pos.2 hC0).le
  -- the division of the steps
  obtain ⟨m₂, hm₂⟩ : ∃ m₂ : ℕ, m₂ = ⌈20000 * X⌉₊ := ⟨_, rfl⟩
  have hm₂l : 20000 * X ≤ m₂ := by rw [hm₂]; exact Nat.le_ceil _
  have hm₂u : (m₂ : ℝ) ≤ 20000 * X + 1 := by rw [hm₂]; exact (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨T, hT⟩ : ∃ T, T = 20000 * (B / r 0 + (c₀ + 1) * ((J + 1) * X) + Real.log (1 / ε) / r 0) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; linarith only [hBr, hcJX, hle]
  have hsplit : ((J * m₂ : ℕ) : ℝ) + T ≤ N := by
    refine le_trans ?_ hN
    have h2 : (J : ℝ) * m₂ ≤ (J + 1) * (20000 * X + 1) :=
      mul_le_mul (by linarith only []) hm₂u (Nat.cast_nonneg _) (by positivity)
    have h4 : (J : ℝ) + 1 ≤ (J + 1) * X := le_mul_of_one_le_right (by positivity) hX
    have h9 := mul_le_mul_of_nonneg_right hc₀50 hJX
    rw [hT]
    push_cast
    linarith only [h2, h4, hJX, h9, hle, hBr]
  obtain ⟨m₀, rfl⟩ : ∃ m₀, N = J * m₂ + m₀ := by
    refine Nat.exists_eq_add_of_le ?_
    exact_mod_cast (by linarith only [hsplit, hT0] : ((J * m₂ : ℕ) : ℝ) ≤ N)
  have hm0 : T ≤ m₀ := by
    push_cast at hsplit
    linarith only [hsplit]
  have hsum : J * m₂ + m₀ = m₀ + J * m₂ := Nat.add_comm _ _
  rw [hsum] at hF ⊢
  -- the change of normalisation
  obtain ⟨G, hG⟩ : ∃ G : ℕ → List (Finset (Fin n)) → ℝ, G = fun j P => C₃⁻¹ * F j P + (1 - C₃⁻¹) := ⟨_, rfl⟩
  have hG1 : ∀ j P, ValidP P → nBlocks P = 1 → G j P ≤ 1 := by
    intro j P hP hone
    have h2 := mul_le_mul_of_nonneg_left (h1 j P hP hone) hCi
    rw [hG]
    linarith only [h2]
  have hGF : ∀ j < m₀ + J * m₂, ∀ l ≤ J, StepGain (r l) (2 * R l) (G j) (G (j + 1)) := by
    intro j hj l hl
    rw [hG]
    exact (hF j hj l hl).affine hCi _
  have hG2 : ∀ P, ValidP P → G 0 P ≤ Real.exp (1 / 200000 * potPhi P) := by
    intro P hP
    by_cases h₂ : 2 ≤ nBlocks P
    · have h3 := h0 P hP
      rw [Real.exp_add] at h3
      have h5 : 1 ≤ potPhi P := by
        have h6 : (2 : ℝ) ≤ nBlocks P := by exact_mod_cast h₂
        linarith only [h6, nBlocks_le_potPhi P]
      have e : C₃ = Real.exp B * x₀ / (x₀ - 1) := by rw [hC₃, hD, mul_div_assoc]
      rw [hG]
      simp only [e]
      refine iter_renorm (Real.exp_pos _) hx₀1 ?_ h3
      rw [hx₀]
      exact Real.exp_le_exp.2 (by linarith only [h5])
    · have := hP.one_le_nBlocks hn
      exact (hG1 _ P hP (by omega)).trans
        (Real.one_le_exp (mul_nonneg (by norm_num) (iter_potPhi_nonneg P)))
  -- the scale `0`
  obtain ⟨e₁, he₁⟩ : ∃ e₁, e₁ = 1 / 200000 * ε / (2 * C₃) / (J + 1) := ⟨_, rfl⟩
  have he₁0 : 0 < e₁ := by rw [he₁]; positivity
  have he₁J : (J + 1) * e₁ = 1 / 200000 * ε / (2 * C₃) := by rw [he₁]; field_simp
  have he₁a : e₁ ≤ 1 / 200000 := by
    have h3 : 1 / 200000 * ε / (2 * C₃) ≤ 1 / 200000 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hC, hε1]
    linarith only [h3, he₁J, mul_nonneg hJ0 he₁0.le]
  have hR1 : (0 : ℝ) < R 1 := by exact_mod_cast hR.one_le 1
  have hc₂ : r 0 * (1 / 20000) ≤ 1 := by linarith only [hR.rate_le 0 (Nat.zero_le _)]
  have hc₂0 : 0 < r 0 * (1 / 20000) := by positivity
  have h3 := iter_phase_two (r := r 0) (F := G) (N := m₀) hn hG1
    (fun j hj => by
      simpa only [hR.first, mul_one] using hGF j (by omega) 0 (Nat.zero_le _))
    (by norm_num) le_rfl hc₂0.le hc₂ (by ring) hG2 m₀ le_rfl
  have h4 : 1 / 200000 * (1 - r 0 * (1 / 20000)) ^ m₀ ≤ e₁ / (40 * R 1) := by
    have hA1 : 1 ≤ 80 * C₃ := by linarith only [hC]
    have hlA : Real.log (80 * C₃) = B + c₀ := by
      rw [hC₃, mul_left_comm, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, hc₀]
    have h5 := iter_log_le_sum (J := J) hA1 (hR.one_le 1) hε
    rw [hlA] at h5
    have u2 := hR.log_le 0 (Nat.zero_le _)
    have hlR : 0 ≤ Real.log (R (0 + 1)) := Real.log_natCast_nonneg _
    have h6 : Real.log (80 * C₃ * (J + 1) * R 1 / ε) / (r 0 * (1 / 20000)) ≤ m₀ := by
      rw [div_le_iff₀ hc₂0]
      have v2 : c₀ + J + Real.log (R (0 + 1)) ≤ (c₀ + 1) * (J + 1) * (X * r 0) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left u2 (by positivity))
        linarith only [mul_nonneg hc₀0 hJ0, mul_nonneg hc₀0 hlR, mul_nonneg hJ0 hlR,
          mul_nonneg (mul_nonneg hc₀0 hJ0) hlR, hc₀0, hJ0, hlR]
      have v3 := mul_le_mul_of_nonneg_right hm0 hc₂0.le
      have v4 : T * (r 0 * (1 / 20000)) = B + (c₀ + 1) * (J + 1) * (X * r 0) + Real.log (1 / ε) := by
        have w1 : B / r 0 * r 0 = B := div_mul_cancel₀ _ hr0.ne'
        have w2 : Real.log (1 / ε) / r 0 * r 0 = Real.log (1 / ε) := div_mul_cancel₀ _ hr0.ne'
        rw [hT]
        linear_combination w1 + w2
      rw [zero_add] at v2
      linarith only [h5, v2, v3, v4]
    have h7 := iter_pow_le hc₂0 hc₂ h6
    rw [Real.exp_neg, Real.exp_log (by positivity)] at h7
    refine (mul_le_mul_of_nonneg_left h7 (by norm_num)).trans (le_of_eq ?_)
    rw [he₁]
    field_simp
    ring
  -- the other scales
  have h5 := iter_phase_two_scales (s := m₀) (m := m₂) (g := 1 / 20000) hn hR hG1
    (fun j _ hj => hGF j hj) he₁0.le he₁a (by norm_num) (by norm_num) (by norm_num)
    (by rw [div_div_eq_mul_div, div_one, mul_comm]; exact hm₂l)
    (fun P hP => (h3 P hP).trans (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right h4 (iter_potPhi_nonneg P)))) J le_rfl _ (validP_singlesP n)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h7 : J * e₁ + e₁ / (40 * R (J + 1)) * potPhi (singlesP n) ≤ ε / (2 * C₃) := by
    rw [hR.last, potPhi_singlesP]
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
  have h12 : C₃⁻¹ * (F (m₀ + J * m₂) (singlesP n) - 1) ≤ 2 * (ε / (2 * C₃)) := by linarith
  rw [inv_mul_le_iff₀ hC0] at h12
  have h13 : C₃ * (2 * (ε / (2 * C₃))) = ε := by field_simp
  linarith only [h12, h13]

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

end StrongKDesign

end
