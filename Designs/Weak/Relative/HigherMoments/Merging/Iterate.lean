import Designs.TwoCopies.VoterReduction.Coins
import Designs.Graphs.Brickwork
import Designs.Weak.Relative.HigherMoments.Merging.Potential

/-!
# Relative-error `k`-designs: iteration over the windows

Let `F 0, F 1, …` be real functions of a partition `P` of the sites with the start bound `F j P ≤ κ ^ (blocks − 1)`.
Suppose that each of the first `N` steps improves exponential bounds in the potential `Φ = potPhi p₀ b₀` (`StepGain`) at
the rate `r l` for partitions with at least `2 R l` blocks, for scales `l = 0, …, J` from `R 0 = 1` to `R (J + 1) = n`
(`RateScales`). This file shows that `F N` at the partition into single sites is at most `1 + ε` as soon as
`N ≥ C ((J + 1) X + log (1 / ε) / r 0)`, where `X` bounds all `(1 + log R (l + 1)) / r l`. The constant `C` does not
depend on `n`, on the scales or on `ε`. With a single scale of rate `r` this is `r N ≥ C log (n / ε)`. A real function
`K l P` of a gate word `l` that satisfies the merge recursion `MergeRec` gives such a sequence with a single scale and
`r = 1`: one step appends one window to the word.

## Main results

* `window_claim`: a bound `K l P ≤ exp (b + a Φ(P))` for all partitions improves, after further gates `W`, by a factor
  `exp (−a δ / 4)` for every block of `P` that is in conflict with a gate of `W`; here `δ = p₀ (p₀ / 4) ^ b₀`.
* `StepGain`: one step improves every exponential bound by a factor `exp (−r a δ / 4)` per nonempty block, for
  partitions with at least `M` blocks.
* `StepGain.affine`: this property is stable under `F ↦ x F + y` with `x ≥ 0`.
* `MergeRec.stepGain`: appending one window to the gate word is such a step, with `r = 1` and `M = 2`.
* `exists_step_count_scales`: the bound `F N (singlesP n) ≤ 1 + ε` for a system of scales.
* `exists_step_count`: the same after `N ≥ (C / r) log (n / ε)` steps with a single scale of rate `r`.
* `exists_window_count`: the bound `K l (singlesP n) ≤ 1 + ε` for words with `C log (n / ε)` windows.

## Proof idea

`window_claim` is an induction over the gates of `W`, last gate first. A gate inside a block changes nothing. A gate
that joins two blocks uses up at most two blocks in conflict, and the average decrease of the potential
(`exp_potPhi_merge_le`) pays for both. A window is in conflict with every nonempty block of a partition that
has at least two of them, so each window gains a factor `exp (−a δ m / 4)`, where `m` is the number of nonempty blocks.

The iteration uses only `StepGain` and the bound `κ ^ (blocks − 1)`, and has two phases. In the first,
`F j P ≤ exp (b + a Φ(P))` with fixed `a`, and at the scale `l` the term `b` shrinks by a factor `1 − r l g₁` per step
down to `2 R l log κ`: either `m` is large and the step gains enough, or `m` is small and the start bound is already
better. The scales are used from the last to the first, with `O(X)` steps each, and in the end `b = 2 log κ`. Then `F`
is replaced by `(F − 1) / C₃ + 1 ≤ exp (a Φ(P))`. In the second phase the weight `a` shrinks by a factor `1 − r l g₂`
per step, because `Φ(P)` is at most a constant times `m`. Here the scales are used from the first to the last. The scale
`0` makes `a` of the order `ε / ((J + 1) R 1)`, and each further scale `l` replaces `R l` by `R (l + 1)`. Partitions
with fewer than `2 R l` blocks have no gain at the rate `r l`, but they keep their earlier bound, which costs a term
`ε / (J + 1)` in the exponent per scale.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## Partitions and conflicts -/

/-- The potential does not depend on the order of the blocks. -/
theorem iter_potPhi_perm {n : ℕ} (p₀ : ℝ) (b₀ : ℕ) {P P' : List (Finset (Fin n))} (h : P.Perm P') :
    potPhi p₀ b₀ P = potPhi p₀ b₀ P' := by
  unfold potPhi
  rw [(h.map _).sum_eq]

/-- The merge weight lies between `0` and `1`. -/
theorem iter_mergeP_mem {p₀ : ℝ} (hp : 0 < p₀) (hp' : p₀ ≤ 18 / 100) (b₀ a b : ℕ) :
    0 ≤ mergeP p₀ b₀ a b ∧ 0 ≤ 1 - mergeP p₀ b₀ a b := by
  unfold mergeP
  split_ifs <;> constructor <;> linarith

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
theorem iter_merge_step {n : ℕ} {p₀ : ℝ} (hp : 0 < p₀) (hp' : p₀ ≤ 18 / 100) {b₀ : ℕ} (hb : 3 ≤ b₀) {a b : ℝ}
    (ha : 0 ≤ a) (ha' : a * (8 * ((b₀ : ℝ) + 2) ^ 2) ≤ p₀ * (p₀ / 4) ^ b₀) {e : Edge n} {A B : Finset (Fin n)}
    {R : List (Finset (Fin n))} (hP : ValidP (A :: B :: R)) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B) {x y z u u' : ℝ}
    (hz : z ≤ mergeP p₀ b₀ A.card B.card * x + (1 - mergeP p₀ b₀ A.card B.card) * y)
    (hx : x ≤ Real.exp (b + a * potPhi p₀ b₀ ((A ∪ B) :: R) - a * (p₀ * (p₀ / 4) ^ b₀) / 4 * u'))
    (hy : y ≤ Real.exp (b + a * potPhi p₀ b₀ (splitP e A B R) - a * (p₀ * (p₀ / 4) ^ b₀) / 4 * u'))
    (hu : u ≤ u' + 2) :
    z ≤ Real.exp (b + a * potPhi p₀ b₀ (A :: B :: R) - a * (p₀ * (p₀ / 4) ^ b₀) / 4 * u) := by
  have hm := exp_potPhi_merge_le hp hp' hb hP h₁ h₂ ha ha'
  obtain ⟨hc, hc'⟩ := iter_mergeP_mem hp hp' b₀ A.card B.card
  have hs : 0 ≤ a * (p₀ * (p₀ / 4) ^ b₀) / 4 := by positivity
  generalize mergeP p₀ b₀ A.card B.card = c at *
  generalize a * (p₀ * (p₀ / 4) ^ b₀) = s at *
  rw [show ∀ w : ℝ, b + w - s / 4 * u' = (b - s / 4 * u') + w from fun w => by ring, Real.exp_add] at hx hy
  have hE := Real.exp_pos (b - s / 4 * u')
  calc z ≤ c * x + (1 - c) * y := hz
    _ ≤ c * (Real.exp (b - s / 4 * u') * Real.exp (a * potPhi p₀ b₀ ((A ∪ B) :: R))) +
        (1 - c) * (Real.exp (b - s / 4 * u') * Real.exp (a * potPhi p₀ b₀ (splitP e A B R))) :=
      add_le_add (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hy hc')
    _ = Real.exp (b - s / 4 * u') * (c * Real.exp (a * potPhi p₀ b₀ ((A ∪ B) :: R)) +
        (1 - c) * Real.exp (a * potPhi p₀ b₀ (splitP e A B R))) := by ring
    _ ≤ Real.exp (b - s / 4 * u') * Real.exp (a * potPhi p₀ b₀ (A :: B :: R) - s / 2) :=
      mul_le_mul_of_nonneg_left hm hE.le
    _ = Real.exp (b + a * potPhi p₀ b₀ (A :: B :: R) - s / 4 * (u' + 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left hu hs])

/-- If `K l P ≤ exp (b + a Φ(P))` for all partitions, then after further gates `W` the bound improves by the factor
`exp (−a p₀ (p₀ / 4) ^ b₀ / 4)` for every nonempty block of `P` that is in conflict with some gate of `W`. -/
theorem window_claim {n : ℕ} {p₀ : ℝ} (hp : 0 < p₀) (hp' : p₀ ≤ 18 / 100) {b₀ : ℕ} (hb : 3 ≤ b₀)
    {K : List (Edge n) → List (Finset (Fin n)) → ℝ} (hK : MergeRec p₀ b₀ K) {a b : ℝ} (ha : 0 ≤ a)
    (ha' : a * (8 * ((b₀ : ℝ) + 2) ^ 2) ≤ p₀ * (p₀ / 4) ^ b₀) (l : List (Edge n))
    (hl : ∀ P, ValidP P → K l P ≤ Real.exp (b + a * potPhi p₀ b₀ P)) (W : List (Edge n)) :
    ∀ P, ValidP P → ∀ U : Finset (Finset (Fin n)), (∀ A ∈ U, A ∈ P ∧ A.Nonempty ∧ ∃ e ∈ W, IsConflict A e) →
      K (l ++ W) P ≤ Real.exp (b + a * potPhi p₀ b₀ P - a * (p₀ * (p₀ / 4) ^ b₀) / 4 * U.card) := by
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
      rw [hK.perm _ _ _ hP hperm, iter_potPhi_perm p₀ b₀ hperm]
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
      refine iter_merge_step hp hp' hb ha ha' hP' h₁ h₂ (hK.merge _ e A B R hP' h₁ h₂)
        (ih _ hP'.merge ((U.erase A).erase B) fun C hC => ?_)
        (ih _ (hP'.split h₁ h₂) ((U.erase A).erase B) fun C hC => ?_) ?_
      · exact ⟨List.mem_cons_of_mem _ (hU' C hC).1, (hU' C hC).2⟩
      · refine ⟨?_, (hU' C hC).2⟩
        simp only [splitP, List.mem_cons, (hU' C hC).1, or_true]
      · have h3 := Finset.pred_card_le_card_erase (s := U) (a := A)
        have h4 := Finset.pred_card_le_card_erase (s := U.erase A) (a := B)
        exact_mod_cast (by omega : U.card ≤ ((U.erase A).erase B).card + 2)

/-- The merge recursion is stable under `K ↦ a K + b` with `a ≥ 0`. -/
theorem MergeRec.affine {n : ℕ} {p₀ : ℝ} {b₀ : ℕ} {K : List (Edge n) → List (Finset (Fin n)) → ℝ}
    (hK : MergeRec p₀ b₀ K) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : MergeRec p₀ b₀ fun l P => a * K l P + b where
  perm l P P' hP h := by simp only [hK.perm l P P' hP h]
  inside l P e A hP hA h₁ h₂ := by
    have := mul_le_mul_of_nonneg_left (hK.inside l P e A hP hA h₁ h₂) ha
    linarith
  merge l e A B R hP h₁ h₂ := by
    have := mul_le_mul_of_nonneg_left (hK.merge l e A B R hP h₁ h₂) ha
    linarith [mul_add a (mergeP p₀ b₀ A.card B.card * K l ((A ∪ B) :: R))
      ((1 - mergeP p₀ b₀ A.card B.card) * K l (splitP e A B R))]

/-- One window improves the bound `K l P ≤ exp (b + a Φ(P))` by the factor `exp (−a p₀ (p₀ / 4) ^ b₀ / 4)` for every
nonempty block of `P`, if there are at least two. -/
theorem iter_window_step {n : ℕ} {p₀ : ℝ} (hp : 0 < p₀) (hp' : p₀ ≤ 18 / 100) {b₀ : ℕ} (hb : 3 ≤ b₀)
    {K : List (Edge n) → List (Finset (Fin n)) → ℝ} (hK : MergeRec p₀ b₀ K) {a b : ℝ} (ha : 0 ≤ a)
    (ha' : a * (8 * ((b₀ : ℝ) + 2) ^ 2) ≤ p₀ * (p₀ / 4) ^ b₀) {l W : List (Edge n)}
    (hl : ∀ P, ValidP P → K l P ≤ Real.exp (b + a * potPhi p₀ b₀ P)) (hW : HasWindowsL W 1 IsWindow)
    {P : List (Finset (Fin n))} (hP : ValidP P) (h₂ : 2 ≤ nBlocks P) :
    K (l ++ W) P ≤ Real.exp (b + a * potPhi p₀ b₀ P - a * (p₀ * (p₀ / 4) ^ b₀) / 4 * nBlocks P) := by
  obtain ⟨x, B, y, hB, -, rfl⟩ := hasWindowsL_succ.1 hW
  rw [← hP.card_blocks]
  refine window_claim hp hp' hb hK ha ha' l hl _ P hP _ fun A hA => ?_
  obtain ⟨hA, hne⟩ := Finset.mem_filter.1 hA
  have hA := List.mem_toFinset.1 hA
  have hne := Finset.nonempty_iff_ne_empty.2 hne
  obtain ⟨e, he, hc⟩ := Coins.exists_conflict_of_isWindow hB (hP.not_absorbed h₂ hA hne)
  exact ⟨hA, hne, e, by simp [he], hc⟩

/-! ## Steps that improve an exponential bound -/

/-- `f'` improves exponential bounds on `f` at the rate `r` for partitions with at least `M` nonempty blocks: whenever
`x f + y ≤ exp (b + a Φ)` on all partitions, with `x ≥ 0` and small `a ≥ 0`, the same bound holds for `f'` with the
additional factor `exp (−r a p₀ (p₀ / 4) ^ b₀ / 4)` for every nonempty block, if there are at least `M`. Here
`Φ = potPhi p₀ b₀`. -/
def StepGain {n : ℕ} (p₀ : ℝ) (b₀ : ℕ) (r : ℝ) (M : ℕ) (f f' : List (Finset (Fin n)) → ℝ) : Prop :=
  ∀ x y a b : ℝ, 0 ≤ x → 0 ≤ a → a * (8 * ((b₀ : ℝ) + 2) ^ 2) ≤ p₀ * (p₀ / 4) ^ b₀ →
    (∀ P, ValidP P → x * f P + y ≤ Real.exp (b + a * potPhi p₀ b₀ P)) →
    ∀ P, ValidP P → M ≤ nBlocks P →
      x * f' P + y ≤ Real.exp (b + a * potPhi p₀ b₀ P - r * (a * (p₀ * (p₀ / 4) ^ b₀) / 4) * nBlocks P)

/-- The gain of a step is stable under `f ↦ x f + y` with `x ≥ 0`. -/
theorem StepGain.affine {n : ℕ} {p₀ : ℝ} {b₀ : ℕ} {r : ℝ} {M : ℕ} {f f' : List (Finset (Fin n)) → ℝ}
    (h : StepGain p₀ b₀ r M f f') {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    StepGain p₀ b₀ r M (fun P => x * f P + y) fun P => x * f' P + y := by
  intro x' y' a b hx' ha ha' hf P hP h₂
  have e : ∀ z : ℝ, x' * (x * z + y) + y' = x' * x * z + (x' * y + y') := fun z => by ring
  simp only [e] at hf ⊢
  exact h _ _ a b (mul_nonneg hx' hx) ha ha' hf P hP h₂

/-- For a function with the merge recursion, appending one window to the gate word is a step with gain at rate `1`. -/
theorem MergeRec.stepGain {n : ℕ} {p₀ : ℝ} (hp : 0 < p₀) (hp' : p₀ ≤ 18 / 100) {b₀ : ℕ} (hb : 3 ≤ b₀)
    {K : List (Edge n) → List (Finset (Fin n)) → ℝ} (hK : MergeRec p₀ b₀ K) (l : List (Edge n))
    {W : List (Edge n)} (hW : HasWindowsL W 1 IsWindow) : StepGain p₀ b₀ 1 2 (K l) (K (l ++ W)) := by
  intro x y a b hx ha ha' hl P hP h₂
  rw [one_mul]
  exact iter_window_step hp hp' hb (hK.affine hx y) ha ha' hl hW hP h₂

/-! ## The first phase -/

/-- The potential of a partition of at least one site is nonnegative. -/
theorem iter_potPhi_nonneg {n : ℕ} (hn : 1 ≤ n) {p₀ : ℝ} (hp : 0 < p₀) (hp' : p₀ ≤ 18 / 100) {b₀ : ℕ}
    {P : List (Finset (Fin n))} (hP : ValidP P) : 0 ≤ potPhi p₀ b₀ P := by
  refine le_trans (mul_nonneg (by positivity) ?_) (mul_nBlocks_le_potPhi hp hp' hP)
  have : (1 : ℝ) ≤ nBlocks P := by exact_mod_cast hP.one_le_nBlocks hn
  linarith

/-- The start bound as an exponential. -/
theorem iter_start_le {κ : ℝ} (hκ : 1 ≤ κ) (m : ℕ) : κ ^ (m - 1) ≤ Real.exp (m * Real.log κ) := by
  rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
  exact pow_le_pow_right₀ hκ (Nat.sub_le _ _)

/-- First phase, one step: with fixed weight `a`, the additive term `β` in the exponent shrinks by the factor `1 − c`,
but not below `M log κ`, if the step has a gain for partitions with at least `M` blocks. -/
theorem iter_phase_one_step {n : ℕ} (hn : 1 ≤ n) {p₀ : ℝ} (hp : 0 < p₀) (hp' : p₀ ≤ 18 / 100) {b₀ : ℕ} {κ : ℝ}
    (hκ : 1 ≤ κ) {r : ℝ} {M : ℕ} {f f' : List (Finset (Fin n)) → ℝ} (h0 : ∀ P, ValidP P → f' P ≤ κ ^ (nBlocks P - 1))
    (hF : StepGain p₀ b₀ r M f f') {a c β : ℝ} (ha : 0 ≤ a) (ha' : a * (8 * ((b₀ : ℝ) + 2) ^ 2) ≤ p₀ * (p₀ / 4) ^ b₀)
    (hc0 : 0 < c) (hc : c ≤ 1 / 2) (hcs : c * (8 * (Real.log κ + 1)) = r * (a * (p₀ * (p₀ / 4) ^ b₀))) (hβ : 0 ≤ β)
    (h : ∀ P, ValidP P → f P ≤ Real.exp (β + a * potPhi p₀ b₀ P)) :
    ∀ P, ValidP P → f' P ≤ Real.exp (max ((1 - c) * β) (M * Real.log κ) + a * potPhi p₀ b₀ P) := by
  intro P hP
  have hκ0 := Real.log_nonneg hκ
  have hΦ := mul_nonneg ha (iter_potPhi_nonneg (b₀ := b₀) hn hp hp' hP)
  have hN : (0 : ℝ) ≤ nBlocks P := Nat.cast_nonneg _
  have hm₁ := le_max_left ((1 - c) * β) (M * Real.log κ)
  have hm₂ := le_max_right ((1 - c) * β) (M * Real.log κ)
  by_cases hM : M ≤ nBlocks P
  · by_cases hm : β ≤ 2 * (Real.log κ + 1) * nBlocks P
    · have h3 := hF 1 0 a β zero_le_one ha ha' (by simpa using h) P hP hM
      rw [one_mul, add_zero] at h3
      refine h3.trans (Real.exp_le_exp.2 ?_)
      have h4 : r * (a * (p₀ * (p₀ / 4) ^ b₀) / 4) * nBlocks P = c * (2 * (Real.log κ + 1) * nBlocks P) := by
        linear_combination (-(nBlocks P : ℝ) / 4) * hcs
      linarith [mul_le_mul_of_nonneg_left hm hc0.le]
    · refine (h0 P hP).trans ((iter_start_le hκ _).trans (Real.exp_le_exp.2 ?_))
      have h4 := mul_le_mul_of_nonneg_right hc hβ
      linarith
  · refine (h0 P hP).trans ((iter_start_le hκ _).trans (Real.exp_le_exp.2 ?_))
    have h4 : (nBlocks P : ℝ) ≤ M := by exact_mod_cast (not_le.1 hM).le
    linarith [mul_le_mul_of_nonneg_right h4 hκ0]

/-- First phase, `m` steps with the same rate: the additive term decreases from `β` to `B ≥ M log κ`, if
`(1 − c) ^ m β ≤ B`. -/
theorem iter_phase_one {n : ℕ} (hn : 1 ≤ n) {p₀ : ℝ} (hp : 0 < p₀) (hp' : p₀ ≤ 18 / 100) {b₀ : ℕ} {κ : ℝ}
    (hκ : 1 ≤ κ) {r : ℝ} {M : ℕ} {F : ℕ → List (Finset (Fin n)) → ℝ} {s m : ℕ}
    (h0 : ∀ j P, ValidP P → F j P ≤ κ ^ (nBlocks P - 1))
    (hF : ∀ j, s ≤ j → j < s + m → StepGain p₀ b₀ r M (F j) (F (j + 1))) {a c β B : ℝ} (ha : 0 ≤ a)
    (ha' : a * (8 * ((b₀ : ℝ) + 2) ^ 2) ≤ p₀ * (p₀ / 4) ^ b₀) (hc0 : 0 < c) (hc : c ≤ 1 / 2)
    (hcs : c * (8 * (Real.log κ + 1)) = r * (a * (p₀ * (p₀ / 4) ^ b₀))) (hB : M * Real.log κ ≤ B)
    (hm : (1 - c) ^ m * β ≤ B) (h : ∀ P, ValidP P → F s P ≤ Real.exp (β + a * potPhi p₀ b₀ P)) :
    ∀ P, ValidP P → F (s + m) P ≤ Real.exp (B + a * potPhi p₀ b₀ P) := by
  have hB0 : 0 ≤ B := (mul_nonneg (Nat.cast_nonneg M) (Real.log_nonneg hκ)).trans hB
  suffices H : ∀ i ≤ m, ∀ P, ValidP P →
      F (s + i) P ≤ Real.exp (max ((1 - c) ^ i * β) B + a * potPhi p₀ b₀ P) by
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
    refine (iter_phase_one_step hn hp hp' hκ (h0 _) (hF (s + i) (by omega) (by omega)) ha ha' hc0 hc hcs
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
theorem iter_phase_two {n : ℕ} (hn : 1 ≤ n) {p₀ : ℝ} (hp : 0 < p₀) (hp' : p₀ ≤ 18 / 100) {b₀ : ℕ} (hb : 3 ≤ b₀)
    {r : ℝ} {F : ℕ → List (Finset (Fin n)) → ℝ} {N : ℕ} (h0 : ∀ j P, ValidP P → nBlocks P = 1 → F j P ≤ 1)
    (hF : ∀ j < N, StepGain p₀ b₀ r 2 (F j) (F (j + 1))) {a c : ℝ} (ha : 0 ≤ a)
    (ha' : a * (8 * ((b₀ : ℝ) + 2) ^ 2) ≤ p₀ * (p₀ / 4) ^ b₀) (hc0 : 0 ≤ c) (hc : c ≤ 1)
    (hcs : c * (4 * ((b₀ : ℝ) + 2)) = r * (p₀ * (p₀ / 4) ^ b₀))
    (h1 : ∀ P, ValidP P → F 0 P ≤ Real.exp (a * potPhi p₀ b₀ P)) :
    ∀ j ≤ N, ∀ P, ValidP P → F j P ≤ Real.exp (a * (1 - c) ^ j * potPhi p₀ b₀ P) := by
  intro j
  induction j with
  | zero => simpa using h1
  | succ j ih =>
    intro hj P hP
    have hr0 : 0 ≤ (1 - c) ^ j := pow_nonneg (by linarith) _
    have hr1 : (1 - c) ^ j ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hΦ := iter_potPhi_nonneg (b₀ := b₀) hn hp hp' hP
    have hs : 0 ≤ a * (1 - c) ^ j := mul_nonneg ha hr0
    have hs' : a * (1 - c) ^ j * (8 * ((b₀ : ℝ) + 2) ^ 2) ≤ p₀ * (p₀ / 4) ^ b₀ :=
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha hr1) (by positivity)).trans ha'
    have ih' := ih (by omega)
    rw [show a * (1 - c) ^ (j + 1) = a * (1 - c) ^ j * (1 - c) by ring]
    generalize a * (1 - c) ^ j = s at *
    by_cases h₂ : 2 ≤ nBlocks P
    · have h3 := hF j (by omega) 1 0 s 0 zero_le_one hs hs' (by simpa using ih') P hP h₂
      rw [one_mul, add_zero, zero_add] at h3
      refine h3.trans (Real.exp_le_exp.2 ?_)
      have h4 : r * (s * (p₀ * (p₀ / 4) ^ b₀) / 4) * nBlocks P = s * c * (((b₀ : ℝ) + 2) * nBlocks P) := by
        linear_combination (-(s * nBlocks P) / 4) * hcs
      linarith [mul_le_mul_of_nonneg_left (potPhi_le hp hp' hb P) (mul_nonneg hs hc0)]
    · have := hP.one_le_nBlocks hn
      exact (h0 _ P hP (by omega)).trans
        (Real.one_le_exp (mul_nonneg (mul_nonneg hs (by linarith)) hΦ))

/-- Second phase at a larger rate `r`, which holds only for partitions with at least `M` blocks: the weight of the
potential shrinks by the factor `1 − c` per step, at the cost of an additive term `a (b₀ + 2) M` in the exponent. The
partitions with fewer blocks keep the bound from the start. -/
theorem iter_phase_two_large {n : ℕ} (hn : 1 ≤ n) {p₀ : ℝ} (hp : 0 < p₀) (hp' : p₀ ≤ 18 / 100) {b₀ : ℕ} (hb : 3 ≤ b₀)
    {r₀ r : ℝ} {M : ℕ} {F : ℕ → List (Finset (Fin n)) → ℝ} {s m : ℕ}
    (h0 : ∀ j P, ValidP P → nBlocks P = 1 → F j P ≤ 1) (hr₀ : 0 ≤ r₀)
    (hF₀ : ∀ j, s ≤ j → j < s + m → StepGain p₀ b₀ r₀ 2 (F j) (F (j + 1)))
    (hF : ∀ j, s ≤ j → j < s + m → StepGain p₀ b₀ r M (F j) (F (j + 1))) {a b c : ℝ} (ha : 0 ≤ a)
    (ha' : a * (8 * ((b₀ : ℝ) + 2) ^ 2) ≤ p₀ * (p₀ / 4) ^ b₀) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hc : c ≤ 1)
    (hcs : c * (4 * ((b₀ : ℝ) + 2)) = r * (p₀ * (p₀ / 4) ^ b₀))
    (h1 : ∀ P, ValidP P → F s P ≤ Real.exp (b + a * potPhi p₀ b₀ P)) :
    ∀ i ≤ m, ∀ P, ValidP P → F (s + i) P ≤ Real.exp (b + a * potPhi p₀ b₀ P) ∧
      F (s + i) P ≤ Real.exp (b + a * (((b₀ : ℝ) + 2) * M) + a * (1 - c) ^ i * potPhi p₀ b₀ P) := by
  have hM0 : 0 ≤ a * (((b₀ : ℝ) + 2) * M) := by positivity
  have hδ : 0 ≤ p₀ * (p₀ / 4) ^ b₀ := by positivity
  intro i
  induction i with
  | zero =>
    intro _ P hP
    refine ⟨h1 P hP, (h1 P hP).trans (Real.exp_le_exp.2 ?_)⟩
    rw [pow_zero, mul_one]
    linarith
  | succ i ih =>
    intro hi P hP
    have hΦ := iter_potPhi_nonneg (b₀ := b₀) hn hp hp' hP
    have hN : (0 : ℝ) ≤ nBlocks P := Nat.cast_nonneg _
    have hfirst : F (s + (i + 1)) P ≤ Real.exp (b + a * potPhi p₀ b₀ P) := by
      by_cases h₂ : 2 ≤ nBlocks P
      · have h3 := hF₀ (s + i) (by omega) (by omega) 1 0 a b zero_le_one ha ha'
          (fun P hP => by simpa using (ih (by omega) P hP).1) P hP h₂
        rw [one_mul, add_zero] at h3
        refine h3.trans (Real.exp_le_exp.2 ?_)
        have : 0 ≤ r₀ * (a * (p₀ * (p₀ / 4) ^ b₀) / 4) * nBlocks P := by positivity
        linarith
      · have := hP.one_le_nBlocks hn
        exact (h0 _ P hP (by omega)).trans (Real.one_le_exp (by positivity))
    refine ⟨hfirst, ?_⟩
    have hr0 : 0 ≤ (1 - c) ^ i := pow_nonneg (by linarith) _
    have hr1 : (1 - c) ^ i ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hs : 0 ≤ a * (1 - c) ^ i := mul_nonneg ha hr0
    have hs' : a * (1 - c) ^ i * (8 * ((b₀ : ℝ) + 2) ^ 2) ≤ p₀ * (p₀ / 4) ^ b₀ :=
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha hr1) (by positivity)).trans ha'
    rw [show a * (1 - c) ^ (i + 1) = a * (1 - c) ^ i * (1 - c) by ring]
    by_cases hM : M ≤ nBlocks P
    · have h3 := hF (s + i) (by omega) (by omega) 1 0 _ (b + a * (((b₀ : ℝ) + 2) * M)) zero_le_one hs hs'
        (fun P hP => by simpa using (ih (by omega) P hP).2) P hP hM
      rw [one_mul, add_zero] at h3
      refine h3.trans (Real.exp_le_exp.2 ?_)
      generalize a * (1 - c) ^ i = z at *
      have h4 : r * (z * (p₀ * (p₀ / 4) ^ b₀) / 4) * nBlocks P = z * c * (((b₀ : ℝ) + 2) * nBlocks P) := by
        linear_combination (-(z * nBlocks P) / 4) * hcs
      linarith [mul_le_mul_of_nonneg_left (potPhi_le hp hp' hb P) (mul_nonneg hs hc0)]
    · refine hfirst.trans (Real.exp_le_exp.2 ?_)
      have h4 : (nBlocks P : ℝ) ≤ M := by exact_mod_cast (not_le.1 hM).le
      have h5 := mul_le_mul_of_nonneg_left ((potPhi_le hp hp' hb P).trans
        (mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ (b₀ : ℝ) + 2))) ha
      have h6 : 0 ≤ a * (1 - c) ^ i * (1 - c) * potPhi p₀ b₀ P :=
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

/-- At every scale `m ≥ X / γ` steps give the factor `1 / R (l + 1)`, if the shrink rate is `r l g` with `g ≥ γ`. -/
theorem RateScales.pow_mul_le {n J : ℕ} {R : ℕ → ℕ} {r : ℕ → ℝ} {X : ℝ} (h : RateScales n J R r X) {l : ℕ} (hl : l ≤ J)
    {γ g : ℝ} (hγ : 0 < γ) (hg : γ ≤ g) (hg1 : r l * g ≤ 1) {m : ℕ} (hm : X / γ ≤ m) :
    (1 - r l * g) ^ m * R (l + 1) ≤ 1 := by
  have hr := h.rate_pos l hl
  have hR : (0 : ℝ) < R (l + 1) := by exact_mod_cast h.one_le _
  have h1 : Real.log (R (l + 1)) / (r l * g) ≤ m := by
    rw [div_le_iff₀ (mul_pos hr (hγ.trans_le hg))]
    have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).1 hm) hr.le
    have h3 := mul_le_mul_of_nonneg_left hg (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hr.le)
    have h4 := h.log_le l hl
    linarith
  have h2 := iter_pow_le (mul_pos hr (hγ.trans_le hg)) hg1 h1
  rw [Real.exp_neg, Real.exp_log hR] at h2
  calc _ ≤ (R (l + 1) : ℝ)⁻¹ * R (l + 1) := mul_le_mul_of_nonneg_right h2 hR.le
    _ = 1 := inv_mul_cancel₀ hR.ne'

/-- The first phase over all scales, from the last to the first: after `m` steps at each scale the additive term is at
most `2 log κ`. -/
theorem iter_phase_one_scales {n : ℕ} (hn : 1 ≤ n) {p₀ : ℝ} (hp : 0 < p₀) (hp' : p₀ ≤ 18 / 100) {b₀ : ℕ} {κ : ℝ}
    (hκ : 1 ≤ κ) {J : ℕ} {R : ℕ → ℕ} {r : ℕ → ℝ} {X : ℝ} (hR : RateScales n J R r X)
    {F : ℕ → List (Finset (Fin n)) → ℝ} {m : ℕ} (h0 : ∀ j P, ValidP P → F j P ≤ κ ^ (nBlocks P - 1))
    (hF : ∀ j < (J + 1) * m, ∀ l ≤ J, StepGain p₀ b₀ (r l) (2 * R l) (F j) (F (j + 1))) {a γ g : ℝ} (ha : 0 ≤ a)
    (ha' : a * (8 * ((b₀ : ℝ) + 2) ^ 2) ≤ p₀ * (p₀ / 4) ^ b₀) (hγ : 0 < γ) (hg : γ ≤ g) (hg1 : g ≤ 1 / 2)
    (hcs : g * (8 * (Real.log κ + 1)) = a * (p₀ * (p₀ / 4) ^ b₀)) (hm : X / γ ≤ m) :
    ∀ i l, i + l = J + 1 → ∀ P, ValidP P →
      F (i * m) P ≤ Real.exp (((2 * R l : ℕ) : ℝ) * Real.log κ + a * potPhi p₀ b₀ P) := by
  have hκ0 := Real.log_nonneg hκ
  have hg0 : 0 < g := hγ.trans_le hg
  intro i
  induction i with
  | zero =>
    intro l hl P hP
    obtain rfl : l = J + 1 := by omega
    rw [zero_mul]
    refine (h0 0 P hP).trans ((iter_start_le hκ _).trans (Real.exp_le_exp.2 ?_))
    have h1 : (nBlocks P : ℝ) ≤ ((2 * R (J + 1) : ℕ) : ℝ) := by
      have := hP.nBlocks_le
      rw [hR.last]
      exact_mod_cast (by omega : nBlocks P ≤ 2 * n)
    linarith [mul_le_mul_of_nonneg_right h1 hκ0, mul_nonneg ha (iter_potPhi_nonneg (b₀ := b₀) hn hp hp' hP)]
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
    refine iter_phase_one hn hp hp' hκ h0 (fun j _ hj => hF j (by omega) l hlJ) ha ha' (mul_pos hr hg0) hc
      (by rw [mul_assoc, hcs]) le_rfl ?_ (ih (l + 1) (by omega)) P hP
    have h1 := hR.pow_mul_le hlJ hγ hg (hc.trans (by norm_num)) hm
    have h2 : (1 : ℝ) ≤ R l := by exact_mod_cast hR.one_le l
    push_cast
    calc (1 - r l * g) ^ m * (2 * R (l + 1) * Real.log κ)
        = (1 - r l * g) ^ m * R (l + 1) * (2 * Real.log κ) := by ring
      _ ≤ 1 * (2 * Real.log κ) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ ≤ R l * (2 * Real.log κ) := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = _ := by ring

/-- The second phase over the scales `1, …, J`: with the weight `η / (2 (b₀ + 2) R (l + 1))` at the scale `l`, each
scale takes `m` steps and adds `η` to the exponent. -/
theorem iter_phase_two_scales {n : ℕ} (hn : 1 ≤ n) {p₀ : ℝ} (hp : 0 < p₀) (hp' : p₀ ≤ 18 / 100) {b₀ : ℕ} (hb : 3 ≤ b₀)
    {J : ℕ} {R : ℕ → ℕ} {r : ℕ → ℝ} {X : ℝ} (hR : RateScales n J R r X)
    {F : ℕ → List (Finset (Fin n)) → ℝ} {s m : ℕ} (h0 : ∀ j P, ValidP P → nBlocks P = 1 → F j P ≤ 1)
    (hF : ∀ j, s ≤ j → j < s + J * m → ∀ l ≤ J, StepGain p₀ b₀ (r l) (2 * R l) (F j) (F (j + 1))) {η γ g : ℝ}
    (hη : 0 ≤ η) (hη' : η * (8 * ((b₀ : ℝ) + 2) ^ 2) ≤ p₀ * (p₀ / 4) ^ b₀) (hγ : 0 < γ) (hg : γ ≤ g) (hg1 : g ≤ 1)
    (hcs : g * (4 * ((b₀ : ℝ) + 2)) = p₀ * (p₀ / 4) ^ b₀) (hm : X / γ ≤ m)
    (h1 : ∀ P, ValidP P → F s P ≤ Real.exp (η / (2 * ((b₀ : ℝ) + 2) * R 1) * potPhi p₀ b₀ P)) :
    ∀ i ≤ J, ∀ P, ValidP P →
      F (s + i * m) P ≤ Real.exp (i * η + η / (2 * ((b₀ : ℝ) + 2) * R (i + 1)) * potPhi p₀ b₀ P) := by
  have hg0 : 0 < g := hγ.trans_le hg
  have hB : (2 : ℝ) ≤ (b₀ : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) b₀]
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
    have hden : 0 < 2 * ((b₀ : ℝ) + 2) * R (i + 1) := by have := hRp (i + 1); positivity
    have ha : 0 ≤ η / (2 * ((b₀ : ℝ) + 2) * R (i + 1)) := div_nonneg hη hden.le
    have haη : η / (2 * ((b₀ : ℝ) + 2) * R (i + 1)) ≤ η := by
      refine div_le_self hη ?_
      nlinarith only [hB, hRp (i + 1)]
    have h2 := (iter_phase_two_large hn hp hp' hb (s := s + i * m) (m := m) h0
      (hR.rate_pos 0 (Nat.zero_le _)).le
      (fun j hj hj' => by simpa only [hR.first, mul_one] using hF j (by omega) (by omega) 0 (Nat.zero_le _))
      (fun j hj hj' => hF j (by omega) (by omega) (i + 1) hi) ha
      ((mul_le_mul_of_nonneg_right haη (by positivity)).trans hη') (mul_nonneg (Nat.cast_nonneg i) hη)
      (mul_pos hr hg0).le hc (by rw [mul_assoc, hcs]) (ih (by omega)) m le_rfl P hP).2
    rw [Nat.succ_mul, ← add_assoc]
    refine h2.trans (Real.exp_le_exp.2 (add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right ?_
      (iter_potPhi_nonneg hn hp hp' hP))))
    · have := (hRp (i + 1)).trans_lt' one_pos
      push_cast
      field_simp
    · have h3 := hR.pow_mul_le hi hγ hg hc hm
      have h4 : (0 : ℝ) < R (i + 1 + 1) := one_pos.trans_le (hRp _)
      have h5 : η / (2 * ((b₀ : ℝ) + 2) * R (i + 1)) ≤ η / (2 * ((b₀ : ℝ) + 2)) := by
        refine div_le_div_of_nonneg_left hη (by positivity) ?_
        exact le_mul_of_one_le_right (by positivity) (hRp _)
      have h6 : 0 ≤ (1 - r (i + 1) * g) ^ m := pow_nonneg (by linarith) _
      calc _ ≤ η / (2 * ((b₀ : ℝ) + 2)) * (1 - r (i + 1) * g) ^ m := mul_le_mul_of_nonneg_right h5 h6
        _ ≤ η / (2 * ((b₀ : ℝ) + 2)) * (R (i + 1 + 1) : ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rwa [← one_div, le_div_iff₀ h4]
        _ = _ := by rw [div_mul_eq_div_div _ (2 * ((b₀ : ℝ) + 2)), ← div_eq_mul_inv]

/-- The number of steps of the scale `0` in the second phase, in logarithms. `A`, `J`, `R` and `ε` enter the ratio of
the weights before and after. -/
theorem iter_log_le {A X ρ ε : ℝ} {J R : ℕ} (hA : 1 ≤ A) (hR : 1 ≤ R) (hρ : 0 < ρ) (hε : 0 < ε)
    (hX : 1 + Real.log R ≤ X * ρ) :
    Real.log (A * (J + 1) * R / ε) ≤ ρ * ((Real.log A + 1) * ((J + 1) * X) + Real.log (1 / ε) / ρ) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hlA := Real.log_nonneg hA
  have hlR : 0 ≤ Real.log R := Real.log_natCast_nonneg R
  have h1 : Real.log (J + 1) ≤ J := by linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < J + 1)]
  rw [mul_div_assoc, div_eq_mul_one_div (R : ℝ) ε, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), mul_add,
    mul_div_cancel₀ _ hρ.ne']
  have h2 : Real.log A + J + Real.log R ≤ (Real.log A + 1) * (J + 1) * (1 + Real.log R) := by
    nlinarith only [mul_nonneg hlA hJ0, mul_nonneg hlA hlR, mul_nonneg hJ0 hlR, mul_nonneg (mul_nonneg hlA hJ0) hlR,
      hlA, hJ0, hlR]
  have h3 := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ (Real.log A + 1) * (J + 1))
  linarith

/-- There is a constant `C`, depending only on `p₀`, `b₀` and `κ`, such that a sequence of functions of partitions with
the bound `κ ^ (blocks − 1)`, in which each of the first `N` steps improves exponential bounds at the rate `r l` for
partitions with at least `2 R l` blocks, for all scales `l ≤ J`, is at most `1 + ε` at the partition into single sites
after `N ≥ C ((J + 1) X + log (1 / ε) / r 0)` steps. -/
theorem exists_step_count_scales {p₀ : ℝ} (hp : 0 < p₀) (hp' : p₀ ≤ 18 / 100) {b₀ : ℕ} (hb : 3 ≤ b₀) {κ : ℝ}
    (hκ : 1 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n J : ℕ) (R : ℕ → ℕ) (r : ℕ → ℝ) (X : ℝ), 1 ≤ n → RateScales n J R r X →
      ∀ (F : ℕ → List (Finset (Fin n)) → ℝ) (N : ℕ), (∀ j P, ValidP P → F j P ≤ κ ^ (nBlocks P - 1)) →
      (∀ j < N, ∀ l ≤ J, StepGain p₀ b₀ (r l) (2 * R l) (F j) (F (j + 1))) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → C * ((J + 1) * X + Real.log (1 / ε) / r 0) ≤ N → F N (singlesP n) ≤ 1 + ε := by
  have hκ0 := Real.log_nonneg hκ
  have hη : 0 < (p₀ / 4) ^ b₀ := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = p₀ * (p₀ / 4) ^ b₀ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ]
    exact (mul_le_of_le_one_right hp.le (pow_le_one₀ (by linarith) (by linarith))).trans (by linarith)
  have hB : (2 : ℝ) ≤ (b₀ : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) b₀]
  obtain ⟨a, haδ⟩ : ∃ a, a * (8 * ((b₀ : ℝ) + 2) ^ 2) = δ := ⟨_, div_mul_cancel₀ δ (by positivity)⟩
  have ha : 0 < a := pos_of_mul_pos_left (haδ ▸ hδ0) (by positivity)
  have ha1 : a ≤ 1 := by nlinarith only [haδ, hδ1, hB, ha]
  obtain ⟨g₁, hg₁⟩ : ∃ c, c * (8 * (Real.log κ + 1)) = a * δ := ⟨_, div_mul_cancel₀ (a * δ) (by positivity)⟩
  have hg₁0 : 0 < g₁ := pos_of_mul_pos_left (hg₁ ▸ mul_pos ha hδ0) (by positivity)
  have hg₁1 : g₁ ≤ 1 / 2 := by
    nlinarith only [hg₁, (mul_le_of_le_one_right ha.le hδ1).trans ha1, mul_nonneg hg₁0.le hκ0]
  obtain ⟨g₂, hg₂⟩ : ∃ c, c * (4 * ((b₀ : ℝ) + 2)) = δ := ⟨_, div_mul_cancel₀ δ (by positivity)⟩
  have hg₂0 : 0 < g₂ := pos_of_mul_pos_left (hg₂ ▸ hδ0) (by positivity)
  have hg₂1 : g₂ ≤ 1 := by nlinarith only [hg₂, hδ1, hB, hg₂0]
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = min g₁ g₂ := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγ]; exact lt_min hg₁0 hg₂0
  have hγ₁ : γ ≤ g₁ := by rw [hγ]; exact min_le_left _ _
  have hγ₂ : γ ≤ g₂ := by rw [hγ]; exact min_le_right _ _
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = Real.exp (a * (p₀ / 4) ^ b₀) := ⟨_, rfl⟩
  have hx₀1 : 1 < x₀ := by rw [hx₀]; exact Real.one_lt_exp_iff.2 (by positivity)
  obtain ⟨B, hBe⟩ : ∃ B, B = Real.exp (2 * Real.log κ) := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hBe]; exact Real.one_le_exp (by positivity)
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = B * x₀ / (x₀ - 1) := ⟨_, rfl⟩
  have hC : 1 ≤ C₃ := by
    rw [hC₃, one_le_div (by linarith)]
    nlinarith only [hB1, hx₀1]
  have hC0 : 0 < C₃ := by linarith
  have hCi : 0 ≤ C₃⁻¹ := (inv_pos.2 hC0).le
  obtain ⟨A, hA⟩ : ∃ A, A = 4 * C₃ * ((b₀ : ℝ) + 2) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith only [hC, hB]
  have hlA := Real.log_nonneg hA1
  refine ⟨2 / γ + 2 + (Real.log A + 1) / g₂, by positivity, ?_⟩
  intro n J R r X hn hR F N h0 hF ε hε hε1 hN
  have hX := hR.one_le_X
  have hr0 := hR.rate_pos 0 (Nat.zero_le _)
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hle : 0 ≤ Real.log (1 / ε) / r 0 := div_nonneg (Real.log_nonneg (by rwa [one_le_div hε])) hr0.le
  -- the division of the steps
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈X / γ⌉₊ := ⟨_, rfl⟩
  have hm1 : X / γ ≤ m := by rw [hm]; exact Nat.le_ceil _
  have hm2 : (m : ℝ) ≤ (1 / γ + 1) * X := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ X / γ)
    rw [← hm] at this
    rw [add_mul, one_mul, one_div_mul_eq_div]
    linarith
  have hsplit : ((2 * J + 1 : ℕ) : ℝ) * m +
      ((Real.log A + 1) * ((J + 1) * X) + Real.log (1 / ε) / r 0) / g₂ ≤ N := by
    refine le_trans ?_ hN
    have h1 : ((2 * J + 1 : ℕ) : ℝ) * m ≤ (2 * (J + 1)) * ((1 / γ + 1) * X) := by
      refine mul_le_mul ?_ hm2 (Nat.cast_nonneg _) (by positivity)
      push_cast
      linarith
    have h2 : 1 / g₂ ≤ 2 / γ + 2 + (Real.log A + 1) / g₂ := by
      have h3 : 1 / g₂ ≤ (Real.log A + 1) / g₂ := div_le_div_of_nonneg_right (by linarith) hg₂0.le
      have : 0 ≤ 2 / γ := by positivity
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hle
    have e : (2 / γ + 2 + (Real.log A + 1) / g₂) * ((J + 1) * X + Real.log (1 / ε) / r 0) =
        (2 * (J + 1)) * ((1 / γ + 1) * X) + (Real.log A + 1) * ((J + 1) * X) / g₂ +
          (2 / γ + 2 + (Real.log A + 1) / g₂) * (Real.log (1 / ε) / r 0) := by ring
    rw [e, add_div]
    have e2 : Real.log (1 / ε) / r 0 / g₂ = 1 / g₂ * (Real.log (1 / ε) / r 0) := by ring
    rw [e2]
    linarith
  obtain ⟨m₀, rfl⟩ : ∃ m₀, N = (2 * J + 1) * m + m₀ := by
    refine Nat.exists_eq_add_of_le ?_
    have : 0 ≤ ((Real.log A + 1) * ((J + 1) * X) + Real.log (1 / ε) / r 0) / g₂ := by positivity
    exact_mod_cast (by push_cast at hsplit ⊢; linarith : (((2 * J + 1) * m : ℕ) : ℝ) ≤ N)
  have hm0 : ((Real.log A + 1) * ((J + 1) * X) + Real.log (1 / ε) / r 0) / g₂ ≤ m₀ := by
    push_cast at hsplit
    linarith
  have hsum : (2 * J + 1) * m + m₀ = (J + 1) * m + m₀ + J * m := by ring
  rw [hsum] at hF ⊢
  -- the first phase
  have h1 := iter_phase_one_scales hn hp hp' hκ hR h0 (fun j hj => hF j (by omega)) ha.le (haδ.trans hδ).le hγ0 hγ₁
    hg₁1 (by rw [hg₁, hδ]) hm1 (J + 1) 0 rfl
  rw [hR.first] at h1
  -- the change of normalisation
  obtain ⟨G, hG⟩ : ∃ G : ℕ → List (Finset (Fin n)) → ℝ, G = fun j P => C₃⁻¹ * F j P + (1 - C₃⁻¹) := ⟨_, rfl⟩
  have hG1 : ∀ j P, ValidP P → nBlocks P = 1 → G j P ≤ 1 := by
    intro j P hP h1
    have h2 := h0 j P hP
    rw [h1, Nat.sub_self, pow_zero] at h2
    rw [hG]
    linarith [mul_le_mul_of_nonneg_left h2 hCi]
  have hGF : ∀ j < (J + 1) * m + m₀ + J * m, ∀ l ≤ J, StepGain p₀ b₀ (r l) (2 * R l) (G j) (G (j + 1)) := by
    intro j hj l hl
    rw [hG]
    exact (hF j hj l hl).affine hCi _
  have hG2 : ∀ P, ValidP P → G ((J + 1) * m) P ≤ Real.exp (a * potPhi p₀ b₀ P) := by
    intro P hP
    by_cases h₂ : 2 ≤ nBlocks P
    · have h3 := h1 P hP
      rw [Real.exp_add] at h3
      have h5 : (p₀ / 4) ^ b₀ ≤ potPhi p₀ b₀ P := by
        refine le_trans (le_mul_of_one_le_right (by positivity) ?_) (mul_nBlocks_le_potPhi hp hp' hP)
        have : (2 : ℝ) ≤ nBlocks P := by exact_mod_cast h₂
        linarith
      rw [hG]
      simp only [hC₃]
      refine iter_renorm (by linarith) hx₀1 ?_ (h3.trans_eq ?_)
      · rw [hx₀]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h5 ha.le)
      · rw [hBe]
        norm_num
    · have := hP.one_le_nBlocks hn
      exact (hG1 _ P hP (by omega)).trans
        (Real.one_le_exp (mul_nonneg ha.le (iter_potPhi_nonneg (b₀ := b₀) hn hp hp' hP)))
  -- the second phase at the scale `0`
  obtain ⟨e₁, he₁⟩ : ∃ e₁, e₁ = a * ε / (2 * C₃) / (J + 1) := ⟨_, rfl⟩
  have he₁0 : 0 < e₁ := by rw [he₁]; positivity
  have he₁J : (J + 1) * e₁ = a * ε / (2 * C₃) := by rw [he₁]; field_simp
  have he₁a : e₁ ≤ a := by
    have h3 : a * ε / (2 * C₃) ≤ a := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [ha, hC, hε1, mul_le_mul_of_nonneg_left hε1 ha.le, mul_le_mul_of_nonneg_left hC ha.le]
    nlinarith only [h3, he₁J, mul_nonneg hJ0 he₁0.le]
  have hR1 : (0 : ℝ) < R 1 := by exact_mod_cast hR.one_le 1
  have hc₂ : r 0 * g₂ ≤ 1 := (mul_le_of_le_one_left hg₂0.le (hR.rate_le 0 (Nat.zero_le _))).trans hg₂1
  have h3 := iter_phase_two (F := fun j => G ((J + 1) * m + j)) (N := m₀) hn hp hp' hb (fun j => hG1 _)
    (fun j hj => by
      simpa only [hR.first, mul_one, add_assoc] using hGF ((J + 1) * m + j) (by omega) 0 (Nat.zero_le _))
    ha.le (haδ.trans hδ).le (mul_pos hr0 hg₂0).le hc₂ (by rw [mul_assoc, hg₂, hδ]) hG2 m₀ le_rfl
  have h4 : a * (1 - r 0 * g₂) ^ m₀ ≤ e₁ / (2 * ((b₀ : ℝ) + 2) * R 1) := by
    have h5 := iter_log_le (J := J) hA1 (hR.one_le 1) hr0 hε (hR.log_le 0 (Nat.zero_le _))
    have h6 : Real.log (A * (J + 1) * R 1 / ε) / (r 0 * g₂) ≤ m₀ := by
      refine le_trans ?_ hm0
      rw [mul_comm (r 0) g₂, ← div_div]
      rw [div_right_comm]
      refine div_le_div_of_nonneg_right ?_ hg₂0.le
      rw [div_le_iff₀ hr0, mul_comm _ (r 0)]
      exact h5
    have h7 := iter_pow_le (mul_pos hr0 hg₂0) hc₂ h6
    rw [Real.exp_neg, Real.exp_log (by positivity)] at h7
    refine (mul_le_mul_of_nonneg_left h7 ha.le).trans (le_of_eq ?_)
    rw [he₁, hA]
    field_simp
    ring
  -- the second phase at the other scales
  have h5 := iter_phase_two_scales (s := (J + 1) * m + m₀) hn hp hp' hb hR hG1 (fun j _ hj => hGF j hj) he₁0.le
    ((mul_le_mul_of_nonneg_right he₁a (by positivity)).trans (haδ.trans hδ).le) hγ0 hγ₂ hg₂1 (by rw [hg₂, hδ]) hm1
    (fun P hP => (h3 P hP).trans (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right h4 (iter_potPhi_nonneg hn hp hp' hP)))) J le_rfl _ (validP_singlesP n)
  have h6 := potPhi_le hp hp' hb (singlesP n)
  rw [nBlocks_singlesP] at h6
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h7 : J * e₁ + e₁ / (2 * ((b₀ : ℝ) + 2) * R (J + 1)) * potPhi p₀ b₀ (singlesP n) ≤ ε / (2 * C₃) := by
    rw [hR.last]
    have h8 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ e₁ / (2 * ((b₀ : ℝ) + 2) * n))
    have h9 : e₁ / (2 * ((b₀ : ℝ) + 2) * n) * (((b₀ : ℝ) + 2) * n) = e₁ / 2 := by field_simp
    have h10 : a * ε / (2 * C₃) ≤ ε / (2 * C₃) :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_left hε.le ha1) (by positivity)
    linarith
  have h8 := h5.trans (Real.exp_le_exp.2 h7)
  have h9 : ε / (2 * C₃) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h10 := Real.abs_exp_sub_one_le (x := ε / (2 * C₃)) (by rwa [abs_of_pos (by positivity)])
  rw [abs_of_pos (a := ε / (2 * C₃)) (by positivity)] at h10
  have h11 := (le_abs_self _).trans h10
  rw [hG] at h8
  have h12 : C₃⁻¹ * (F ((J + 1) * m + m₀ + J * m) (singlesP n) - 1) ≤ 2 * (ε / (2 * C₃)) := by linarith
  rw [inv_mul_le_iff₀ hC0] at h12
  have h13 : C₃ * (2 * (ε / (2 * C₃))) = ε := by field_simp
  linarith

/-- For `n ≥ 2` and `0 < ε ≤ 1` the sum `1 + log n + log (1 / ε)` is at most `3 log (n / ε)`. -/
theorem iter_log_div_le {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 + Real.log n + Real.log (1 / ε) ≤ 3 * Real.log (n / ε) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 / 2 ≤ Real.log n := by linarith [Real.log_le_log (by norm_num) hn2, Real.log_two_gt_d9]
  have h2 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  rw [div_eq_mul_one_div (n : ℝ) ε, Real.log_mul (by positivity) (by positivity)]
  linarith

/-- There is a constant `C`, depending only on `p₀`, `b₀` and `κ`, such that a sequence of functions of partitions with
the bound `κ ^ (blocks − 1)`, in which each of the first `N` steps improves exponential bounds at the rate `r ≤ 1`, is
at most `1 + ε` at the partition into single sites after `N ≥ (C / r) log (n / ε)` steps. This is the case of a single
scale of `exists_step_count_scales`. -/
theorem exists_step_count {p₀ : ℝ} (hp : 0 < p₀) (hp' : p₀ ≤ 18 / 100) {b₀ : ℕ} (hb : 3 ≤ b₀) {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ (F : ℕ → List (Finset (Fin n)) → ℝ) (N : ℕ),
      (∀ j P, ValidP P → F j P ≤ κ ^ (nBlocks P - 1)) → (∀ j < N, StepGain p₀ b₀ r 2 (F j) (F (j + 1))) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → C * Real.log (n / ε) ≤ r * N → F N (singlesP n) ≤ 1 + ε := by
  obtain ⟨C, hC, H⟩ := exists_step_count_scales hp hp' hb hκ
  refine ⟨3 * C, by positivity, fun n hn r hr hr1 F N h0 hF ε hε hε1 hN => ?_⟩
  refine H n 0 _ _ _ (by omega) (RateScales.single (by omega) hr hr1) F N h0 (fun j hj l hl => ?_) ε hε hε1 ?_
  · obtain rfl : l = 0 := by omega
    simpa using hF j hj
  · have h1 := mul_le_mul_of_nonneg_left (iter_log_div_le hn hε hε1) hC.le
    rw [Nat.cast_zero, zero_add, one_mul, ← add_div, mul_div_assoc', div_le_iff₀ hr]
    linarith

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

/-- There is a constant `C`, depending only on `p₀`, `b₀` and `κ`, such that every function `K` with the merge recursion
and the start bound `κ ^ (blocks − 1)` is at most `1 + ε` at the partition into single sites, for every gate word with
at least `C log (n / ε)` disjoint windows. -/
theorem exists_window_count {p₀ : ℝ} (hp : 0 < p₀) (hp' : p₀ ≤ 18 / 100) {b₀ : ℕ} (hb : 3 ≤ b₀) {κ : ℝ}
    (hκ : 1 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ K : List (Edge n) → List (Finset (Fin n)) → ℝ, MergeRec p₀ b₀ K →
      (∀ l P, ValidP P → K l P ≤ κ ^ (nBlocks P - 1)) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (l : List (Edge n)) (N : ℕ), HasWindowsL l N IsWindow → C * Real.log (n / ε) ≤ N →
      K l (singlesP n) ≤ 1 + ε := by
  obtain ⟨C, hC, H⟩ := exists_step_count hp hp' hb hκ
  refine ⟨C, hC, fun n hn K hK h0 ε hε hε1 l N hl hN => ?_⟩
  obtain ⟨u, rfl, hu⟩ := exists_window_prefixes N l hl
  refine H n hn 1 one_pos le_rfl (fun j => K (u j)) N (fun j => h0 (u j)) (fun j hj => ?_) ε hε hε1 (by rwa [one_mul])
  obtain ⟨W, hW, h⟩ := hu j hj
  simpa only [h] using hK.stepGain hp hp' hb (u j) hW

end StrongKDesign

end
