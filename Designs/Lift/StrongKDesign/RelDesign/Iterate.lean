import StrongDesign.Coins
import StrongKDesign.Brickwork.Rows.Brick
import StrongKDesign.RelDesign.Potential

/-!
# Relative-error `k`-designs: iteration over the windows

Let `F 0, F 1, …` be real functions of a partition `P` of the sites with the start bound `F j P ≤ κ ^ (blocks − 1)`, in
which each of the first `N` steps improves exponential bounds in the potential `Φ = potPhi p₀ b₀` at a rate `r ≤ 1`
(`StepGain`). This file shows that `F N` at the partition into single sites is at most `1 + ε` as soon as
`r N ≥ C log (n / ε)`, with `C` independent of `n`, `r` and `ε`. A real function `K l P` of a gate word `l` that
satisfies the merge recursion `MergeRec` gives such a sequence with `r = 1`: one step appends one window to the word.

## Main results

* `window_claim`: a bound `K l P ≤ exp (b + a Φ(P))` for all partitions improves, after further gates `W`, by a factor
  `exp (−a δ / 4)` for every block of `P` that is in conflict with a gate of `W`; here `δ = p₀ (p₀ / 4) ^ b₀`.
* `StepGain`: one step improves every exponential bound by a factor `exp (−r a δ / 4)` per nonempty block.
* `StepGain.affine`: this property is stable under `F ↦ x F + y` with `x ≥ 0`.
* `MergeRec.stepGain`: appending one window to the gate word is such a step, with `r = 1`.
* `exists_step_count`: the bound `F N (singlesP n) ≤ 1 + ε` after `N ≥ (C / r) log (n / ε)` steps.
* `exists_window_count`: the bound `K l (singlesP n) ≤ 1 + ε` for words with `C log (n / ε)` windows.

## Proof idea

`window_claim` is an induction over the gates of `W`, last gate first. A gate inside a block changes nothing. A gate
that joins two blocks uses up at most two blocks in conflict, and the average decrease of the potential
(`exp_potPhi_merge_le`) pays for both. A window is in conflict with every nonempty block of a partition that
has at least two of them, so each window gains a factor `exp (−a δ m / 4)`, where `m` is the number of nonempty blocks.

The iteration uses only `StepGain` and the bound `κ ^ (blocks − 1)`, and has two phases. In the first, `F j P ≤ exp (b +
a Φ(P))` with fixed `a`, and `b` shrinks by a factor `1 − r c₁` per step: either `m` is large and the step gains enough,
or `m` is small and the start bound is already better. After `O(log n) / r` steps `b ≤ 1`. Then `F` is replaced by `(F −
1) / C₃ + 1 ≤ exp (a Φ(P))`, and in the second phase the weight `a` shrinks by a factor `1 − r c₂` per step, because
`Φ(P)` is at most a constant times `m`.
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

/-- `f'` improves exponential bounds on `f` at the rate `r`: whenever `x f + y ≤ exp (b + a Φ)` on all partitions, with
`x ≥ 0` and small `a ≥ 0`, the same bound holds for `f'` with the additional factor
`exp (−r a p₀ (p₀ / 4) ^ b₀ / 4)` for every nonempty block, if there are at least two. Here `Φ = potPhi p₀ b₀`. -/
def StepGain {n : ℕ} (p₀ : ℝ) (b₀ : ℕ) (r : ℝ) (f f' : List (Finset (Fin n)) → ℝ) : Prop :=
  ∀ x y a b : ℝ, 0 ≤ x → 0 ≤ a → a * (8 * ((b₀ : ℝ) + 2) ^ 2) ≤ p₀ * (p₀ / 4) ^ b₀ →
    (∀ P, ValidP P → x * f P + y ≤ Real.exp (b + a * potPhi p₀ b₀ P)) →
    ∀ P, ValidP P → 2 ≤ nBlocks P →
      x * f' P + y ≤ Real.exp (b + a * potPhi p₀ b₀ P - r * (a * (p₀ * (p₀ / 4) ^ b₀) / 4) * nBlocks P)

/-- The gain of a step is stable under `f ↦ x f + y` with `x ≥ 0`. -/
theorem StepGain.affine {n : ℕ} {p₀ : ℝ} {b₀ : ℕ} {r : ℝ} {f f' : List (Finset (Fin n)) → ℝ}
    (h : StepGain p₀ b₀ r f f') {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    StepGain p₀ b₀ r (fun P => x * f P + y) fun P => x * f' P + y := by
  intro x' y' a b hx' ha ha' hf P hP h₂
  have e : ∀ z : ℝ, x' * (x * z + y) + y' = x' * x * z + (x' * y + y') := fun z => by ring
  simp only [e] at hf ⊢
  exact h _ _ a b (mul_nonneg hx' hx) ha ha' hf P hP h₂

/-- For a function with the merge recursion, appending one window to the gate word is a step with gain at rate `1`. -/
theorem MergeRec.stepGain {n : ℕ} {p₀ : ℝ} (hp : 0 < p₀) (hp' : p₀ ≤ 18 / 100) {b₀ : ℕ} (hb : 3 ≤ b₀)
    {K : List (Edge n) → List (Finset (Fin n)) → ℝ} (hK : MergeRec p₀ b₀ K) (l : List (Edge n))
    {W : List (Edge n)} (hW : HasWindowsL W 1 IsWindow) : StepGain p₀ b₀ 1 (K l) (K (l ++ W)) := by
  intro x y a b hx ha ha' hl P hP h₂
  rw [one_mul]
  exact iter_window_step hp hp' hb (hK.affine hx y) ha ha' hl hW hP h₂

/-! ## The two phases -/

/-- The potential of a partition of at least one site is nonnegative. -/
theorem iter_potPhi_nonneg {n : ℕ} (hn : 1 ≤ n) {p₀ : ℝ} (hp : 0 < p₀) (hp' : p₀ ≤ 18 / 100) {b₀ : ℕ}
    {P : List (Finset (Fin n))} (hP : ValidP P) : 0 ≤ potPhi p₀ b₀ P := by
  refine le_trans (mul_nonneg (by positivity) ?_) (mul_nBlocks_le_potPhi hp hp' hP)
  have : (1 : ℝ) ≤ nBlocks P := by exact_mod_cast hP.one_le_nBlocks hn
  linarith

/-- The start bound in exponential form. -/
theorem iter_start_le {κ : ℝ} (hκ : 1 ≤ κ) (m : ℕ) : κ ^ (m - 1) ≤ Real.exp (m * Real.log κ) := by
  rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
  exact pow_le_pow_right₀ hκ (Nat.sub_le _ _)

/-- First phase: with fixed weight `a`, the additive term `n log κ` in the exponent shrinks by the factor `1 − c` per
step. -/
theorem iter_phase_one {n : ℕ} (hn : 1 ≤ n) {p₀ : ℝ} (hp : 0 < p₀) (hp' : p₀ ≤ 18 / 100) {b₀ : ℕ} {κ : ℝ}
    (hκ : 1 ≤ κ) {r : ℝ} {F : ℕ → List (Finset (Fin n)) → ℝ} {N : ℕ}
    (h0 : ∀ j P, ValidP P → F j P ≤ κ ^ (nBlocks P - 1)) (hF : ∀ j < N, StepGain p₀ b₀ r (F j) (F (j + 1)))
    {a c : ℝ} (ha : 0 ≤ a) (ha' : a * (8 * ((b₀ : ℝ) + 2) ^ 2) ≤ p₀ * (p₀ / 4) ^ b₀) (hc0 : 0 < c) (hc : c ≤ 1 / 2)
    (hcs : c * (8 * (Real.log κ + 1)) = r * (a * (p₀ * (p₀ / 4) ^ b₀))) :
    ∀ j ≤ N, ∀ P, ValidP P → F j P ≤ Real.exp ((1 - c) ^ j * (n * Real.log κ) + a * potPhi p₀ b₀ P) := by
  have hκ0 := Real.log_nonneg hκ
  intro j
  induction j with
  | zero =>
    intro _ P hP
    refine (h0 0 P hP).trans ((iter_start_le hκ _).trans (Real.exp_le_exp.2 ?_))
    have h1 : (nBlocks P : ℝ) ≤ n := by exact_mod_cast hP.nBlocks_le
    have h2 := mul_le_mul_of_nonneg_right h1 hκ0
    have h3 := mul_nonneg ha (iter_potPhi_nonneg (b₀ := b₀) hn hp hp' hP)
    rw [pow_zero, one_mul]
    linarith
  | succ j ih =>
    intro hj P hP
    have hb0 : 0 ≤ (1 - c) ^ j * (n * Real.log κ) :=
      mul_nonneg (pow_nonneg (by linarith) _) (mul_nonneg (Nat.cast_nonneg _) hκ0)
    have hΦ := mul_nonneg ha (iter_potPhi_nonneg (b₀ := b₀) hn hp hp' hP)
    have ih' := ih (by omega)
    rw [show (1 - c) ^ (j + 1) * (n * Real.log κ) = (1 - c) * ((1 - c) ^ j * (n * Real.log κ)) by ring]
    generalize (1 - c) ^ j * (n * Real.log κ) = β at *
    have h1c : 0 ≤ (1 - c) * β := mul_nonneg (by linarith) hb0
    by_cases h₂ : 2 ≤ nBlocks P
    · by_cases hm : β ≤ 2 * (Real.log κ + 1) * nBlocks P
      · have h3 := hF j (by omega) 1 0 a β zero_le_one ha ha' (by simpa using ih') P hP h₂
        rw [one_mul, add_zero] at h3
        refine h3.trans (Real.exp_le_exp.2 ?_)
        have h4 : r * (a * (p₀ * (p₀ / 4) ^ b₀) / 4) * nBlocks P = c * (2 * (Real.log κ + 1) * nBlocks P) := by
          linear_combination (-(nBlocks P : ℝ) / 4) * hcs
        linarith [mul_le_mul_of_nonneg_left hm hc0.le]
      · refine (h0 _ P hP).trans ((iter_start_le hκ _).trans (Real.exp_le_exp.2 ?_))
        have h3 : (0 : ℝ) ≤ nBlocks P := Nat.cast_nonneg _
        have h4 := mul_le_mul_of_nonneg_right hc hb0
        linarith
    · refine (h0 _ P hP).trans ?_
      rw [show nBlocks P - 1 = 0 by omega, pow_zero]
      exact Real.one_le_exp (by linarith)

/-- Change of normalisation between the phases: if `1 < x₀ ≤ x` and `k ≤ e x`, then `C₃⁻¹ k + (1 − C₃⁻¹) ≤ x` with
`C₃ = e x₀ / (x₀ − 1)`. -/
theorem iter_renorm {x₀ x k : ℝ} (hx₀ : 1 < x₀) (hx : x₀ ≤ x) (hk : k ≤ Real.exp 1 * x) :
    (Real.exp 1 * x₀ / (x₀ - 1))⁻¹ * k + (1 - (Real.exp 1 * x₀ / (x₀ - 1))⁻¹) ≤ x := by
  have he := Real.exp_pos 1
  have h1 : 0 < x₀ - 1 := by linarith
  have hC : 0 < Real.exp 1 * x₀ / (x₀ - 1) := by positivity
  have h2 : Real.exp 1 * x ≤ Real.exp 1 * x₀ / (x₀ - 1) * (x - 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1]
    nlinarith
  have h3 : (Real.exp 1 * x₀ / (x₀ - 1))⁻¹ * (k - 1) ≤ x - 1 := by
    rw [inv_mul_le_iff₀ hC]
    linarith
  linarith

/-- Second phase: without additive term, the weight of the potential shrinks by the factor `1 − c` per step. -/
theorem iter_phase_two {n : ℕ} (hn : 1 ≤ n) {p₀ : ℝ} (hp : 0 < p₀) (hp' : p₀ ≤ 18 / 100) {b₀ : ℕ} (hb : 3 ≤ b₀)
    {r : ℝ} {F : ℕ → List (Finset (Fin n)) → ℝ} {N : ℕ} (h0 : ∀ j P, ValidP P → nBlocks P = 1 → F j P ≤ 1)
    (hF : ∀ j < N, StepGain p₀ b₀ r (F j) (F (j + 1))) {a c : ℝ} (ha : 0 ≤ a)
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

/-! ## The number of steps -/

/-- `N ≥ L / c` factors `1 − c` give a factor at most `exp (−L)`. -/
theorem iter_pow_le {c L : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {N : ℕ} (hN : L / c ≤ N) :
    (1 - c) ^ N ≤ Real.exp (-L) := by
  calc (1 - c) ^ N ≤ Real.exp (-c) ^ N :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-c)]) _
    _ = Real.exp (-(N * c)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.2 (neg_le_neg ((div_le_iff₀ hc).1 hN))

/-- The bound after `N₁` steps of the first phase and `N₂` of the second. Constants: `a = δ / (8 (b₀ + 2) ^ 2)`,
`c₁ = r a δ / (8 (log κ + 1))`, `c₂ = r δ / (4 (b₀ + 2))` with `δ = p₀ (p₀ / 4) ^ b₀`, and `C₃` from `iter_renorm`. -/
theorem iter_two_phases {n : ℕ} (hn : 1 ≤ n) {p₀ : ℝ} (hp : 0 < p₀) (hp' : p₀ ≤ 18 / 100) {b₀ : ℕ} (hb : 3 ≤ b₀)
    {κ : ℝ} (hκ : 1 ≤ κ) {r : ℝ} {F : ℕ → List (Finset (Fin n)) → ℝ} {N₁ N₂ : ℕ}
    (h0 : ∀ j P, ValidP P → F j P ≤ κ ^ (nBlocks P - 1))
    (hF : ∀ j < N₁ + N₂, StepGain p₀ b₀ r (F j) (F (j + 1))) {a c₁ c₂ C₃ : ℝ} (ha : 0 < a)
    (ha' : a * (8 * ((b₀ : ℝ) + 2) ^ 2) ≤ p₀ * (p₀ / 4) ^ b₀) (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1 / 2)
    (hcs₁ : c₁ * (8 * (Real.log κ + 1)) = r * (a * (p₀ * (p₀ / 4) ^ b₀))) (hc₂ : 0 < c₂) (hc₂' : c₂ ≤ 1)
    (hcs₂ : c₂ * (4 * ((b₀ : ℝ) + 2)) = r * (p₀ * (p₀ / 4) ^ b₀))
    (hC₃ : C₃ = Real.exp 1 * Real.exp (a * (p₀ / 4) ^ b₀) / (Real.exp (a * (p₀ / 4) ^ b₀) - 1))
    (hN₁ : (1 - c₁) ^ N₁ * (n * Real.log κ) ≤ 1) :
    F (N₁ + N₂) (singlesP n) ≤ 1 + C₃ * (Real.exp (a * (1 - c₂) ^ N₂ * (((b₀ : ℝ) + 2) * n)) - 1) := by
  have hx₀ : 1 < Real.exp (a * (p₀ / 4) ^ b₀) := Real.one_lt_exp_iff.2 (by positivity)
  have hC : 0 < C₃ := by
    rw [hC₃]
    have : 0 < Real.exp (a * (p₀ / 4) ^ b₀) - 1 := by linarith
    positivity
  have hCi : 0 ≤ C₃⁻¹ := (inv_pos.2 hC).le
  have hone : ∀ j P, ValidP P → nBlocks P - 1 = 0 → C₃⁻¹ * F j P + (1 - C₃⁻¹) ≤ 1 := by
    intro j P hP h1
    have h2 := h0 j P hP
    rw [h1, pow_zero] at h2
    linarith [mul_le_mul_of_nonneg_left h2 hCi]
  have key := iter_phase_two (F := fun j P => C₃⁻¹ * F (N₁ + j) P + (1 - C₃⁻¹)) (N := N₂) hn hp hp' hb
    (fun j P hP h1 => hone _ P hP (by omega)) (fun j hj => (hF (N₁ + j) (by omega)).affine hCi _) ha.le ha'
    hc₂.le hc₂' hcs₂ (fun P hP => ?_) N₂ le_rfl _ (validP_singlesP n)
  · have hΦ := potPhi_le hp hp' hb (singlesP n)
    rw [nBlocks_singlesP] at hΦ
    have hr : 0 ≤ a * (1 - c₂) ^ N₂ := mul_nonneg ha.le (pow_nonneg (by linarith) _)
    have h2 := key.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hΦ hr))
    have h3 : C₃⁻¹ * (F (N₁ + N₂) (singlesP n) - 1) ≤
        Real.exp (a * (1 - c₂) ^ N₂ * (((b₀ : ℝ) + 2) * n)) - 1 := by linarith
    rw [inv_mul_le_iff₀ hC] at h3
    linarith
  · by_cases h₂ : 2 ≤ nBlocks P
    · have h3 := iter_phase_one (N := N₁) hn hp hp' hκ h0 (fun j hj => hF j (by omega)) ha.le ha' hc₁ hc₁' hcs₁
        N₁ le_rfl P hP
      have h4 : F N₁ P ≤ Real.exp 1 * Real.exp (a * potPhi p₀ b₀ P) := by
        rw [← Real.exp_add]
        exact h3.trans (Real.exp_le_exp.2 (by linarith))
      have h5 : (p₀ / 4) ^ b₀ ≤ potPhi p₀ b₀ P := by
        refine le_trans (le_mul_of_one_le_right (by positivity) ?_) (mul_nBlocks_le_potPhi hp hp' hP)
        have : (2 : ℝ) ≤ nBlocks P := by exact_mod_cast h₂
        linarith
      rw [hC₃]
      exact iter_renorm hx₀ (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h5 ha.le)) h4
    · exact (hone _ P hP (by omega)).trans
        (Real.one_le_exp (mul_nonneg ha.le (iter_potPhi_nonneg (b₀ := b₀) hn hp hp' hP)))

/-- The first phase needs `(log n + log κ) / c` steps. -/
theorem iter_count_one {n : ℕ} (hn : 1 ≤ n) {κ c : ℝ} (hκ : 1 ≤ κ) (hc : 0 < c) (hc1 : c ≤ 1) {N : ℕ}
    (hN : (Real.log n + Real.log κ) / c ≤ N) : (1 - c) ^ N * (n * Real.log κ) ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hκ0 := Real.log_nonneg hκ
  have h1 := iter_pow_le hc hc1 hN
  rw [Real.exp_neg, Real.exp_add, Real.exp_log hn0, Real.exp_log (by linarith)] at h1
  have h2 : Real.log κ ≤ κ := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < κ)]
  calc (1 - c) ^ N * (n * Real.log κ) ≤ (n * κ)⁻¹ * (n * κ) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hn0.le) (by positivity) (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)

/-- The second phase needs `(log (n / ε) + 2 C₃ s) / c` steps; `s` bounds weight times potential per site. -/
theorem iter_count_two {n : ℕ} (hn : 1 ≤ n) {ε c C₃ s : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1)
    (hC : 1 ≤ C₃) (hs : 0 < s) {N : ℕ} (hN : (Real.log (n / ε) + 2 * C₃ * s) / c ≤ N) :
    C₃ * (Real.exp ((1 - c) ^ N * (s * n)) - 1) ≤ ε := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := iter_pow_le hc hc1 hN
  have hM : 0 < 2 * C₃ * s := by positivity
  have hr : 0 ≤ (1 - c) ^ N := pow_nonneg (by linarith) _
  rw [Real.exp_neg, Real.exp_add, Real.exp_log (by positivity)] at h1
  have h2 : 2 * C₃ * s ≤ Real.exp (2 * C₃ * s) := by linarith [Real.add_one_le_exp (2 * C₃ * s)]
  have h3 : 2 * C₃ * ((1 - c) ^ N * (s * n)) ≤ ε := by
    calc 2 * C₃ * ((1 - c) ^ N * (s * n)) = (1 - c) ^ N * (n * (2 * C₃ * s)) := by ring
      _ ≤ (n / ε * Real.exp (2 * C₃ * s))⁻¹ * (n * Real.exp (2 * C₃ * s)) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hn0.le) (by positivity) (by positivity)
      _ = ε := by
        have := Real.exp_pos (2 * C₃ * s)
        field_simp
  have hy : 0 ≤ (1 - c) ^ N * (s * n) := by positivity
  generalize (1 - c) ^ N * (s * n) = y at *
  have h4 : y ≤ 1 := by nlinarith
  have h5 := Real.abs_exp_sub_one_le (abs_le.2 ⟨by linarith, h4⟩)
  rw [abs_of_nonneg hy] at h5
  have h6 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h5) (by linarith : 0 ≤ C₃)
  linarith

/-- If `r N` is at least a constant times `L ≥ 1 / 2`, then `N` steps suffice for both phases, whose shrink rates are
`r c₁` and `r c₂`. -/
theorem iter_count_total {L L' c₁ c₂ g M r : ℝ} (hL : 1 / 2 ≤ L) (hL0 : 0 ≤ L') (hL' : L' ≤ L) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hg : 0 ≤ g) (hM : 0 ≤ M) (hr : 0 < r) (hr1 : r ≤ 1) {N : ℕ}
    (hN : ((1 + 2 * g) / c₁ + (1 + 2 * M) / c₂ + 2) * L ≤ r * N) :
    ∃ N₁ N₂ : ℕ, N = N₁ + N₂ ∧ (L' + g) / (r * c₁) ≤ N₁ ∧ (L + M) / (r * c₂) ≤ N₂ := by
  have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (L' + g) / (r * c₁))).le
  have h2 : r * ((L' + g) / (r * c₁)) ≤ (1 + 2 * g) / c₁ * L := by
    rw [← mul_div_assoc, mul_div_mul_left _ _ hr.ne', div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hc₁.le
  have h3 : r * ((L + M) / (r * c₂)) ≤ (1 + 2 * M) / c₂ * L := by
    rw [← mul_div_assoc, mul_div_mul_left _ _ hr.ne', div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hc₂.le
  have h4 : (⌈(L' + g) / (r * c₁)⌉₊ : ℝ) + (L + M) / (r * c₂) ≤ N := by
    refine le_of_mul_le_mul_left ?_ hr
    linarith [mul_le_mul_of_nonneg_left h1 hr.le]
  have h5 : 0 ≤ (L + M) / (r * c₂) := div_nonneg (by linarith) (by positivity)
  have h6 : ⌈(L' + g) / (r * c₁)⌉₊ ≤ N := by exact_mod_cast (by linarith : (⌈(L' + g) / (r * c₁)⌉₊ : ℝ) ≤ N)
  refine ⟨_, N - ⌈(L' + g) / (r * c₁)⌉₊, by omega, Nat.le_ceil _, ?_⟩
  rw [Nat.cast_sub h6]
  linarith

/-- There is a constant `C`, depending only on `p₀`, `b₀` and `κ`, such that a sequence of functions of partitions with
the bound `κ ^ (blocks − 1)`, in which each of the first `N` steps improves exponential bounds at the rate `r ≤ 1`, is
at most `1 + ε` at the partition into single sites after `N ≥ (C / r) log (n / ε)` steps. -/
theorem exists_step_count {p₀ : ℝ} (hp : 0 < p₀) (hp' : p₀ ≤ 18 / 100) {b₀ : ℕ} (hb : 3 ≤ b₀) {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ (F : ℕ → List (Finset (Fin n)) → ℝ) (N : ℕ),
      (∀ j P, ValidP P → F j P ≤ κ ^ (nBlocks P - 1)) → (∀ j < N, StepGain p₀ b₀ r (F j) (F (j + 1))) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → C * Real.log (n / ε) ≤ r * N → F N (singlesP n) ≤ 1 + ε := by
  have hg := Real.log_nonneg hκ
  have hη : 0 < (p₀ / 4) ^ b₀ := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = p₀ * (p₀ / 4) ^ b₀ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ]
    exact (mul_le_of_le_one_right hp.le (pow_le_one₀ (by linarith) (by linarith))).trans (by linarith)
  have hB : (2 : ℝ) ≤ (b₀ : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) b₀]
  obtain ⟨a, haδ⟩ : ∃ a, a * (8 * ((b₀ : ℝ) + 2) ^ 2) = δ := ⟨_, div_mul_cancel₀ δ (by positivity)⟩
  have ha : 0 < a := pos_of_mul_pos_left (haδ ▸ hδ0) (by positivity)
  have ha1 : a ≤ 1 := by nlinarith
  obtain ⟨c₁, hcs₁⟩ : ∃ c, c * (8 * (Real.log κ + 1)) = a * δ := ⟨_, div_mul_cancel₀ (a * δ) (by positivity)⟩
  have hc₁ : 0 < c₁ := pos_of_mul_pos_left (hcs₁ ▸ mul_pos ha hδ0) (by positivity)
  have hc₁' : c₁ ≤ 1 / 2 := by nlinarith [(mul_le_of_le_one_right ha.le hδ1).trans ha1, mul_nonneg hc₁.le hg]
  obtain ⟨c₂, hcs₂⟩ : ∃ c, c * (4 * ((b₀ : ℝ) + 2)) = δ := ⟨_, div_mul_cancel₀ δ (by positivity)⟩
  have hc₂ : 0 < c₂ := pos_of_mul_pos_left (hcs₂ ▸ hδ0) (by positivity)
  have hc₂' : c₂ ≤ 1 := by nlinarith
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = Real.exp 1 * Real.exp (a * (p₀ / 4) ^ b₀) / (Real.exp (a * (p₀ / 4) ^ b₀) - 1) :=
    ⟨_, rfl⟩
  have hC : 1 ≤ C₃ := by
    have hx₀ : 1 < Real.exp (a * (p₀ / 4) ^ b₀) := Real.one_lt_exp_iff.2 (by positivity)
    rw [hC₃, one_le_div (by linarith)]
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hs : 0 < a * ((b₀ : ℝ) + 2) := by positivity
  have hM : 0 < 2 * C₃ * (a * ((b₀ : ℝ) + 2)) := by positivity
  refine ⟨(1 + 2 * Real.log κ) / c₁ + (1 + 2 * (2 * C₃ * (a * ((b₀ : ℝ) + 2)))) / c₂ + 2, by positivity, ?_⟩
  intro n hn r hr hr1 F N h0 hF ε hε hε1 hN
  have hn1 : 1 ≤ n := by omega
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnε : (n : ℝ) ≤ n / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have hL' : Real.log n ≤ Real.log (n / ε) := Real.log_le_log (by linarith) hnε
  have hL : 1 / 2 ≤ Real.log n := by
    linarith [Real.log_le_log (by norm_num) hn2, Real.log_two_gt_d9]
  have hr₁ : r * c₁ ≤ c₁ := mul_le_of_le_one_left hc₁.le hr1
  have hr₂ : r * c₂ ≤ c₂ := mul_le_of_le_one_left hc₂.le hr1
  obtain ⟨N₁, N₂, rfl, hN₁, hN₂⟩ :=
    iter_count_total (hL.trans hL') (by linarith) hL' hc₁ hc₂ hg hM.le hr hr1 hN
  refine (iter_two_phases hn1 hp hp' hb hκ h0 hF ha (haδ.trans hδ).le (mul_pos hr hc₁) (hr₁.trans hc₁')
    (by rw [mul_assoc, hcs₁, hδ]) (mul_pos hr hc₂) (hr₂.trans hc₂') (by rw [mul_assoc, hcs₂, hδ]) hC₃
    (iter_count_one hn1 hκ (mul_pos hr hc₁) (by linarith) hN₁)).trans ?_
  have h2 := iter_count_two hn1 hε hε1 (mul_pos hr hc₂) (hr₂.trans hc₂') hC hs hN₂
  rw [show ∀ x : ℝ, a * x * (((b₀ : ℝ) + 2) * n) = x * (a * ((b₀ : ℝ) + 2) * n) from fun x => by ring]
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
