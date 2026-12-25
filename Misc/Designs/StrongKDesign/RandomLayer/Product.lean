import Designs.TwoCopies.Criteria.RandomEdgeReduction
import Designs.Model.Windows
import Misc.Designs.StrongKDesign.ArbProof

/-!
# Random-pairs layer: products, slices and blocks of i.i.d. schedules

The probability toolkit of `Notes/plans/RANDOM_LAYER_SCOUT.md` §5 T2. A random schedule `S : Fin T → Edge n` has
i.i.d. letters with law `w`; probabilities are finite sums `∑ S ∈ univ.filter E, schedWeight w S`.

## Main definitions

* `schedSlice S j`: the `j`-th of the `m` consecutive slices of length `τ` of `S : Fin (m * τ) → Edge n`.
* `blkOff ℓL ℓM i`, `blkLen ℓL ℓM i`, `schedBlocks ℓL ℓM l i`: the block layout of `ArbBlocksK` (even blocks of
  length `ℓL`, odd blocks of length `ℓM`, consecutive from the start of `l`).

## Main results

* `sum_schedWeight_slice_prod`, `sum_schedWeight_slice`: disjoint slices are independent.
* `prob_half_bad_le`: if each slice is bad with probability `≤ 1/16`, at least half of the `m` slices are bad with
  probability `≤ (1/2)^m`.
* `hasWindows_of_many_good`: a schedule with at least `N` slices satisfying `P` has `HasWindows _ N P`.
* `prob_not_hasWindows_le`: with `2 N ≤ m` and slices failing `P` with probability `≤ 1/16`, the schedule fails
  `HasWindows _ N P` with probability `≤ (1/2)^m`.
* `markov_sched`: Markov's inequality for finite weighted sums.
* `prob_exists_le`: the union bound.
* `ofFn_eq_schedBlocks`: `List.ofFn S = [] ++ (List.ofFn fun i : Fin (2k − 3) => B i).flatten ++ Y`, the shape that
  `ArbBlocksK` consumes, with `B = schedBlocks ℓL ℓM (List.ofFn S)` and `Y` the tail after `(k−1) ℓL + (k−2) ℓM`.
* `sum_schedWeight_drop_take`, `prob_drop_take`: a window `drop o, take ℓ` of an i.i.d. schedule is i.i.d. of length
  `ℓ`; `prob_schedBlock_L`, `prob_schedBlock_M`: the same for the `L` blocks `2 i` and `M` blocks `2 i + 1`.
* `pred_ofFn_get`: a predicate of a schedule reads the same on `(List.ofFn B).get` as on `B`.
-/

open Finset

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-! ## Weights -/

/-- Markov's inequality for a finite weighted sum. -/
theorem markov_sched {ι : Type*} [Fintype ι] (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) {a : ℝ}
    (ha : 0 < a) : ∑ i ∈ univ.filter (fun i => a < f i), w i ≤ (∑ i, w i * f i) / a := by
  rw [le_div_iff₀ ha, sum_mul]
  calc ∑ i ∈ univ.filter (fun i => a < f i), w i * a
      ≤ ∑ i ∈ univ.filter (fun i => a < f i), w i * f i :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (mem_filter.1 hi).2.le (hw i)
    _ ≤ ∑ i, w i * f i :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => mul_nonneg (hw i) (hf i)

/-- The union bound for a finite weighted sum. -/
theorem prob_exists_le {ι κ : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Finset κ)
    (E : κ → ι → Prop) [∀ j, DecidablePred (E j)] [DecidablePred fun i => ∃ j ∈ s, E j i] :
    ∑ i ∈ univ.filter (fun i => ∃ j ∈ s, E j i), w i ≤ ∑ j ∈ s, ∑ i ∈ univ.filter (E j), w i := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  split_ifs with h
  · obtain ⟨j, hj, hE⟩ := h
    have := single_le_sum (f := fun j => if E j i then w i else 0)
      (fun j _ => by split_ifs <;> simp [hw i]) hj
    simpa [hE] using this
  · exact sum_nonneg fun j _ => by split_ifs <;> simp [hw i]

/-! ## Slices -/

/-- The `j`-th slice (positions `j τ, …, j τ + τ − 1`) of a schedule of length `m τ`. -/
def schedSlice {m τ : ℕ} (S : Fin (m * τ) → Edge n) (j : Fin m) : Fin τ → Edge n :=
  fun t => S (finProdFinEquiv (j, t))

/-- Cutting a schedule into its slices. -/
def schedSliceEquiv (m τ : ℕ) : (Fin (m * τ) → Edge n) ≃ (Fin m → Fin τ → Edge n) where
  toFun S := fun j => schedSlice S j
  invFun F := fun x => F (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2
  left_inv S := funext fun x => by simp only [schedSlice, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv F := funext fun j => funext fun t => by simp only [schedSlice, Equiv.symm_apply_apply]

theorem schedWeight_eq_prod_slice (w : Edge n → ℝ) {m τ : ℕ} (S : Fin (m * τ) → Edge n) :
    schedWeight w S = ∏ j, schedWeight w (schedSlice S j) := by
  unfold schedWeight schedSlice
  rw [← Fintype.prod_prod_type' (fun j t => w (S (finProdFinEquiv (j, t))))]
  exact (Equiv.prod_comp finProdFinEquiv fun x => w (S x)).symm

/-- Independence of disjoint slices, for arbitrary per-slice factors. -/
theorem sum_schedWeight_slice_prod (w : Edge n → ℝ) (m τ : ℕ) (f : Fin m → (Fin τ → Edge n) → ℝ) :
    ∑ S : Fin (m * τ) → Edge n, schedWeight w S * ∏ j, f j (schedSlice S j) =
      ∏ j, ∑ B : Fin τ → Edge n, schedWeight w B * f j B := by
  rw [Fintype.prod_sum (fun j B => schedWeight w B * f j B)]
  refine Fintype.sum_equiv (schedSliceEquiv m τ) _ _ fun S => ?_
  rw [schedWeight_eq_prod_slice, ← prod_mul_distrib]
  rfl

/-- Independence of disjoint slices: the probability that every slice `j` satisfies `E j` is the product. -/
theorem sum_schedWeight_slice (w : Edge n → ℝ) (m τ : ℕ) (E : Fin m → (Fin τ → Edge n) → Prop)
    [∀ j, DecidablePred (E j)] [DecidablePred fun S : Fin (m * τ) → Edge n => ∀ j, E j (schedSlice S j)] :
    ∑ S : Fin (m * τ) → Edge n, schedWeight w S * (if ∀ j, E j (schedSlice S j) then 1 else 0) =
      ∏ j, ∑ B : Fin τ → Edge n, schedWeight w B * (if E j B then 1 else 0) := by
  rw [← sum_schedWeight_slice_prod]
  refine sum_congr rfl fun S _ => ?_
  congr 1
  split_ifs with h
  · exact (prod_eq_one fun j _ => by simp [h j]).symm
  · push Not at h
    obtain ⟨j, hj⟩ := h
    exact (prod_eq_zero (mem_univ j) (by simp [hj])).symm

/-- If each slice is bad with probability at most `1/16`, at least half of the `m` slices are bad with
probability at most `(1/2)^m`. -/
theorem prob_half_bad_le (w : Edge n → ℝ) (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (m τ : ℕ)
    (Bad : (Fin τ → Edge n) → Prop) [DecidablePred Bad]
    (hp : ∑ B ∈ univ.filter Bad, schedWeight w B ≤ 1 / 16) :
    ∑ S ∈ univ.filter (fun S : Fin (m * τ) → Edge n => m ≤ 2 * #{j | Bad (schedSlice S j)}), schedWeight w S ≤
      (1 / 2) ^ m := by
  set h := (m + 1) / 2 with hh
  set pb := ∑ B : Fin τ → Edge n, schedWeight w B * (if Bad B then 1 else 0) with hpb
  have hpb' : pb = ∑ B ∈ univ.filter Bad, schedWeight w B := by
    rw [hpb, sum_filter]; simp [mul_ite]
  have hpb0 : 0 ≤ pb := sum_nonneg fun B _ => mul_nonneg (schedWeight_nonneg w hw0 B) (by split_ifs <;> norm_num)
  have hw' : ∀ S : Fin (m * τ) → Edge n, 0 ≤ schedWeight w S := fun S => schedWeight_nonneg w hw0 S
  -- indicator bound
  have hind : ∀ S : Fin (m * τ) → Edge n, (if m ≤ 2 * #{j | Bad (schedSlice S j)} then (1 : ℝ) else 0) ≤
      ∑ A ∈ (univ : Finset (Fin m)).powersetCard h, ∏ j ∈ A, (if Bad (schedSlice S j) then 1 else 0) := by
    intro S
    have hnn : ∀ A ∈ (univ : Finset (Fin m)).powersetCard h,
        0 ≤ ∏ j ∈ A, (if Bad (schedSlice S j) then (1 : ℝ) else 0) :=
      fun A _ => prod_nonneg fun j _ => by split_ifs <;> norm_num
    split_ifs with hm
    · obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq (s := univ.filter fun j => Bad (schedSlice S j)) (n := h)
        (by omega)
      have hmem : A ∈ (univ : Finset (Fin m)).powersetCard h := mem_powersetCard.2 ⟨subset_univ _, hAc⟩
      have h1 : ∏ j ∈ A, (if Bad (schedSlice S j) then (1 : ℝ) else 0) = 1 :=
        prod_eq_one fun j hj => by simp [(mem_filter.1 (hA hj)).2]
      calc (1 : ℝ) = ∏ j ∈ A, (if Bad (schedSlice S j) then (1 : ℝ) else 0) := h1.symm
        _ ≤ _ := single_le_sum hnn hmem
    · exact sum_nonneg hnn
  -- each subset
  have hA : ∀ A ∈ (univ : Finset (Fin m)).powersetCard h,
      ∑ S : Fin (m * τ) → Edge n, schedWeight w S * ∏ j ∈ A, (if Bad (schedSlice S j) then (1 : ℝ) else 0) =
        pb ^ h := by
    intro A hA
    set f : Fin m → (Fin τ → Edge n) → ℝ := fun j B => if j ∈ A then (if Bad B then 1 else 0) else 1 with hf
    have e : ∀ S : Fin (m * τ) → Edge n, ∏ j ∈ A, (if Bad (schedSlice S j) then (1 : ℝ) else 0) =
        ∏ j, f j (schedSlice S j) := fun S => by
      rw [hf, prod_ite_mem, univ_inter]
    simp_rw [e]
    rw [sum_schedWeight_slice_prod w m τ f]
    have e2 : ∀ j : Fin m, ∑ B : Fin τ → Edge n, schedWeight w B * f j B = if j ∈ A then pb else 1 := fun j => by
      rw [hf]
      by_cases hj : j ∈ A
      · simp only [hj, ↓reduceIte]
        exact hpb.symm
      · simp [hj, sum_schedWeight w _ hw1]
    simp_rw [e2]
    rw [prod_ite_mem, univ_inter, prod_const, (mem_powersetCard.1 hA).2]
  calc ∑ S ∈ univ.filter (fun S : Fin (m * τ) → Edge n => m ≤ 2 * #{j | Bad (schedSlice S j)}), schedWeight w S
      = ∑ S : Fin (m * τ) → Edge n, schedWeight w S *
          (if m ≤ 2 * #{j | Bad (schedSlice S j)} then (1 : ℝ) else 0) := by
        rw [sum_filter]; simp [mul_ite]
    _ ≤ ∑ S : Fin (m * τ) → Edge n, schedWeight w S *
          ∑ A ∈ (univ : Finset (Fin m)).powersetCard h, ∏ j ∈ A, (if Bad (schedSlice S j) then (1 : ℝ) else 0) :=
        sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hind S) (hw' S)
    _ = ∑ A ∈ (univ : Finset (Fin m)).powersetCard h, pb ^ h := by
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl hA
    _ = (m.choose h : ℝ) * pb ^ h := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ m * (1 / 16) ^ h := by
        gcongr
        · exact_mod_cast Nat.choose_le_two_pow m h
        · rw [hpb']; exact hp
    _ ≤ (2 : ℝ) ^ m * (1 / 4) ^ m := by
        gcongr
        rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, ← pow_mul]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = (1 / 2) ^ m := by
        rw [← mul_pow]; norm_num

/-! ## Windows from good slices -/

theorem hasWindowsL_flatten_ofFn (P : List (Edge n) → Prop) [DecidablePred P] :
    ∀ {m : ℕ} (f : Fin m → List (Edge n)) {N : ℕ}, N ≤ #{j | P (f j)} →
      HasWindowsL (List.ofFn f).flatten N P
  | 0, f, N, hN => by
    have : N = 0 := by simpa using hN
    subst this
    exact hasWindowsL_zero _ _
  | m + 1, f, N, hN => by
    rw [Fin.card_filter_univ_succ] at hN
    rw [List.ofFn_succ, List.flatten_cons]
    by_cases h0 : P (f 0)
    · simp only [h0, ↓reduceIte] at hN
      cases N with
      | zero => exact hasWindowsL_zero _ _
      | succ N =>
        exact hasWindowsL_succ.2 ⟨[], f 0, _, h0,
          hasWindowsL_flatten_ofFn P (fun j => f j.succ) (by omega), by simp⟩
    · simp only [h0, ↓reduceIte] at hN
      exact hasWindowsL_prepend _ (hasWindowsL_flatten_ofFn P (fun j => f j.succ) hN)

theorem ofFn_eq_flatten_slice {m τ : ℕ} (S : Fin (m * τ) → Edge n) :
    List.ofFn S = (List.ofFn fun j => List.ofFn (schedSlice S j)).flatten := by
  rw [List.ofFn_mul]
  congr 1
  refine List.ofFn_inj.2 (funext fun i => List.ofFn_inj.2 (funext fun t => ?_))
  unfold schedSlice
  congr 1
  ext
  simp only [finProdFinEquiv_apply_val]
  ring

/-- A schedule cut into `m` slices of which at least `N` satisfy `P` has `N` windows of type `P`. -/
theorem hasWindows_of_many_good {m τ : ℕ} (S : Fin (m * τ) → Edge n) (P : List (Edge n) → Prop)
    [DecidablePred P] {N : ℕ} (hN : N ≤ #{j | P (List.ofFn (schedSlice S j))}) : HasWindows S N P := by
  rw [hasWindows_iff, ofFn_eq_flatten_slice]
  exact hasWindowsL_flatten_ofFn P _ hN

/-- With `2 N ≤ m` slices, each failing `P` with probability `≤ 1/16`, the schedule fails to have `N` windows of
type `P` with probability `≤ (1/2)^m`. -/
theorem prob_not_hasWindows_le (w : Edge n → ℝ) (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {m τ N : ℕ}
    (hN : 2 * N ≤ m) (P : List (Edge n) → Prop) [DecidablePred P]
    [DecidablePred fun S : Fin (m * τ) → Edge n => HasWindows S N P]
    (hp : ∑ B ∈ univ.filter (fun B : Fin τ → Edge n => ¬ P (List.ofFn B)), schedWeight w B ≤ 1 / 16) :
    ∑ S ∈ univ.filter (fun S : Fin (m * τ) → Edge n => ¬ HasWindows S N P), schedWeight w S ≤ (1 / 2) ^ m := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun S _ _ => schedWeight_nonneg w hw0 S)
    (prob_half_bad_le w hw0 hw1 m τ (fun B => ¬ P (List.ofFn B)) hp)
  intro S hS
  rw [mem_filter] at hS ⊢
  refine ⟨mem_univ _, ?_⟩
  by_contra hm
  refine hS.2 (hasWindows_of_many_good S P ?_)
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
    (fun j => P (List.ofFn (schedSlice S j)))
  rw [card_univ, Fintype.card_fin] at hc
  omega

/-! ## Blocks -/

/-- Offset of block `i` in the layout `L M L M ⋯` (even blocks of length `ℓL`, odd blocks of length `ℓM`). -/
def blkOff (ℓL ℓM i : ℕ) : ℕ := (i + 1) / 2 * ℓL + i / 2 * ℓM

/-- Length of block `i`. -/
def blkLen (ℓL ℓM i : ℕ) : ℕ := if i % 2 = 0 then ℓL else ℓM

/-- Block `i` of the list `l`. -/
def schedBlocks (ℓL ℓM : ℕ) (l : List (Edge n)) (i : ℕ) : List (Edge n) :=
  (l.drop (blkOff ℓL ℓM i)).take (blkLen ℓL ℓM i)

theorem blkOff_zero (ℓL ℓM : ℕ) : blkOff ℓL ℓM 0 = 0 := by simp [blkOff]

theorem blkOff_succ (ℓL ℓM i : ℕ) : blkOff ℓL ℓM (i + 1) = blkOff ℓL ℓM i + blkLen ℓL ℓM i :=
  blockCount_succ ℓL ℓM i

theorem blkOff_even (ℓL ℓM i : ℕ) : blkOff ℓL ℓM (2 * i) = i * ℓL + i * ℓM := by
  unfold blkOff
  rw [show (2 * i + 1) / 2 = i by omega, show 2 * i / 2 = i by omega]

theorem blkOff_odd (ℓL ℓM i : ℕ) : blkOff ℓL ℓM (2 * i + 1) = (i + 1) * ℓL + i * ℓM := by
  unfold blkOff
  rw [show (2 * i + 1 + 1) / 2 = i + 1 by omega, show (2 * i + 1) / 2 = i by omega]

theorem blkLen_even (ℓL ℓM i : ℕ) : blkLen ℓL ℓM (2 * i) = ℓL := by simp [blkLen]

theorem blkLen_odd (ℓL ℓM i : ℕ) : blkLen ℓL ℓM (2 * i + 1) = ℓM := by
  simp [blkLen, Nat.add_mod]

theorem blkOff_last (ℓL ℓM k : ℕ) (hk : 2 ≤ k) : blkOff ℓL ℓM (2 * k - 3) = (k - 1) * ℓL + (k - 2) * ℓM := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [show 2 * (j + 2) - 3 = 2 * j + 1 by omega, blkOff_odd]
  rw [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega]

/-- The end of the `L` block `2 i` (`i < k − 1`) is within `(k−1) ℓL + (k−2) ℓM`. -/
theorem blkL_end_le (ℓL ℓM : ℕ) {k i : ℕ} (hi : i < k - 1) :
    blkOff ℓL ℓM (2 * i) + ℓL ≤ (k - 1) * ℓL + (k - 2) * ℓM := by
  rw [blkOff_even]
  have h1 : (i + 1) * ℓL ≤ (k - 1) * ℓL := Nat.mul_le_mul_right _ (by omega)
  have h2 : i * ℓM ≤ (k - 2) * ℓM := Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- The end of the `M` block `2 i + 1` (`i < k − 2`) is within `(k−1) ℓL + (k−2) ℓM`. -/
theorem blkM_end_le (ℓL ℓM : ℕ) {k i : ℕ} (hi : i < k - 2) :
    blkOff ℓL ℓM (2 * i + 1) + ℓM ≤ (k - 1) * ℓL + (k - 2) * ℓM := by
  rw [blkOff_odd]
  have h1 : (i + 1) * ℓL ≤ (k - 1) * ℓL := Nat.mul_le_mul_right _ (by omega)
  have h2 : (i + 1) * ℓM ≤ (k - 2) * ℓM := Nat.mul_le_mul_right _ (by omega)
  nlinarith

theorem drop_eq_flatten_blocks {α : Type*} (off len : ℕ → ℕ) (hoff : ∀ i, off (i + 1) = off i + len i)
    (l : List α) : ∀ J : ℕ,
      l.drop (off 0) = (List.ofFn fun i : Fin J => (l.drop (off i)).take (len i)).flatten ++ l.drop (off J)
  | 0 => by simp
  | J + 1 => by
    rw [drop_eq_flatten_blocks off len hoff l J, List.ofFn_succ', List.concat_eq_append, List.flatten_concat,
      List.append_assoc, hoff, ← List.drop_drop]
    simp only [Fin.val_castSucc, Fin.val_last, List.take_append_drop]

/-- The block decomposition consumed by `ArbBlocksK`: `X = []`, the blocks `schedBlocks ℓL ℓM (List.ofFn S) i`
(`i < 2k − 3`) and the tail after `(k−1) ℓL + (k−2) ℓM`. -/
theorem ofFn_eq_schedBlocks (ℓL ℓM k : ℕ) (hk : 2 ≤ k) {T : ℕ} (S : Fin T → Edge n) :
    List.ofFn S = [] ++ (List.ofFn fun i : Fin (2 * k - 3) => schedBlocks ℓL ℓM (List.ofFn S) i).flatten ++
      (List.ofFn S).drop ((k - 1) * ℓL + (k - 2) * ℓM) := by
  have h := drop_eq_flatten_blocks (blkOff ℓL ℓM) (blkLen ℓL ℓM) (blkOff_succ ℓL ℓM) (List.ofFn S) (2 * k - 3)
  rw [blkOff_zero, List.drop_zero, blkOff_last ℓL ℓM k hk] at h
  rw [List.nil_append]
  exact h

theorem schedBlocks_length (ℓL ℓM : ℕ) (l : List (Edge n)) (i : ℕ)
    (h : blkOff ℓL ℓM i + blkLen ℓL ℓM i ≤ l.length) : (schedBlocks ℓL ℓM l i).length = blkLen ℓL ℓM i := by
  unfold schedBlocks
  rw [List.length_take, List.length_drop]
  omega

/-! ## Marginals of blocks -/

theorem schedWeight_append (w : Edge n → ℝ) {a b : ℕ} (x : Fin a → Edge n) (y : Fin b → Edge n) :
    schedWeight w (Fin.append x y) = schedWeight w x * schedWeight w y := by
  unfold schedWeight
  rw [Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

theorem sum_append {a b : ℕ} (G : (Fin (a + b) → Edge n) → ℝ) :
    ∑ S : Fin (a + b) → Edge n, G S = ∑ x : Fin a → Edge n, ∑ y : Fin b → Edge n, G (Fin.append x y) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv a b) _ _ fun p => rfl).symm

/-- The window `drop o, take ℓ` of an i.i.d. schedule is an i.i.d. schedule of length `ℓ`. -/
theorem sum_schedWeight_drop_take (w : Edge n → ℝ) (hw1 : ∑ e, w e = 1) {T : ℕ} (o ℓ : ℕ) (h : o + ℓ ≤ T)
    (F : List (Edge n) → ℝ) :
    ∑ S : Fin T → Edge n, schedWeight w S * F (((List.ofFn S).drop o).take ℓ) =
      ∑ B : Fin ℓ → Edge n, schedWeight w B * F (List.ofFn B) := by
  obtain ⟨r, rfl⟩ : ∃ r, T = o + ℓ + r := ⟨T - (o + ℓ), by omega⟩
  have e : ∀ (x : Fin o → Edge n) (B : Fin ℓ → Edge n) (y : Fin r → Edge n),
      ((List.ofFn (Fin.append (Fin.append x B) y)).drop o).take ℓ = List.ofFn B := fun x B y => by
    rw [List.ofFn_fin_append, List.ofFn_fin_append, List.append_assoc,
      List.drop_left' (List.length_ofFn), List.take_left' (List.length_ofFn)]
  rw [sum_append]
  simp_rw [sum_append (a := o) (b := ℓ), schedWeight_append, e]
  simp_rw [mul_assoc, ← mul_sum, ← sum_mul, sum_schedWeight w _ hw1]
  simp

/-- The probability of an event of the window `drop o, take ℓ` is its probability for a schedule of length `ℓ`. -/
theorem prob_drop_take (w : Edge n → ℝ) (hw1 : ∑ e, w e = 1) {T : ℕ} (o ℓ : ℕ) (h : o + ℓ ≤ T)
    (E : List (Edge n) → Prop) [DecidablePred E] :
    ∑ S ∈ univ.filter (fun S : Fin T → Edge n => E (((List.ofFn S).drop o).take ℓ)), schedWeight w S =
      ∑ B ∈ univ.filter (fun B : Fin ℓ → Edge n => E (List.ofFn B)), schedWeight w B := by
  have := sum_schedWeight_drop_take w hw1 o ℓ h fun l => if E l then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at this
  rw [sum_filter, sum_filter]
  exact this

/-- The `L` block `2 i` (`i < k − 1`) of an i.i.d. schedule of length `T ≥ (k−1) ℓL + (k−2) ℓM` is i.i.d. of
length `ℓL`. -/
theorem prob_schedBlock_L (w : Edge n → ℝ) (hw1 : ∑ e, w e = 1) (ℓL ℓM : ℕ) {k i T : ℕ} (hi : i < k - 1)
    (hT : (k - 1) * ℓL + (k - 2) * ℓM ≤ T) (E : List (Edge n) → Prop) [DecidablePred E] :
    ∑ S ∈ univ.filter (fun S : Fin T → Edge n => E (schedBlocks ℓL ℓM (List.ofFn S) (2 * i))), schedWeight w S =
      ∑ B ∈ univ.filter (fun B : Fin ℓL → Edge n => E (List.ofFn B)), schedWeight w B := by
  unfold schedBlocks
  simp_rw [blkLen_even]
  exact prob_drop_take w hw1 _ _ ((blkL_end_le ℓL ℓM hi).trans hT) E

/-- The `M` block `2 i + 1` (`i < k − 2`) of an i.i.d. schedule of length `T ≥ (k−1) ℓL + (k−2) ℓM` is i.i.d. of
length `ℓM`. -/
theorem prob_schedBlock_M (w : Edge n → ℝ) (hw1 : ∑ e, w e = 1) (ℓL ℓM : ℕ) {k i T : ℕ} (hi : i < k - 2)
    (hT : (k - 1) * ℓL + (k - 2) * ℓM ≤ T) (E : List (Edge n) → Prop) [DecidablePred E] :
    ∑ S ∈ univ.filter (fun S : Fin T → Edge n => E (schedBlocks ℓL ℓM (List.ofFn S) (2 * i + 1))),
        schedWeight w S =
      ∑ B ∈ univ.filter (fun B : Fin ℓM → Edge n => E (List.ofFn B)), schedWeight w B := by
  unfold schedBlocks
  simp_rw [blkLen_odd]
  exact prob_drop_take w hw1 _ _ ((blkM_end_le ℓL ℓM hi).trans hT) E

/-- A predicate of a schedule reads the same on `(List.ofFn B).get` as on `B`. -/
theorem pred_ofFn_get {α : Type*} (P : ∀ L, (Fin L → α) → Prop) {ℓ : ℕ} (B : Fin ℓ → α) :
    P (List.ofFn B).length (List.ofFn B).get ↔ P ℓ B := by
  have h : (⟨(List.ofFn B).length, (List.ofFn B).get⟩ : Σ L, Fin L → α) = ⟨ℓ, B⟩ :=
    Fin.sigma_eq_of_eq_comp_cast (List.length_ofFn) (funext fun i => List.get_ofFn B i)
  exact Iff.of_eq (congrArg (fun x : (Σ L, Fin L → α) => P x.1 x.2) h)

end StrongKDesign
