import Designs.Strong.Additive.HigherMoments.Matchings.Law
import Designs.Strong.Relative.Matchings.PairLayer
import Designs.Weak.Relative.HigherMoments.Matchings.Step

/-!
# One random matching and the number of separated pairs of sites

For a partition `P` of `n` sites let `X(P)` be the number of ordered pairs of sites in different blocks. One random
matching contains about `X(P) / (2 n)` gates between different blocks. This file shows that the squared norm after one
random matching improves an exponential bound by the factor `exp (-c X(P) / n)`, and not only by a factor for every
block (`stepGain_matchOut`). For two blocks of `n / 2` sites this gain is of order `n`.

## Main results

* `sepInd P x y`: `1` if no block of `P` contains both `x` and `y`, and `0` otherwise. `sepRho P = X(P) / n`.
* `crossPot P = potPhi P + sepRho P / 400`: the potential.
* **`sum_perm_pairsRev_le`**: the bound for the merge recursion `MergeRec` and the gates on a random matching.
* **`hsN_partCE_matchOut_succ_le`**: if `‖E_P Y_s‖² ≤ exp (b + a crossPot P) N` for all partitions `P`, where `Y_s` is
  the output of `s` random matchings, then `‖E_P Y_{s+1}‖² ≤ exp (b + a crossPot P - a sepRho P / 2000) N`.

**Proof idea.** The gates of the matching are removed one after the other, starting with the last one. A gate between
two blocks lowers the average of `exp (a potPhi)` by the factor `1 - a / 29`. It merges the two blocks `A` and `B` with
some probability, and then the later gates between `A` and `B` give no gain any more. The merge lowers `X(P)` by `2 |A|
|B|`, and the second term of the potential pays for this loss. The first pair of a random order of the sites lies in
different blocks with probability at least `X(P) / n²`, and the sites of this pair are lost for the other gates; on
average this costs less than the gain (`sum_perm_exp_le`).
-/

open Finset

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Separated pairs of sites -/

open Classical in
/-- `1` if no block of `P` contains both `x` and `y`, and `0` otherwise. -/
def sepInd (P : List (Finset (Fin n))) (x y : Fin n) : ℝ := if ∃ A ∈ P, x ∈ A ∧ y ∈ A then 0 else 1

/-- The number of ordered pairs of positions whose sites lie in different blocks of `P`. -/
def sepSum (P : List (Finset (Fin n))) {m : ℕ} (c : Fin m → Fin n) : ℝ := ∑ i, ∑ j, sepInd P (c i) (c j)

/-- The number of sites outside of the block of a site, averaged over all sites. -/
def sepRho (P : List (Finset (Fin n))) : ℝ := sepSum P (fun x : Fin n => x) / n

/-- The potential: the potential `potPhi` of the blocks and a multiple of the number of separated pairs. -/
def crossPot (P : List (Finset (Fin n))) : ℝ := potPhi P + sepRho P / 400

theorem sepInd_eq_zero {P : List (Finset (Fin n))} {A : Finset (Fin n)} (hA : A ∈ P) {x y : Fin n} (hx : x ∈ A)
    (hy : y ∈ A) : sepInd P x y = 0 := by
  unfold sepInd
  exact ite_eq_left ⟨A, hA, hx, hy⟩

theorem sepInd_eq_one {P : List (Finset (Fin n))} {x y : Fin n} (h : ¬ ∃ A ∈ P, x ∈ A ∧ y ∈ A) : sepInd P x y = 1 := by
  unfold sepInd
  exact ite_eq_right h

theorem sepInd_nonneg (P : List (Finset (Fin n))) (x y : Fin n) : 0 ≤ sepInd P x y := by
  unfold sepInd
  split_ifs
  · exact le_rfl
  · exact zero_le_one

theorem sepInd_le_one (P : List (Finset (Fin n))) (x y : Fin n) : sepInd P x y ≤ 1 := by
  unfold sepInd
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem sepInd_symm (P : List (Finset (Fin n))) (x y : Fin n) : sepInd P x y = sepInd P y x := by
  by_cases h : ∃ A ∈ P, x ∈ A ∧ y ∈ A
  · obtain ⟨A, hA, hx, hy⟩ := h
    rw [sepInd_eq_zero hA hx hy, sepInd_eq_zero hA hy hx]
  · have h' : ¬ ∃ A ∈ P, y ∈ A ∧ x ∈ A := fun ⟨A, hA, hy, hx⟩ => h ⟨A, hA, hx, hy⟩
    rw [sepInd_eq_one h, sepInd_eq_one h']

theorem sepInd_self {P : List (Finset (Fin n))} (hP : ValidP P) (x : Fin n) : sepInd P x x = 0 := by
  obtain ⟨A, hA, hx⟩ := hP.2 x
  exact sepInd_eq_zero hA hx hx

theorem sepInd_perm {P P' : List (Finset (Fin n))} (h : P.Perm P') (x y : Fin n) : sepInd P x y = sepInd P' x y := by
  by_cases h1 : ∃ A ∈ P, x ∈ A ∧ y ∈ A
  · obtain ⟨A, hA, hx, hy⟩ := h1
    rw [sepInd_eq_zero hA hx hy, sepInd_eq_zero (h.mem_iff.1 hA) hx hy]
  · have h' : ¬ ∃ A ∈ P', x ∈ A ∧ y ∈ A := fun ⟨A, hA, hx, hy⟩ => h1 ⟨A, h.mem_iff.2 hA, hx, hy⟩
    rw [sepInd_eq_one h1, sepInd_eq_one h']

theorem sepSum_perm {P P' : List (Finset (Fin n))} (h : P.Perm P') {m : ℕ} (c : Fin m → Fin n) :
    sepSum P c = sepSum P' c := by
  unfold sepSum
  simp only [sepInd_perm h]

theorem sepSum_nonneg (P : List (Finset (Fin n))) {m : ℕ} (c : Fin m → Fin n) : 0 ≤ sepSum P c :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sepInd_nonneg _ _ _

theorem sepRho_nonneg (P : List (Finset (Fin n))) : 0 ≤ sepRho P :=
  div_nonneg (sepSum_nonneg P _) (Nat.cast_nonneg n)

theorem crossPot_perm {P P' : List (Finset (Fin n))} (h : P.Perm P') : crossPot P = crossPot P' := by
  unfold crossPot sepRho
  rw [iter_potPhi_perm h, sepSum_perm h]

/-- The indicator of a set of sites. -/
def siteInd (A : Finset (Fin n)) (x : Fin n) : ℝ := if x ∈ A then 1 else 0

theorem siteInd_nonneg (A : Finset (Fin n)) (x : Fin n) : 0 ≤ siteInd A x := by
  unfold siteInd
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem sum_siteInd (A : Finset (Fin n)) : ∑ x, siteInd A x = A.card := by
  unfold siteInd
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]

/-- For different positions with different sites the sum of an indicator is at most the size of the set. -/
theorem sum_siteInd_comp_le (A : Finset (Fin n)) {m : ℕ} {c : Fin m → Fin n} (hc : Function.Injective c) :
    ∑ i, siteInd A (c i) ≤ A.card := by
  rw [← sum_siteInd A, ← sum_image (s := univ) (g := c) (f := siteInd A) fun a _ b _ hab => hc hab]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => siteInd_nonneg A x

/-- A merge of two blocks joins exactly the pairs between them. -/
theorem sepInd_merge {A B : Finset (Fin n)} {R : List (Finset (Fin n))} (hP : ValidP (A :: B :: R)) (x y : Fin n) :
    sepInd (A :: B :: R) x y =
      sepInd ((A ∪ B) :: R) x y + (siteInd A x * siteInd B y + siteInd B x * siteInd A y) := by
  have hAB : Disjoint A B := (List.pairwise_cons.1 hP.1).1 B List.mem_cons_self
  -- two sites in different ones of the two blocks lie in no common block
  have key : ∀ {u v : Fin n}, u ∈ A → v ∈ B → sepInd (A :: B :: R) u v = 1 := by
    intro u v hu hv
    refine sepInd_eq_one ?_
    rintro ⟨C, hC, huC, hvC⟩
    have h1 : A = C := iter_eq_of_mem hP List.mem_cons_self hC hu huC
    exact disjoint_left.1 hAB (h1 ▸ hvC) hv
  by_cases h1 : x ∈ A ∧ y ∈ B
  · have h2 : x ∉ B := fun h => disjoint_left.1 hAB h1.1 h
    have h3 : sepInd ((A ∪ B) :: R) x y = 0 :=
      sepInd_eq_zero List.mem_cons_self (mem_union_left _ h1.1) (mem_union_right _ h1.2)
    rw [key h1.1 h1.2, h3]
    unfold siteInd
    rw [ite_eq_left h1.1, ite_eq_left h1.2, ite_eq_right h2]
    ring
  by_cases h2 : x ∈ B ∧ y ∈ A
  · have h2' : x ∉ A := fun h => disjoint_left.1 hAB h h2.1
    have h3 : sepInd ((A ∪ B) :: R) x y = 0 :=
      sepInd_eq_zero List.mem_cons_self (mem_union_right _ h2.1) (mem_union_left _ h2.2)
    rw [sepInd_symm, key h2.2 h2.1, h3]
    unfold siteInd
    rw [ite_eq_right h2', ite_eq_left h2.1, ite_eq_left h2.2]
    ring
  have h3 : siteInd A x * siteInd B y = 0 := by
    unfold siteInd
    by_cases hx : x ∈ A
    · rw [ite_eq_right fun hy => h1 ⟨hx, hy⟩, mul_zero]
    · rw [ite_eq_right hx, zero_mul]
  have h4 : siteInd B x * siteInd A y = 0 := by
    unfold siteInd
    by_cases hx : x ∈ B
    · rw [ite_eq_right fun hy => h2 ⟨hx, hy⟩, mul_zero]
    · rw [ite_eq_right hx, zero_mul]
  rw [h3, h4, add_zero, add_zero]
  by_cases h : ∃ C ∈ A :: B :: R, x ∈ C ∧ y ∈ C
  · obtain ⟨C, hC, hx, hy⟩ := h
    rw [sepInd_eq_zero hC hx hy]
    simp only [List.mem_cons] at hC
    rcases hC with rfl | rfl | hC
    · rw [sepInd_eq_zero List.mem_cons_self (mem_union_left _ hx) (mem_union_left _ hy)]
    · rw [sepInd_eq_zero List.mem_cons_self (mem_union_right _ hx) (mem_union_right _ hy)]
    · rw [sepInd_eq_zero (List.mem_cons_of_mem _ hC) hx hy]
  · have h' : ¬ ∃ C ∈ (A ∪ B) :: R, x ∈ C ∧ y ∈ C := by
      rintro ⟨C, hC, hx, hy⟩
      rcases List.mem_cons.1 hC with rfl | hC
      · rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
        · exact h ⟨A, List.mem_cons_self, hx, hy⟩
        · exact h1 ⟨hx, hy⟩
        · exact h2 ⟨hx, hy⟩
        · exact h ⟨B, List.mem_cons_of_mem _ List.mem_cons_self, hx, hy⟩
      · exact h ⟨C, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC), hx, hy⟩
    rw [sepInd_eq_one h, sepInd_eq_one h']

/-- A failed merge separates more pairs, except for the ends of the gate, which it joins. -/
theorem sepInd_le_keep {e : Edge n} {A B : Finset (Fin n)} {R : List (Finset (Fin n))} (hP : ValidP (A :: B :: R))
    (x y : Fin n) :
    sepInd (A :: B :: R) x y ≤ sepInd (keepGateP e A B R) x y +
      (siteInd {e.1.1} x * siteInd {e.1.2} y + siteInd {e.1.2} x * siteInd {e.1.1} y) := by
  have h0 := mul_nonneg (siteInd_nonneg {e.1.1} x) (siteInd_nonneg {e.1.2} y)
  have h1 := mul_nonneg (siteInd_nonneg {e.1.2} x) (siteInd_nonneg {e.1.1} y)
  have hone : ∀ z : Fin n, siteInd {z} z = 1 := fun z => by
    unfold siteInd
    exact ite_eq_left (mem_singleton_self z)
  by_cases h : ∃ C ∈ keepGateP e A B R, x ∈ C ∧ y ∈ C
  · obtain ⟨C, hC, hx, hy⟩ := h
    have hle := sepInd_nonneg (keepGateP e A B R) x y
    have old : (∃ C ∈ A :: B :: R, x ∈ C ∧ y ∈ C) → sepInd (A :: B :: R) x y ≤ sepInd (keepGateP e A B R) x y +
        (siteInd {e.1.1} x * siteInd {e.1.2} y + siteInd {e.1.2} x * siteInd {e.1.1} y) := by
      rintro ⟨C, hC, hx, hy⟩
      rw [sepInd_eq_zero hC hx hy]
      linarith only [h0, h1, hle]
    simp only [keepGateP, List.mem_cons] at hC
    rcases hC with rfl | rfl | rfl | hC
    · exact old ⟨A, List.mem_cons_self, mem_of_mem_erase hx, mem_of_mem_erase hy⟩
    · have hle1 := sepInd_le_one (A :: B :: R) x y
      by_cases hxy : x = y
      · subst hxy
        rw [sepInd_self hP]
        linarith only [h0, h1, hle]
      · rcases mem_insert.1 hx with rfl | hx <;> rcases mem_insert.1 hy with rfl | hy
        · exact absurd rfl hxy
        · obtain rfl := mem_singleton.1 hy
          have h2 : siteInd {e.1.1} e.1.1 * siteInd {e.1.2} e.1.2 = 1 := by rw [hone, hone, mul_one]
          linarith only [h2, h1, hle, hle1]
        · obtain rfl := mem_singleton.1 hx
          have h2 : siteInd {e.1.2} e.1.2 * siteInd {e.1.1} e.1.1 = 1 := by rw [hone, hone, mul_one]
          linarith only [h2, h0, hle, hle1]
        · exact absurd ((mem_singleton.1 hx).trans (mem_singleton.1 hy).symm) hxy
    · exact old ⟨B, List.mem_cons_of_mem _ List.mem_cons_self, mem_of_mem_erase hx, mem_of_mem_erase hy⟩
    · exact old ⟨C, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC), hx, hy⟩
  · rw [sepInd_eq_one h]
    linarith only [h0, h1, sepInd_le_one (A :: B :: R) x y]

/-- The new separated pairs after a failed merge contain an end of the gate. -/
theorem sepInd_keep_le (e : Edge n) (A B : Finset (Fin n)) (R : List (Finset (Fin n))) (x y : Fin n) :
    sepInd (keepGateP e A B R) x y ≤ sepInd (A :: B :: R) x y +
      ((siteInd {e.1.1} x + siteInd {e.1.2} x) + (siteInd {e.1.1} y + siteInd {e.1.2} y)) := by
  have h0 := siteInd_nonneg {e.1.1} x
  have h1 := siteInd_nonneg {e.1.2} x
  have h2 := siteInd_nonneg {e.1.1} y
  have h3 := siteInd_nonneg {e.1.2} y
  have hS := sepInd_nonneg (A :: B :: R) x y
  have hS1 := sepInd_le_one (keepGateP e A B R) x y
  have hone : ∀ z : Fin n, siteInd {z} z = 1 := fun z => by
    unfold siteInd
    exact ite_eq_left (mem_singleton_self z)
  by_cases hx1 : x = e.1.1
  · have h := hone e.1.1
    rw [← hx1] at h h2 ⊢
    linarith only [h, h1, h2, h3, hS, hS1]
  by_cases hx2 : x = e.1.2
  · have h := hone e.1.2
    rw [← hx2] at h h3 ⊢
    linarith only [h, h0, h2, h3, hS, hS1]
  by_cases hy1 : y = e.1.1
  · have h := hone e.1.1
    rw [← hy1] at h h0 ⊢
    linarith only [h, h0, h1, h3, hS, hS1]
  by_cases hy2 : y = e.1.2
  · have h := hone e.1.2
    rw [← hy2] at h h1 ⊢
    linarith only [h, h0, h1, h2, hS, hS1]
  by_cases h : ∃ C ∈ A :: B :: R, x ∈ C ∧ y ∈ C
  · obtain ⟨C, hC, hx, hy⟩ := h
    have h' : sepInd (keepGateP e A B R) x y = 0 := by
      simp only [List.mem_cons] at hC
      unfold keepGateP
      rcases hC with rfl | rfl | hC
      · exact sepInd_eq_zero List.mem_cons_self (mem_erase.2 ⟨hx1, hx⟩) (mem_erase.2 ⟨hy1, hy⟩)
      · exact sepInd_eq_zero (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          (mem_erase.2 ⟨hx2, hx⟩) (mem_erase.2 ⟨hy2, hy⟩)
      · exact sepInd_eq_zero (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC))) hx hy
    linarith only [h', h0, h1, h2, h3, hS]
  · have h' := sepInd_eq_one h
    linarith only [h', h0, h1, h2, h3, hS1]

/-- A merge lowers the number of separated pairs by at most `2 |A| |B|`. -/
theorem sepSum_le_merge {A B : Finset (Fin n)} {R : List (Finset (Fin n))} (hP : ValidP (A :: B :: R)) {m : ℕ}
    {c : Fin m → Fin n} (hc : Function.Injective c) :
    sepSum (A :: B :: R) c ≤ sepSum ((A ∪ B) :: R) c + 2 * ((A.card : ℝ) * B.card) := by
  have e : sepSum (A :: B :: R) c = sepSum ((A ∪ B) :: R) c +
      ((∑ i, siteInd A (c i)) * (∑ j, siteInd B (c j)) + (∑ i, siteInd B (c i)) * ∑ j, siteInd A (c j)) := by
    unfold sepSum
    simp only [sepInd_merge hP, sum_add_distrib, sum_mul_sum]
  have hA := sum_siteInd_comp_le A hc
  have hB := sum_siteInd_comp_le B hc
  have hB0 : 0 ≤ ∑ j, siteInd B (c j) := sum_nonneg fun j _ => siteInd_nonneg B (c j)
  have h := mul_le_mul hA hB hB0 (Nat.cast_nonneg A.card)
  rw [e]
  linarith only [h, mul_comm (∑ i, siteInd B (c i)) (∑ j, siteInd A (c j))]

/-- For all sites, a merge lowers the number of separated pairs by exactly `2 |A| |B|`. -/
theorem sepSum_merge_univ {A B : Finset (Fin n)} {R : List (Finset (Fin n))} (hP : ValidP (A :: B :: R)) :
    sepSum (A :: B :: R) (fun x : Fin n => x) =
      sepSum ((A ∪ B) :: R) (fun x : Fin n => x) + 2 * ((A.card : ℝ) * B.card) := by
  unfold sepSum
  simp only [sepInd_merge hP, sum_add_distrib, ← sum_mul_sum, sum_siteInd]
  ring

/-- A failed merge lowers the number of separated pairs by at most `2`. -/
theorem sepSum_le_keep {e : Edge n} {A B : Finset (Fin n)} {R : List (Finset (Fin n))} (hP : ValidP (A :: B :: R))
    {m : ℕ} {c : Fin m → Fin n} (hc : Function.Injective c) :
    sepSum (A :: B :: R) c ≤ sepSum (keepGateP e A B R) c + 2 := by
  have h := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin m))) =>
    sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin m))) => sepInd_le_keep (e := e) hP (c i) (c j)
  have hs : ∀ z : Fin n, ∑ i, siteInd {z} (c i) ≤ 1 := fun z =>
    (sum_siteInd_comp_le {z} hc).trans_eq (by rw [card_singleton, Nat.cast_one])
  have h0 : ∀ z : Fin n, 0 ≤ ∑ i, siteInd {z} (c i) := fun z => sum_nonneg fun i _ => siteInd_nonneg _ _
  have h1 := mul_le_mul (hs e.1.1) (hs e.1.2) (h0 _) zero_le_one
  refine h.trans ?_
  unfold sepSum
  simp only [sum_add_distrib, ← sum_mul_sum]
  linarith only [h1, mul_comm (∑ i, siteInd {e.1.2} (c i)) (∑ i, siteInd {e.1.1} (c i))]

/-- A failed merge raises the number of separated pairs of sites by at most `4 n`. -/
theorem sepSum_keep_univ_le (e : Edge n) (A B : Finset (Fin n)) (R : List (Finset (Fin n))) :
    sepSum (keepGateP e A B R) (fun x : Fin n => x) ≤ sepSum (A :: B :: R) (fun x : Fin n => x) + 4 * n := by
  have h1 : ∀ z : Fin n, ∑ x, siteInd {z} x = 1 := fun z => by rw [sum_siteInd, card_singleton, Nat.cast_one]
  have h := sum_le_sum fun x (_ : x ∈ (univ : Finset (Fin n))) =>
    sum_le_sum fun y (_ : y ∈ (univ : Finset (Fin n))) => sepInd_keep_le e A B R x y
  refine h.trans (le_of_eq ?_)
  unfold sepSum
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, h1]
  ring

/-! ## The gates of a layer, with the first pair last -/

/-- The gates `(c 0, c 1), (c 2, c 3), …` in reversed order. -/
def pairsRev : (m : ℕ) → (Fin m → Fin n) → List (Edge n)
  | 0, _ => []
  | 1, _ => []
  | m + 2, c => pairsRev m (fun i => c i.succ.succ) ++ if h : c 0 ≠ c 1 then [⟨(c 0, c 1), h⟩] else []

theorem pairsRev_eq_ofFn : ∀ (b m : ℕ) (hb : m / 2 = b) (c : Fin m → Fin n) (hc : Function.Injective c),
    pairsRev m c = (List.ofFn fun i : Fin b => (⟨(c ⟨2 * i.val, by omega⟩, c ⟨2 * i.val + 1, by omega⟩), fun h => by
      have := congrArg Fin.val (hc h)
      simp at this⟩ : Edge n)).reverse
  | 0, 0, _, c, _ => by rw [List.ofFn_zero, List.reverse_nil, pairsRev]
  | 0, 1, _, c, _ => by rw [List.ofFn_zero, List.reverse_nil, pairsRev]
  | 0, m + 2, hb, _, _ => absurd hb (by omega)
  | b + 1, 0, hb, _, _ => absurd hb (by omega)
  | b + 1, 1, hb, _, _ => absurd hb (by omega)
  | b + 1, m + 2, hb, c, hc => by
    have hne : c 0 ≠ c 1 := fun h => absurd (congrArg Fin.val (hc h)) (by simp)
    have hc' : Function.Injective fun i : Fin m => c i.succ.succ := fun i j h =>
      Fin.succ_injective _ (Fin.succ_injective _ (hc h))
    rw [List.ofFn_succ, List.reverse_cons, pairsRev, dite_eq_left hne,
      pairsRev_eq_ofFn b m (by omega) (fun i => c i.succ.succ) hc']
    congr 1

/-- The reversed layer of a permutation. -/
theorem matchLayer_reverse_eq_pairsRev (σ : Equiv.Perm (Fin n)) : (matchLayer σ).reverse = pairsRev n σ := by
  rw [matchLayer_eq_ofFn, pairsRev_eq_ofFn (n / 2) n rfl σ σ.injective]
  rfl

/-- The sum over all layers of a function of the gates. -/
theorem sum_matchLayer_eq (F : List (Edge n) → ℝ) :
    ∑ σ : Equiv.Perm (Fin n), F (matchLayer σ) = ∑ σ : Equiv.Perm (Fin n), F (pairsRev n σ) := by
  rw [← Equiv.sum_comp (Equiv.mulRight (revBlocks n)) fun σ : Equiv.Perm (Fin n) => F (matchLayer σ)]
  refine sum_congr rfl fun σ _ => ?_
  rw [Equiv.coe_mulRight, ← matchLayer_reverse, matchLayer_reverse_eq_pairsRev]

/-! ## The average over the first pair -/

/-- The sum over all orders of a function of the site at one position. -/
theorem sum_perm_one {m : ℕ} (f : Fin m → ℝ) (i : Fin m) :
    (m : ℝ) * ∑ π : Equiv.Perm (Fin m), f (π i) = m.factorial * ∑ k, f k := by
  have h : ∀ j, ∑ π : Equiv.Perm (Fin m), f (π j) = ∑ π : Equiv.Perm (Fin m), f (π i) := fun j => by
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) fun π : Equiv.Perm (Fin m) => f (π i)]
    refine sum_congr rfl fun π _ => ?_
    rw [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  calc (m : ℝ) * ∑ π : Equiv.Perm (Fin m), f (π i) = ∑ j : Fin m, ∑ π : Equiv.Perm (Fin m), f (π j) := by
        rw [sum_congr rfl fun j _ => h j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ π : Equiv.Perm (Fin m), ∑ j, f (π j) := sum_comm
    _ = ∑ _π : Equiv.Perm (Fin m), ∑ k, f k := sum_congr rfl fun π _ => Equiv.sum_comp π f
    _ = m.factorial * ∑ k, f k := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- `exp (u - v) ≤ 1 + 2 u - v / 2` for `u, v ∈ [0, 1]`. -/
theorem exp_sub_le_of_mem_unit {u v : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    Real.exp (u - v) ≤ 1 + 2 * u - v / 2 := by
  have h1 : Real.exp u ≤ 1 + 2 * u := by
    have h := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := u) (by rwa [abs_of_nonneg hu]))).2
    have hu2 : u ^ 2 ≤ u := by nlinarith only [hu, hu1]
    linarith only [h, hu2]
  have h2 := Rqc.exp_neg_le_one_sub_half hv hv1
  rw [sub_eq_add_neg, Real.exp_add]
  refine (mul_le_mul h1 h2 (Real.exp_pos _).le (by linarith only [hu])).trans ?_
  have h3 := mul_nonneg hu hv
  linarith only [h3, show (1 + 2 * u) * (1 - v / 2) = 1 + 2 * u - v / 2 - u * v by ring]

/-- **The first pair of a random order.** Let `d k = Σ_l D(k, l)` for a symmetric function `D ∈ [0, 1]` of two of `M`
positions that vanishes on the diagonal, with the total sum `X`. The gain from the first pair is larger than the loss of
the two positions for the other pairs. -/
theorem sum_perm_exp_le {m : ℕ} (hm : m + 2 ≤ n) (D : Fin (m + 2) → Fin (m + 2) → ℝ) (h0 : ∀ i j, 0 ≤ D i j)
    (h1 : ∀ i j, D i j ≤ 1) (hd : ∀ i, D i i = 0) {a s : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hs : s = a / (2000 * (n : ℝ) ^ 2)) :
    ∑ π : Equiv.Perm (Fin (m + 2)), Real.exp (s * m * (2 * (∑ j, D (π 0) j + ∑ j, D (π 1) j)) -
        a / 100 * D (π 0) (π 1)) ≤
      (m + 2).factorial * Real.exp (-(2 * s * ∑ i, ∑ j, D i j)) := by
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ i, ∑ j, D i j := ⟨_, rfl⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmn : (m : ℝ) + 2 ≤ n := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hsn : s * (n : ℝ) ^ 2 = a / 2000 := by
    rw [hs]
    field_simp
  have hf0 : (0 : ℝ) ≤ (m + 2).factorial := Nat.cast_nonneg _
  have hdle : ∀ i, ∑ j, D i j ≤ n := fun i => by
    calc ∑ j, D i j ≤ ∑ _j : Fin (m + 2), (1 : ℝ) := sum_le_sum fun j _ => h1 i j
      _ = m + 2 := by simp
      _ ≤ n := hmn
  have hd0 : ∀ i, 0 ≤ ∑ j, D i j := fun i => sum_nonneg fun j _ => h0 i j
  -- the linear bound for one order
  have hpt : ∀ π : Equiv.Perm (Fin (m + 2)), Real.exp (s * m * (2 * (∑ j, D (π 0) j + ∑ j, D (π 1) j)) -
      a / 100 * D (π 0) (π 1)) ≤
      1 + 4 * s * m * (∑ j, D (π 0) j) + 4 * s * m * (∑ j, D (π 1) j) - a / 200 * D (π 0) (π 1) := by
    intro π
    have hsm : 0 ≤ s * m := mul_nonneg hs0 hm0
    have hu0 : 0 ≤ s * m * (2 * (∑ j, D (π 0) j + ∑ j, D (π 1) j)) :=
      mul_nonneg hsm (mul_nonneg two_pos.le (add_nonneg (hd0 _) (hd0 _)))
    have hu1 : s * m * (2 * (∑ j, D (π 0) j + ∑ j, D (π 1) j)) ≤ 1 := by
      have e1 : 2 * (∑ j, D (π 0) j + ∑ j, D (π 1) j) ≤ 4 * n := by linarith only [hdle (π 0), hdle (π 1)]
      have e2 : s * m ≤ s * n := mul_le_mul_of_nonneg_left (by linarith only [hmn]) hs0
      have e3 := mul_le_mul e2 e1 (mul_nonneg two_pos.le (add_nonneg (hd0 _) (hd0 _))) (mul_nonneg hs0 hn0.le)
      have e4 : s * n * (4 * n) = 4 * (s * (n : ℝ) ^ 2) := by ring
      rw [e4, hsn] at e3
      linarith only [e3, ha']
    have hv0 : 0 ≤ a / 100 * D (π 0) (π 1) := mul_nonneg (by linarith only [ha]) (h0 _ _)
    have hv1 : a / 100 * D (π 0) (π 1) ≤ 1 := by
      have e := mul_le_mul_of_nonneg_left (h1 (π 0) (π 1)) (by linarith only [ha] : 0 ≤ a / 100)
      linarith only [e, ha']
    refine (exp_sub_le_of_mem_unit hu0 hu1 hv0 hv1).trans (le_of_eq ?_)
    ring
  -- the three averages
  have hne : (0 : Fin (m + 2)) ≠ 1 := fun h => absurd (congrArg Fin.val h) (by simp)
  have a0 := sum_perm_one (fun i => ∑ j, D i j) (0 : Fin (m + 2))
  have a1 := sum_perm_one (fun i => ∑ j, D i j) (1 : Fin (m + 2))
  have a2 := sum_perm_pair D hne
  have e2 : (∑ k, ∑ l, if k = l then 0 else D k l) = X := by
    rw [hX]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    by_cases hkl : k = l
    · rw [ite_eq_left hkl, ← hkl, hd]
    · rw [ite_eq_right hkl]
  rw [e2] at a2
  rw [← hX] at a0 a1
  push_cast at a0 a1 a2
  obtain ⟨S0, hS0⟩ : ∃ S0, S0 = ∑ π : Equiv.Perm (Fin (m + 2)), ∑ j, D (π 0) j := ⟨_, rfl⟩
  obtain ⟨S1, hS1⟩ : ∃ S1, S1 = ∑ π : Equiv.Perm (Fin (m + 2)), ∑ j, D (π 1) j := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S2, S2 = ∑ π : Equiv.Perm (Fin (m + 2)), D (π 0) (π 1) := ⟨_, rfl⟩
  rw [← hS0] at a0
  rw [← hS1] at a1
  rw [← hS2] at a2
  have hS00 : 0 ≤ S0 := by rw [hS0]; exact sum_nonneg fun π _ => hd0 _
  have hS10 : 0 ≤ S1 := by rw [hS1]; exact sum_nonneg fun π _ => hd0 _
  have hS20 : 0 ≤ S2 := by rw [hS2]; exact sum_nonneg fun π _ => h0 _ _
  obtain ⟨f, hf⟩ : ∃ f : ℝ, f = (m + 2).factorial := ⟨_, rfl⟩
  rw [← hf] at a0 a1 a2 hf0 ⊢
  have b0 : m * S0 ≤ f * X := by linarith only [a0, hS00]
  have b1 : m * S1 ≤ f * X := by linarith only [a1, hS10]
  have b2 : f * X ≤ (n : ℝ) ^ 2 * S2 := by
    rw [← a2]
    refine mul_le_mul_of_nonneg_right ?_ hS20
    nlinarith only [hmn, hm0]
  have b3 : 20 * s * (f * X) ≤ a / 100 * S2 := by
    have h := mul_le_mul_of_nonneg_left b2 hs0
    have e : s * ((n : ℝ) ^ 2 * S2) = a / 2000 * S2 := by rw [← hsn]; ring
    rw [e] at h
    linarith only [h]
  rw [← hX]
  calc _ ≤ ∑ π : Equiv.Perm (Fin (m + 2)), (1 + 4 * s * m * (∑ j, D (π 0) j) + 4 * s * m * (∑ j, D (π 1) j) -
        a / 200 * D (π 0) (π 1)) := sum_le_sum fun π _ => hpt π
    _ = f + 4 * s * m * S0 + 4 * s * m * S1 - a / 200 * S2 := by
        rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_const, card_univ,
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one, ← hS0, ← hS1, ← hS2, ← hf]
    _ ≤ f * (1 - 2 * s * X) := by
        have c0 := mul_le_mul_of_nonneg_left b0 hs0
        have c1 := mul_le_mul_of_nonneg_left b1 hs0
        linarith only [c0, c1, b3]
    _ ≤ f * Real.exp (-(2 * s * X)) := by
        refine mul_le_mul_of_nonneg_left ?_ hf0
        linarith only [Real.add_one_le_exp (-(2 * s * X))]

/-! ## The bound for one layer -/

/-- **One gate.** A bound for the average over the orders `ρ` of the earlier gates improves by the factor
`exp (-a / 100)` if the last gate `e` joins two different blocks. -/
theorem sum_gate_le {K : List (Edge n) → List (Finset (Fin n)) → ℝ} (hK : MergeRec K) (hn : 1 ≤ n) {a b s : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hs : s = a / (2000 * (n : ℝ) ^ 2)) {ι : Type*} [Fintype ι]
    (l : ι → List (Edge n)) {m : ℕ} {c : Fin m → Fin n} (hc : Function.Injective c) {f : ℝ} (hf : 0 ≤ f)
    (ih : ∀ P, ValidP P → ∑ ρ, K (l ρ) P ≤ f * Real.exp (b + a * crossPot P - s * m * sepSum P c)) (e : Edge n)
    {P : List (Finset (Fin n))} (hP : ValidP P) :
    ∑ ρ, K (l ρ ++ [e]) P ≤
      f * Real.exp (b + a * crossPot P - s * m * sepSum P c - a / 100 * sepInd P e.1.1 e.1.2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨A, hA, h₁⟩ := hP.2 e.1.1
  obtain ⟨B, hB, h₂⟩ := hP.2 e.1.2
  by_cases hAB : A = B
  · subst hAB
    rw [sepInd_eq_zero hA h₁ h₂, mul_zero, sub_zero]
    exact (sum_le_sum fun ρ _ => hK.inside _ P e A hP hA h₁ h₂).trans (ih P hP)
  have hperm : P.Perm (A :: B :: (P.erase A).erase B) :=
    (List.perm_cons_erase hA).trans
      ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hAB)).2 hB)).cons A)
  generalize (P.erase A).erase B = R at hperm
  have hP' := hP.perm hperm
  rw [sum_congr rfl fun ρ _ => hK.perm (l ρ ++ [e]) _ _ hP hperm, crossPot_perm hperm, sepSum_perm hperm,
    sepInd_perm hperm]
  have hI := mul_le_mul_of_nonneg_left (sepInd_le_one (A :: B :: R) e.1.1 e.1.2) (by linarith only [ha] : 0 ≤ a / 100)
  have hm := exp_potPhi_merge_le hP' h₁ h₂ ha ha'
  obtain ⟨hp0, hp1⟩ := mergeP_mem A.card B.card
  have hmn : (m : ℝ) ≤ n := by
    have h := Fintype.card_le_of_injective c hc
    rw [Fintype.card_fin, Fintype.card_fin] at h
    exact_mod_cast h
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hsn : s * n = a / 2000 / n := by
    rw [hs]
    field_simp
  have hsm : s * m ≤ a / 400 / n := by
    have h1 := mul_le_mul_of_nonneg_left hmn hs0
    have h2 : a / 2000 / n ≤ a / 400 / n := div_le_div_of_nonneg_right (by linarith only [ha]) hn0.le
    linarith only [h1, h2, hsn]
  have hsm0 : 0 ≤ s * m := mul_nonneg hs0 (Nat.cast_nonneg m)
  have hsm2 : s * m * 2 ≤ a / 200 := by
    have h1 : a / 400 / n ≤ a / 400 := div_le_self (by linarith only [ha]) (by exact_mod_cast hn)
    linarith only [hsm, h1]
  -- the two new partitions
  obtain ⟨G, hG⟩ : ∃ G, G = b + a / 400 / n * sepSum (A :: B :: R) (fun x : Fin n => x) -
      s * m * sepSum (A :: B :: R) c := ⟨_, rfl⟩
  have hpot : ∀ Q : List (Finset (Fin n)), a * crossPot Q = a * potPhi Q +
      a / 400 / n * sepSum Q (fun x : Fin n => x) := fun Q => by
    unfold crossPot sepRho
    ring
  have k1 : ∑ ρ, K (l ρ) ((A ∪ B) :: R) ≤ f * (Real.exp (G + a / 66) * Real.exp (a * potPhi ((A ∪ B) :: R))) := by
    refine (ih _ hP'.merge).trans (mul_le_mul_of_nonneg_left ?_ hf)
    rw [← Real.exp_add, hpot]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_left (sepSum_le_merge hP' hc) hsm0
    have h2 := sepSum_merge_univ hP'
    have h3 : 0 ≤ 2 * ((A.card : ℝ) * B.card) := by positivity
    have h4 := mul_le_mul_of_nonneg_right hsm h3
    rw [hG, h2]
    linarith only [h1, h4, ha]
  have k2 : ∑ ρ, K (l ρ) (keepGateP e A B R) ≤
      f * (Real.exp (G + a / 66) * Real.exp (a * potPhi (keepGateP e A B R))) := by
    refine (ih _ (hP'.keepGate h₁ h₂)).trans (mul_le_mul_of_nonneg_left ?_ hf)
    rw [← Real.exp_add, hpot]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_left (sepSum_le_keep (e := e) hP' hc) hsm0
    have h2 := mul_le_mul_of_nonneg_left (sepSum_keep_univ_le e A B R) (by positivity : 0 ≤ a / 400 / n)
    have h3 : a / 400 / n * (4 * n) = a / 100 := by
      calc a / 400 / n * (4 * n) = a / 100 * ((n : ℝ) / n) := by ring
        _ = a / 100 := by rw [div_self hn0.ne', mul_one]
    rw [mul_add, h3] at h2
    rw [hG]
    linarith only [h1, h2, hsm2, ha]
  have hp1' : 0 ≤ 1 - mergeP A.card B.card := sub_nonneg.2 hp1
  have hE := (Real.exp_pos (G + a / 66)).le
  calc ∑ ρ, K (l ρ ++ [e]) (A :: B :: R)
      ≤ ∑ ρ, (mergeP A.card B.card * K (l ρ) ((A ∪ B) :: R) +
          (1 - mergeP A.card B.card) * K (l ρ) (keepGateP e A B R)) :=
        sum_le_sum fun ρ _ => hK.merge _ e A B R hP' h₁ h₂
    _ = mergeP A.card B.card * ∑ ρ, K (l ρ) ((A ∪ B) :: R) +
          (1 - mergeP A.card B.card) * ∑ ρ, K (l ρ) (keepGateP e A B R) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ mergeP A.card B.card * (f * (Real.exp (G + a / 66) * Real.exp (a * potPhi ((A ∪ B) :: R)))) +
          (1 - mergeP A.card B.card) *
            (f * (Real.exp (G + a / 66) * Real.exp (a * potPhi (keepGateP e A B R)))) :=
        add_le_add (mul_le_mul_of_nonneg_left k1 hp0) (mul_le_mul_of_nonneg_left k2 hp1')
    _ = f * (Real.exp (G + a / 66) * (mergeP A.card B.card * Real.exp (a * potPhi ((A ∪ B) :: R)) +
          (1 - mergeP A.card B.card) * Real.exp (a * potPhi (keepGateP e A B R)))) := by ring
    _ ≤ f * (Real.exp (G + a / 66) * Real.exp (a * potPhi (A :: B :: R) - a / 29)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hE) hf
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hf
        rw [← Real.exp_add, hpot]
        refine Real.exp_le_exp.2 ?_
        rw [hG]
        linarith only [hI, ha]

/-- The number of separated pairs without the first two positions. -/
theorem sepSum_tail_ge {P : List (Finset (Fin n))} {m : ℕ} (c : Fin (m + 2) → Fin n) (π : Equiv.Perm (Fin (m + 2))) :
    sepSum P c - 2 * (∑ j, sepInd P (c (π 0)) (c j) + ∑ j, sepInd P (c (π 1)) (c j)) ≤
      sepSum P fun i : Fin m => c (π i.succ.succ) := by
  obtain ⟨g, hg⟩ : ∃ g : Fin (m + 2) → Fin (m + 2) → ℝ, g = fun i j => sepInd P (c (π i)) (c (π j)) := ⟨_, rfl⟩
  have hsymm : ∀ i j, g i j = g j i := fun i j => by rw [hg]; exact sepInd_symm P _ _
  have hnn : ∀ i j, 0 ≤ g i j := fun i j => by rw [hg]; exact sepInd_nonneg P _ _
  have hrow : ∀ i, ∑ j, sepInd P (c (π i)) (c j) = ∑ j, g i j := fun i => by
    rw [hg]
    exact (Equiv.sum_comp π fun j => sepInd P (c (π i)) (c j)).symm
  have htot : sepSum P c = ∑ i, ∑ j, g i j := by
    unfold sepSum
    rw [← Equiv.sum_comp π fun i => ∑ j, sepInd P (c i) (c j)]
    exact sum_congr rfl fun i _ => hrow i
  have split : ∀ f : Fin (m + 2) → ℝ, ∑ i, f i = f 0 + (f 1 + ∑ i : Fin m, f i.succ.succ) := fun f => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    rfl
  have htail : (sepSum P fun i : Fin m => c (π i.succ.succ)) = ∑ i : Fin m, ∑ j : Fin m, g i.succ.succ j.succ.succ := by
    rw [hg]
    rfl
  rw [hrow, hrow, htot, htail, split fun i => ∑ j, g i j]
  have h1 : ∑ i : Fin m, ∑ j, g i.succ.succ j = ∑ i : Fin m, g 0 i.succ.succ + (∑ i : Fin m, g 1 i.succ.succ +
      ∑ i : Fin m, ∑ j : Fin m, g i.succ.succ j.succ.succ) := by
    rw [sum_congr rfl fun (i : Fin m) _ => split fun j => g i.succ.succ j, sum_add_distrib, sum_add_distrib,
      sum_congr rfl fun (i : Fin m) _ => hsymm i.succ.succ 0, sum_congr rfl fun (i : Fin m) _ => hsymm i.succ.succ 1]
  rw [h1, split fun j => g 0 j, split fun j => g 1 j]
  linarith only [hnn 0 0, hnn 0 1, hnn 1 0, hnn 1 1]

/-- **The merge recursion for a random matching.** If `K l P ≤ exp (b + a crossPot P)` for all partitions, then after
the gates on a random order of the sites `c 0, …, c (m - 1)` the average is smaller by the factor `exp (-a m X / (2000
n²))`, where `X` is the number of separated pairs among these sites. -/
theorem sum_perm_pairsRev_le {K : List (Edge n) → List (Finset (Fin n)) → ℝ} (hK : MergeRec K) (hn : 1 ≤ n) {a b s : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hs : s = a / (2000 * (n : ℝ) ^ 2)) (l : List (Edge n))
    (hl : ∀ P, ValidP P → K l P ≤ Real.exp (b + a * crossPot P)) :
    ∀ (m : ℕ) (c : Fin m → Fin n), Function.Injective c → ∀ P, ValidP P →
      ∑ σ : Equiv.Perm (Fin m), K (l ++ pairsRev m (c ∘ σ)) P ≤
        m.factorial * Real.exp (b + a * crossPot P - s * m * sepSum P c)
  | 0, c, _, P, hP => by
    have h : ∑ σ : Equiv.Perm (Fin 0), K (l ++ pairsRev 0 (c ∘ σ)) P = (Nat.factorial 0 : ℝ) * K l P := by
      rw [sum_congr rfl fun σ _ => by rw [pairsRev, List.append_nil], sum_const, card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]
    rw [h, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left (hl P hP) (Nat.cast_nonneg _)
  | 1, c, _, P, hP => by
    have h : ∑ σ : Equiv.Perm (Fin 1), K (l ++ pairsRev 1 (c ∘ σ)) P = (Nat.factorial 1 : ℝ) * K l P := by
      rw [sum_congr rfl fun σ _ => by rw [pairsRev, List.append_nil], sum_const, card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]
    have h0 : sepSum P c = 0 := by
      unfold sepSum
      rw [Fin.sum_univ_one, Fin.sum_univ_one, sepInd_self hP]
    rw [h, h0, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (hl P hP) (Nat.cast_nonneg _)
  | m + 2, c, hc, P, hP => by
    obtain ⟨ext, e0, e1, e2⟩ := Rqc.exists_tailPerm m
    have hmn : m + 2 ≤ n := by
      have h := Fintype.card_le_of_injective c hc
      rwa [Fintype.card_fin, Fintype.card_fin] at h
    have hs0 : 0 ≤ s := by rw [hs]; positivity
    have hsm0 : 0 ≤ s * m := mul_nonneg hs0 (Nat.cast_nonneg m)
    have hf0 : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    -- a fixed first pair
    have h2 : ∀ π : Equiv.Perm (Fin (m + 2)),
        ∑ ρ : Equiv.Perm (Fin m), K (l ++ pairsRev (m + 2) (c ∘ (π * ext ρ : Equiv.Perm _))) P ≤
          m.factorial * (Real.exp (b + a * crossPot P - s * m * sepSum P c) *
            Real.exp (s * m * (2 * (∑ j, sepInd P (c (π 0)) (c j) + ∑ j, sepInd P (c (π 1)) (c j))) -
              a / 100 * sepInd P (c (π 0)) (c (π 1)))) := by
      intro π
      have hne : c (π 0) ≠ c (π 1) := fun h => absurd (congrArg Fin.val (π.injective (hc h))) (by simp)
      have hc' : Function.Injective fun i : Fin m => c (π i.succ.succ) := fun i j h =>
        Fin.succ_injective _ (Fin.succ_injective _ (π.injective (hc h)))
      have hlist : ∀ ρ : Equiv.Perm (Fin m), l ++ pairsRev (m + 2) (c ∘ (π * ext ρ : Equiv.Perm _)) =
          (l ++ pairsRev m ((fun i : Fin m => c (π i.succ.succ)) ∘ ρ)) ++ [⟨(c (π 0), c (π 1)), hne⟩] := by
        intro ρ
        have t0 : (c ∘ (π * ext ρ : Equiv.Perm _)) 0 = c (π 0) := congrArg (fun z => c (π z)) (e0 ρ)
        have t1 : (c ∘ (π * ext ρ : Equiv.Perm _)) 1 = c (π 1) := congrArg (fun z => c (π z)) (e1 ρ)
        have t2 : (fun i : Fin m => (c ∘ (π * ext ρ : Equiv.Perm _)) i.succ.succ) =
            (fun i : Fin m => c (π i.succ.succ)) ∘ ρ := funext fun i => congrArg (fun z => c (π z)) (e2 ρ i)
        have hne' : (c ∘ (π * ext ρ : Equiv.Perm _)) 0 ≠ (c ∘ (π * ext ρ : Equiv.Perm _)) 1 := by
          rw [t0, t1]
          exact hne
        have t3 : (⟨((c ∘ (π * ext ρ : Equiv.Perm _)) 0, (c ∘ (π * ext ρ : Equiv.Perm _)) 1), hne'⟩ : Edge n) =
            ⟨(c (π 0), c (π 1)), hne⟩ := Subtype.ext (Prod.ext t0 t1)
        rw [pairsRev, dite_eq_left hne', t2, t3, List.append_assoc]
      rw [sum_congr rfl fun ρ _ => by rw [hlist ρ]]
      have h3 := sum_gate_le hK hn ha ha' hs
        (fun ρ : Equiv.Perm (Fin m) => l ++ pairsRev m ((fun i : Fin m => c (π i.succ.succ)) ∘ ρ)) hc' hf0.le
        (fun Q hQ => sum_perm_pairsRev_le hK hn ha ha' hs l hl m _ hc' Q hQ) ⟨(c (π 0), c (π 1)), hne⟩ hP
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ hf0.le)
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h4 := mul_le_mul_of_nonneg_left (sepSum_tail_ge (P := P) c π) hsm0
      show b + a * crossPot P - s * m * (sepSum P fun i : Fin m => c (π i.succ.succ)) -
        a / 100 * sepInd P (c (π 0)) (c (π 1)) ≤ _
      linarith only [h4]
    -- the average over the first pair
    have h4 := (Rqc.factorial_mul_sum_perm
      (fun π : Equiv.Perm (Fin (m + 2)) => K (l ++ pairsRev (m + 2) (c ∘ π)) P) ext).le.trans
      (sum_le_sum fun π _ => h2 π)
    have h5 := sum_perm_exp_le hmn (fun i j => sepInd P (c i) (c j)) (fun _ _ => sepInd_nonneg _ _ _)
      (fun _ _ => sepInd_le_one _ _ _) (fun _ => sepInd_self hP _) ha ha' hs
    rw [← mul_sum, ← mul_sum] at h4
    have h6 := le_of_mul_le_mul_left h4 hf0
    refine h6.trans ((mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le).trans (le_of_eq ?_))
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    unfold sepSum
    push_cast
    ring

/-! ## The averaged layer -/

/-- **One more random matching.** Let `Y_s` be the output of `s` random matchings. If `‖E_P Y_s‖² ≤ exp (b + a crossPot
P) N` for all partitions, then `‖E_P Y_{s+1}‖² ≤ exp (b + a crossPot P - a sepRho P / 2000) N`. -/
theorem hsN_partCE_matchOut_succ_le (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q) (hn : 1 ≤ n)
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (s : ℕ) {a b N : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hN : 0 < N)
    (h : ∀ P, ValidP P → hsN (partCE t α P (matchOut t 0 α n s Y)) ≤ Real.exp (b + a * crossPot P) * N)
    {P : List (Finset (Fin n))} (hP : ValidP P) :
    hsN (partCE t α P (matchOut t 0 α n (s + 1) Y)) ≤ Real.exp (b + a * crossPot P - a / 2000 * sepRho P) * N := by
  obtain ⟨V, hV⟩ : ∃ V, V = matchOut t 0 α n s Y := ⟨_, rfl⟩
  rw [← hV] at h
  have hK := (mergeRec_procK t α hq V).affine (inv_nonneg.2 hN.le) 0
  have hl : ∀ Q, ValidP Q → N⁻¹ * procK t α V [] Q + 0 ≤ Real.exp (b + a * crossPot Q) := by
    intro Q hQ
    rw [add_zero, inv_mul_le_iff₀ hN, mul_comm N]
    have h1 := h Q hQ
    have h2 : procK t α V [] Q = hsN (partCE t α Q V) := by
      unfold procK
      rw [chanList_nil]
    rwa [h2]
  have h1 := sum_perm_pairsRev_le hK hn ha ha' rfl [] hl n (fun x => x) (fun _ _ h => h) P hP
  have h2 : ∑ σ : Equiv.Perm (Fin n), (N⁻¹ * procK t α V ([] ++ pairsRev n ((fun x : Fin n => x) ∘ σ)) P + 0) =
      N⁻¹ * ∑ σ : Equiv.Perm (Fin n), procK t α V (matchLayer σ) P := by
    rw [sum_matchLayer_eq fun S => procK t α V S P, mul_sum]
    exact sum_congr rfl fun σ _ => add_zero _
  rw [h2, inv_mul_le_iff₀ hN] at h1
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h3 : hsN (partCE t α P (matchOut t 0 α n (s + 1) Y)) ≤
      (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), procK t α V (matchLayer σ) P := by
    rw [matchOut_succ, ← hV]
    refine (hsN_map_layerAvg_le t α (partCE t α P) V).trans (le_of_eq ?_)
    show ∑ σ : Equiv.Perm (Fin n), 1 / (n.factorial : ℝ) * hsN (partCE t α P (chanList t 0 α (matchLayer σ) V)) = _
    rw [← mul_sum, one_div]
    rfl
  refine h3.trans ((inv_mul_le_iff₀ hfac).2 (h1.trans (le_of_eq ?_)))
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have e : a / (2000 * (n : ℝ) ^ 2) * n * sepSum P (fun x : Fin n => x) = a / 2000 * sepRho P := by
    unfold sepRho
    field_simp
  rw [e]
  ring

end StrongKDesign

end
