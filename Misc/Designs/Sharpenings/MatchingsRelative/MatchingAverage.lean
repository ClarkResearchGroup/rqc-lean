import Designs.LowerBounds.SharpTwoDesign.MatchingMoments

/-!
# Averages of products over the pairs of a random perfect matching

Give a pair of sites the weight `Z`, `g` or `1` if two, one or none of its sites lie in a set `A`. The average over a
uniformly random perfect matching of the product of these weights depends only on `w = |A|`; call it `F w`. Then
`F 0 = 1` and `(n - w) F(w + 1) = g (n - 2 w) F(w) + w Z F(w - 1)`.

## Main results

* `permAvg_prod_pairWt_le`: `F |A| ≤ B ^ |A|` under a one-step condition on `g`, `Z`, `B`.
* `permAvg_pow_cnt_le`: a set with more than `r₀` sites inside and outside is crossed by many pairs: the mean of
  `x ^ (number of crossings)` is at most `(9 / 10) ^ r₀` for `x ≤ 8 / 9`.
-/

open Finset

noncomputable section

namespace StrongDesign

open StrongKDesign
open SharpLower (sum_halves)

variable {n : ℕ}

/-- The weight of a gate: `Z`, `g` or `1` if two, one or none of its sites lie in `A`. -/
def pairWt (g Z : ℝ) (A : Finset (Fin n)) (e : Edge n) : ℝ :=
  if e.1.1 ∈ A then if e.1.2 ∈ A then Z else g else if e.1.2 ∈ A then g else 1

/-! ## The product over the pairs -/

/-- `pairWt` for two sites. -/
private def ptWt (g Z : ℝ) (A : Finset (Fin n)) (x y : Fin n) : ℝ :=
  if x ∈ A then if y ∈ A then Z else g else if y ∈ A then g else 1

/-- The product of the weights over the pairs of a matching. -/
private def layerWt (g Z : ℝ) (v : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : ℝ :=
  ∏ i : Fin (n / 2), ptWt g Z A (ptA v i) (ptB v i)

private theorem prod_map_pairWt (g Z : ℝ) (v : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    ((matchLayer v).map (pairWt g Z A)).prod = layerWt g Z v A := by
  unfold layerWt matchLayer
  rw [Fin.prod_univ_def, List.map_map]
  rfl

private theorem pow_cnt_eq (x : ℝ) (v : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    x ^ cnt A (matchLayer v) = layerWt x 1 v A := by
  unfold layerWt
  rw [cnt_matchLayer, ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i _ => ?_
  by_cases h1 : ptA v i ∈ A <;> by_cases h2 : ptB v i ∈ A <;> simp [ptWt, h1, h2]

private theorem ptWt_congr (g Z : ℝ) {A A' : Finset (Fin n)} {x y x' y' : Fin n} (h1 : x ∈ A ↔ x' ∈ A')
    (h2 : y ∈ A ↔ y' ∈ A') : ptWt g Z A x y = ptWt g Z A' x' y' := by
  by_cases h3 : x' ∈ A' <;> by_cases h4 : y' ∈ A' <;> simp only [ptWt, h1, h2, h3, h4, ↓reduceIte]

private theorem image_ne (v : Equiv.Perm (Fin n)) {x y : ℕ} (hx : x < n) (hy : y < n) (h : x ≠ y) :
    v ⟨x, hx⟩ ≠ v ⟨y, hy⟩ := fun e => h (congrArg Fin.val (v.injective e))

/-- The factors of the other pairs do not see the two sites of the `i`-th pair. -/
private theorem exists_layerWt_eq (g Z : ℝ) (v : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (i : Fin (n / 2)) :
    ∃ r : ℝ, ∀ A' : Finset (Fin n), (∀ x, x ≠ ptA v i → x ≠ ptB v i → (x ∈ A' ↔ x ∈ A)) →
      layerWt g Z v A' = ptWt g Z A' (ptA v i) (ptB v i) * r := by
  refine ⟨∏ j ∈ univ.erase i, ptWt g Z A (ptA v j) (ptB v j), fun A' h => ?_⟩
  refine (mul_prod_erase univ (fun j => ptWt g Z A' (ptA v j) (ptB v j)) (mem_univ i)).symm.trans
    (congrArg₂ (· * ·) rfl (prod_congr rfl fun j hj => ?_))
  have hji : j.val ≠ i.val := fun e => ne_of_mem_erase hj (Fin.ext e)
  have h1 : ptA v j ≠ ptA v i := image_ne v (by omega) (by omega) (by omega)
  have h2 : ptA v j ≠ ptB v i := image_ne v (by omega) (by omega) (by omega)
  have h3 : ptB v j ≠ ptA v i := image_ne v (by omega) (by omega) (by omega)
  have h4 : ptB v j ≠ ptB v i := image_ne v (by omega) (by omega) (by omega)
  exact ptWt_congr g Z (h _ h1 h2) (h _ h3 h4)

/-! ## The recursion -/

private theorem sum_eq_of_pairs (hn : Even n) (v : Equiv.Perm (Fin n)) (F K : Fin n → ℝ)
    (h : ∀ i, F (ptA v i) + F (ptB v i) = K (ptA v i) + K (ptB v i)) : ∑ x, F x = ∑ x, K x :=
  (Equiv.sum_comp v F).symm.trans ((sum_halves hn fun x => F (v x)).trans
    ((sum_congr rfl fun i _ => h i).trans ((sum_halves hn fun x => K (v x)).symm.trans (Equiv.sum_comp v K))))

/-- For every matching: adding or removing one site. Each pair contributes the same to both sides. -/
private theorem sum_layerWt (hn : Even n) (g Z : ℝ) (v : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    ∑ x, (if x ∈ A then -Z * layerWt g Z v (A.erase x) else layerWt g Z v (insert x A)) =
      ∑ x, if x ∈ A then -g * layerWt g Z v A else g * layerWt g Z v A := by
  refine sum_eq_of_pairs hn v _ _ fun i => ?_
  obtain ⟨r, hr⟩ := exists_layerWt_eq g Z v A i
  have hab : ptA v i ≠ ptB v i := image_ne v (by omega) (by omega) (by omega)
  have e0 := hr A fun _ _ _ => Iff.rfl
  have e1 : layerWt g Z v (insert (ptA v i) A) = (if ptB v i ∈ A then Z else g) * r := by
    rw [hr (insert (ptA v i) A) fun x h1 _ => mem_insert.trans (or_iff_right h1)]
    simp [ptWt, hab.symm]
  have e2 : layerWt g Z v (insert (ptB v i) A) = (if ptA v i ∈ A then Z else g) * r := by
    rw [hr (insert (ptB v i) A) fun x _ h2 => mem_insert.trans (or_iff_right h2)]
    simp [ptWt, hab]
  have e3 : layerWt g Z v (A.erase (ptA v i)) = (if ptB v i ∈ A then g else 1) * r := by
    rw [hr (A.erase (ptA v i)) fun x h1 _ => mem_erase.trans (and_iff_right h1)]
    simp [ptWt, hab.symm]
  have e4 : layerWt g Z v (A.erase (ptB v i)) = (if ptA v i ∈ A then g else 1) * r := by
    rw [hr (A.erase (ptB v i)) fun x _ h2 => mem_erase.trans (and_iff_right h2)]
    simp [ptWt, hab]
  by_cases ha : ptA v i ∈ A <;> by_cases hb : ptB v i ∈ A <;>
    simp only [ha, hb, e0, e1, e2, e3, e4, ptWt, ↓reduceIte] <;> ring

/-- The average of `layerWt` over the sets of `w` sites. -/
private def wtAvg (n : ℕ) (g Z : ℝ) (w : ℕ) : ℝ := setAvg n w (layerWt g Z 1)

private theorem permAvg_layerWt (g Z : ℝ) (A : Finset (Fin n)) :
    permAvg n (fun v => layerWt g Z v A) = wtAvg n g Z A.card := by
  have h1 : ∀ v : Equiv.Perm (Fin n), layerWt g Z v A = layerWt g Z 1 (A.map v.symm.toEmbedding) := by
    intro v
    have hm : ∀ x, v x ∈ A ↔ x ∈ A.map v.symm.toEmbedding := by
      intro x
      rw [mem_map_equiv, Equiv.symm_symm]
    unfold layerWt
    exact prod_congr rfl fun i _ => ptWt_congr g Z (hm ⟨2 * i.val, by omega⟩) (hm ⟨2 * i.val + 1, by omega⟩)
  have h2 : permAvg n (fun v => layerWt g Z 1 (A.map v.symm.toEmbedding)) =
      permAvg n fun v => layerWt g Z 1 (A.map v.toEmbedding) := by
    unfold permAvg
    congr 1
    exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) fun v => layerWt g Z 1 (A.map v.toEmbedding)
  exact (congrArg (permAvg n) (funext h1)).trans (h2.trans (permAvg_map_eq_setAvg A (layerWt g Z 1)))

private theorem sum_ite_card (A : Finset (Fin n)) (a b : ℝ) :
    ∑ x, (if x ∈ A then a else b) = A.card * a + ((n : ℝ) - A.card) * b := by
  have h1 : ∑ x, (if x ∈ A then (1 : ℝ) else 0) = A.card := by simp
  have h2 : ∀ x, (if x ∈ A then a else b) = b + (if x ∈ A then (1 : ℝ) else 0) * (a - b) := by
    intro x
    split_ifs <;> ring
  rw [sum_congr rfl fun x _ => h2 x, sum_add_distrib, ← sum_mul, h1, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

private theorem wtAvg_rec (hn : Even n) (g Z : ℝ) {w : ℕ} (hw : w ≤ n) :
    ((n : ℝ) - w) * wtAvg n g Z (w + 1) =
      g * (n - 2 * w) * wtAvg n g Z w + w * (Z * wtAvg n g Z (w - 1)) := by
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := w)
    (by rwa [card_univ, Fintype.card_fin])
  have h1 : ∀ x, permAvg n (fun v => if x ∈ A then -Z * layerWt g Z v (A.erase x) else layerWt g Z v (insert x A)) =
      if x ∈ A then -Z * wtAvg n g Z (w - 1) else wtAvg n g Z (w + 1) := by
    intro x
    by_cases hx : x ∈ A
    · simp only [hx, ↓reduceIte]
      rw [permAvg_const_mul, permAvg_layerWt, card_erase_of_mem hx, hA]
    · simp only [hx, ↓reduceIte]
      rw [permAvg_layerWt, card_insert_of_notMem hx, hA]
  have h2 : ∀ x, permAvg n (fun v => if x ∈ A then -g * layerWt g Z v A else g * layerWt g Z v A) =
      if x ∈ A then -g * wtAvg n g Z w else g * wtAvg n g Z w := by
    intro x
    by_cases hx : x ∈ A <;> simp only [hx, ↓reduceIte] <;> rw [permAvg_const_mul, permAvg_layerWt, hA]
  have h3 := congrArg (permAvg n) (funext fun v => sum_layerWt hn g Z v A)
  rw [permAvg_sum, permAvg_sum, sum_congr rfl fun x _ => h1 x, sum_congr rfl fun x _ => h2 x, sum_ite_card,
    sum_ite_card, hA] at h3
  linear_combination h3

private theorem wtAvg_zero (g Z : ℝ) : wtAvg n g Z 0 = 1 := by
  have h := permAvg_layerWt (n := n) g Z ∅
  have e : (fun v : Equiv.Perm (Fin n) => layerWt g Z v ∅) = fun _ => 1 :=
    funext fun v => by simp [layerWt, ptWt]
  rw [e, permAvg_const, card_empty] at h
  exact h.symm

/-! ## Bounds -/

/-- One step of the recursion. -/
private theorem recStep_le {N u g Z a B P F₀ F₁ F₂ : ℝ} (hg : 0 ≤ g) (hZ : 0 ≤ Z) (hu : 0 < u) (huN : 2 * u ≤ N)
    (hau : u ≤ a * (N - u)) (hP : 0 ≤ P) (hgZ : g * B ≤ Z) (h : (1 - a) * (g * B) + a * Z ≤ B ^ 2) (h0 : F₀ ≤ P)
    (h1 : F₁ ≤ P * B) (hr : (N - u) * F₂ = g * (N - 2 * u) * F₁ + u * (Z * F₀)) : F₂ ≤ P * B ^ 2 := by
  have hN : 0 < N - u := by linarith only [hu, huN]
  have s1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hg (sub_nonneg.2 huN))
  have s2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0 hZ) hu.le
  have s3 := mul_le_mul_of_nonneg_right hau (sub_nonneg.2 hgZ)
  have s4 := mul_le_mul_of_nonneg_left h hN.le
  have s5 : g * (N - 2 * u) * B + u * Z ≤ (N - u) * B ^ 2 := by linarith only [s3, s4]
  have s6 := mul_le_mul_of_nonneg_left s5 hP
  refine le_of_mul_le_mul_left ?_ hN
  linarith only [hr, s1, s2, s6]

private theorem wtAvg_le (hn : Even n) {g Z a B : ℝ} (hg : 0 ≤ g) (hZ : 0 ≤ Z) (hB : 0 ≤ B) (hgB : g ≤ B)
    (hgZ : g * B ≤ Z) (h : (1 - a) * (g * B) + a * Z ≤ B ^ 2) {K : ℕ} (hK : 2 * K ≤ n)
    (ha : ∀ w < K, (w : ℝ) ≤ a * (n - w)) {w : ℕ} (hw : w ≤ K) : wtAvg n g Z w ≤ B ^ w := by
  have key : ∀ w, w + 1 ≤ K → wtAvg n g Z w ≤ B ^ w ∧ wtAvg n g Z (w + 1) ≤ B ^ (w + 1) := by
    intro w
    induction w with
    | zero =>
      intro h1
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have h2 := wtAvg_rec hn g Z (Nat.zero_le n)
      rw [wtAvg_zero, Nat.cast_zero] at h2
      have h3 : (n : ℝ) * wtAvg n g Z (0 + 1) = n * g := by linear_combination h2
      have h4 : wtAvg n g Z (0 + 1) = g := mul_left_cancel₀ hn0 h3
      refine ⟨((wtAvg_zero g Z).trans (pow_zero B).symm).le, ?_⟩
      rw [h4, zero_add, pow_one]
      exact hgB
    | succ w ih =>
      intro h1
      obtain ⟨i1, i2⟩ := ih (by omega)
      have h2 := wtAvg_rec hn g Z (w := w + 1) (by omega)
      rw [Nat.add_sub_cancel] at h2
      have h3 : 2 * ((w + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * (w + 1) ≤ n)
      have h4 : (0 : ℝ) < ((w + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos w)
      exact ⟨i2, (recStep_le hg hZ h4 h3 (ha (w + 1) (by omega)) (pow_nonneg hB w) hgZ h i1
        (i2.trans_eq (pow_succ B w)) h2).trans_eq (by ring)⟩
  cases w with
  | zero => exact ((wtAvg_zero g Z).trans (pow_zero B).symm).le
  | succ w => exact (key w hw).2

/-- The average of the product of the weights over a random perfect matching. -/
theorem permAvg_prod_pairWt_le (hn : Even n) {g Z a B : ℝ} (hg : 0 ≤ g) (hZ : 0 ≤ Z) (hB : 0 ≤ B) (hgB : g ≤ B)
    (hgZ : g * B ≤ Z) (h : (1 - a) * (g * B) + a * Z ≤ B ^ 2) (A : Finset (Fin n)) (hA : 2 * A.card ≤ n)
    (ha : ∀ w < A.card, (w : ℝ) ≤ a * (n - w)) :
    permAvg n (fun v => ((matchLayer v).map (pairWt g Z A)).prod) ≤ B ^ A.card := by
  have e := (congrArg (permAvg n) (funext fun v => prod_map_pairWt g Z v A)).trans (permAvg_layerWt g Z A)
  exact e.trans_le (wtAvg_le hn hg hZ hB hgB hgZ h hA ha le_rfl)

/-- The same gates cross a set and its complement. -/
theorem cnt_compl_eq (A : Finset (Fin n)) (S : List (Edge n)) : cnt Aᶜ S = cnt A S := by
  unfold cnt
  refine List.countP_congr fun e _ => ?_
  by_cases h1 : e.1.1 ∈ A <;> by_cases h2 : e.1.2 ∈ A <;> simp [h1, h2]

/-- Many pairs of a random perfect matching cross a set with more than `r₀` sites inside and outside. -/
theorem permAvg_pow_cnt_le (hn : Even n) {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 8 / 9) {r₀ : ℕ} (hr : 21 * r₀ ≤ n)
    (A : Finset (Fin n)) (h1 : r₀ < A.card) (h2 : A.card + r₀ < n) :
    permAvg n (fun v => x ^ cnt A (matchLayer v)) ≤ (9 / 10) ^ r₀ := by
  -- up to `r₀ + 1` sites
  have base : 2 * (r₀ + 1) ≤ n → ∀ w ≤ r₀ + 1, wtAvg n x 1 w ≤ (9 / 10) ^ w := by
    intro hK w hw
    refine wtAvg_le hn (a := 1 / 20) h0 zero_le_one (by norm_num) (by linarith only [hx]) (by linarith only [hx]) ?_ hK
      (fun u hu => ?_) hw
    · have e : ((9 : ℝ) / 10) ^ 2 = 81 / 100 := by norm_num
      rw [e]
      linarith only [hx]
    · have h3 : (21 : ℝ) * u ≤ n := by exact_mod_cast (by omega : 21 * u ≤ n)
      linarith only [h3]
  -- more sites do not increase the average
  have step : ∀ j, 2 * (r₀ + j + 1) ≤ n →
      wtAvg n x 1 (r₀ + j) ≤ (9 / 10) ^ r₀ ∧ wtAvg n x 1 (r₀ + j + 1) ≤ (9 / 10) ^ r₀ := by
    intro j
    induction j with
    | zero =>
      intro hj
      exact ⟨base hj r₀ (Nat.le_succ r₀), (base hj (r₀ + 1) le_rfl).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ r₀))⟩
    | succ j ih =>
      intro hj
      obtain ⟨i1, i2⟩ := ih (by omega)
      have h3 := wtAvg_rec hn x 1 (w := r₀ + j + 1) (by omega)
      rw [Nat.add_sub_cancel] at h3
      have h4 : 2 * ((r₀ + j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * (r₀ + j + 1) ≤ n)
      have h5 : (0 : ℝ) < ((r₀ + j + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos _)
      have h6 := recStep_le (a := 1) (B := 1) h0 zero_le_one h5 h4 (by linarith only [h4]) (by positivity)
        (by linarith only [hx]) (by norm_num) i1 (i2.trans_eq (mul_one _).symm) h3
      exact ⟨i2, h6.trans_eq (by rw [one_pow, mul_one])⟩
  have key : ∀ w, r₀ < w → 2 * w ≤ n → wtAvg n x 1 w ≤ (9 / 10) ^ r₀ := by
    intro w h3 h4
    obtain ⟨j, rfl⟩ : ∃ j, w = r₀ + j + 1 := ⟨w - r₀ - 1, by omega⟩
    exact (step j h4).2
  have e : ∀ A' : Finset (Fin n), permAvg n (fun v => x ^ cnt A' (matchLayer v)) = wtAvg n x 1 A'.card := fun A' =>
    (congrArg (permAvg n) (funext fun v => pow_cnt_eq x v A')).trans (permAvg_layerWt x 1 A')
  have hc : A.card + Aᶜ.card = n := by rw [card_add_card_compl, Fintype.card_fin]
  rcases le_total (2 * A.card) n with h | h
  · exact (e A).trans_le (key _ h1 h)
  · have e2 : permAvg n (fun v => x ^ cnt A (matchLayer v)) = permAvg n fun v => x ^ cnt Aᶜ (matchLayer v) :=
      congrArg (permAvg n) (funext fun v => by rw [cnt_compl_eq])
    exact (e2.trans (e Aᶜ)).trans_le (key _ (by omega) (by omega))

end StrongDesign

end
