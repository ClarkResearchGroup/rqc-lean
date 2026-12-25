import Designs.Strong.Relative.Matchings.PairLayer

/-!
# One step of the recursion for the norm of a random matching

Let `P` satisfy the rules of the Haar twirls (`RegionProj`) and the block bounds `BlockBounds P v l₀`. For a set `S` of
`m` sites and a random pair `e ⊆ S` let `F_e = P e P (S \ e)`. If `P S x = 0`, the overlap of `F_e x` and `F_{e'} x` is at most

* `2 / 2^(m − 4)` if `e` and `e'` are disjoint, by the bound for `(2, m − 4, 2)`;
* `v + 2 / 2^(m − 3)` if they have one common site `a`: up to the bound for `(1, m − 3, 1)` both vectors can be projected
  onto the range of `P (S \ {a})`, and `‖P (S \ {a}) P e − P S‖² ≤ v` by the bound for `(1, 1, m − 2)`.

A row sum gives `E ‖F_e x‖² ≤ μ ‖x‖²` with `μ = (4 v + o(1)) / m`.

## Main results

* **`sum_pair_le`**: this bound, for the sum over all ordered pairs of distinct sites;
* `pair_gap`, **`avgLe_start`**: a bound `AvgLe P m c` with some `c < 1` that depends on `m` only;
* **`avgLe_step`**: from `m` to `m + 2` sites. If `s = 2 / (m + 2)` and `E ‖F_e x‖² ≤ μ ‖x‖²`, then `AvgLe P m c` gives
  `AvgLe P (m + 2) b` for every `b` with `c (1 − s) + (1 − c) μ ≤ b (1 − c s)`.
-/

open Finset

noncomputable section

namespace StrongKDesign

open Rqc

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-! ## A row-sum bound -/

/-- Let `w i` be the images of `z` under orthogonal projections, with `re ⟨w i, w j⟩ ≤ c i j ‖w i‖ ‖w j‖`. If the rows of
`c` have sums at most `R`, then `∑ ‖w i‖² ≤ R ‖z‖²`. -/
theorem sum_norm_sq_le_of_rows {κ : Type*} [Fintype κ] {z : V} {w : κ → V} {c : κ → κ → ℝ} {R : ℝ}
    (hw : ∀ i, (inner ℂ z (w i)).re = ‖w i‖ ^ 2) (hc : ∀ i j, (inner ℂ (w i) (w j)).re ≤ c i j * (‖w i‖ * ‖w j‖))
    (hc0 : ∀ i j, 0 ≤ c i j) (hsymm : ∀ i j, c i j = c j i) (hR0 : 0 ≤ R) (hR : ∀ i, ∑ j, c i j ≤ R) :
    ∑ i, ‖w i‖ ^ 2 ≤ R * ‖z‖ ^ 2 := by
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ i, ‖w i‖ ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ sum_nonneg fun i _ => sq_nonneg _
  have h1 : A ≤ ‖z‖ * ‖∑ i, w i‖ := by
    have e : (inner ℂ z (∑ i, w i)).re = A := by
      rw [inner_sum, Complex.re_sum, hA]
      exact sum_congr rfl fun i _ => hw i
    rw [← e]
    exact re_inner_le_norm (𝕜 := ℂ) _ _
  have h2 : ‖∑ i, w i‖ ^ 2 ≤ R * A := by
    have e : (inner ℂ (∑ i, w i) (∑ i, w i)).re = ‖∑ i, w i‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [← e, sum_inner, Complex.re_sum]
    simp only [inner_sum, Complex.re_sum]
    have h3 : ∀ i j, (inner ℂ (w i) (w j)).re ≤ c i j * ‖w i‖ ^ 2 / 2 + c j i * ‖w j‖ ^ 2 / 2 := fun i j => by
      rw [hsymm j i]
      have h4 := mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖w i‖ ‖w j‖) (hc0 i j)
      linarith only [hc i j, h4]
    refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h3 i j).trans ?_
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun i j => c j i * ‖w j‖ ^ 2 / 2), ← two_mul, hA, mul_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_div, ← sum_mul]
    linarith only [mul_le_mul_of_nonneg_right (hR i) (sq_nonneg ‖w i‖)]
  rw [← hA]
  rcases hA0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_right ?_ h0
    calc A * A = A ^ 2 := (sq A).symm
      _ ≤ (‖z‖ * ‖∑ i, w i‖) ^ 2 := pow_le_pow_left₀ hA0 h1 2
      _ = ‖z‖ ^ 2 * ‖∑ i, w i‖ ^ 2 := mul_pow _ _ _
      _ ≤ ‖z‖ ^ 2 * (R * A) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = R * ‖z‖ ^ 2 * A := by ring

variable {ι : Type*} [DecidableEq ι] {P : Finset ι → V →ₗ[ℂ] V}

/-! ## The overlap of two pairs -/

section Overlap

variable (h : RegionProj P)
include h

/-- Vectors in the ranges of `P (A ∪ B)` and `P (B ∪ C)`, compared with `P (A ∪ B ∪ C)`. -/
theorem inner_sub_le_of_prodSqLe {A B C : Finset ι} {η : ℝ} (hη : 0 ≤ η)
    (hN : ProdSqLe (P (A ∪ B)) (P (B ∪ C)) (P (A ∪ B ∪ C)) (η ^ 2)) {w w' : V} (hw : P (A ∪ B) w = w)
    (hw' : P (B ∪ C) w' = w') : (inner ℂ w w').re ≤ (inner ℂ w (P (A ∪ B ∪ C) w')).re + η * (‖w‖ * ‖w'‖) := by
  have e : inner ℂ w w' = inner ℂ w (P (A ∪ B) (P (B ∪ C) w') - P (A ∪ B ∪ C) w') + inner ℂ w (P (A ∪ B ∪ C) w') := by
    rw [← inner_add_right, sub_add_cancel, hw', ← (h.proj _).isSymmetric, hw]
  have h1 : ‖P (A ∪ B) (P (B ∪ C) w') - P (A ∪ B ∪ C) w'‖ ≤ η * ‖w'‖ :=
    le_of_sq_le_sq (by rw [mul_pow]; exact hN w') (by positivity)
  have h2 := (re_inner_le_norm (𝕜 := ℂ) w (P (A ∪ B) (P (B ∪ C) w') - P (A ∪ B ∪ C) w')).trans
    (mul_le_mul_of_nonneg_left h1 (norm_nonneg w))
  rw [e, Complex.add_re]
  have h3 : ‖w‖ * (η * ‖w'‖) = η * (‖w‖ * ‖w'‖) := by ring
  rw [h3] at h2
  linarith only [show (inner ℂ w (P (A ∪ B) (P (B ∪ C) w') - P (A ∪ B ∪ C) w')).re ≤ η * (‖w‖ * ‖w'‖) from h2]

/-- **Two disjoint pairs** `{a, b}` and `{c, d}` in `S`. -/
theorem overlap_disjoint {S : Finset ι} {l : ℕ} {η : ℝ} (hη : 0 ≤ η) (hN : BlockSq P 2 l 2 (η ^ 2)) (hS : #S = l + 4)
    {a b c d : ι} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {w w' : V} (hw : P (S \ {a, b}) w = w) (hw' : P (S \ {c, d}) w' = w')
    (h0 : P S w' = 0) : (inner ℂ w w').re ≤ η * (‖w‖ * ‖w'‖) := by
  have e1 : ({c, d} : Finset ι) ∪ S \ {a, b, c, d} = S \ {a, b} := by
    ext s; simp only [mem_union, mem_sdiff, mem_insert, mem_singleton]; grind
  have e2 : S \ {a, b, c, d} ∪ {a, b} = S \ {c, d} := by
    ext s; simp only [mem_union, mem_sdiff, mem_insert, mem_singleton]; grind
  have e3 : ({c, d} : Finset ι) ∪ S \ {a, b, c, d} ∪ {a, b} = S := by
    ext s; simp only [mem_union, mem_sdiff, mem_insert, mem_singleton]; grind
  have hsub : ({a, b, c, d} : Finset ι) ⊆ S := by
    intro s; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl | rfl) <;> assumption
  have h4 : #({a, b, c, d} : Finset ι) = 4 := by
    rw [card_insert_of_notMem (by simp [hab, hac, had]), card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd]
  have hN' := hN {c, d} (S \ {a, b, c, d}) {a, b} (disjoint_left.2 fun s => by simp; grind)
    (disjoint_left.2 fun s => by simp; grind) (disjoint_left.2 fun s => by simp; grind) (card_pair hcd)
    (by rw [card_sdiff_of_subset hsub]; omega) (card_pair hab)
  have h1 := inner_sub_le_of_prodSqLe h hη hN' (w := w) (w' := w') (by rw [e1]; exact hw) (by rw [e2]; exact hw')
  rwa [e3, h0, inner_zero_right, Complex.zero_re, zero_add] at h1

/-- **Two pairs with one common site**, `{a, b}` and `{a, c}` in `S`. -/
theorem overlap_one {S : Finset ι} {l : ℕ} {v η : ℝ} (hv : 0 ≤ v) (hη : 0 ≤ η) (hN : BlockSq P 1 l 1 (η ^ 2))
    (hC : BlockSq P 1 1 (l + 1) v) (hS : #S = l + 3) {a b c : ι} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {w w' : V} (hw : P (S \ {a, b}) w = w) (hw' : P (S \ {a, c}) w' = w')
    (hwe : P {a, b} w = w) (hwe' : P {a, c} w' = w') (h0 : P S w = 0) (h0' : P S w' = 0) :
    (inner ℂ w w').re ≤ (v + η) * (‖w‖ * ‖w'‖) := by
  have e1 : ({c} : Finset ι) ∪ S \ {a, b, c} = S \ {a, b} := by
    ext s; simp only [mem_union, mem_sdiff, mem_insert, mem_singleton]; grind
  have e2 : S \ {a, b, c} ∪ {b} = S \ {a, c} := by
    ext s; simp only [mem_union, mem_sdiff, mem_insert, mem_singleton]; grind
  have e3 : ({c} : Finset ι) ∪ S \ {a, b, c} ∪ {b} = S \ {a} := by
    ext s; simp only [mem_union, mem_sdiff, mem_insert, mem_singleton]; grind
  have hsub : ({a, b, c} : Finset ι) ⊆ S := by
    intro s; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl) <;> assumption
  have h3 : #({a, b, c} : Finset ι) = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  have hN' := hN {c} (S \ {a, b, c}) {b} (disjoint_left.2 fun s => by simp; grind)
    (disjoint_left.2 fun s => by simp; grind) (disjoint_left.2 fun s => by simp; grind) (card_singleton c)
    (by rw [card_sdiff_of_subset hsub]; omega) (card_singleton b)
  have h1 := inner_sub_le_of_prodSqLe h hη hN' (w := w) (w' := w') (by rw [e1]; exact hw) (by rw [e2]; exact hw')
  rw [e3] at h1
  -- the projection of a vector fixed by a pair that contains `a` onto the range of `P (S \ {a})`
  have key : ∀ {b : ι} {w : V}, b ∈ S → a ≠ b → P {a, b} w = w → P S w = 0 →
      ‖P (S \ {a}) w‖ ≤ Real.sqrt v * ‖w‖ := by
    intro b w hb hab hwe h0
    have f1 : ({a} : Finset ι) ∪ {b} = {a, b} := rfl
    have f2 : ({b} : Finset ι) ∪ S \ {a, b} = S \ {a} := by
      ext s; simp only [mem_union, mem_sdiff, mem_insert, mem_singleton]; grind
    have f3 : ({a} : Finset ι) ∪ {b} ∪ S \ {a, b} = S := by
      ext s; simp only [mem_union, mem_sdiff, mem_insert, mem_singleton]; grind
    have fsub : ({a, b} : Finset ι) ⊆ S := by
      intro s; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> assumption
    have k := (hC {a} {b} (S \ {a, b}) (by simpa using hab) (disjoint_left.2 fun s => by simp; grind)
      (disjoint_left.2 fun s => by simp; grind) (card_singleton a) (card_singleton b)
      (by rw [card_sdiff_of_subset fsub, card_pair hab]; omega)).symm hv (h.proj _) (h.proj _) (h.proj _) w
    rw [f3, f2, f1, hwe, h0, sub_zero] at k
    refine le_of_sq_le_sq ?_ (by positivity)
    rwa [mul_pow, Real.sq_sqrt hv]
  have h4 : (inner ℂ w (P (S \ {a}) w')).re ≤ v * (‖w‖ * ‖w'‖) := by
    have e : inner ℂ w (P (S \ {a}) w') = inner ℂ (P (S \ {a}) w) (P (S \ {a}) w') := by
      rw [(h.proj _).isSymmetric, symProj_idem (h.proj _)]
    rw [e]
    refine (re_inner_le_norm (𝕜 := ℂ) _ _).trans ((mul_le_mul (key hb hab hwe h0) (key hc hac hwe' h0')
      (norm_nonneg _) (by positivity)).trans (le_of_eq ?_))
    calc Real.sqrt v * ‖w‖ * (Real.sqrt v * ‖w'‖) = Real.sqrt v ^ 2 * (‖w‖ * ‖w'‖) := by ring
      _ = _ := by rw [Real.sq_sqrt hv]
  linarith only [h1, h4]

end Overlap

/-! ## A random pair, with the projection of the other sites -/

/-- **The projections `P e P (S \ e)` for the pairs `e` in a set `S` of `m` sites.** If `P S z = 0`, the sum over the ordered
pairs of `‖P (S \ e) P e z‖²` is at most `(4 m (v + 2 / 2^(m − 3)) + 2 + m² (2 / 2^(m − 4))) ‖z‖²`. -/
theorem sum_pair_le (h : RegionProj P) {v : ℝ} {l₀ : ℕ} (hB : BlockBounds P v l₀) (hv : 0 ≤ v) {m : ℕ} (hm : l₀ + 4 ≤ m)
    (t : Fin m ↪ ι) {z : V} (hz : P (univ.map t) z = 0) :
    (∑ k, ∑ l, if k = l then 0 else ‖P (univ.map t \ {t k, t l}) (P {t k, t l} z)‖ ^ 2) ≤
      (4 * m * (v + 2 / 2 ^ (m - 3)) + 2 + m ^ 2 * (2 / 2 ^ (m - 4))) * ‖z‖ ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S, S = univ.map t := ⟨_, rfl⟩
  have hcard : #S = m := by rw [hS, card_map, card_univ, Fintype.card_fin]
  have hmem : ∀ i, t i ∈ S := fun i => hS ▸ mem_map_of_mem t (mem_univ i)
  rw [← hS] at hz ⊢
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = v + 2 / 2 ^ (m - 3) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 2 / 2 ^ (m - 4) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  rw [← hx, ← hy]
  let w : Fin m × Fin m → V := fun p => if p.1 = p.2 then 0 else P (S \ {t p.1, t p.2}) (P {t p.1, t p.2} z)
  let δ : Fin m → Fin m → ℝ := fun i j => if i = j then 1 else 0
  have hδ0 : ∀ i j, 0 ≤ δ i j := fun i j => by
    show 0 ≤ if i = j then (1 : ℝ) else 0
    split_ifs <;> norm_num
  have hδc : ∀ i j, δ i j = δ j i := fun i j => by simp only [δ, eq_comm]
  have hδ1 : ∀ i, δ i i = 1 := fun i => ite_eq_left rfl
  let c : Fin m × Fin m → Fin m × Fin m → ℝ := fun p r =>
    x * (δ p.1 r.1 + δ p.1 r.2 + δ p.2 r.1 + δ p.2 r.2) + (δ p.1 r.1 * δ p.2 r.2 + δ p.1 r.2 * δ p.2 r.1) + y
  -- the vectors `w p`
  have hdisj : ∀ i j, Disjoint (S \ {t i, t j}) ({t i, t j} : Finset ι) := fun i j => sdiff_disjoint
  have hw : ∀ p : Fin m × Fin m, p.1 ≠ p.2 → w p = P (S \ {t p.1, t p.2}) (P {t p.1, t p.2} z) := fun p hp => ite_eq_right hp
  have hw1 : ∀ p : Fin m × Fin m, p.1 ≠ p.2 → P (S \ {t p.1, t p.2}) (w p) = w p := fun p hp => by
    rw [hw p hp, symProj_idem (h.proj _)]
  have hw2 : ∀ p : Fin m × Fin m, p.1 ≠ p.2 → P {t p.1, t p.2} (w p) = w p := fun p hp => by
    rw [hw p hp, ← h.comm (hdisj _ _), symProj_idem (h.proj _)]
  have hw3 : ∀ p : Fin m × Fin m, p.1 ≠ p.2 → P S (w p) = 0 := fun p hp => by
    rw [hw p hp, h.absorb sdiff_subset, h.absorb (by
      intro s; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> exact hmem _), hz]
  have key := sum_norm_sq_le_of_rows (z := z) (w := w) (c := c) (R := 4 * m * x + 2 + m ^ 2 * y) (fun p => ?_)
    (fun p r => ?_) (fun p r => ?_) (fun p r => ?_) (by positivity) (fun p => le_of_eq ?_)
  · rw [Fintype.sum_prod_type] at key
    refine le_trans (le_of_eq (sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_)) key
    show (if k = l then (0 : ℝ) else _) = ‖if k = l then (0 : V) else _‖ ^ 2
    split_ifs <;> simp
  · by_cases hp : p.1 = p.2
    · have : w p = 0 := ite_eq_left hp
      simp [this]
    · have e : inner ℂ z (w p) = inner ℂ (w p) (w p) := by
        nth_rewrite 2 [hw p hp]
        rw [(h.proj _).isSymmetric, hw1 p hp, (h.proj _).isSymmetric, hw2 p hp]
      rw [e]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (w p)
  · by_cases hp : p.1 = p.2
    · have : w p = 0 := ite_eq_left hp
      simp [this]
    by_cases hr : r.1 = r.2
    · have : w r = 0 := ite_eq_left hr
      simp [this]
    obtain ⟨i, j⟩ := p
    obtain ⟨k, l⟩ := r
    simp only at hp hr
    have hij : t i ≠ t j := fun e => hp (t.injective e)
    have hkl : t k ≠ t l := fun e => hr (t.injective e)
    have hN1 := hB.middle_one (m - 3) (by omega)
    have hN2 := hB.middle_two (m - 4) (by omega)
    have hC := hB.corner (m - 3 + 1) (by omega)
    have hn0 : 0 ≤ ‖w (i, j)‖ * ‖w (k, l)‖ := by positivity
    have hη1 : (0 : ℝ) ≤ 2 / 2 ^ (m - 3) := by positivity
    have hm3 : #S = m - 3 + 3 := by omega
    -- the entry of `c` is at least the bound of the case at hand
    have done : ∀ {b : ℝ}, (inner ℂ (w (i, j)) (w (k, l))).re ≤ b * (‖w (i, j)‖ * ‖w (k, l)‖) → b ≤ c (i, j) (k, l) →
        (inner ℂ (w (i, j)) (w (k, l))).re ≤ c (i, j) (k, l) * (‖w (i, j)‖ * ‖w (k, l)‖) := fun h1 h2 =>
      h1.trans (mul_le_mul_of_nonneg_right h2 hn0)
    have hcs : (inner ℂ (w (i, j)) (w (k, l))).re ≤ 1 * (‖w (i, j)‖ * ‖w (k, l)‖) := by
      rw [one_mul]; exact re_inner_le_norm (𝕜 := ℂ) _ _
    have hx1 : ∀ s : ℝ, 0 ≤ s → 0 ≤ x * s := fun s hs => mul_nonneg hx0 hs
    have d1 := hδ0 i k
    have d2 := hδ0 i l
    have d3 := hδ0 j k
    have d4 := hδ0 j l
    have p1 := mul_nonneg d1 d4
    have p2 := mul_nonneg d2 d3
    have x1 := mul_nonneg hx0 d1
    have x2 := mul_nonneg hx0 d2
    have x3 := mul_nonneg hx0 d3
    have x4 := mul_nonneg hx0 d4
    have ce : c (i, j) (k, l) = x * δ i k + x * δ i l + x * δ j k + x * δ j l + δ i k * δ j l + δ i l * δ j k + y := by
      show x * (δ i k + δ i l + δ j k + δ j l) + (δ i k * δ j l + δ i l * δ j k) + y = _
      ring
    have a1 := hw1 (i, j) hp
    have a2 := hw2 (i, j) hp
    have a3 := hw3 (i, j) hp
    have b1 := hw1 (k, l) hr
    have b2 := hw2 (k, l) hr
    have b3 := hw3 (k, l) hr
    simp only at a1 a2 b1 b2
    by_cases hik : i = k
    · subst hik
      by_cases hjl : j = l
      · subst hjl
        refine done hcs ?_
        rw [ce, hδ1, hδ1] at *
        linarith only [x1, x2, x3, x4, p2, hy0, hx0]
      · refine done (overlap_one h hv hη1 hN1 hC hm3 (hmem i) (hmem j) (hmem l) hij hkl (fun e => hjl (t.injective e))
          a1 b1 a2 b2 a3 b3) ?_
        rw [← hx, ce, hδ1]
        linarith only [x2, x3, x4, p1, p2, hy0, d4]
    by_cases hil : i = l
    · subst hil
      by_cases hjk : j = k
      · subst hjk
        refine done hcs ?_
        rw [ce, hδ1, hδ1]
        linarith only [x1, x4, p1, hy0, hx0]
      · rw [pair_comm (t k)] at b1 b2
        refine done (overlap_one h hv hη1 hN1 hC hm3 (hmem i) (hmem j) (hmem k) hij hkl.symm
          (fun e => hjk (t.injective e)) a1 b1 a2 b2 a3 b3) ?_
        rw [← hx, ce, hδ1]
        linarith only [x1, x3, x4, p1, p2, hy0, d3]
    by_cases hjk : j = k
    · subst hjk
      rw [pair_comm (t i)] at a1 a2
      refine done (overlap_one h hv hη1 hN1 hC hm3 (hmem j) (hmem i) (hmem l) hij.symm hkl
        (fun e => hil (t.injective e)) a1 b1 a2 b2 a3 b3) ?_
      rw [← hx, ce, hδ1]
      linarith only [x1, x2, x4, p1, p2, hy0, d2]
    by_cases hjl : j = l
    · subst hjl
      rw [pair_comm (t i)] at a1 a2
      rw [pair_comm (t k)] at b1 b2
      refine done (overlap_one h hv hη1 hN1 hC hm3 (hmem j) (hmem i) (hmem k) hij.symm hkl.symm
        (fun e => hik (t.injective e)) a1 b1 a2 b2 a3 b3) ?_
      rw [← hx, ce, hδ1]
      linarith only [x1, x2, x3, p1, p2, hy0, d1]
    · refine done (overlap_disjoint h (by positivity) hN2 (by omega) (hmem i) (hmem j) (hmem k) (hmem l) hij
        (fun e => hik (t.injective e)) (fun e => hil (t.injective e)) (fun e => hjk (t.injective e))
        (fun e => hjl (t.injective e)) hkl a1 b1 b3) ?_
      rw [← hy, ce]
      linarith only [x1, x2, x3, x4, p1, p2]
  · have h1 := mul_nonneg hx0 (add_nonneg (add_nonneg (add_nonneg (hδ0 p.1 r.1) (hδ0 p.1 r.2)) (hδ0 p.2 r.1)) (hδ0 p.2 r.2))
    exact add_nonneg (add_nonneg h1 (add_nonneg (mul_nonneg (hδ0 _ _) (hδ0 _ _)) (mul_nonneg (hδ0 _ _) (hδ0 _ _)))) hy0
  · show x * (δ p.1 r.1 + δ p.1 r.2 + δ p.2 r.1 + δ p.2 r.2) + (δ p.1 r.1 * δ p.2 r.2 + δ p.1 r.2 * δ p.2 r.1) + y =
      x * (δ r.1 p.1 + δ r.1 p.2 + δ r.2 p.1 + δ r.2 p.2) + (δ r.1 p.1 * δ r.2 p.2 + δ r.1 p.2 * δ r.2 p.1) + y
    rw [hδc p.1 r.1, hδc p.1 r.2, hδc p.2 r.1, hδc p.2 r.2]
    ring
  · -- the row sum
    have s0 : ∀ i, ∑ j, δ i j = 1 := fun i => by simp [δ]
    have s1 : ∀ i, ∑ r : Fin m × Fin m, δ i r.1 = m := fun i => by
      rw [Fintype.sum_prod_type]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_sum, s0, mul_one]
    have s2 : ∀ i, ∑ r : Fin m × Fin m, δ i r.2 = m := fun i => by
      rw [Fintype.sum_prod_type]
      simp only [s0, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have s3 : ∀ i j, ∑ r : Fin m × Fin m, δ i r.1 * δ j r.2 = 1 := fun i j => by
      simp [δ, Fintype.sum_prod_type]
    have s4 : ∀ i j, ∑ r : Fin m × Fin m, δ i r.2 * δ j r.1 = 1 := fun i j => by
      simp [δ, Fintype.sum_prod_type]
    show ∑ r : Fin m × Fin m, (x * (δ p.1 r.1 + δ p.1 r.2 + δ p.2 r.1 + δ p.2 r.2) +
      (δ p.1 r.1 * δ p.2 r.2 + δ p.1 r.2 * δ p.2 r.1) + y) = _
    simp only [sum_add_distrib, ← mul_sum, s1, s2, s3, s4, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring

/-! ## A first bound below one -/

/-- **The gap of the pairs.** `‖x − P S x‖²` is at most `2^(m + 1) − 2` times the sum of `‖x − P {a, b} x‖²` over the ordered
pairs of distinct sites of a set `S` of `m` sites. -/
theorem pair_gap (h : RegionProj P) {v : ℝ} {l₀ : ℕ} (hB : BlockBounds P v l₀) (x : V) {m : ℕ} (hm : 2 ≤ m) :
    ∀ S : Finset ι, #S = m → ‖x - P S x‖ ^ 2 ≤
      (2 ^ (m + 1) - 2) * ∑ a ∈ S, ∑ b ∈ S, if a = b then 0 else ‖x - P {a, b} x‖ ^ 2 := by
  have hf0 : ∀ a b : ι, 0 ≤ if a = b then (0 : ℝ) else ‖x - P {a, b} x‖ ^ 2 := fun a b => by
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  have hpair : ∀ {S : Finset ι} {a b : ι}, a ∈ S → b ∈ S → a ≠ b →
      ‖x - P {a, b} x‖ ^ 2 ≤ ∑ a ∈ S, ∑ b ∈ S, if a = b then 0 else ‖x - P {a, b} x‖ ^ 2 := by
    intro S a b ha hb hab
    refine le_trans (le_of_eq (ite_eq_right hab).symm) ((single_le_sum (f := fun b => if a = b then (0 : ℝ) else
      ‖x - P {a, b} x‖ ^ 2) (fun b _ => hf0 a b) hb).trans (single_le_sum (f := fun a => ∑ b ∈ S,
        if a = b then (0 : ℝ) else ‖x - P {a, b} x‖ ^ 2) (fun a _ => sum_nonneg fun b _ => hf0 a b) ha))
  induction m, hm using Nat.le_induction with
  | base =>
    intro S hS
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hS
    have h1 := hpair (S := {a, b}) (mem_insert_self a _) (mem_insert_of_mem (mem_singleton_self b)) hab
    have h2 : (0 : ℝ) ≤ ‖x - P {a, b} x‖ ^ 2 := sq_nonneg _
    norm_num
    linarith only [h1, h2]
  | succ m hm ih =>
    intro S hS
    obtain ⟨s, S', hs, rfl, hS'⟩ := card_eq_succ.1 hS
    obtain ⟨b, hb⟩ : S'.Nonempty := card_pos.1 (by omega)
    have hsb : s ≠ b := fun e => hs (e ▸ hb)
    have e1 : ({s} : Finset ι) ∪ {b} = {s, b} := rfl
    have e2 : ({b} : Finset ι) ∪ S' \ {b} = S' := union_sdiff_of_subset (singleton_subset_iff.2 hb)
    have e3 : ({s} : Finset ι) ∪ {b} ∪ S' \ {b} = insert s S' := by rw [union_assoc, e2]; rfl
    have hN := hB.corner_half (m - 1) (by omega) {s} {b} (S' \ {b}) (by simpa using hsb)
      (by simpa using fun h' : s ∈ S' => absurd h' hs) disjoint_sdiff (card_singleton s) (card_singleton b)
      (by rw [card_sdiff_of_subset (singleton_subset_iff.2 hb), hS', card_singleton])
    rw [e3, e1, e2] at hN
    have hsub1 : ({s, b} : Finset ι) ⊆ insert s S' := insert_subset_insert s (singleton_subset_iff.2 hb)
    have h1 := symProj_two_layer_gap (h.proj {s, b}) (h.proj S') (h.proj (insert s S'))
      (fun z hz => ⟨by rw [← hz, h.fix hsub1], by rw [← hz, h.fix (subset_insert s S')]⟩) (c := 1 / 2) (by norm_num)
      (fun z => le_of_sq_le_sq (by rw [mul_pow]; exact hN z) (by positivity)) x
    rw [symProj_re_inner_sub (h.proj _), symProj_re_inner_sub (h.proj _), symProj_re_inner_sub (h.proj _)] at h1
    have h2 := ih S' hS'
    have h3 : (∑ a ∈ S', ∑ b ∈ S', if a = b then 0 else ‖x - P {a, b} x‖ ^ 2) ≤
        ∑ a ∈ insert s S', ∑ b ∈ insert s S', if a = b then 0 else ‖x - P {a, b} x‖ ^ 2 :=
      (sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (subset_insert s S') fun b _ _ => hf0 a b).trans
        (sum_le_sum_of_subset_of_nonneg (subset_insert s S') fun a _ _ => sum_nonneg fun b _ => hf0 a b)
    have h4 := hpair (S := insert s S') (mem_insert_self s S') (mem_insert_of_mem hb) hsb
    have hK : (0 : ℝ) ≤ 2 ^ (m + 1) - 2 := by
      have : (2 : ℝ) ^ 1 ≤ 2 ^ (m + 1) := pow_le_pow_right₀ one_le_two (by omega)
      linarith only [this]
    have h5 := mul_le_mul_of_nonneg_left h3 hK
    have e : (2 : ℝ) ^ (m + 1 + 1) - 2 = 2 * (2 ^ (m + 1) - 2) + 2 := by ring
    rw [e]
    linarith only [h1, h2, h4, h5]

/-- **A bound below one for a fixed number of sites.** -/
theorem avgLe_start (h : RegionProj P) {v : ℝ} {l₀ : ℕ} (hB : BlockBounds P v l₀) (m : ℕ) :
    AvgLe P (m + 2) (1 - 1 / ((2 ^ (m + 3) - 2) * ((m + 2) * (m + 1)))) := by
  refine avgLe_of_ker h fun t z hz => ?_
  have hK : (0 : ℝ) < 2 ^ (m + 3) - 2 := by
    have : (2 : ℝ) ^ 2 ≤ 2 ^ (m + 3) := pow_le_pow_right₀ one_le_two (by omega)
    linarith only [this]
  have hM : (0 : ℝ) < ((m : ℝ) + 2) * (m + 1) := by positivity
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
  have h1 := pair_gap h hB z (m := m + 2) (by omega) (univ.map t) (by rw [card_map, card_univ, Fintype.card_fin])
  rw [hz, sub_zero, sum_map] at h1
  simp only [sum_map, t.injective.eq_iff, symProj_norm_sq_sub (h.proj _)] at h1
  have h2 := sum_perm_pair (fun k l => ‖z‖ ^ 2 - ‖P {t k, t l} z‖ ^ 2) h01
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 : ∑ π : Equiv.Perm (Fin (m + 2)), ‖pairLayer P (m + 2) (t ∘ π) z‖ ^ 2 ≤
      ∑ π : Equiv.Perm (Fin (m + 2)), ‖P {t (π 0), t (π 1)} z‖ ^ 2 := sum_le_sum fun π _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_pairLayer_le h m _ _) 2
  have hfac : (0 : ℝ) < (m + 2).factorial := by exact_mod_cast (m + 2).factorial_pos
  refine h3.trans ?_
  have h4 := mul_le_mul_of_nonneg_left h1 hfac.le
  push_cast at h2
  generalize (∑ k, ∑ l, if k = l then (0 : ℝ) else ‖z‖ ^ 2 - ‖P {t k, t l} z‖ ^ 2) = D at h1 h2 h4
  generalize ∑ π : Equiv.Perm (Fin (m + 2)), ‖P {t (π 0), t (π 1)} z‖ ^ 2 = E at h2 h3 ⊢
  generalize ((m + 2).factorial : ℝ) = N at *
  have e : N * ((1 - 1 / ((2 ^ (m + 3) - 2) * (((m : ℝ) + 2) * (m + 1)))) * ‖z‖ ^ 2) =
      N * ‖z‖ ^ 2 - N * ‖z‖ ^ 2 / ((2 ^ (m + 3) - 2) * (((m : ℝ) + 2) * (m + 1))) := by ring
  rw [e, le_sub_comm, div_le_iff₀ (mul_pos hK hM)]
  have h5 : N * ‖z‖ ^ 2 ≤ (2 ^ (m + 3) - 2) * (N * D) := by
    have e1 : (2 : ℝ) ^ (m + 2 + 1) = 2 ^ (m + 3) := rfl
    rw [e1] at h4
    linarith only [h4]
  rw [← h2] at h5
  linarith only [h5]

/-! ## The step -/

/-- **From `m` to `m + 2` sites.** -/
theorem avgLe_step (h : RegionProj P) {v : ℝ} {l₀ : ℕ} (hB : BlockBounds P v l₀) (hv : 0 ≤ v) {m : ℕ}
    (hm : l₀ + 2 ≤ m) {b c μ : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hμ : 4 * ((m : ℝ) + 2) * (v + 2 / 2 ^ (m - 1)) + 2 + ((m : ℝ) + 2) ^ 2 * (2 / 2 ^ (m - 2)) ≤
      μ * (((m : ℝ) + 2) * (m + 1)))
    (hb : c * (1 - 2 / ((m : ℝ) + 2)) + (1 - c) * μ ≤ b * (1 - c * (2 / ((m : ℝ) + 2)))) (hA : AvgLe P m c) :
    AvgLe P (m + 2) b := by
  refine avgLe_of_ker h fun t z hz => ?_
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have hM : (0 : ℝ) < ((m : ℝ) + 2) * (m + 1) := by positivity
  have hfac : (0 : ℝ) < (m + 2).factorial := by exact_mod_cast (m + 2).factorial_pos
  have h1 := sum_layer_le_of_tail hA t z
  have h2 := sum_defect_le h t z
  have h3 := sum_pair_le h hB hv (m := m + 2) (by omega) t hz
  have h4 := sum_perm_pair (fun k l => ‖P (univ.map t \ {t k, t l}) (P {t k, t l} z)‖ ^ 2) h01
  rw [show m + 2 - 3 = m - 1 by omega, show m + 2 - 4 = m - 2 by omega] at h3
  push_cast at h3 h4
  have hn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
  have h5 := h3.trans (mul_le_mul_of_nonneg_right hμ hn)
  generalize (∑ k, ∑ l, if k = l then (0 : ℝ) else ‖P (univ.map t \ {t k, t l}) (P {t k, t l} z)‖ ^ 2) = W at h4 h5
  generalize ∑ π : Equiv.Perm (Fin (m + 2)), ‖P (univ.map t \ {t (π 0), t (π 1)}) (P {t (π 0), t (π 1)} z)‖ ^ 2 = Q
    at h1 h4
  generalize ∑ π : Equiv.Perm (Fin (m + 2)), ‖P {t (π 0), t (π 1)} z‖ ^ 2 = K at h1 h2
  generalize ∑ π : Equiv.Perm (Fin (m + 2)), ‖pairLayer P (m + 2) (t ∘ π) z‖ ^ 2 = A at h1 h2 ⊢
  generalize ((m + 2).factorial : ℝ) = N at *
  generalize ‖z‖ ^ 2 = n at *
  have hQ : Q ≤ N * (μ * n) := by
    refine le_of_mul_le_mul_left ?_ hM
    have h6 := mul_le_mul_of_nonneg_left h5 hfac.le
    calc ((m : ℝ) + 2) * (m + 1) * Q = N * W := by rw [← h4]; ring
      _ ≤ N * (μ * (((m : ℝ) + 2) * (m + 1)) * n) := h6
      _ = _ := by ring
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 2 / ((m : ℝ) + 2) := ⟨_, rfl⟩
  have hs2 : s * (((m : ℝ) + 2) / 2) = 1 := by rw [hs]; field_simp
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s < 1 := by rw [hs, div_lt_one (by positivity)]; linarith only [hm2]
  rw [← hs] at hb
  have hK : K ≤ N * n - s * (N * n - A) := by
    have h6 := mul_le_mul_of_nonneg_left h2 hs0.le
    rw [← mul_assoc, hs2, one_mul] at h6
    linarith only [h6]
  have hcs : 0 < 1 - c * s := by
    have := mul_le_mul_of_nonneg_right hc1 hs0.le
    linarith only [this, hs1]
  refine le_of_mul_le_mul_right (a := 1 - c * s) ?_ hcs
  have h7 := mul_le_mul_of_nonneg_left hK hc0
  have h8 := mul_le_mul_of_nonneg_left hQ (sub_nonneg.2 hc1)
  have h9 := mul_le_mul_of_nonneg_left hb (mul_nonneg hfac.le hn)
  linarith only [h1, h7, h8, h9]

end StrongKDesign

end
