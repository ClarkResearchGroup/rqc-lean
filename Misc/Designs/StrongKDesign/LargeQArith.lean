import Misc.Designs.StrongKDesign.LargeQStatement

/-!
# Strong `k`-designs at large local dimension: the rate `th_k`

Notes: TEX Theorem 11, sketch step (1), and plan `Notes/plans/ANALYSIS.md` E10. Elementary bounds on
`thK q t = 2 (1 − ∏_{i=1}^{t−1} ((q − i)/(q + i))²)` (`Misc/Designs/StrongKDesign/LargeQStatement.lean`).

## Main results

* `thK_le`: `th_k ≤ 4k(k − 1)/q` for `1 ≤ q`, `k ≤ q`. Each factor is `1 − x_i` with
  `x_i = 4qi/(q + i)² ≤ 4i/q`, and `1 − ∏(1 − x_i) ≤ ∑ x_i` (`one_sub_prod_le_sum`).
* `thK_le_half`: `th_k ≤ 1/2` for `k ≥ 2` and `q ≥ 8k(k − 1)`.
* `thK_nonneg`, `thK_mono` (`th_r ≤ th_k` for `r ≤ k ≤ q + 1`), `thK_pos` (`0 < th_k` for `2 ≤ k ≤ q`).
-/

noncomputable section

namespace StrongKDesign

/-- `1 − ∏ y_i ≤ ∑ (1 − y_i)` for `y_i ∈ [0, 1]`. -/
theorem one_sub_prod_le_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ y i)
    (h1 : ∀ i ∈ s, y i ≤ 1) : 1 - ∏ i ∈ s, y i ≤ ∑ i ∈ s, (1 - y i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hP1 : ∏ i ∈ s, y i ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have ha1 := h1 a (Finset.mem_insert_self a s)
    nlinarith [mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hP1)]

/-- The factor `((q − i)/(q + i))²` of `th_t`. -/
def thFac (q i : ℕ) : ℝ := (((q : ℝ) - i) / ((q : ℝ) + i)) ^ 2

theorem thK_eq (q t : ℕ) : thK q t = 2 * (1 - ∏ i ∈ Finset.Ico 1 t, thFac q i) := rfl

theorem thFac_nonneg (q i : ℕ) : 0 ≤ thFac q i := sq_nonneg _

theorem thFac_le_one {q i : ℕ} (hi : 1 ≤ i) (hiq : i ≤ q) : thFac q i ≤ 1 := by
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have h2 : (i : ℝ) ≤ q := by exact_mod_cast hiq
  exact pow_le_one₀ (div_nonneg (by linarith) (by linarith)) (div_le_one_of_le₀ (by linarith) (by linarith))

/-- `1 − ((q − i)/(q + i))² = 4qi/(q + i)² ≤ 4i/q`. -/
theorem one_sub_thFac_le {q : ℕ} (hq : 1 ≤ q) (i : ℕ) : 1 - thFac q i ≤ 4 * (i : ℝ) / q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hqi : (0 : ℝ) < q + i := by linarith
  unfold thFac
  rw [div_pow, one_sub_div (by positivity), div_le_div_iff₀ (by positivity) hq']
  nlinarith [mul_nonneg hi (by positivity : (0 : ℝ) ≤ 2 * q * i + i ^ 2)]

theorem sum_range_cast_mul_two (k : ℕ) : (∑ i ∈ Finset.range k, (i : ℝ)) * 2 = k * ((k : ℝ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring

theorem prod_thFac_le_one {q t : ℕ} (ht : t ≤ q + 1) (s : Finset ℕ) (hs : s ⊆ Finset.Ico 1 t) :
    ∏ i ∈ s, thFac q i ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => thFac_nonneg q i) fun i hi => by
    have := Finset.mem_Ico.mp (hs hi)
    exact thFac_le_one this.1 (by omega)

/-- `th_t ≥ 0` for `t ≤ q + 1`. -/
theorem thK_nonneg {q t : ℕ} (ht : t ≤ q + 1) : 0 ≤ thK q t := by
  rw [thK_eq]
  have := prod_thFac_le_one ht _ (subset_refl _)
  linarith

/-- `th_r ≤ th_k` for `r ≤ k ≤ q + 1`. -/
theorem thK_mono {q r k : ℕ} (hr : r ≤ k) (hk : k ≤ q + 1) : thK q r ≤ thK q k := by
  rw [thK_eq, thK_eq]
  have hsub : Finset.Ico 1 r ⊆ Finset.Ico 1 k := Finset.Ico_subset_Ico_right hr
  have h := Finset.prod_sdiff (f := thFac q) hsub
  have hA := prod_thFac_le_one hk _ (Finset.sdiff_subset (s := Finset.Ico 1 k) (t := Finset.Ico 1 r))
  have hB : 0 ≤ ∏ i ∈ Finset.Ico 1 r, thFac q i := Finset.prod_nonneg fun i _ => thFac_nonneg q i
  nlinarith [mul_le_mul_of_nonneg_right hA hB]

/-- `th_k > 0` for `2 ≤ k ≤ q`. -/
theorem thK_pos {q k : ℕ} (hk : 2 ≤ k) (hkq : k ≤ q) : 0 < thK q k := by
  rw [thK_eq]
  have hsub : ({1} : Finset ℕ) ⊆ Finset.Ico 1 k := by
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    exact Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have h := Finset.prod_sdiff (f := thFac q) hsub
  rw [Finset.prod_singleton] at h
  have hA := prod_thFac_le_one (q := q) (t := k) (by omega) _
    (Finset.sdiff_subset (s := Finset.Ico 1 k) (t := ({1} : Finset ℕ)))
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  have h1 : thFac q 1 < 1 := by
    unfold thFac
    push_cast
    exact pow_lt_one₀ (div_nonneg (by linarith) (by linarith)) ((div_lt_one (by linarith)).2 (by linarith))
      (by norm_num)
  have h0 := thFac_nonneg q 1
  nlinarith [mul_le_mul_of_nonneg_right hA h0]

/-- `th_k ≤ 4k(k − 1)/q` for `1 ≤ q` and `k ≤ q`. -/
theorem thK_le {q k : ℕ} (hq : 1 ≤ q) (hkq : k ≤ q) : thK q k ≤ 4 * k * ((k : ℝ) - 1) / q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 := one_sub_prod_le_sum (Finset.Ico 1 k) (thFac q) (fun i _ => thFac_nonneg q i)
    (fun i hi => by have := Finset.mem_Ico.mp hi; exact thFac_le_one this.1 (by omega))
  have h2 : ∑ i ∈ Finset.Ico 1 k, (1 - thFac q i) ≤ ∑ i ∈ Finset.Ico 1 k, 4 * (i : ℝ) / q :=
    Finset.sum_le_sum fun i _ => one_sub_thFac_le hq i
  have h3 : ∑ i ∈ Finset.Ico 1 k, 4 * (i : ℝ) / q ≤ ∑ i ∈ Finset.range k, 4 * (i : ℝ) / q := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => by positivity
    intro i hi
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  have h4 : ∑ i ∈ Finset.range k, 4 * (i : ℝ) / q = 2 * (k * ((k : ℝ) - 1)) / q := by
    rw [← Finset.sum_div, ← Finset.mul_sum, ← sum_range_cast_mul_two]
    ring
  rw [thK_eq]
  calc 2 * (1 - ∏ i ∈ Finset.Ico 1 k, thFac q i) ≤ 2 * (2 * (k * ((k : ℝ) - 1)) / q) := by
        linarith
    _ = 4 * k * ((k : ℝ) - 1) / q := by ring

/-- `th_k ≤ 1/2` for `k ≥ 2` and `q ≥ 8k(k − 1)`. -/
theorem thK_le_half {q k : ℕ} (hk : 2 ≤ k) (hq : 8 * k * (k - 1) ≤ q) : thK q k ≤ 1 / 2 := by
  have hkq : k ≤ q := le_trans (by nlinarith [Nat.sub_add_cancel (show 1 ≤ k by omega)]) hq
  have hq1 : 1 ≤ q := by omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq1
  have hqr : 8 * (k : ℝ) * ((k : ℝ) - 1) ≤ q := by
    have : ((8 * k * (k - 1) : ℕ) : ℝ) ≤ q := by exact_mod_cast hq
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, Nat.cast_ofNat] at this
  refine (thK_le hq1 hkq).trans ?_
  rw [div_le_iff₀ hq']
  linarith

end StrongKDesign
