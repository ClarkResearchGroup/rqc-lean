import PathGap.Qubit.Words

/-!
# Sine modes of the words with one end at an end of the chain

The product `twoLayerAvg n` of the averages over the two Clifford layers acts on the centred words `cword n 0 j` and
`cword n j n`, for even `j`, as two steps of a walk of the end `j` on the path `0, …, n`, absorbed at both ends. It is
diagonalised by the functions `sin (π k j / n)`, with eigenvalues `((4/5) cos (π k / n)) ^ 2`. See Section 6 of
Z. Dong and X. Fan, arXiv:2609.40164.

## Main results

* `twoLayerAvg_mode`: the sine modes are eigenvectors;
* `sum_sin_mul_sin`: orthogonality of the functions `k ↦ sin (π k j / n)`, `1 ≤ k < n / 2`, for even `j`;
* `oneChange_solve`: if `f` is a combination of the centred words above and is orthogonal to the two modes `k = 1`, the
  equation `c² z - twoLayerAvg z = f` with `c = (4/5) cos (π / n)` has a solution with
  `⟨z, f⟩ ≤ ⟨f, f⟩ / (c² - c₂²)`, `c₂ = (4/5) cos (2 π / n)`.
-/

open Matrix Rqc Rqc.PauliLabel

noncomputable section

namespace PathGap.Qubit

variable {n : ℕ}

/-! ## Trigonometric sums -/

theorem sum_cos_telescope (x : ℝ) (N : ℕ) :
    2 * Real.sin (x / 2) * ∑ k ∈ Finset.range N, Real.cos (k * x) =
      Real.sin (N * x - x / 2) + Real.sin (x / 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : ((N + 1 : ℕ) : ℝ) * x - x / 2 = N * x + x / 2 := by push_cast; ring
    rw [h1, Real.sin_add, Real.sin_sub]
    ring

/-- `∑ k < n, cos (2 π k d / n)` is `0` for an integer `d` with `0 < |d| < n`. -/
theorem sum_cos_eq_zero {d : ℤ} (h0 : d ≠ 0) (hd : |d| < n) :
    ∑ k ∈ Finset.range n, Real.cos (k * (2 * Real.pi * d / n)) = 0 := by
  have hn : (n : ℝ) ≠ 0 := by
    have : (0 : ℤ) < n := lt_of_le_of_lt (abs_nonneg d) hd
    exact_mod_cast this.ne'
  have hs : Real.sin (2 * Real.pi * d / n / 2) ≠ 0 := by
    intro h
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h
    have h1 : (m : ℝ) * n = d := by
      field_simp at hm
      linarith
    have h2 : m * n = d := by exact_mod_cast h1
    exact h0 (Int.eq_zero_of_abs_lt_dvd ⟨m, by rw [← h2, mul_comm]⟩ hd)
  have h := sum_cos_telescope (2 * Real.pi * d / n) n
  have h2 : (n : ℝ) * (2 * Real.pi * d / n) - 2 * Real.pi * d / n / 2 =
      -(2 * Real.pi * d / n / 2) + d * (2 * Real.pi) := by field_simp; ring
  rw [h2, Real.sin_add_int_mul_two_pi, Real.sin_neg, neg_add_cancel] at h
  exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero two_ne_zero hs)

/-- The indices `k` with `1 ≤ k < n / 2`. -/
def modeSet (n : ℕ) : Finset ℕ := (Finset.range n).filter fun k => 0 < k ∧ 2 * k < n

theorem mem_modeSet {k : ℕ} : k ∈ modeSet n ↔ 0 < k ∧ 2 * k < n := by
  simp only [modeSet, Finset.mem_filter, Finset.mem_range]; omega

theorem sum_range_eq_two_mul (F : ℕ → ℝ) (h0 : F 0 = 0) (h1 : ∀ k, 2 * k = n → F k = 0)
    (h2 : ∀ k, 0 < k → k < n → F (n - k) = F k) : ∑ k ∈ Finset.range n, F k = 2 * ∑ k ∈ modeSet n, F k := by
  have e1 : ∑ k ∈ Finset.range n, F k =
      ∑ k ∈ modeSet n, F k + ∑ k ∈ (Finset.range n).filter (fun k => n < 2 * k), F k := by
    rw [modeSet, ← Finset.sum_union]
    · refine (Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_).symm
      intro k hk hk'
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, not_or, not_and] at hk hk'
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact h0
      · exact h1 k (by have := hk'.1 hk hk0; have := hk'.2 hk; omega)
    · rw [Finset.disjoint_filter]; intro k _ h h'; omega
  have e2 : ∑ k ∈ (Finset.range n).filter (fun k => n < 2 * k), F k = ∑ k ∈ modeSet n, F k := by
    refine Finset.sum_nbij' (fun k => n - k) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_modeSet, Finset.mem_filter, Finset.mem_range] at *; omega
    · intro k hk; simp only [mem_modeSet, Finset.mem_filter, Finset.mem_range] at *; omega
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at *; omega
    · intro k hk; simp only [mem_modeSet] at *; omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      exact (h2 k (by omega) hk.1).symm
  rw [e1, e2]; ring

/-- Orthogonality of the sine functions on the modes `1 ≤ k < n / 2`. -/
theorem sum_sin_mul_sin {a b : ℕ} (ha : 0 < a) (ha' : 2 * a < n) (hb : 0 < b) (hb' : 2 * b < n) :
    ∑ k ∈ modeSet n, Real.sin ((2 * a : ℕ) * (Real.pi * k / n)) * Real.sin ((2 * b : ℕ) * (Real.pi * k / n)) =
      if a = b then (n : ℝ) / 4 else 0 := by
  have hn : (n : ℝ) ≠ 0 := by have : 0 < n := by omega
                              positivity
  have hrefl : ∀ c k : ℕ, k < n → Real.sin ((2 * c : ℕ) * (Real.pi * (n - k : ℕ) / n)) =
      -Real.sin ((2 * c : ℕ) * (Real.pi * k / n)) := by
    intro c k hk
    rw [Nat.cast_sub hk.le, show ((2 * c : ℕ) : ℝ) * (Real.pi * (n - k) / n) =
      -((2 * c : ℕ) * (Real.pi * k / n)) + c * (2 * Real.pi) by push_cast; field_simp; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_neg]
  have h := sum_range_eq_two_mul (n := n)
    (fun k => Real.sin ((2 * a : ℕ) * (Real.pi * k / n)) * Real.sin ((2 * b : ℕ) * (Real.pi * k / n)))
    (by simp) (fun k hk => by
      have : ((2 * a : ℕ) : ℝ) * (Real.pi * k / n) = a * Real.pi := by
        have hk' : (n : ℝ) = 2 * k := by exact_mod_cast hk.symm
        rw [hk'] at hn ⊢
        push_cast
        have : (k : ℝ) ≠ 0 := fun h => hn (by rw [h, mul_zero])
        field_simp
      simp only [this, Real.sin_nat_mul_pi, zero_mul])
    (fun k _ hk => by simp only [hrefl _ k hk, neg_mul_neg])
  have hprod : ∀ k : ℕ, Real.sin ((2 * a : ℕ) * (Real.pi * k / n)) * Real.sin ((2 * b : ℕ) * (Real.pi * k / n)) =
      (Real.cos (k * (2 * Real.pi * ((a : ℤ) - b : ℤ) / n)) -
        Real.cos (k * (2 * Real.pi * ((a : ℤ) + b : ℤ) / n))) / 2 := by
    intro k
    have e1 : (k : ℝ) * (2 * Real.pi * ((a : ℤ) - b : ℤ) / n) =
        (2 * a : ℕ) * (Real.pi * k / n) - (2 * b : ℕ) * (Real.pi * k / n) := by push_cast; ring
    have e2 : (k : ℝ) * (2 * Real.pi * ((a : ℤ) + b : ℤ) / n) =
        (2 * a : ℕ) * (Real.pi * k / n) + (2 * b : ℕ) * (Real.pi * k / n) := by push_cast; ring
    rw [e1, e2, Real.cos_sub, Real.cos_add]; ring
  simp only [hprod] at h ⊢
  rw [← Finset.sum_div, Finset.sum_sub_distrib,
    sum_cos_eq_zero (d := (a : ℤ) + b) (by omega) (by rw [abs_lt]; omega), sub_zero] at h
  by_cases hab : a = b
  · subst hab
    simp only [sub_self, Int.cast_zero, mul_zero, zero_div, Real.cos_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at h
    simp only [sub_self, Int.cast_zero, mul_zero, zero_div, Real.cos_zero, ite_true]
    linarith
  · rw [sum_cos_eq_zero (d := (a : ℤ) - b) (by omega) (by rw [abs_lt]; omega)] at h
    simp only [hab, ite_false]
    linarith

/-! ## Summation by parts on a path -/


theorem sum_path_by_parts {V : Type*} [AddCommGroup V] [Module ℝ V] (t : ℕ → ℝ) (E : ℕ → V) (N : ℕ) :
    ∑ j ∈ Finset.range N, t (j + 1) • (E j + E (j + 2)) + (t 0 • E 1 + t (N + 1) • E N) =
      ∑ j ∈ Finset.range N, (t j + t (j + 2)) • E (j + 1) + (t 1 • E 0 + t N • E (N + 1)) := by
  induction N with
  | zero => simp [add_comm]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h := congrArg (fun v => v + (t (N + 1) • E (N + 2) + t (N + 2) • E (N + 1))) ih
    refine Eq.trans ?_ (h.trans ?_) <;> module

/-- The function `j ↦ sin (j φ)` on the integers with `j % 2 = e`, and `0` on the others. -/
def paritySin (e : ℕ) (φ : ℝ) (j : ℕ) : ℝ := if j % 2 = e then Real.sin (j * φ) else 0

theorem paritySin_add {e : ℕ} (he : e < 2) (φ : ℝ) (j : ℕ) :
    paritySin e φ j + paritySin e φ (j + 2) = 2 * Real.cos φ * paritySin (1 - e) φ (j + 1) := by
  simp only [paritySin]
  by_cases h : j % 2 = e
  · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_left (by omega),
      show (j : ℝ) * φ = (j + 1 : ℕ) * φ - φ by push_cast; ring,
      show ((j + 2 : ℕ) : ℝ) * φ = (j + 1 : ℕ) * φ + φ by push_cast; ring, Real.sin_sub, Real.sin_add]
    ring
  · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega)]; simp

/-- The combination `∑ sin (j φ) • E j` over the integers `0 < j < n` with `j % 2 = e`. -/
def sineSum {V : Type*} [AddCommGroup V] [Module ℝ V] (n e : ℕ) (φ : ℝ) (E : ℕ → V) : V :=
  ∑ j ∈ Finset.range (n - 1), paritySin e φ (j + 1) • E (j + 1)

/-- One step of the walk maps a sine mode on the integers of one parity to the sine mode on those of the other
parity. -/
theorem map_sineSum {V : Type*} [AddCommGroup V] [Module ℝ V] {E : ℕ → V} (hE0 : E 0 = 0) (hEn : E n = 0) {e : ℕ}
    (he : e < 2) (hn : 1 ≤ n) {φ : ℝ} (hφ : Real.sin (n * φ) = 0) (A : V →ₗ[ℝ] V)
    (hA : ∀ j, 0 < j → j < n → j % 2 = e → A (E j) = (2 / 5 : ℝ) • (E (j - 1) + E (j + 1))) :
    A (sineSum n e φ E) = (4 / 5 * Real.cos φ) • sineSum n (1 - e) φ E := by
  have h1 : A (sineSum n e φ E) =
      (2 / 5 : ℝ) • ∑ j ∈ Finset.range (n - 1), paritySin e φ (j + 1) • (E j + E (j + 2)) := by
    rw [sineSum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_smul]
    by_cases h : (j + 1) % 2 = e
    · rw [hA (j + 1) (by omega) (by have := Finset.mem_range.1 hj; omega) h, smul_comm]; rfl
    · simp [paritySin, h]
  have h2 := sum_path_by_parts (paritySin e φ) E (n - 1)
  have h3 : paritySin e φ (n - 1 + 1) = 0 := by
    rw [Nat.sub_add_cancel hn, paritySin, hφ, ite_self]
  have h4 : paritySin e φ 0 = 0 := by simp [paritySin]
  rw [h3, h4, hE0, Nat.sub_add_cancel hn, hEn] at h2
  simp only [zero_smul, smul_zero, add_zero] at h2
  rw [h1, h2, sineSum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [paritySin_add he, smul_smul, smul_smul]
  congr 1
  ring

/-! ## The modes of the centred words -/

/-- The centred word on the sites `a ≤ k < b`. -/
def cword (n a b : ℕ) : PauliLabel n → ℝ := centered (word a b)

@[simp] theorem cword_apply_zero (a b : ℕ) : cword n a b 0 = 0 := centered_apply_zero _

theorem sum_cword (hn : 1 ≤ n) (a b : ℕ) : ∑ p, cword n a b p = 0 := sum_centered hn (word_apply_zero a b)

theorem cword_of_le {a b : ℕ} (h : b ≤ a) : cword n a b = 0 := by
  rw [cword, word_of_le h, ← centeredL_apply, map_zero]

theorem cword_full (hn : 1 ≤ n) : cword n 0 n = 0 := centered_word_full hn

theorem layerAvg_cword (ℓ a b : ℕ) : layerAvg ℓ (cword n a b) = centered (layerAvg ℓ (word a b)) :=
  layerAvg_centered ℓ (word_apply_zero a b)

/-- The product of the averages over the layers `1` and `0`. -/
def twoLayerAvg (n : ℕ) : (PauliLabel n → ℝ) →ₗ[ℝ] (PauliLabel n → ℝ) := layerAvgL 0 ∘ₗ layerAvgL 1

theorem twoLayerAvg_apply (f : PauliLabel n → ℝ) : twoLayerAvg n f = layerAvg 0 (layerAvg 1 f) := by
  rw [twoLayerAvg, LinearMap.comp_apply, layerAvgL_apply, layerAvgL_apply]

/-- `twoLayerAvg` is symmetric on the functions fixed by the average over the layer `0`. -/
theorem twoLayerAvg_dot {f g : PauliLabel n → ℝ} (hf : layerAvg 0 f = f) (hg : layerAvg 0 g = g) :
    twoLayerAvg n f ⬝ᵥ g = f ⬝ᵥ twoLayerAvg n g := by
  rw [twoLayerAvg_apply, twoLayerAvg_apply, layerAvg_dot, hg, layerAvg_dot, ← layerAvg_dot 0 f, hf]

/-- The centred words with one end at an end of the chain: `cword n 0 j` and `cword n j n`. -/
def endWord (n : ℕ) (s : Bool) (j : ℕ) : PauliLabel n → ℝ := if s then cword n 0 j else cword n j n

theorem endWord_zero (hn : 1 ≤ n) (s : Bool) : endWord n s 0 = 0 := by
  cases s
  · exact cword_full hn
  · exact cword_of_le le_rfl

theorem endWord_self (hn : 1 ≤ n) (s : Bool) : endWord n s n = 0 := by
  cases s
  · exact cword_of_le le_rfl
  · exact cword_full hn

theorem layerAvg_endWord (s : Bool) {ℓ j : ℕ} (hj : 0 < j) (hjn : j < n) (hℓ : (j - 1) % 2 = ℓ) :
    layerAvg ℓ (endWord n s j) = (2 / 5 : ℝ) • (endWord n s (j - 1) + endWord n s (j + 1)) := by
  cases s
  · simp only [endWord, Bool.false_eq_true, ite_false, layerAvg_cword]
    rw [layerAvg_word_left ⟨hj, hjn, hℓ⟩ (by simp [IsSplit]) hjn, centered_smul, centered_add]; rfl
  · simp only [endWord, ite_true, layerAvg_cword]
    rw [layerAvg_word_right (by simp [IsSplit]) ⟨hj, hjn, hℓ⟩ hj, centered_smul, centered_add]; rfl

theorem layerAvg_endWord_self (s : Bool) {j : ℕ} (hj : j % 2 = 0) : layerAvg 0 (endWord n s j) = endWord n s j := by
  have h : ¬ IsSplit n 0 j := by simp only [IsSplit]; omega
  cases s
  · simp only [endWord, Bool.false_eq_true, ite_false, layerAvg_cword]
    rw [layerAvg_word_none h (by simp [IsSplit])]; rfl
  · simp only [endWord, ite_true, layerAvg_cword]
    rw [layerAvg_word_none (by simp [IsSplit]) h]; rfl

theorem sum_endWord (hn : 1 ≤ n) (s : Bool) (j : ℕ) : ∑ p, endWord n s j p = 0 := by
  cases s <;> exact sum_cword hn _ _

@[simp] theorem endWord_apply_zero (s : Bool) (j : ℕ) : endWord n s j 0 = 0 := by
  cases s <;> exact cword_apply_zero _ _

/-- The sine mode `∑ sin (π k j / n) • endWord n s j` over the even integers `0 < j < n`. -/
def mode (n k : ℕ) (s : Bool) : PauliLabel n → ℝ := sineSum n 0 (Real.pi * k / n) (endWord n s)

/-- The eigenvalue `((4/5) cos (π k / n)) ^ 2`. -/
def modeVal (n k : ℕ) : ℝ := (4 / 5 * Real.cos (Real.pi * k / n)) ^ 2

/-- The sine modes are eigenvectors of the product of the averages over the two layers. -/
theorem twoLayerAvg_mode (hn : 1 ≤ n) (k : ℕ) (s : Bool) :
    twoLayerAvg n (mode n k s) = modeVal n k • mode n k s := by
  have hφ : Real.sin (n * (Real.pi * k / n)) = 0 := by
    have : (n : ℝ) ≠ 0 := by positivity
    rw [show (n : ℝ) * (Real.pi * k / n) = k * Real.pi by field_simp, Real.sin_nat_mul_pi]
  rw [twoLayerAvg, LinearMap.comp_apply, mode,
    map_sineSum (endWord_zero hn s) (endWord_self hn s) (by norm_num) hn hφ (layerAvgL 1)
      (fun j h0 h1 h2 => by rw [layerAvgL_apply, layerAvg_endWord s h0 h1 (by omega)]),
    map_smul,
    map_sineSum (endWord_zero hn s) (endWord_self hn s) (by norm_num) hn hφ (layerAvgL 0)
      (fun j h0 h1 h2 => by rw [layerAvgL_apply, layerAvg_endWord s h0 h1 (by omega)]),
    smul_smul, modeVal, sq]

/-- A centred word with one end at an end of the chain is a combination of the sine modes. -/
theorem endWord_eq_sum_mode (s : Bool) {a : ℕ} (ha : 0 < a) (ha' : 2 * a < n) :
    endWord n s (2 * a) =
      ∑ k ∈ modeSet n, (4 / n * Real.sin ((2 * a : ℕ) * (Real.pi * k / n))) • mode n k s := by
  have hn : (n : ℝ) ≠ 0 := by have : 0 < n := by omega
                              positivity
  simp only [mode, sineSum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rw [Finset.sum_eq_single (2 * a - 1)]
  · rw [show 2 * a - 1 + 1 = 2 * a by omega]
    have h := sum_sin_mul_sin ha ha' ha ha'
    rw [ite_eq_left rfl] at h
    have : ∑ k ∈ modeSet n, 4 / (n : ℝ) * Real.sin ((2 * a : ℕ) * (Real.pi * k / n)) *
        paritySin 0 (Real.pi * k / n) (2 * a) = 1 := by
      simp only [paritySin, Nat.mul_mod_right, ite_true, mul_assoc, ← Finset.mul_sum]
      rw [h]; field_simp
    rw [this, one_smul]
  · intro j hj hne
    have hj' := Finset.mem_range.1 hj
    by_cases hp : (j + 1) % 2 = 0
    · obtain ⟨b, hb⟩ : ∃ b, j + 1 = 2 * b := ⟨(j + 1) / 2, by omega⟩
      have h := sum_sin_mul_sin ha ha' (b := b) (by omega) (by omega)
      rw [ite_eq_right (by omega)] at h
      have : ∑ k ∈ modeSet n, 4 / (n : ℝ) * Real.sin ((2 * a : ℕ) * (Real.pi * k / n)) *
          paritySin 0 (Real.pi * k / n) (j + 1) = 0 := by
        simp only [paritySin, hp, ite_true, mul_assoc, ← Finset.mul_sum]
        rw [hb, h, mul_zero]
      rw [this, zero_smul]
    · simp [paritySin, hp]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- The span of the centred words with one end at an end of the chain and the other one at an even integer. -/
def oneChange (n : ℕ) : Submodule ℝ (PauliLabel n → ℝ) :=
  Submodule.span ℝ {f | ∃ s a, 0 < a ∧ 2 * a < n ∧ f = endWord n s (2 * a)}

theorem endWord_mem_oneChange (s : Bool) {a : ℕ} (ha : 0 < a) (ha' : 2 * a < n) : endWord n s (2 * a) ∈ oneChange n :=
  Submodule.subset_span ⟨s, a, ha, ha', rfl⟩

theorem layerAvg_of_mem_oneChange {f : PauliLabel n → ℝ} (hf : f ∈ oneChange n) : layerAvg 0 f = f := by
  have h : oneChange n ≤ LinearMap.ker (layerAvgL 0 - LinearMap.id) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨s, a, -, -, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, layerAvgL_apply, layerAvg_endWord_self s (by omega)]
    simp
  have := h hf
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, layerAvgL_apply, LinearMap.id_apply, sub_eq_zero] at this

/-- The span of the two sine modes with index `k`. -/
def modeSpan (n k : ℕ) : Submodule ℝ (PauliLabel n → ℝ) := Submodule.span ℝ (Set.range (mode n k))

theorem mode_layerAvg (k : ℕ) (s : Bool) : layerAvg 0 (mode n k s) = mode n k s := by
  rw [mode, sineSum, layerAvg_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [layerAvg_smul]
  by_cases h : (j + 1) % 2 = 0
  · rw [layerAvg_endWord_self s h]
  · simp [paritySin, h]

theorem modeSpan_facts (hn : 1 ≤ n) {k : ℕ} {f : PauliLabel n → ℝ} (hf : f ∈ modeSpan n k) :
    f 0 = 0 ∧ ∑ p, f p = 0 ∧ layerAvg 0 f = f ∧ twoLayerAvg n f = modeVal n k • f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s, rfl⟩ := hf
    refine ⟨by simp [mode, sineSum], ?_, mode_layerAvg k s, twoLayerAvg_mode hn k s⟩
    simp only [mode, sineSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_endWord hn, mul_zero, Finset.sum_const_zero]
  | zero => simp
  | add f g _ _ h1 h2 =>
    refine ⟨by simp [h1.1, h2.1], by simp [Finset.sum_add_distrib, h1.2.1, h2.2.1],
      by rw [layerAvg_add, h1.2.2.1, h2.2.2.1], by rw [map_add, h1.2.2.2, h2.2.2.2, smul_add]⟩
  | smul c f _ h =>
    refine ⟨by simp [h.1], by simp [← Finset.mul_sum, h.2.1], by rw [layerAvg_smul, h.2.2.1],
      by rw [map_smul, h.2.2.2, smul_comm]⟩

/-- Every element of `oneChange n` is a sum of eigenvectors, one for each mode. -/
theorem exists_mode_decomp {f : PauliLabel n → ℝ} (hf : f ∈ oneChange n) :
    ∃ g : ℕ → PauliLabel n → ℝ, (∀ k, g k ∈ modeSpan n k) ∧ f = ∑ k ∈ modeSet n, g k := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s, a, ha, ha', rfl⟩ := hf
    exact ⟨_, fun k => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩), endWord_eq_sum_mode s ha ha'⟩
  | zero => exact ⟨0, fun k => zero_mem _, by simp⟩
  | add f g _ _ h1 h2 =>
    obtain ⟨u, hu, rfl⟩ := h1
    obtain ⟨v, hv, rfl⟩ := h2
    exact ⟨u + v, fun k => add_mem (hu k) (hv k), by simp [Finset.sum_add_distrib]⟩
  | smul c f _ h =>
    obtain ⟨u, hu, rfl⟩ := h
    exact ⟨c • u, fun k => Submodule.smul_mem _ _ (hu k), by simp [Finset.smul_sum]⟩

/-! ## The equation on the span -/

theorem modeVal_lt {j k : ℕ} (hjk : j < k) (hk : 2 * k < n) : modeVal n k < modeVal n j := by
  have hn : (0 : ℝ) < n := by have : 0 < n := by omega
                              positivity
  have hk' : (2 : ℝ) * k < n := by exact_mod_cast hk
  have hjk' : (j : ℝ) < k := by exact_mod_cast hjk
  have h1 : Real.pi * k / n < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hn two_pos]; nlinarith [Real.pi_pos]
  have h2 : Real.pi * j / n < Real.pi * k / n := by
    gcongr
  have h0 : 0 ≤ Real.pi * j / n := by positivity
  have h3 : Real.cos (Real.pi * k / n) < Real.cos (Real.pi * j / n) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi_div_two h0 h1.le h2
  have h4 : 0 < Real.cos (Real.pi * k / n) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  simp only [modeVal]
  gcongr

theorem modeSpan_dot (hn : 1 ≤ n) {j k : ℕ} (hj : j ∈ modeSet n) (hk : k ∈ modeSet n) (hjk : j ≠ k)
    {f g : PauliLabel n → ℝ} (hf : f ∈ modeSpan n j) (hg : g ∈ modeSpan n k) : f ⬝ᵥ g = 0 := by
  have h1 := modeSpan_facts hn hf
  have h2 := modeSpan_facts hn hg
  have h := twoLayerAvg_dot h1.2.2.1 h2.2.2.1
  rw [h1.2.2.2, h2.2.2.2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  have hne : modeVal n j ≠ modeVal n k := by
    rcases lt_or_gt_of_ne hjk with h' | h'
    · exact (modeVal_lt h' (mem_modeSet.1 hk).2).ne'
    · exact (modeVal_lt h' (mem_modeSet.1 hj).2).ne
  have h3 : (modeVal n j - modeVal n k) * (f ⬝ᵥ g) = 0 := by linarith
  exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne)

/-- The equation `c² z - twoLayerAvg z = f` for `f` orthogonal to the two modes with eigenvalue
`c² = ((4/5) cos (π / n)) ^ 2`. -/
theorem oneChange_solve (hn : 5 ≤ n) {f : PauliLabel n → ℝ} (hf : f ∈ oneChange n) (h : ∀ s, f ⬝ᵥ mode n 1 s = 0) :
    ∃ z : PauliLabel n → ℝ, z 0 = 0 ∧ ∑ p, z p = 0 ∧ layerAvg 0 z = z ∧ modeVal n 1 • z - twoLayerAvg n z = f ∧
      (modeVal n 1 - modeVal n 2) * (z ⬝ᵥ f) ≤ f ⬝ᵥ f := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨g, hg, hfg⟩ := exists_mode_decomp hf
  have h1 : 1 ∈ modeSet n := mem_modeSet.2 (by omega)
  have hort : ∀ j ∈ modeSet n, ∀ u ∈ modeSpan n j, u ⬝ᵥ f = u ⬝ᵥ g j := by
    intro j hj u hu
    rw [hfg, dotProduct_sum, Finset.sum_eq_single j]
    · intro k hk hkj; exact modeSpan_dot hn1 hj hk hkj.symm hu (hg k)
    · intro h; exact absurd hj h
  have hspan : ∀ u ∈ modeSpan n 1, u ⬝ᵥ f = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨s, rfl⟩ := hu; rw [dotProduct_comm]; exact h s
    | zero => simp
    | add u v _ _ h1 h2 => rw [add_dotProduct, h1, h2, add_zero]
    | smul c u _ h => rw [smul_dotProduct, h, smul_zero]
  have hg1 : g 1 = 0 := by
    have := hspan _ (hg 1)
    rw [hort 1 h1 _ (hg 1)] at this
    exact dotProduct_self_eq_zero.1 this
  set r : ℕ → ℝ := fun k => (modeVal n 1 - modeVal n k)⁻¹ with hr
  have hlt : ∀ k ∈ modeSet n, k ≠ 1 → modeVal n k < modeVal n 1 := fun k hk hk1 => by
    have := mem_modeSet.1 hk; exact modeVal_lt (by omega) this.2
  have hfac := fun k => modeSpan_facts hn1 (hg k)
  refine ⟨∑ k ∈ modeSet n, r k • g k, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Finset.sum_apply, (hfac _).1]
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (hfac _).2.1, mul_zero, Finset.sum_const_zero]
  · rw [layerAvg_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [layerAvg_smul, (hfac k).2.2.1]
  · rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, hfg]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_smul, (hfac k).2.2.2, smul_smul, smul_smul, ← sub_smul]
    by_cases hk1 : k = 1
    · rw [hk1, hg1, smul_zero]
    · have : modeVal n 1 - modeVal n k ≠ 0 := (sub_pos.2 (hlt k hk hk1)).ne'
      rw [show modeVal n 1 * r k - r k * modeVal n k = 1 by simp only [hr]; field_simp, one_smul]
  · have e1 : f ⬝ᵥ f = ∑ k ∈ modeSet n, g k ⬝ᵥ g k := by
      conv_lhs => rw [hfg, sum_dotProduct]
      rw [← hfg]
      exact Finset.sum_congr rfl fun k hk => hort k hk _ (hg k)
    rw [e1, sum_dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [smul_dotProduct, hort k hk _ (hg k), smul_eq_mul, ← mul_assoc]
    by_cases hk1 : k = 1
    · rw [hk1, hg1]; simp
    · have h2 := hlt k hk hk1
      have h3 : modeVal n k ≤ modeVal n 2 := by
        have := mem_modeSet.1 hk
        rcases (show k = 2 ∨ 2 < k by omega) with rfl | h'
        · exact le_rfl
        · exact (modeVal_lt h' this.2).le
      have h4 : 0 ≤ g k ⬝ᵥ g k := Finset.sum_nonneg fun p _ => mul_self_nonneg _
      refine mul_le_of_le_one_left h4 ?_
      rw [hr, ← div_eq_mul_inv, div_le_one (by linarith)]
      linarith

end PathGap.Qubit

end
