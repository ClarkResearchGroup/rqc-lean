import PcgLean.Cert.Spec

/-!
# Validity of the log tables (kernel-checked)

`logBounds m j n` is a computable pair of rational bounds for `log m + j log 2` from the atanh series
`log m = 2 Σ z^(2i+1)/(2i+1)`, `z = (m-1)/(m+1)`, truncated after `n` terms with a geometric tail bound.
`logBounds_sound` proves soundness for all `m > 0`; `tableOK` / `refOK_*` then follow from Boolean
checks (`decide +kernel`) comparing these bounds with the data in `Table.lean`.
-/

namespace PCG.Cert
open Real

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def atStep (z : ℚ) : ℕ → ℚ × ℚ
  | 0 => (0, z)
  | n + 1 => ((atStep z n).1 + (atStep z n).2 / (2 * (n : ℚ) + 1), (atStep z n).2 * z * z)

def atBounds (m : ℚ) (n : ℕ) : ℚ × ℚ :=
  let z := (m - 1) / (m + 1)
  let sp := atStep z n
  let B := 2 * |sp.2| / ((2 * (n : ℚ) + 1) * (1 - z * z))
  (2 * sp.1 - B, 2 * sp.1 + B)

def logBounds (m : ℚ) (j : ℤ) (n : ℕ) : ℚ × ℚ :=
  let b := atBounds m n
  let c := atBounds 2 n
  (b.1 + min ((j : ℚ) * c.1) ((j : ℚ) * c.2), b.2 + max ((j : ℚ) * c.1) ((j : ℚ) * c.2))

def tblCheck (n : ℕ) : Bool :=
  (List.range 255).all fun i => (List.range 8).any fun e =>
    decide (2 ^ e ≤ i + 1 ∧ i + 1 < 2 ^ (e + 1)) &&
      (let b := logBounds (((i + 1 : ℕ) : ℚ) / 2 ^ e) ((e : ℤ) - 8) n
       decide (lgLo (i + 1) ≤ b.1) && decide (b.2 ≤ lgHi (i + 1)))

set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem atStep_spec (z : ℚ) (n : ℕ) :
    (((atStep z n).1 : ℚ) : ℝ) = ∑ i ∈ Finset.range n, (z : ℝ) ^ (2 * i + 1) / (2 * (i : ℝ) + 1) ∧
    (((atStep z n).2 : ℚ) : ℝ) = (z : ℝ) ^ (2 * n + 1) := by
  induction n with
  | zero => simp [atStep]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · simp only [atStep]; push_cast; rw [h1, h2, Finset.sum_range_succ]
    · simp only [atStep]; push_cast; rw [h2]; ring

theorem atBounds_sound (m : ℚ) (hm : 0 < m) (n : ℕ) :
    (((atBounds m n).1 : ℚ) : ℝ) ≤ Real.log (m : ℝ) ∧ Real.log (m : ℝ) ≤ (((atBounds m n).2 : ℚ) : ℝ) := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set z : ℝ := ((m : ℝ) - 1) / ((m : ℝ) + 1) with hz
  have hzq : ((((m - 1) / (m + 1) : ℚ)) : ℝ) = z := by rw [hz]; push_cast; rfl
  have hzabs : |z| < 1 := by
    rw [hz, abs_div, abs_of_pos (by linarith : (0:ℝ) < (m:ℝ) + 1), div_lt_one (by linarith)]
    rw [abs_lt]; constructor <;> linarith
  have hz2 : z * z < 1 := by
    have := abs_nonneg z
    have : |z| * |z| < 1 := by nlinarith
    rwa [← abs_mul, abs_mul_self] at this
  have hz20 : 0 ≤ z * z := mul_self_nonneg z
  have hS := Real.hasSum_log_sub_log_of_abs_lt_one hzabs
  have hlog : Real.log (1 + z) - Real.log (1 - z) = Real.log (m : ℝ) := by
    rw [← Real.log_div (by linarith [abs_lt.mp hzabs]) (by linarith [abs_lt.mp hzabs])]
    congr 1
    rw [hz]; field_simp; ring
  rw [hlog] at hS
  set f : ℕ → ℝ := fun k => (2 : ℝ) * (1 / (2 * k + 1)) * z ^ (2 * k + 1) with hf
  have htail := (hasSum_nat_add_iff' n).mpr hS
  -- geometric bound
  set c : ℝ := 2 * |z| ^ (2 * n + 1) / (2 * (n : ℝ) + 1) with hc
  have hgeo : HasSum (fun k : ℕ => c * (z * z) ^ k) (c * (1 - z * z)⁻¹) := by
    have := hasSum_geometric_of_lt_one hz20 hz2
    exact this.mul_left c
  have hbd : ∀ k : ℕ, ‖f (k + n)‖ ≤ c * (z * z) ^ k := by
    intro k
    simp only [hf, Real.norm_eq_abs]
    have hn : (0:ℝ) < 2 * (n:ℝ) + 1 := by positivity
    have hkn : (0:ℝ) < 2 * ((k + n : ℕ) : ℝ) + 1 := by positivity
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * ((k + n : ℕ) : ℝ) + 1))]
    have e1 : |z| ^ (2 * (k + n) + 1) = |z| ^ (2 * n + 1) * (z * z) ^ k := by
      rw [show 2 * (k + n) + 1 = (2 * n + 1) + 2 * k by ring, pow_add, pow_mul, sq, abs_mul_abs_self]
    rw [e1, hc]
    have : 1 / (2 * ((k + n : ℕ) : ℝ) + 1) ≤ 1 / (2 * (n:ℝ) + 1) := by
      apply one_div_le_one_div_of_le hn; push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have hp : 0 ≤ |z| ^ (2 * n + 1) * (z * z) ^ k := by positivity
    calc 2 * (1 / (2 * ((k + n : ℕ) : ℝ) + 1)) * (|z| ^ (2 * n + 1) * (z * z) ^ k)
        ≤ 2 * (1 / (2 * (n:ℝ) + 1)) * (|z| ^ (2 * n + 1) * (z * z) ^ k) := by gcongr
      _ = 2 * |z| ^ (2 * n + 1) / (2 * (n : ℝ) + 1) * (z * z) ^ k := by ring
  have hnorm := tsum_of_norm_bounded hgeo hbd
  rw [htail.tsum_eq, Real.norm_eq_abs] at hnorm
  have hSum : ∑ i ∈ Finset.range n, f i = 2 * ∑ i ∈ Finset.range n, z ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; simp only [hf]; ring
  rw [hSum] at hnorm
  obtain ⟨s1, s2⟩ := atStep_spec ((m - 1) / (m + 1)) n
  rw [hzq] at s1 s2
  have hB : (((2 * |(atStep ((m - 1) / (m + 1)) n).2| / ((2 * (n : ℚ) + 1) * (1 - ((m - 1) / (m + 1)) * ((m - 1) / (m + 1))))) : ℚ) : ℝ)
      = c * (1 - z * z)⁻¹ := by
    push_cast
    rw [s2, abs_pow, hc, ← hz]
    have : (1 - z * z) ≠ 0 := by linarith
    have hn : (2 * (n:ℝ) + 1) ≠ 0 := by positivity
    field_simp
  unfold atBounds
  simp only []
  push_cast at hB ⊢
  rw [hB, s1]
  constructor <;> (rw [abs_le] at hnorm; linarith [hnorm.1, hnorm.2])

theorem logBounds_sound (m : ℚ) (hm : 0 < m) (j : ℤ) (n : ℕ) :
    (((logBounds m j n).1 : ℚ) : ℝ) ≤ Real.log (m : ℝ) + (j : ℝ) * Real.log 2 ∧
    Real.log (m : ℝ) + (j : ℝ) * Real.log 2 ≤ (((logBounds m j n).2 : ℚ) : ℝ) := by
  obtain ⟨b1, b2⟩ := atBounds_sound m hm n
  obtain ⟨c1, c2⟩ := atBounds_sound 2 (by norm_num) n
  push_cast at c1 c2
  unfold logBounds
  simp only []
  push_cast
  rcases le_total (0 : ℝ) (j : ℝ) with hj | hj
  · constructor
    · have : min ((j : ℝ) * ((atBounds 2 n).1 : ℝ)) ((j : ℝ) * ((atBounds 2 n).2 : ℝ)) ≤ (j : ℝ) * Real.log 2 :=
        (min_le_left _ _).trans (by gcongr)
      linarith
    · have : (j : ℝ) * Real.log 2 ≤ max ((j : ℝ) * ((atBounds 2 n).1 : ℝ)) ((j : ℝ) * ((atBounds 2 n).2 : ℝ)) :=
        (by gcongr : (j : ℝ) * Real.log 2 ≤ (j : ℝ) * ((atBounds 2 n).2 : ℝ)).trans (le_max_right _ _)
      linarith
  · constructor
    · have : min ((j : ℝ) * ((atBounds 2 n).1 : ℝ)) ((j : ℝ) * ((atBounds 2 n).2 : ℝ)) ≤ (j : ℝ) * Real.log 2 :=
        (min_le_right _ _).trans (by nlinarith)
      linarith
    · have : (j : ℝ) * Real.log 2 ≤ max ((j : ℝ) * ((atBounds 2 n).1 : ℝ)) ((j : ℝ) * ((atBounds 2 n).2 : ℝ)) :=
        (by nlinarith : (j : ℝ) * Real.log 2 ≤ (j : ℝ) * ((atBounds 2 n).1 : ℝ)).trans (le_max_left _ _)
      linarith

theorem tableOK_of (h : tblCheck 25 = true) : TableOK := by
  intro k hk1 hk2
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  unfold tblCheck at h
  rw [List.all_eq_true] at h
  have hi := h i (List.mem_range.mpr (by omega))
  rw [List.any_eq_true] at hi
  obtain ⟨e, he, hi⟩ := hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨⟨hlo, hhi⟩, hb1, hb2⟩ := hi
  have hm : (0 : ℚ) < ((i + 1 : ℕ) : ℚ) / 2 ^ e := by positivity
  obtain ⟨s1, s2⟩ := logBounds_sound _ hm ((e : ℤ) - 8) 25
  have key : Real.log (((i + 1 : ℕ) : ℝ) / 256)
      = Real.log ((((i + 1 : ℕ) : ℚ) / 2 ^ e : ℚ) : ℝ) + (((e : ℤ) - 8 : ℤ) : ℝ) * Real.log 2 := by
    push_cast
    have h2e : (0:ℝ) < 2 ^ e := by positivity
    have hk : (0:ℝ) < ((i : ℝ) + 1) := by positivity
    rw [Real.log_div hk.ne' h2e.ne', Real.log_pow,
      show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_div hk.ne' (by positivity), Real.log_pow]
    ring
  rw [key]
  constructor
  · refine le_trans ?_ s1
    exact_mod_cast hb1
  · refine le_trans s2 ?_
    exact_mod_cast hb2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tableOK : TableOK := tableOK_of (by decide +kernel)

theorem refOK_of (a m : ℚ) (j : ℤ) (hm : 0 < m) (ha : (a : ℝ) = (m : ℝ) * 2 ^ j)
    (h : refLo a ≤ (logBounds m j 25).1 ∧ (logBounds m j 25).2 ≤ refHi a) : RefOK a := by
  obtain ⟨s1, s2⟩ := logBounds_sound m hm j 25
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have : Real.log (a : ℝ) = Real.log (m : ℝ) + (j : ℝ) * Real.log 2 := by
    rw [ha, Real.log_mul hm'.ne' (by positivity), Real.log_zpow]
  unfold RefOK
  rw [this]
  constructor
  · exact le_trans (by exact_mod_cast h.1) s1
  · exact le_trans s2 (by exact_mod_cast h.2)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem refOK_quarter : RefOK (1/4) := refOK_of _ 1 (-2) (by norm_num) (by norm_num) (by decide +kernel)
theorem refOK_3quarter : RefOK (3/4) := refOK_of _ (3/2) (-1) (by norm_num) (by norm_num) (by decide +kernel)
theorem refOK_3eighth : RefOK (3/8) := refOK_of _ (3/2) (-2) (by norm_num) (by norm_num) (by decide +kernel)
theorem refOK_5eighth : RefOK (5/8) := refOK_of _ (5/4) (-1) (by norm_num) (by norm_num) (by decide +kernel)
theorem refOK_tenth : RefOK (1/10) := refOK_of _ (8/5) (-4) (by norm_num) (by norm_num) (by decide +kernel)
theorem refOK_9tenth : RefOK (9/10) := refOK_of _ (9/5) (-1) (by norm_num) (by norm_num) (by decide +kernel)
theorem refOK_half : RefOK (1/2) := refOK_of _ 1 (-1) (by norm_num) (by norm_num) (by decide +kernel)

end PCG.Cert
