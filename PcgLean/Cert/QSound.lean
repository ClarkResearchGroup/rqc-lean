import PcgLean.Cert.Spec
import PcgLean.LemmaR
import PcgLean.CondKL
open Real Set
namespace PCG.Cert

/-! ## Part 1: quadratic bounds for the Bernoulli KL -/

/-- Explicit form of `klb · a` (valid for all real `y`, with the convention `log 0 = 0`). -/
noncomputable def kg (a y : ℝ) : ℝ :=
  y * Real.log y - y * Real.log a + ((1 - y) * Real.log (1 - y) - (1 - y) * Real.log (1 - a))

lemma klb_eq_kg {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (y : ℝ) : klb y a = kg a y := by
  have h1 : a ≠ 0 := ha.1.ne'
  have h2 : 1 - a ≠ 0 := (sub_pos.2 ha.2).ne'
  have e1 : y * Real.log (y / a) = y * Real.log y - y * Real.log a := by
    by_cases hy : y = 0
    · simp [hy]
    · rw [Real.log_div hy h1]; ring
  have e2 : (1 - y) * Real.log ((1 - y) / (1 - a))
      = (1 - y) * Real.log (1 - y) - (1 - y) * Real.log (1 - a) := by
    by_cases hy : 1 - y = 0
    · rw [hy]; simp
    · rw [Real.log_div hy h2]; ring
  unfold klb kg
  rw [e1, e2]

lemma kg_continuous (a : ℝ) : Continuous (kg a) := by
  have h1 := Real.continuous_mul_log
  have h2 : Continuous fun y : ℝ => (1 - y) * Real.log (1 - y) :=
    h1.comp (continuous_const.sub continuous_id)
  show Continuous fun y : ℝ => y * Real.log y - y * Real.log a
      + ((1 - y) * Real.log (1 - y) - (1 - y) * Real.log (1 - a))
  exact (h1.sub (continuous_id.mul continuous_const)).add
    (h2.sub ((continuous_const.sub continuous_id).mul continuous_const))

lemma kg_hasDeriv (a : ℝ) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (kg a) (Real.log y - Real.log a - Real.log (1 - y) + Real.log (1 - a)) y := by
  have hy0 : y ≠ 0 := hy.1.ne'
  have hy1 : 1 - y ≠ 0 := (sub_pos.2 hy.2).ne'
  have d1 := Real.hasDerivAt_mul_log hy0
  have d2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x)) (-(Real.log (1 - y) + 1)) y := by
    have := (Real.hasDerivAt_mul_log hy1).comp y ((hasDerivAt_id y).const_sub 1)
    exact this.congr_deriv (by ring)
  have d3 : HasDerivAt (fun x : ℝ => x * Real.log a) (Real.log a) y := by
    simpa using (hasDerivAt_id y).mul_const (Real.log a)
  have d4 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - a)) (-Real.log (1 - a)) y := by
    simpa using ((hasDerivAt_id y).const_sub 1).mul_const (Real.log (1 - a))
  have := (d1.sub d3).add (d2.sub d4)
  show HasDerivAt (fun y : ℝ => y * Real.log y - y * Real.log a
      + ((1 - y) * Real.log (1 - y) - (1 - y) * Real.log (1 - a))) _ y
  convert this using 1
  ring


/-- Core monotonicity argument: if `ε (1/f - κ) ≥ 0` on `(a,b)` then `ε (D(b‖a) - κ (b-a)²/2) ≥ 0`. -/
lemma core_mono {a b ε κ : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ≤ 1) (hab : a ≤ b)
    (hcurv : ∀ y ∈ Ioo a b, 0 ≤ ε * (1 / (y * (1 - y)) - κ)) :
    0 ≤ ε * (kg a b - κ / 2 * (b - a) ^ 2) := by
  have hI : ∀ y ∈ Ico a b, y ∈ Ioo (0:ℝ) 1 := fun y hy => ⟨ha.1.trans_le hy.1, hy.2.trans_le hb⟩
  let h : ℝ → ℝ := fun y => ε * (Real.log y - Real.log a - Real.log (1 - y) + Real.log (1 - a)
      - κ * (y - a))
  have hh_deriv : ∀ y ∈ Ioo (0:ℝ) 1, HasDerivAt h (ε * (1 / (y * (1 - y)) - κ)) y := by
    intro y hy
    have hy0 : y ≠ 0 := hy.1.ne'
    have hy1 : 1 - y ≠ 0 := (sub_pos.2 hy.2).ne'
    have l1 := Real.hasDerivAt_log hy0
    have l2 := ((hasDerivAt_id y).const_sub 1).log hy1
    have l3 : HasDerivAt (fun x : ℝ => κ * (x - a)) κ y := by
      simpa using ((hasDerivAt_id y).sub_const a).const_mul κ
    have := ((((l1.sub_const (Real.log a)).sub l2).add_const (Real.log (1 - a))).sub l3).const_mul ε
    refine this.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hmono : MonotoneOn h (Ico a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico a b)
    · intro y hy; exact (hh_deriv y (hI y hy)).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ico] at hy
      exact (hh_deriv y (hI y ⟨hy.1.le, hy.2⟩)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ico] at hy
      rw [(hh_deriv y (hI y ⟨hy.1.le, hy.2⟩)).deriv]
      exact hcurv y hy
  have ha0 : h a = 0 := by simp [h]
  have hh_nn : ∀ y ∈ Ico a b, 0 ≤ h y := by
    intro y hy
    have := hmono ⟨le_rfl, lt_of_le_of_lt hy.1 hy.2⟩ hy hy.1
    rwa [ha0] at this
  let φ : ℝ → ℝ := fun y => ε * (kg a y - κ / 2 * (y - a) ^ 2)
  have hφ_deriv : ∀ y ∈ Ioo (0:ℝ) 1, HasDerivAt φ (h y) y := by
    intro y hy
    have d1 := kg_hasDeriv a hy
    have d2 : HasDerivAt (fun x : ℝ => κ / 2 * (x - a) ^ 2) (κ * (y - a)) y := by
      have := (((hasDerivAt_id y).sub_const a).pow 2).const_mul (κ / 2)
      refine this.congr_deriv ?_
      simp only [id]
      ring
    have := (d1.sub d2).const_mul ε
    refine this.congr_deriv ?_
    simp only [h]
  have hφ : MonotoneOn φ (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · have : Continuous φ :=
        ((kg_continuous a).sub (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).const_mul ε
      exact this.continuousOn
    · intro y hy
      rw [interior_Icc] at hy
      exact (hφ_deriv y ⟨ha.1.trans hy.1, hy.2.trans_le hb⟩).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [(hφ_deriv y ⟨ha.1.trans hy.1, hy.2.trans_le hb⟩).deriv]
      exact hh_nn y ⟨hy.1.le, hy.2⟩
  have := hφ ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hφa : φ a = 0 := by simp [φ, kg]
  rw [hφa] at this
  exact this


lemma core_mono_any {a b ε κ : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hcurv : ∀ y ∈ Ioo (min a b) (max a b), 0 ≤ ε * (1 / (y * (1 - y)) - κ)) :
    0 ≤ ε * (klb b a - κ / 2 * (b - a) ^ 2) := by
  rw [klb_eq_kg ha]
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab] at hcurv
    exact core_mono ha hb.2 hab hcurv
  · rw [min_eq_right hab, max_eq_left hab] at hcurv
    have ha' : (1 - a) ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have := core_mono (a := 1 - a) (b := 1 - b) (ε := ε) (κ := κ) ha' (by linarith [hb.1])
      (by linarith) (by
        intro y hy
        have := hcurv (1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
        have e : (1 - y) * (1 - (1 - y)) = y * (1 - y) := by ring
        rwa [e] at this)
    have e1 : kg a b = kg (1 - a) (1 - b) := by
      rw [← klb_eq_kg ha, ← klb_eq_kg ha', klb_symm]
    rw [e1]
    have e2 : (b - a) ^ 2 = (1 - b - (1 - a)) ^ 2 := by ring
    rw [e2]
    exact this

/-- (L) lower quadratic bound: `f ≤ M` on the interval between `a` and `b`. -/
lemma klb_lower {a b M : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hM : ∀ w : ℝ, min a b ≤ w → w ≤ max a b → w * (1 - w) ≤ M) :
    (b - a) ^ 2 / (2 * M) ≤ klb b a := by
  have hfa : 0 < a * (1 - a) := mul_pos ha.1 (by linarith [ha.2])
  have hMpos : 0 < M := lt_of_lt_of_le hfa (hM a (min_le_left _ _) (le_max_left _ _))
  have := core_mono_any (ε := 1) (κ := 1 / M) ha hb (by
    intro y hy
    have hy0 : 0 < y := lt_of_le_of_lt (le_min ha.1.le hb.1) hy.1
    have hy1 : y < 1 := lt_of_lt_of_le hy.2 (max_le ha.2.le hb.2)
    have hf : 0 < y * (1 - y) := mul_pos hy0 (by linarith)
    have hfM := hM y hy.1.le hy.2.le
    have : 1 / M ≤ 1 / (y * (1 - y)) := one_div_le_one_div_of_le hf hfM
    linarith)
  have e : (b - a) ^ 2 / (2 * M) = 1 / M / 2 * (b - a) ^ 2 := by field_simp
  rw [e]
  linarith

/-- (U) upper quadratic bound: `f ≥ m > 0` on the interval between `a` and `b`. -/
lemma klb_upper {a b m : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hm : 0 < m)
    (hM : ∀ w : ℝ, min a b ≤ w → w ≤ max a b → m ≤ w * (1 - w)) :
    klb b a ≤ (b - a) ^ 2 / (2 * m) := by
  have := core_mono_any (ε := -1) (κ := 1 / m) ha hb (by
    intro y hy
    have hfM := hM y hy.1.le hy.2.le
    have hf : 0 < y * (1 - y) := lt_of_lt_of_le hm hfM
    have : 1 / (y * (1 - y)) ≤ 1 / m := one_div_le_one_div_of_le hm hfM
    linarith)
  have e : (b - a) ^ 2 / (2 * m) = 1 / m / 2 * (b - a) ^ 2 := by field_simp
  rw [e]
  linarith

/-! ## Part 2: `fmax`, `fmin`, tilt facts -/

lemma fmax_ge (lo hi : ℚ) (w : ℝ) (h1 : (lo : ℝ) ≤ w) (h2 : w ≤ (hi : ℝ)) :
    w * (1 - w) ≤ ((fmax lo hi : ℚ) : ℝ) := by
  unfold fmax
  split_ifs with hc hc'
  · push_cast
    nlinarith [sq_nonneg (w - 1 / 2)]
  · have h3 : (hi : ℝ) < 1 / 2 := by
      have := (Rat.cast_lt (K := ℝ)).2 hc'
      push_cast at this
      exact this
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (by linarith : (0:ℝ) ≤ 1 - hi - w)]
  · have h3 : ¬ (hi : ℚ) < 1 / 2 := hc'
    have h4 : (1 / 2 : ℚ) < lo := by
      by_contra hh
      exact hc ⟨not_lt.1 hh, not_lt.1 h3⟩
    have h5 : (1 / 2 : ℝ) < lo := by
      have := (Rat.cast_lt (K := ℝ)).2 h4
      push_cast at this
      exact this
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : (0:ℝ) ≤ w + lo - 1)]

lemma fmin_le (lo hi : ℚ) (w : ℝ) (h1 : (lo : ℝ) ≤ w) (h2 : w ≤ (hi : ℝ)) :
    ((fmin lo hi : ℚ) : ℝ) ≤ w * (1 - w) := by
  unfold fmin
  push_cast
  rcases le_total w (1 / 2) with h | h
  · refine min_le_of_left_le ?_
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : (0:ℝ) ≤ 1 - w - lo)]
  · refine min_le_of_right_le ?_
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (by linarith : (0:ℝ) ≤ w + hi - 1)]


lemma q_cast_tilt (a p : ℚ) : ((Cert.tilt a p : ℚ) : ℝ) = PCG.tilt (a : ℝ) (p : ℝ) := by
  unfold Cert.tilt PCG.tilt
  push_cast
  rfl

lemma q_cast_sig (cs : Case) (s p : ℚ) :
    ((sig cs s p : ℚ) : ℝ)
      = (1 - (s : ℝ)) * PCG.tilt (cs.a0 : ℝ) (p : ℝ) + (s : ℝ) * PCG.tilt (cs.a1 : ℝ) (p : ℝ) := by
  unfold sig
  push_cast
  rw [q_cast_tilt, q_cast_tilt]

/-- exact linearisation `t_a(p) - a = g e / (1 - k e)`. -/
lemma tilt_sub_formula {a p : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) :
    PCG.tilt a p - a = 2 * a * (1 - a) * (2 * p - 1) / (1 - (1 - 2 * a) * (2 * p - 1)) := by
  have hD := tilt_denom_pos ha hp
  have h2 : 1 - (1 - 2 * a) * (2 * p - 1) = 2 * (a * p + (1 - a) * (1 - p)) := by ring
  rw [h2]
  unfold PCG.tilt
  field_simp
  ring

lemma q_tilt_mono_p {a p q : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    PCG.tilt a p ≤ PCG.tilt a q := by
  have hDp := tilt_denom_pos ha ⟨hp, hpq.trans hq⟩
  have hDq := tilt_denom_pos ha ⟨hp.trans hpq, hq⟩
  unfold PCG.tilt
  rw [div_le_div_iff₀ hDp hDq]
  nlinarith [mul_nonneg (mul_nonneg ha.1.le (by linarith [ha.2] : (0:ℝ) ≤ 1 - a)) (sub_nonneg.2 hpq)]

lemma q_tilt_mono_a {a a' p : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (ha' : a' ∈ Ioo (0:ℝ) 1) (haa : a ≤ a')
    (hp : p ∈ Icc (0:ℝ) 1) : PCG.tilt a p ≤ PCG.tilt a' p := by
  have hDa := tilt_denom_pos ha hp
  have hDa' := tilt_denom_pos ha' hp
  unfold PCG.tilt
  rw [div_le_div_iff₀ hDa hDa']
  nlinarith [mul_nonneg (mul_nonneg hp.1 (by linarith [hp.2] : (0:ℝ) ≤ 1 - p)) (sub_nonneg.2 haa)]

lemma tilt_denom' {a p : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) :
    0 < 1 - (1 - 2 * a) * (2 * p - 1) := by
  have := tilt_denom_pos ha hp
  nlinarith

lemma abs_k_lt {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) : |1 - 2 * a| < 1 := by
  rw [abs_lt]; constructor <;> linarith [ha.1, ha.2]

lemma tilt_abs_lb {a p E : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1)
    (hE : |2 * p - 1| ≤ E) :
    2 * a * (1 - a) * |2 * p - 1| / (1 + |1 - 2 * a| * E) ≤ |PCG.tilt a p - a| := by
  rw [tilt_sub_formula ha hp]
  have hD := tilt_denom' ha hp
  have hg : 0 < 2 * a * (1 - a) := by
    have := ha.1; have := ha.2; apply mul_pos; · linarith
    · linarith
  rw [abs_div, abs_of_pos hD, abs_mul, abs_of_pos hg]
  apply div_le_div_of_nonneg_left (by positivity) hD
  have h1 := neg_abs_le ((1 - 2 * a) * (2 * p - 1))
  rw [abs_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left hE (abs_nonneg (1 - 2 * a))
  linarith

lemma tilt_abs_ub {a p E : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1)
    (hE : |2 * p - 1| ≤ E) (hE3 : E ≤ 1) :
    |PCG.tilt a p - a| ≤ 2 * a * (1 - a) / (1 - |1 - 2 * a| * E) * |2 * p - 1| := by
  rw [tilt_sub_formula ha hp]
  have hD := tilt_denom' ha hp
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hE
  have hk := abs_k_lt ha
  have hk0 := abs_nonneg (1 - 2 * a)
  have hD' : 0 < 1 - |1 - 2 * a| * E := by nlinarith
  have hg : 0 < 2 * a * (1 - a) := by
    have := ha.1; have := ha.2; apply mul_pos; · linarith
    · linarith
  rw [abs_div, abs_of_pos hD, abs_mul, abs_of_pos hg, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_left (by positivity) hD'
  have h1 := le_abs_self ((1 - 2 * a) * (2 * p - 1))
  rw [abs_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left hE (abs_nonneg (1 - 2 * a))
  linarith


/-- Bounds for one branch `t_a(p)` on a box in `p`. -/
lemma branch_bounds {a p p1 p2 W E : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1)
    (hpp : p1 ≤ p) (hpp' : p ≤ p2) (hp1 : 0 ≤ p1) (hp2 : p2 ≤ 1)
    (hW : ∀ w : ℝ, min a (PCG.tilt a p1) ≤ w → w ≤ max a (PCG.tilt a p2) → w * (1 - w) ≤ W)
    (hE : |2 * p - 1| ≤ E) (hE3 : E ≤ 1) :
    (2 * a * (1 - a)) ^ 2 * |2 * p - 1| ^ 2 / ((1 + |1 - 2 * a| * E) ^ 2 * 2 * W)
        ≤ klb (PCG.tilt a p) a
    ∧ |PCG.tilt a p - a| ≤ 2 * a * (1 - a) / (1 - |1 - 2 * a| * E) * |2 * p - 1| := by
  refine ⟨?_, tilt_abs_ub ha hp hE hE3⟩
  have ht := tilt_mem_Icc ha hp
  have hm1 : PCG.tilt a p1 ≤ PCG.tilt a p := q_tilt_mono_p ha hp1 hpp hp.2
  have hm2 : PCG.tilt a p ≤ PCG.tilt a p2 := q_tilt_mono_p ha hp.1 hpp' hp2
  have hWl := klb_lower ha ht (fun w h1 h2 => hW w
    (le_trans (min_le_min le_rfl hm1) h1) (le_trans h2 (max_le_max le_rfl hm2)))
  have hWpos : 0 < W := by
    have hfa : 0 < a * (1 - a) := mul_pos ha.1 (by linarith [ha.2])
    exact lt_of_lt_of_le hfa (hW a (min_le_left _ _) (le_max_left _ _))
  have hg : 0 < 2 * a * (1 - a) := by
    have := ha.1; have := ha.2; apply mul_pos; · linarith
    · linarith
  have hk0 := abs_nonneg (1 - 2 * a)
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hE
  have hden : 0 < 1 + |1 - 2 * a| * E := by positivity
  have hlb := tilt_abs_lb ha hp hE
  have hsq : (2 * a * (1 - a) * |2 * p - 1| / (1 + |1 - 2 * a| * E)) ^ 2
      ≤ (PCG.tilt a p - a) ^ 2 := by
    rw [← sq_abs (PCG.tilt a p - a)]
    exact pow_le_pow_left₀ (by positivity) hlb 2
  have e : (2 * a * (1 - a)) ^ 2 * |2 * p - 1| ^ 2 / ((1 + |1 - 2 * a| * E) ^ 2 * 2 * W)
      = (2 * a * (1 - a) * |2 * p - 1| / (1 + |1 - 2 * a| * E)) ^ 2 / (2 * W) := by
    field_simp
  rw [e]
  calc _ ≤ (PCG.tilt a p - a) ^ 2 / (2 * W) := by gcongr
    _ ≤ _ := hWl

lemma lin_interp_le {s1 s s2 M0 M1 T : ℝ} (h1 : s1 ≤ s) (h2 : s ≤ s2)
    (hT1 : (1 - s1) * M0 + s1 * M1 ≤ T) (hT2 : (1 - s2) * M0 + s2 * M1 ≤ T) :
    (1 - s) * M0 + s * M1 ≤ T := by
  rcases le_total M0 M1 with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]


/-- The final 2×2 positive-semidefinite step. -/
lemma quad_final {th C Ws Wg κ Thi U V P : ℝ}
    (hα : 0 < th / (2 * Ws) - κ ^ 2 / (2 * Wg))
    (hc : (κ * Thi / (2 * Wg)) ^ 2 ≤ (th / (2 * Ws) - κ ^ 2 / (2 * Wg)) * (C * P - Thi ^ 2 / (2 * Wg))) :
    0 ≤ th * (U ^ 2 / (2 * Ws)) + C * P * V ^ 2 - (κ * U + Thi * V) ^ 2 / (2 * Wg) := by
  generalize hαd : th / (2 * Ws) - κ ^ 2 / (2 * Wg) = α at hα hc
  generalize hγd : C * P - Thi ^ 2 / (2 * Wg) = γ at hc
  generalize hcd : κ * Thi / (2 * Wg) = c at hc
  have hid : th * (U ^ 2 / (2 * Ws)) + C * P * V ^ 2 - (κ * U + Thi * V) ^ 2 / (2 * Wg)
      = α * U ^ 2 - 2 * c * U * V + γ * V ^ 2 := by
    rw [← hαd, ← hγd, ← hcd]
    ring
  rw [hid]
  have h1 : 0 ≤ α * (α * U ^ 2 - 2 * c * U * V + γ * V ^ 2) := by
    have e : α * (α * U ^ 2 - 2 * c * U * V + γ * V ^ 2)
        = (α * U - c * V) ^ 2 + (α * γ - c ^ 2) * V ^ 2 := by ring
    rw [e]
    have := mul_nonneg (sub_nonneg.2 hc) (sq_nonneg V)
    nlinarith [sq_nonneg (α * U - c * V)]
  exact (mul_nonneg_iff_of_pos_left hα).1 h1

/-- Real-variable core of `testQ_sound`. -/
lemma main_real {th C as a0 a1 asg s p s1 s2 p1 p2 Ws W0 W1 Wg E Thi : ℝ}
    (hth : 0 ≤ th) (hC : 0 ≤ C)
    (has : as ∈ Ioo (0:ℝ) 1) (ha0 : a0 ∈ Ioo (0:ℝ) 1) (ha1 : a1 ∈ Ioo (0:ℝ) 1)
    (hasg : asg ∈ Ioo (0:ℝ) 1) (ha01 : a0 ≤ a1)
    (hcons : (1 - as) * a0 + as * a1 = asg)
    (hs1 : 0 ≤ s1) (hss : s1 ≤ s) (hss' : s ≤ s2) (hs2 : s2 ≤ 1)
    (hp1 : 0 ≤ p1) (hpp : p1 ≤ p) (hpp' : p ≤ p2) (hp2 : p2 ≤ 1)
    (hWs : ∀ w : ℝ, min as s1 ≤ w → w ≤ max as s2 → w * (1 - w) ≤ Ws)
    (hW0 : ∀ w : ℝ, min a0 (PCG.tilt a0 p1) ≤ w → w ≤ max a0 (PCG.tilt a0 p2) →
      w * (1 - w) ≤ W0)
    (hW1 : ∀ w : ℝ, min a1 (PCG.tilt a1 p1) ≤ w → w ≤ max a1 (PCG.tilt a1 p2) →
      w * (1 - w) ≤ W1)
    (hWg : 0 < Wg)
    (hWg' : ∀ w : ℝ, min asg ((1 - s1) * PCG.tilt a0 p1 + s1 * PCG.tilt a1 p1) ≤ w →
      w ≤ max asg ((1 - s2) * PCG.tilt a0 p2 + s2 * PCG.tilt a1 p2) → Wg ≤ w * (1 - w))
    (hE : |2 * p - 1| ≤ E) (hE3 : E ≤ 1)
    (hT1 : (1 - s1) * (2 * a0 * (1 - a0) / (1 - |1 - 2 * a0| * E))
      + s1 * (2 * a1 * (1 - a1) / (1 - |1 - 2 * a1| * E)) ≤ Thi)
    (hT2 : (1 - s2) * (2 * a0 * (1 - a0) / (1 - |1 - 2 * a0| * E))
      + s2 * (2 * a1 * (1 - a1) / (1 - |1 - 2 * a1| * E)) ≤ Thi)
    (hα : 0 < th / (2 * Ws) - (a1 - a0) ^ 2 / (2 * Wg))
    (hc : ((a1 - a0) * Thi / (2 * Wg)) ^ 2 ≤ (th / (2 * Ws) - (a1 - a0) ^ 2 / (2 * Wg)) *
      (C * ((1 - s2) * (2 * a0 * (1 - a0)) ^ 2 / ((1 + |1 - 2 * a0| * E) ^ 2 * 2 * W0)
          + s1 * (2 * a1 * (1 - a1)) ^ 2 / ((1 + |1 - 2 * a1| * E) ^ 2 * 2 * W1))
        - Thi ^ 2 / (2 * Wg))) :
    0 ≤ G2 th C as a0 a1 asg s p := by
  have hpI : p ∈ Icc (0:ℝ) 1 := ⟨hp1.trans hpp, hpp'.trans hp2⟩
  have hs01 : s ∈ Icc (0:ℝ) 1 := ⟨hs1.trans hss, hss'.trans hs2⟩
  have hs1' : 0 ≤ 1 - s := by linarith [hs01.2]
  have hs2' : 0 ≤ 1 - s2 := by linarith
  have hs0 : 0 ≤ s := hs01.1
  have t0I := tilt_mem_Icc ha0 hpI
  have t1I := tilt_mem_Icc ha1 hpI
  have hV : 0 ≤ |2 * p - 1| := abs_nonneg _
  -- first term
  have F1 : th * ((s - as) ^ 2 / (2 * Ws)) ≤ th * klb s as :=
    mul_le_mul_of_nonneg_left (klb_lower has hs01 (fun w h1 h2 => hWs w
      (le_trans (min_le_min le_rfl hss) h1) (le_trans h2 (max_le_max le_rfl hss')))) hth
  -- branches
  obtain ⟨B0, U0⟩ := branch_bounds ha0 hpI hpp hpp' hp1 hp2 hW0 hE hE3
  obtain ⟨B1, U1⟩ := branch_bounds ha1 hpI hpp hpp' hp1 hp2 hW1 hE hE3
  set L0 := (2 * a0 * (1 - a0)) ^ 2 * |2 * p - 1| ^ 2 / ((1 + |1 - 2 * a0| * E) ^ 2 * 2 * W0) with hL0
  set L1 := (2 * a1 * (1 - a1)) ^ 2 * |2 * p - 1| ^ 2 / ((1 + |1 - 2 * a1| * E) ^ 2 * 2 * W1) with hL1
  have hW0pos : 0 < W0 := by
    have hfa : 0 < a0 * (1 - a0) := mul_pos ha0.1 (by linarith [ha0.2])
    exact lt_of_lt_of_le hfa (hW0 a0 (min_le_left _ _) (le_max_left _ _))
  have hW1pos : 0 < W1 := by
    have hfa : 0 < a1 * (1 - a1) := mul_pos ha1.1 (by linarith [ha1.2])
    exact lt_of_lt_of_le hfa (hW1 a1 (min_le_left _ _) (le_max_left _ _))
  have hE0 : 0 ≤ E := hV.trans hE
  have hL0nn : 0 ≤ L0 := by positivity
  have hL1nn : 0 ≤ L1 := by positivity
  have F2 : C * ((1 - s2) * L0 + s1 * L1)
      ≤ C * ((1 - s) * klb (PCG.tilt a0 p) a0 + s * klb (PCG.tilt a1 p) a1) := by
    apply mul_le_mul_of_nonneg_left _ hC
    have k0 := klb_nonneg t0I ha0
    have k1 := klb_nonneg t1I ha1
    have x0 : (1 - s2) * L0 ≤ (1 - s) * klb (PCG.tilt a0 p) a0 :=
      mul_le_mul (by linarith) B0 hL0nn hs1'
    have x1 : s1 * L1 ≤ s * klb (PCG.tilt a1 p) a1 :=
      mul_le_mul hss B1 hL1nn hs0
    linarith
  -- sigma
  have m0 : PCG.tilt a0 p1 ≤ PCG.tilt a0 p := q_tilt_mono_p ha0 hp1 hpp hpI.2
  have m1 : PCG.tilt a1 p1 ≤ PCG.tilt a1 p := q_tilt_mono_p ha1 hp1 hpp hpI.2
  have n0 : PCG.tilt a0 p ≤ PCG.tilt a0 p2 := q_tilt_mono_p ha0 hpI.1 hpp' hp2
  have n1 : PCG.tilt a1 p ≤ PCG.tilt a1 p2 := q_tilt_mono_p ha1 hpI.1 hpp' hp2
  have d01 : PCG.tilt a0 p ≤ PCG.tilt a1 p := q_tilt_mono_a ha0 ha1 ha01 hpI
  have hσA : (1 - s1) * PCG.tilt a0 p1 + s1 * PCG.tilt a1 p1
      ≤ (1 - s) * PCG.tilt a0 p + s * PCG.tilt a1 p := by
    linarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - s1) (sub_nonneg.2 m0),
      mul_nonneg hs1 (sub_nonneg.2 m1), mul_nonneg (sub_nonneg.2 hss) (sub_nonneg.2 d01)]
  have hσB : (1 - s) * PCG.tilt a0 p + s * PCG.tilt a1 p
      ≤ (1 - s2) * PCG.tilt a0 p2 + s2 * PCG.tilt a1 p2 := by
    linarith [mul_nonneg hs2' (sub_nonneg.2 n0),
      mul_nonneg (hs0.trans hss') (sub_nonneg.2 n1), mul_nonneg (sub_nonneg.2 hss') (sub_nonneg.2 d01)]
  have hσI : (1 - s) * PCG.tilt a0 p + s * PCG.tilt a1 p ∈ Icc (0:ℝ) 1 := by
    constructor
    · linarith [mul_nonneg hs1' t0I.1, mul_nonneg hs0 t1I.1]
    · linarith [mul_nonneg hs1' (sub_nonneg.2 t0I.2), mul_nonneg hs0 (sub_nonneg.2 t1I.2)]
  have F3' := klb_upper hasg hσI hWg (fun w h1 h2 => hWg' w
    (le_trans (min_le_min le_rfl hσA) h1) (le_trans h2 (max_le_max le_rfl hσB)))
  -- bound on |σ - a_σ|
  have hMi : (1 - s) * (2 * a0 * (1 - a0) / (1 - |1 - 2 * a0| * E))
      + s * (2 * a1 * (1 - a1) / (1 - |1 - 2 * a1| * E)) ≤ Thi :=
    lin_interp_le hss hss' hT1 hT2
  have hdec : (1 - s) * PCG.tilt a0 p + s * PCG.tilt a1 p - asg
      = (a1 - a0) * (s - as) + (1 - s) * (PCG.tilt a0 p - a0) + s * (PCG.tilt a1 p - a1) := by
    rw [← hcons]; ring
  have habs : |(1 - s) * PCG.tilt a0 p + s * PCG.tilt a1 p - asg|
      ≤ (a1 - a0) * |s - as| + Thi * |2 * p - 1| := by
    rw [hdec]
    have h3 := abs_add_three ((a1 - a0) * (s - as)) ((1 - s) * (PCG.tilt a0 p - a0))
      (s * (PCG.tilt a1 p - a1))
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ha01), abs_of_nonneg hs1',
      abs_of_nonneg hs0] at h3
    have x0 := mul_le_mul_of_nonneg_left U0 hs1'
    have x1 := mul_le_mul_of_nonneg_left U1 hs0
    have x2 := mul_le_mul_of_nonneg_right hMi hV
    linarith
  have hsq : ((1 - s) * PCG.tilt a0 p + s * PCG.tilt a1 p - asg) ^ 2
      ≤ ((a1 - a0) * |s - as| + Thi * |2 * p - 1|) ^ 2 := by
    rw [← sq_abs ((1 - s) * PCG.tilt a0 p + s * PCG.tilt a1 p - asg)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have F4 : klb ((1 - s) * PCG.tilt a0 p + s * PCG.tilt a1 p) asg
      ≤ ((a1 - a0) * |s - as| + Thi * |2 * p - 1|) ^ 2 / (2 * Wg) :=
    F3'.trans (by gcongr)
  -- the quadratic form
  have hU : (s - as) ^ 2 = |s - as| ^ 2 := (sq_abs _).symm
  rw [hU] at F1
  have hLP : (1 - s2) * L0 + s1 * L1
      = ((1 - s2) * (2 * a0 * (1 - a0)) ^ 2 / ((1 + |1 - 2 * a0| * E) ^ 2 * 2 * W0)
          + s1 * (2 * a1 * (1 - a1)) ^ 2 / ((1 + |1 - 2 * a1| * E) ^ 2 * 2 * W1))
        * |2 * p - 1| ^ 2 := by
    rw [hL0, hL1]; ring
  have hfin := quad_final (th := th) (C := C) (Ws := Ws) (Wg := Wg) (κ := a1 - a0) (Thi := Thi)
    (U := |s - as|) (V := |2 * p - 1|)
    (P := (1 - s2) * (2 * a0 * (1 - a0)) ^ 2 / ((1 + |1 - 2 * a0| * E) ^ 2 * 2 * W0)
          + s1 * (2 * a1 * (1 - a1)) ^ 2 / ((1 + |1 - 2 * a1| * E) ^ 2 * 2 * W1)) hα hc
  unfold PCG.G2 PCG.F3
  rw [hLP] at F2
  linarith


theorem testQ_sound (cs : Case) (hv : cs.Valid) {s1 s2 p1 p2 : ℚ}
    (hb : InUnit s1 s2 p1 p2) (h : testQ cs s1 s2 p1 p2 = true) : BoxOK cs s1 s2 p1 p2 := by
  intro s hs1 hs2 p hp1 hp2
  unfold testQ at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  generalize hEd : max |2 * p1 - 1| |2 * p2 - 1| = E at h
  generalize hWsd : fmax (min cs.as s1) (max cs.as s2) = Ws at h
  generalize hW0d : fmax (min cs.a0 (Cert.tilt cs.a0 p1)) (max cs.a0 (Cert.tilt cs.a0 p2)) = W0 at h
  generalize hW1d : fmax (min cs.a1 (Cert.tilt cs.a1 p1)) (max cs.a1 (Cert.tilt cs.a1 p2)) = W1 at h
  generalize hWgd : fmin (min cs.asg (sig cs s1 p1)) (max cs.asg (sig cs s2 p2)) = Wg at h
  generalize hThd : max ((1 - s1) * (2 * cs.a0 * (1 - cs.a0) / (1 - |1 - 2 * cs.a0| * E))
        + s1 * (2 * cs.a1 * (1 - cs.a1) / (1 - |1 - 2 * cs.a1| * E)))
      ((1 - s2) * (2 * cs.a0 * (1 - cs.a0) / (1 - |1 - 2 * cs.a0| * E))
        + s2 * (2 * cs.a1 * (1 - cs.a1) / (1 - |1 - 2 * cs.a1| * E))) = Thi at h
  obtain ⟨⟨hWg, hα⟩, hc⟩ := h
  have hs1r : (0:ℝ) ≤ s1 := by exact_mod_cast hb.s1_nn
  have hs2r : (s2:ℝ) ≤ 1 := by exact_mod_cast hb.s2_le
  have hp1r : (0:ℝ) ≤ p1 := by exact_mod_cast hb.p1_nn
  have hp2r : (p2:ℝ) ≤ 1 := by exact_mod_cast hb.p2_le
  have has : (cs.as : ℝ) ∈ Ioo (0:ℝ) 1 :=
    ⟨by exact_mod_cast hv.as_pos, by exact_mod_cast hv.as_lt⟩
  have ha0 : (cs.a0 : ℝ) ∈ Ioo (0:ℝ) 1 :=
    ⟨by exact_mod_cast hv.a0_pos, by exact_mod_cast lt_of_le_of_lt hv.a01 hv.a1_lt⟩
  have ha1 : (cs.a1 : ℝ) ∈ Ioo (0:ℝ) 1 :=
    ⟨by exact_mod_cast lt_of_lt_of_le hv.a0_pos hv.a01, by exact_mod_cast hv.a1_lt⟩
  have hasg : (cs.asg : ℝ) ∈ Ioo (0:ℝ) 1 :=
    ⟨by exact_mod_cast hv.asg_pos, by exact_mod_cast hv.asg_lt⟩
  have hcons : (1 - (cs.as : ℝ)) * cs.a0 + cs.as * cs.a1 = cs.asg := by exact_mod_cast hv.cons
  have hE1 : |2 * (p1 : ℝ) - 1| ≤ (E : ℝ) := by
    have : |2 * p1 - 1| ≤ E := by rw [← hEd]; exact le_max_left _ _
    exact_mod_cast this
  have hE2 : |2 * (p2 : ℝ) - 1| ≤ (E : ℝ) := by
    have : |2 * p2 - 1| ≤ E := by rw [← hEd]; exact le_max_right _ _
    exact_mod_cast this
  have hE3 : (E : ℝ) ≤ 1 := by
    have : E ≤ 1 := by
      rw [← hEd]
      refine max_le ?_ ?_
      · rw [abs_le]; constructor <;> linarith [hb.p1_nn, hb.p12, hb.p2_le]
      · rw [abs_le]; constructor <;> linarith [hb.p1_nn, hb.p12, hb.p2_le]
    exact_mod_cast this
  have hE : |2 * p - 1| ≤ (E : ℝ) := by
    have h1 := abs_le.1 hE1
    have h2 := abs_le.1 hE2
    rw [abs_le]; constructor <;> linarith
  have hT1 : (1 - (s1 : ℝ)) * (2 * (cs.a0 : ℝ) * (1 - cs.a0) / (1 - |1 - 2 * (cs.a0 : ℝ)| * (E : ℝ)))
      + s1 * (2 * (cs.a1 : ℝ) * (1 - cs.a1) / (1 - |1 - 2 * (cs.a1 : ℝ)| * (E : ℝ))) ≤ (Thi : ℝ) := by
    have : (1 - s1) * (2 * cs.a0 * (1 - cs.a0) / (1 - |1 - 2 * cs.a0| * E))
        + s1 * (2 * cs.a1 * (1 - cs.a1) / (1 - |1 - 2 * cs.a1| * E)) ≤ Thi := by
      rw [← hThd]; exact le_max_left _ _
    exact_mod_cast this
  have hT2 : (1 - (s2 : ℝ)) * (2 * (cs.a0 : ℝ) * (1 - cs.a0) / (1 - |1 - 2 * (cs.a0 : ℝ)| * (E : ℝ)))
      + s2 * (2 * (cs.a1 : ℝ) * (1 - cs.a1) / (1 - |1 - 2 * (cs.a1 : ℝ)| * (E : ℝ))) ≤ (Thi : ℝ) := by
    have : (1 - s2) * (2 * cs.a0 * (1 - cs.a0) / (1 - |1 - 2 * cs.a0| * E))
        + s2 * (2 * cs.a1 * (1 - cs.a1) / (1 - |1 - 2 * cs.a1| * E)) ≤ Thi := by
      rw [← hThd]; exact le_max_right _ _
    exact_mod_cast this
  unfold Greal
  refine main_real (Ws := (Ws : ℝ)) (W0 := (W0 : ℝ)) (W1 := (W1 : ℝ)) (Wg := (Wg : ℝ))
    (E := (E : ℝ)) (Thi := (Thi : ℝ)) (s1 := (s1 : ℝ)) (s2 := (s2 : ℝ)) (p1 := (p1 : ℝ))
    (p2 := (p2 : ℝ)) (by exact_mod_cast hv.th_nn) (by exact_mod_cast hv.C_nn)
    has ha0 ha1 hasg (by exact_mod_cast hv.a01) hcons hs1r hs1 hs2 hs2r hp1r hp1 hp2 hp2r
    ?_ ?_ ?_ (by exact_mod_cast hWg) ?_ hE hE3 hT1 hT2 (by exact_mod_cast hα) (by exact_mod_cast hc)
  · intro w h1 h2
    have := fmax_ge (min cs.as s1) (max cs.as s2) w (by push_cast; exact h1) (by push_cast; exact h2)
    rwa [hWsd] at this
  · intro w h1 h2
    have := fmax_ge (min cs.a0 (Cert.tilt cs.a0 p1)) (max cs.a0 (Cert.tilt cs.a0 p2)) w
      (by rw [Rat.cast_min, q_cast_tilt]; exact h1) (by rw [Rat.cast_max, q_cast_tilt]; exact h2)
    rwa [hW0d] at this
  · intro w h1 h2
    have := fmax_ge (min cs.a1 (Cert.tilt cs.a1 p1)) (max cs.a1 (Cert.tilt cs.a1 p2)) w
      (by rw [Rat.cast_min, q_cast_tilt]; exact h1) (by rw [Rat.cast_max, q_cast_tilt]; exact h2)
    rwa [hW1d] at this
  · intro w h1 h2
    have := fmin_le (min cs.asg (sig cs s1 p1)) (max cs.asg (sig cs s2 p2)) w
      (by rw [Rat.cast_min, q_cast_sig]; exact h1) (by rw [Rat.cast_max, q_cast_sig]; exact h2)
    rwa [hWgd] at this

end PCG.Cert
