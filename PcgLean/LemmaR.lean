import PcgLean.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lemma R: reduction of the two-bit inequalities from `[0,1]³` to `[0,1]²`

Main results (statements are the trust base):
* `PCG.lemmaR` : for `(s,t₀,t₁) ∈ [0,1]³` there is `p ∈ [0,1]` whose tilt point has the same
  `σ` and a bracket no larger.
* `PCG.F3_nonneg_of_G2_nonneg` : `G ≥ 0` on `[0,1]²` ⇒ `F ≥ 0` on `[0,1]³`.
* `PCG.J1_of_G2`, `PCG.J2_of_G2` : the certificate's two-variable claims (with the parameter
  tuples of `twobit_certificate_v2.py`, `make_case`) imply (J1), (J2).
-/

open Real Set

noncomputable section

namespace PCG

/-! ## Step 0: a Bregman-type log inequality and nonnegativity of `klb` -/

/-- For `y ∈ [0,1]` and `t ∈ (0,1)`: `y - t ≤ y * log (y / t)`. -/
lemma aux_ylogyt {y t : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    y - t ≤ y * log (y / t) := by
  obtain ⟨ht0, _ht1⟩ := ht
  rcases eq_or_lt_of_le hy.1 with hy0 | hy0
  · simp [← hy0]; linarith
  · have hxpos : 0 < y / t := div_pos hy0 ht0
    have hlog := Real.one_sub_inv_le_log_of_pos hxpos
    have hinv : (y / t)⁻¹ = t / y := by field_simp
    rw [hinv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hy0.le
    have heq : y * (1 - t / y) = y - t := by field_simp
    rw [heq] at hmul
    exact hmul

/-- `klb` is nonnegative whenever the reference point `t` is interior. -/
lemma klb_nonneg {y t : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    0 ≤ klb y t := by
  have ht' : (1 - t) ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hy' : (1 - y) ∈ Icc (0:ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h1 := aux_ylogyt hy ht
  have h2 := aux_ylogyt hy' ht'
  unfold klb
  linarith [h1, h2]

/-! ## Step 1: facts about `tilt` -/

/-- The denominator of `tilt a p` is strictly positive on the square. -/
lemma tilt_denom_pos {a p : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) :
    0 < a * p + (1 - a) * (1 - p) := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hp0, hp1⟩ := hp
  rcases le_total p (1/2) with h | h
  · have h1 : 0 < (1 - a) * (1 - p) := mul_pos (by linarith) (by linarith)
    nlinarith [mul_nonneg ha0.le hp0]
  · have h2 : 0 < a * p := mul_pos ha0 (by linarith)
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - a) (by linarith : (0:ℝ) ≤ 1 - p)]

@[simp] lemma tilt_zero (a : ℝ) : tilt a 0 = 0 := by simp [tilt]

lemma tilt_one {a : ℝ} (ha : a ≠ 0) : tilt a 1 = 1 := by
  unfold tilt
  have h : a * 1 + (1 - a) * (1 - 1) = a := by ring
  rw [h, mul_one]
  exact div_self ha

lemma tilt_mem_Icc {a p : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) :
    tilt a p ∈ Icc (0:ℝ) 1 := by
  have hD := tilt_denom_pos ha hp
  unfold tilt
  refine ⟨div_nonneg (mul_nonneg ha.1.le hp.1) hD.le, ?_⟩
  rw [div_le_one hD]
  nlinarith [mul_nonneg (by linarith [ha.2] : (0:ℝ) ≤ 1 - a) (by linarith [hp.2] : (0:ℝ) ≤ 1 - p)]

lemma tilt_mem_Ioo {a p : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1) :
    tilt a p ∈ Ioo (0:ℝ) 1 := by
  have hD := tilt_denom_pos ha ⟨hp.1.le, hp.2.le⟩
  unfold tilt
  refine ⟨div_pos (mul_pos ha.1 hp.1) hD, ?_⟩
  rw [div_lt_one hD]
  nlinarith [mul_pos (by linarith [ha.2] : (0:ℝ) < 1 - a) (by linarith [hp.2] : (0:ℝ) < 1 - p)]

lemma tilt_continuousOn {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (tilt a) (Icc (0:ℝ) 1) := by
  have hnum : Continuous (fun p : ℝ => a * p) := continuous_const.mul continuous_id
  have hden : Continuous (fun p : ℝ => a * p + (1 - a) * (1 - p)) :=
    (continuous_const.mul continuous_id).add
      (continuous_const.mul (continuous_const.sub continuous_id))
  have hcont : ContinuousOn (fun p : ℝ => a * p / (a * p + (1 - a) * (1 - p))) (Icc (0:ℝ) 1) :=
    ContinuousOn.div hnum.continuousOn hden.continuousOn (fun p hp => (tilt_denom_pos ha hp).ne')
  exact hcont

/-! ## Step 2: the three-point (Bregman) identity for `klb` -/

/-- For `y ≥ 0` and `a > 0`: `y * log (y/a) = y * log y - y * log a`.
(True even at `y = 0` since `log 0 = 0` makes both sides `0`.) -/
lemma aux_mul_log_div (y a : ℝ) (ha : 0 < a) (hy : 0 ≤ y) :
    y * log (y / a) = y * log y - y * log a := by
  rcases eq_or_lt_of_le hy with h | h
  · obtain rfl : y = 0 := h.symm
    simp
  · rw [Real.log_div h.ne' ha.ne']
    ring

/-- The three-point identity for `klb`: for `a ∈ (0,1)`, `ys ∈ (0,1)`, `y ∈ [0,1]`,
`klb y a = klb ys a + klb y ys + (y - ys) * (log (ys/a) - log ((1-ys)/(1-a)))`. -/
lemma three_point {a ys y : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hys : ys ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) :
    klb y a = klb ys a + klb y ys +
      (y - ys) * (log (ys / a) - log ((1 - ys) / (1 - a))) := by
  obtain ⟨hys0, hys1⟩ := hys
  obtain ⟨hy0, hy1⟩ := hy
  have e1 : y * log (y / a) = y * log y - y * log a := aux_mul_log_div y a ha0 hy0
  have e2 : (1 - y) * log ((1 - y) / (1 - a)) = (1 - y) * log (1 - y) - (1 - y) * log (1 - a) :=
    aux_mul_log_div (1 - y) (1 - a) (by linarith) (by linarith)
  have e3 : ys * log (ys / a) = ys * log ys - ys * log a := aux_mul_log_div ys a ha0 hys0.le
  have e4 : (1 - ys) * log ((1 - ys) / (1 - a))
      = (1 - ys) * log (1 - ys) - (1 - ys) * log (1 - a) :=
    aux_mul_log_div (1 - ys) (1 - a) (by linarith) (by linarith)
  have e5 : y * log (y / ys) = y * log y - y * log ys := aux_mul_log_div y ys hys0 hy0
  have e6 : (1 - y) * log ((1 - y) / (1 - ys))
      = (1 - y) * log (1 - y) - (1 - y) * log (1 - ys) :=
    aux_mul_log_div (1 - y) (1 - ys) (by linarith) (by linarith)
  have hLa : log (ys / a) = log ys - log a := Real.log_div hys0.ne' ha0.ne'
  have hLb : log ((1 - ys) / (1 - a)) = log (1 - ys) - log (1 - a) :=
    Real.log_div (by linarith) (by linarith)
  unfold klb
  rw [e1, e2, e3, e4, e5, e6, hLa, hLb]
  ring

/-- Symmetry of `klb`: `klb (1-t) (1-x) = klb t x`. -/
lemma klb_symm (t x : ℝ) : klb (1 - t) (1 - x) = klb t x := by
  have e1 : (1 - (1 - t)) = t := by ring
  have e2 : (1 - (1 - x)) = x := by ring
  unfold klb
  rw [e1, e2]
  ring

/-- The logit identity: for `a ∈ (0,1)`, `p ∈ (0,1)`, with `y* = tilt a p`,
`log (y*/a) - log ((1-y*)/(1-a)) = log p - log (1-p)`. -/
lemma logit_identity {a p : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1) :
    log (tilt a p / a) - log ((1 - tilt a p) / (1 - a)) = log p - log (1 - p) := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hp0, hp1⟩ := hp
  have hD : 0 < a * p + (1 - a) * (1 - p) := tilt_denom_pos ⟨ha0, ha1⟩ ⟨hp0.le, hp1.le⟩
  have h1a : (0:ℝ) < 1 - a := by linarith
  have hy : tilt a p = a * p / (a * p + (1 - a) * (1 - p)) := rfl
  have h1 : tilt a p / a = p / (a * p + (1 - a) * (1 - p)) := by
    rw [hy, div_div, div_eq_div_iff (by positivity) hD.ne']
    ring
  have hnum : 1 - tilt a p = (1 - a) * (1 - p) / (a * p + (1 - a) * (1 - p)) := by
    rw [hy]
    field_simp [hD.ne']
    ring
  have h2 : (1 - tilt a p) / (1 - a) = (1 - p) / (a * p + (1 - a) * (1 - p)) := by
    rw [hnum]
    field_simp [hD.ne', h1a.ne']
  rw [h1, h2, Real.log_div hp0.ne' hD.ne', Real.log_div (by linarith : (1:ℝ) - p ≠ 0) hD.ne']
  ring

/-! ## Step 3: helper facts for the boundary cases `p = 0`, `p = 1` -/

lemma mul_klb_zero_le {c t a : ℝ} (h : c * t = 0) : c * klb 0 a ≤ c * klb t a := by
  rcases mul_eq_zero.mp h with h1 | h1 <;> simp [h1]

lemma mul_klb_one_le {c t a : ℝ} (h : c * (1 - t) = 0) : c * klb 1 a ≤ c * klb t a := by
  rcases mul_eq_zero.mp h with h1 | h1
  · simp [h1]
  · have : t = 1 := by linarith
    simp [this]

/-- If `x, y ≥ 0` and `x + y = 0` then `x = 0`. -/
lemma eq_zero_of_add_eq_zero_left {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 0) :
    x = 0 :=
  le_antisymm (by linarith) hx

/-! ## Lemma R -/

/-- Lemma R. -/
theorem lemmaR {a₀ a₁ s t₀ t₁ : ℝ} (ha₀ : a₀ ∈ Ioo (0:ℝ) 1) (ha₁ : a₁ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) (ht₀ : t₀ ∈ Icc (0:ℝ) 1) (ht₁ : t₁ ∈ Icc (0:ℝ) 1) :
    ∃ p ∈ Icc (0:ℝ) 1,
      (1 - s) * tilt a₀ p + s * tilt a₁ p = (1 - s) * t₀ + s * t₁ ∧
      (1 - s) * klb (tilt a₀ p) a₀ + s * klb (tilt a₁ p) a₁
        ≤ (1 - s) * klb t₀ a₀ + s * klb t₁ a₁ := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨ht00, ht01⟩ := ht₀
  obtain ⟨ht10, ht11⟩ := ht₁
  set σ : ℝ := (1 - s) * t₀ + s * t₁ with hσdef
  have hσ : σ ∈ Icc (0:ℝ) 1 := by
    constructor
    · nlinarith
    · nlinarith
  have hcont : ContinuousOn (fun p => (1 - s) * tilt a₀ p + s * tilt a₁ p) (Icc (0:ℝ) 1) :=
    (continuousOn_const.mul (tilt_continuousOn ha₀)).add
      (continuousOn_const.mul (tilt_continuousOn ha₁))
  have h0 : (fun p => (1 - s) * tilt a₀ p + s * tilt a₁ p) 0 = 0 := by simp
  have h1 : (fun p => (1 - s) * tilt a₀ p + s * tilt a₁ p) 1 = 1 := by
    simp [tilt_one ha₀.1.ne', tilt_one ha₁.1.ne']
  have hmem : σ ∈ Icc ((fun p => (1 - s) * tilt a₀ p + s * tilt a₁ p) 0)
      ((fun p => (1 - s) * tilt a₀ p + s * tilt a₁ p) 1) := by
    rw [h0, h1]; exact hσ
  have hsub := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hcont hmem
  obtain ⟨p, hp, hpeq⟩ := hsub
  simp only at hpeq
  refine ⟨p, hp, hpeq, ?_⟩
  -- Case split on whether p is a boundary point.
  rcases eq_or_lt_of_le hp.1 with hp0 | hp0
  · -- p = 0
    have hpz : p = 0 := hp0.symm
    subst hpz
    simp only [tilt_zero, mul_zero, add_zero] at hpeq ⊢
    have hzero : (1 - s) * t₀ + s * t₁ = 0 := by rw [← hσdef]; exact hpeq.symm
    have h1s : 0 ≤ (1 - s) * t₀ := mul_nonneg (by linarith) ht00
    have h2s : 0 ≤ s * t₁ := mul_nonneg hs0 ht10
    have e1 : (1 - s) * t₀ = 0 := eq_zero_of_add_eq_zero_left h1s h2s hzero
    have e2 : s * t₁ = 0 := by
      have := eq_zero_of_add_eq_zero_left h2s h1s (by linarith)
      linarith
    have i1 := mul_klb_zero_le (a := a₀) e1
    have i2 := mul_klb_zero_le (a := a₁) e2
    linarith
  · rcases eq_or_lt_of_le hp.2 with hp1' | hp1'
    · -- p = 1
      have hpo : p = 1 := hp1'
      subst hpo
      simp only [tilt_one ha₀.1.ne', tilt_one ha₁.1.ne', mul_one] at hpeq ⊢
      have hone : (1 - s) * t₀ + s * t₁ = 1 := by rw [← hσdef]; linarith [hpeq]
      have halg : (1 - s) * (1 - t₀) + s * (1 - t₁) = 1 - ((1 - s) * t₀ + s * t₁) := by ring
      have hzero2 : (1 - s) * (1 - t₀) + s * (1 - t₁) = 0 := by rw [halg, hone]; ring
      have h1s : 0 ≤ (1 - s) * (1 - t₀) := mul_nonneg (by linarith) (by linarith)
      have h2s : 0 ≤ s * (1 - t₁) := mul_nonneg hs0 (by linarith)
      have e1 : (1 - s) * (1 - t₀) = 0 := eq_zero_of_add_eq_zero_left h1s h2s hzero2
      have e2 : s * (1 - t₁) = 0 := by
        have := eq_zero_of_add_eq_zero_left h2s h1s (by linarith)
        linarith
      have i1 := mul_klb_one_le (a := a₀) e1
      have i2 := mul_klb_one_le (a := a₁) e2
      linarith
    · -- p ∈ (0,1)
      have hpI : p ∈ Ioo (0:ℝ) 1 := ⟨hp0, hp1'⟩
      have hy0mem : tilt a₀ p ∈ Ioo (0:ℝ) 1 := tilt_mem_Ioo ha₀ hpI
      have hy1mem : tilt a₁ p ∈ Ioo (0:ℝ) 1 := tilt_mem_Ioo ha₁ hpI
      have id0 := three_point ha₀.1 ha₀.2 hy0mem (⟨ht00, ht01⟩ : t₀ ∈ Icc (0:ℝ) 1)
      have id1 := three_point ha₁.1 ha₁.2 hy1mem (⟨ht10, ht11⟩ : t₁ ∈ Icc (0:ℝ) 1)
      have hL0 : log (tilt a₀ p / a₀) - log ((1 - tilt a₀ p) / (1 - a₀)) = log p - log (1 - p) :=
        logit_identity ha₀ hpI
      have hL1 : log (tilt a₁ p / a₁) - log ((1 - tilt a₁ p) / (1 - a₁)) = log p - log (1 - p) :=
        logit_identity ha₁ hpI
      have hnn0 : 0 ≤ klb t₀ (tilt a₀ p) := klb_nonneg ⟨ht00, ht01⟩ hy0mem
      have hnn1 : 0 ≤ klb t₁ (tilt a₁ p) := klb_nonneg ⟨ht10, ht11⟩ hy1mem
      -- combine
      have key : (1 - s) * klb t₀ a₀ + s * klb t₁ a₁
          - ((1 - s) * klb (tilt a₀ p) a₀ + s * klb (tilt a₁ p) a₁)
          = (1 - s) * klb t₀ (tilt a₀ p) + s * klb t₁ (tilt a₁ p)
            + (log p - log (1 - p)) *
              ((1 - s) * (t₀ - tilt a₀ p) + s * (t₁ - tilt a₁ p)) := by
        rw [id0, id1, hL0, hL1]; ring
      have hzero : (1 - s) * (t₀ - tilt a₀ p) + s * (t₁ - tilt a₁ p) = 0 := by
        have heq : (1 - s) * (t₀ - tilt a₀ p) + s * (t₁ - tilt a₁ p)
            = ((1 - s) * t₀ + s * t₁) - ((1 - s) * tilt a₀ p + s * tilt a₁ p) := by ring
        rw [heq, ← hσdef, hpeq, sub_self]
      rw [hzero, mul_zero, add_zero] at key
      linarith [key, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - s) hnn0, mul_nonneg hs0 hnn1]

/-! ## From `G ≥ 0` on the square to `F ≥ 0` on the cube -/

/-- `G ≥ 0` on the square implies `F ≥ 0` on the cube. -/
theorem F3_nonneg_of_G2_nonneg {θ C a_s a₀ a₁ a_σ : ℝ} (hC : 0 ≤ C)
    (ha₀ : a₀ ∈ Ioo (0:ℝ) 1) (ha₁ : a₁ ∈ Ioo (0:ℝ) 1)
    (hG : ∀ s ∈ Icc (0:ℝ) 1, ∀ p ∈ Icc (0:ℝ) 1, 0 ≤ G2 θ C a_s a₀ a₁ a_σ s p) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t₀ ∈ Icc (0:ℝ) 1, ∀ t₁ ∈ Icc (0:ℝ) 1,
      0 ≤ F3 θ C a_s a₀ a₁ a_σ s t₀ t₁ := by
  intro s hs t₀ ht₀ t₁ ht₁
  obtain ⟨p, hp, hσeq, hbracket⟩ := lemmaR ha₀ ha₁ hs ht₀ ht₁
  have hGp := hG s hs p hp
  unfold G2 at hGp
  unfold F3 at hGp ⊢
  rw [hσeq] at hGp
  have hmul := mul_le_mul_of_nonneg_left hbracket hC
  linarith [hGp, hmul]

/-! ## The certificate cases -/

lemma xs_mem_Ioo {q : ℝ} (hq : 2 ≤ q) : xs q ∈ Ioo (0:ℝ) 1 := by
  unfold xs
  constructor
  · apply div_pos <;> linarith
  · rw [div_lt_one (by linarith : (0:ℝ) < 2 * q)]
    linarith

lemma one_sub_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : (1 - x) ∈ Ioo (0:ℝ) 1 :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

lemma rr_mem_Ioo {q : ℝ} (hq : 2 ≤ q) : rr q ∈ Ioo (0:ℝ) 1 := by
  have hq0 : (0:ℝ) < q := by linarith
  have hden : (0:ℝ) < q ^ 2 + 1 := by positivity
  have hqm1 : (0:ℝ) < q - 1 := by linarith
  have hsq : (0:ℝ) < (q - 1) ^ 2 := by positivity
  unfold rr
  constructor
  · rw [sub_pos, div_lt_iff₀ hden]
    nlinarith [hsq]
  · have h1 : 0 ≤ q / (q ^ 2 + 1) := by positivity
    linarith
lemma half_mem_Ioo : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num

/-- The certificate's (J1) case, `Case("J1", xs, xs, 1-xs, beta, η₀, C₀)`, implies (J1). -/
theorem J1_of_G2 {q η₀ C₀ : ℝ} (hq : 2 ≤ q) (hC₀ : 0 ≤ C₀)
    (hG : ∀ s ∈ Icc (0:ℝ) 1, ∀ p ∈ Icc (0:ℝ) 1,
      0 ≤ G2 η₀ C₀ (xs q) (xs q) (1 - xs q) (beta q) s p) :
    J1 q η₀ C₀ := by
  have hxs := xs_mem_Ioo hq
  have h1mxs := one_sub_mem_Ioo hxs
  have hF := F3_nonneg_of_G2_nonneg hC₀ hxs h1mxs hG
  intro s t₀ t₁ hs ht₀ ht₁
  have ht₁' : (1 - t₁) ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
  have := hF s hs t₀ ht₀ (1 - t₁) ht₁'
  unfold F3 at this
  rw [klb_symm t₁ (xs q)] at this
  linarith [this]

/-- The certificate's (J2) case, `Case("J2", beta, r, 1/2, xs, κ₀, C₁)`, implies (J2). -/
theorem J2_of_G2 {q κ₀ C₁ : ℝ} (hq : 2 ≤ q) (hC₁ : 0 ≤ C₁)
    (hG : ∀ s ∈ Icc (0:ℝ) 1, ∀ p ∈ Icc (0:ℝ) 1,
      0 ≤ G2 κ₀ C₁ (beta q) (rr q) (1 / 2) (xs q) s p) :
    J2 q κ₀ C₁ := by
  have hrr := rr_mem_Ioo hq
  have hF := F3_nonneg_of_G2_nonneg hC₁ hrr half_mem_Ioo hG
  intro s t₀ t₁ hs ht₀ ht₁
  have := hF s hs t₀ ht₀ t₁ ht₁
  unfold F3 at this
  linarith [this]

end PCG
