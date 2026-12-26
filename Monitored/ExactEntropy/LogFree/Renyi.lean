import ExactEntropy.Variance.Pointwise
import RqcLean.Analysis.Entropy

/-!
# Log-free variance: Rényi sandwich and the pointwise bound on `d G`

`mh l = (1/d) ∑ √(d l i)`.  With `c = log d - Sent l`:
* `renyi_lower : -2 log (mh l) ≤ c`, `renyi_upper : c ≤ log (Variance.Pointwise.mt l 2)`;
* `dG_le_P : d G ≤ 1.065 a + 14.605 m̃₃/a + 13.54 a (0.7 s + 0.35 r⁴)` for every factorisation
  `√a · mh l = s r` with `s, r > 0`.  In the application `s = √a (1/d) tr X^{1/2}` and `r = (tr X/d)^{-1/2}`,
  so that the right side is linear in quantities whose expectations are known.  The factorisation is separated by
  `pow_four_le_of_pow_five`: `v⁴ ≤ 0.7 s + 0.35 r⁴` for `v⁵ = s r`.
-/

open Rqc
open Real Finset

namespace LogFree

open Variance.Pointwise

section
variable {d : ℕ} {l : Fin d → ℝ}

/-- `m̃_{1/2} = (1/d) ∑ √(d l i)`. -/
noncomputable def mh (l : Fin d → ℝ) : ℝ := (1 / (d : ℝ)) * ∑ i, Real.sqrt ((d : ℝ) * l i)

variable (hpos : ∀ i, 0 < l i) (hsum : ∑ i, l i = 1)
include hpos hsum

theorem mh_pos : 0 < mh l := by
  have hd := Rqc.dim_pos_of_sum_eq_one hpos hsum
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  unfold mh
  have : 0 < ∑ i, Real.sqrt ((d : ℝ) * l i) :=
    Finset.sum_pos (fun i _ => Real.sqrt_pos.2 (by have := hpos i; positivity)) Finset.univ_nonempty
  positivity

/-- `S ≤ 2 log ∑ √l` (weighted Jensen). -/
theorem Sent_le_two_log : Sent l ≤ 2 * Real.log (∑ i, Real.sqrt (l i)) := by
  have h := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := Finset.univ) (w := l)
    (p := fun i => (Real.sqrt (l i))⁻¹)
    (fun i _ => (hpos i).le) hsum (fun i _ => Set.mem_Ioi.2 (inv_pos.2 (Real.sqrt_pos.2 (hpos i))))
  simp only [smul_eq_mul] at h
  have e1 : ∀ i, l i * (Real.sqrt (l i))⁻¹ = Real.sqrt (l i) := fun i => by
    have hs := Real.sqrt_pos.2 (hpos i)
    have := Real.mul_self_sqrt (hpos i).le
    field_simp
    nlinarith [this]
  have e2 : ∀ i, l i * Real.log ((Real.sqrt (l i))⁻¹) = -(1 / 2) * (l i * Real.log (l i)) := fun i => by
    rw [Real.log_inv, Real.log_sqrt (hpos i).le]; ring
  simp only [e1, e2] at h
  rw [← Finset.mul_sum] at h
  unfold Sent
  have : ∑ i, l i * Real.log (l i) = -Sent l := by unfold Sent; ring
  rw [this] at h
  linarith

/-- lower Rényi sandwich: `-2 log m̃_{1/2} ≤ log d - S`. -/
theorem renyi_lower : -2 * Real.log (mh l) ≤ Real.log d - Sent l := by
  have hd := Rqc.dim_pos_of_sum_eq_one hpos hsum
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hsq : 0 < ∑ i, Real.sqrt (l i) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact Finset.sum_pos (fun i _ => Real.sqrt_pos.2 (hpos i)) Finset.univ_nonempty
  have hmh' : mh l = (∑ i, Real.sqrt (l i)) / Real.sqrt d := by
    unfold mh
    have : ∀ i, Real.sqrt ((d : ℝ) * l i) = Real.sqrt d * Real.sqrt (l i) := fun i => Real.sqrt_mul hd'.le _
    simp only [this]
    rw [← Finset.mul_sum]
    have h1 := Real.mul_self_sqrt hd'.le
    field_simp
    nlinarith [h1]
  rw [hmh', Real.log_div hsq.ne' (Real.sqrt_pos.2 hd').ne', Real.log_sqrt hd'.le]
  linarith [Sent_le_two_log hpos hsum]

/-- upper Rényi sandwich: `log d - S ≤ log m̃₂`. -/
theorem renyi_upper : Real.log d - Sent l ≤ Real.log (Variance.Pointwise.mt l 2) := by
  have hd := Rqc.dim_pos_of_sum_eq_one hpos hsum
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm2e : Variance.Pointwise.mt l 2 = (d : ℝ) * ∑ i, l i ^ 2 := by
    unfold Variance.Pointwise.mt; rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; field_simp
  have hsq : 0 < ∑ i, l i ^ 2 := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact Finset.sum_pos (fun i _ => by have := hpos i; positivity) Finset.univ_nonempty
  rw [hm2e, Real.log_mul hd'.ne' hsq.ne']
  linarith [neg_Sent_le hpos hsum]

end

/-! ### Scalar pieces -/

/-- weighted AM-GM: `v⁴ ≤ 0.7 s + 0.35 r⁴` for `v⁵ = s r` -/
theorem pow_four_le_of_pow_five {v s r : ℝ} (hv : 0 ≤ v) (hr : 0 < r) (h : v ^ 5 = s * r) :
    v ^ 4 ≤ 7 / 10 * s + 7 / 20 * r ^ 4 := by
  -- `(z - z₀)² (4z³ + 3z₀z² + 2z₀²z + z₀³) = 4z⁵ - 5z₀z⁴ + z₀⁵` at `z = v/r`, `z₀ = 8/7`
  have h1 : 0 ≤ (v - 8 / 7 * r) ^ 2 * (4 * v ^ 3 + 3 * (8 / 7 * r) * v ^ 2 + 2 * (8 / 7 * r) ^ 2 * v
      + (8 / 7 * r) ^ 3) := by positivity
  have h2 : (v - 8 / 7 * r) ^ 2 * (4 * v ^ 3 + 3 * (8 / 7 * r) * v ^ 2 + 2 * (8 / 7 * r) ^ 2 * v
      + (8 / 7 * r) ^ 3) = 4 * v ^ 5 - 40 / 7 * (r * v ^ 4) + (8 / 7) ^ 5 * r ^ 5 := by ring
  have h3 : 0 ≤ r ^ 5 := by positivity
  rw [h2, h] at h1
  have h4 : r * v ^ 4 ≤ r * (7 / 10 * s + 7 / 20 * r ^ 4) := by
    have e : r * (7 / 10 * s + 7 / 20 * r ^ 4) = 7 / 10 * (s * r) + 7 / 20 * r ^ 5 := by ring
    rw [e]
    linarith
  exact le_of_mul_le_mul_left h4 hr

theorem exp_neg_two_le' : exp (-2) ≤ (1 / 7.389 : ℝ) := by
  have h1 : (2718281828 / 1000000000 : ℝ) < exp 1 := by
    have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
  have h2 : exp 2 = exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
  have h3 : (7389 / 1000 : ℝ) < exp 2 := by rw [h2]; nlinarith
  rw [Real.exp_neg]
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  norm_num; linarith

/-- centring term, both sides. -/
theorem centring (m2 m3 mh a c s r : ℝ) (ha : 0 < a) (hm2 : 0 < m2) (hmh : 0 < mh) (hs : 0 < s) (hr : 0 < r)
    (h23 : m2 ^ 2 ≤ m3) (hlo : -2 * Real.log mh ≤ c) (hhi : c ≤ Real.log m2) (hsr : √a * mh = s * r) :
    2 * m2 * (Real.log a - c) ^ 2 ≤ 100 * exp (-2) * (m3 / a + a * (7 / 10 * s + 7 / 20 * r ^ 4)) := by
  have hE : 0 < exp (-2) := exp_pos _
  have hm3 : 0 ≤ m3 := le_trans (sq_nonneg _) h23
  have hdiv : 0 ≤ exp (-2) * (m3 / a) := by positivity
  have hnn2 : 0 ≤ exp (-2) * (a * (7 / 10 * s + 7 / 20 * r ^ 4)) := by positivity
  have h5 : m2 ^ 2 / a ≤ m3 / a := div_le_div_of_nonneg_right h23 ha.le
  have h5' : exp (-2) * (m2 ^ 2 / a) ≤ exp (-2) * (m3 / a) := mul_le_mul_of_nonneg_left h5 hE.le
  rcases le_or_gt (Real.log a) c with h | h
  · -- c ≥ log a
    have hw : 1 ≤ m2 / a := by
      have : Real.log a ≤ Real.log m2 := h.trans hhi
      have := (Real.log_le_log_iff ha hm2).1 this
      rw [le_div_iff₀ ha]; linarith
    have hlw : Real.log (m2 / a) = Real.log m2 - Real.log a := Real.log_div hm2.ne' ha.ne'
    have h1 : (Real.log a - c) ^ 2 ≤ Real.log (m2 / a) ^ 2 := by
      have : (Real.log a - c) ^ 2 = (c - Real.log a) ^ 2 := by ring
      rw [this]; apply pow_le_pow_left₀ (by linarith); rw [hlw]; linarith
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (log_sq_le _ hw)) (by linarith : 0 ≤ 2 * m2)
    have e : 2 * m2 * (4 * exp (-2) * (m2 / a)) = 8 * (exp (-2) * (m2 ^ 2 / a)) := by ring
    rw [e] at h3
    linarith
  · -- c < log a: `log a - c ≤ 2 log u` for `u = √a mh`, and `v = u^{1/5}`
    have hu0 : 0 < √a * mh := mul_pos (Real.sqrt_pos.2 ha) hmh
    have hlu : Real.log (√a * mh) = Real.log a / 2 + Real.log mh := by
      rw [Real.log_mul (Real.sqrt_pos.2 ha).ne' hmh.ne', Real.log_sqrt ha.le]
    have hu1 : 1 < √a * mh := (Real.log_pos_iff hu0.le).1 (by linarith)
    obtain ⟨v, hv1, hv5⟩ : ∃ v : ℝ, 1 ≤ v ∧ v ^ 5 = √a * mh :=
      ⟨(√a * mh) ^ (((5 : ℕ) : ℝ)⁻¹), Real.one_le_rpow hu1.le (by positivity),
        Real.rpow_inv_natCast_pow hu0.le (by norm_num)⟩
    have hl5 : Real.log (√a * mh) = 5 * Real.log v := by rw [← hv5, Real.log_pow]; norm_num
    have hl2 : Real.log (v ^ 2) = 2 * Real.log v := by rw [Real.log_pow]; norm_num
    have h2 := log_sq_le (v ^ 2) (one_le_pow₀ hv1)
    rw [hl2] at h2
    have h3 : (Real.log a - c) ^ 2 ≤ (10 * Real.log v) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h4 : (Real.log a - c) ^ 2 ≤ 100 * (exp (-2) * v ^ 2) := by
      have e : (10 * Real.log v) ^ 2 = 25 * (2 * Real.log v) ^ 2 := by ring
      rw [e] at h3
      linarith
    -- `m2 v² ≤ (m2²/a + a v⁴)/2`
    have key : 2 * (m2 * v ^ 2) ≤ m2 ^ 2 / a + a * v ^ 4 := by
      have e : m2 ^ 2 / a + a * v ^ 4 - 2 * (m2 * v ^ 2) = a * (m2 / a - v ^ 2) ^ 2 := by
        linear_combination (m2 / a - 2 * v ^ 2) * (mul_div_cancel₀ m2 ha.ne').symm
      have : 0 ≤ a * (m2 / a - v ^ 2) ^ 2 := by positivity
      linarith
    have h6 : v ^ 4 ≤ 7 / 10 * s + 7 / 20 * r ^ 4 :=
      pow_four_le_of_pow_five (by linarith) hr (hv5.trans hsr)
    have h7 : 2 * (m2 * v ^ 2) ≤ m3 / a + a * (7 / 10 * s + 7 / 20 * r ^ 4) :=
      key.trans (add_le_add h5 (mul_le_mul_of_nonneg_left h6 ha.le))
    calc 2 * m2 * (Real.log a - c) ^ 2 ≤ 2 * m2 * (100 * (exp (-2) * v ^ 2)) :=
          mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = 100 * exp (-2) * (2 * (m2 * v ^ 2)) := by ring
      _ ≤ 100 * exp (-2) * (m3 / a + a * (7 / 10 * s + 7 / 20 * r ^ 4)) :=
          mul_le_mul_of_nonneg_left h7 (by linarith)

section
variable {d : ℕ} {l : Fin d → ℝ}
variable (hpos : ∀ i, 0 < l i) (hsum : ∑ i, l i = 1)
include hpos hsum

/-- pointwise bound with centring left in: `dG ≤ 1.065 a + 1.065 m̃₃/a + 2 m̃₂ (log a - c)²`. -/
theorem dG_centred (a : ℝ) (ha : 0 < a) :
    (d : ℝ) * Rqc.sqLogVar l ≤ (1065 / 1000 : ℝ) * a + (1065 / 1000 : ℝ) * (Variance.Pointwise.mt l 3 / a)
      + 2 * Variance.Pointwise.mt l 2 * (Real.log a - (Real.log d - Sent l)) ^ 2 := by
  have hd := Rqc.dim_pos_of_sum_eq_one hpos hsum
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set c := Real.log d - Sent l with hc
  have hx : ∀ i, 0 < (d : ℝ) * l i := fun i => by have := hpos i; positivity
  have hG : (d : ℝ) * Rqc.sqLogVar l = (1 / (d : ℝ)) * ∑ i, ((d : ℝ) * l i) ^ 2 * (Real.log ((d : ℝ) * l i) - c) ^ 2 := by
    unfold Rqc.sqLogVar
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    have hl := hpos i
    rw [Real.log_mul hd'.ne' hl.ne', hc]
    field_simp; ring
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => term_pw ((d : ℝ) * l i) a c (hx i) ha)
  have hs1 : ∑ i, (d : ℝ) * l i = d := by rw [← Finset.mul_sum, hsum, mul_one]
  have hs3 : ∑ i, ((d : ℝ) * l i) ^ 3 = (d : ℝ) * Variance.Pointwise.mt l 3 := by
    unfold Variance.Pointwise.mt; field_simp
  have hs2 : ∑ i, ((d : ℝ) * l i) ^ 2 = (d : ℝ) * Variance.Pointwise.mt l 2 := by
    unfold Variance.Pointwise.mt; field_simp
  have hg : ∑ i, ((1065 / 1000 : ℝ) * (a * ((d : ℝ) * l i) + ((d : ℝ) * l i) ^ 3 / a)
        + 2 * (((d : ℝ) * l i) ^ 2 * (Real.log a - c) ^ 2))
      = (1065 / 1000 : ℝ) * a * d + ((1065 / 1000 : ℝ) / a) * ((d : ℝ) * Variance.Pointwise.mt l 3)
        + (2 * (Real.log a - c) ^ 2) * ((d : ℝ) * Variance.Pointwise.mt l 2) := by
    have : ∀ i, (1065 / 1000 : ℝ) * (a * ((d : ℝ) * l i) + ((d : ℝ) * l i) ^ 3 / a)
        + 2 * (((d : ℝ) * l i) ^ 2 * (Real.log a - c) ^ 2)
        = ((1065 / 1000 : ℝ) * a) * ((d : ℝ) * l i) + ((1065 / 1000 : ℝ) / a) * ((d : ℝ) * l i) ^ 3
          + (2 * (Real.log a - c) ^ 2) * ((d : ℝ) * l i) ^ 2 := fun i => by ring
    have t1 : ∑ i, ((1065 / 1000 : ℝ) * a) * ((d : ℝ) * l i) = ((1065 / 1000 : ℝ) * a) * d := by
      rw [← Finset.mul_sum, hs1]
    have t2 : ∑ i, ((1065 / 1000 : ℝ) / a) * ((d : ℝ) * l i) ^ 3
        = ((1065 / 1000 : ℝ) / a) * ((d : ℝ) * Variance.Pointwise.mt l 3) := by rw [← Finset.mul_sum, hs3]
    have t3 : ∑ i, (2 * (Real.log a - c) ^ 2) * ((d : ℝ) * l i) ^ 2
        = (2 * (Real.log a - c) ^ 2) * ((d : ℝ) * Variance.Pointwise.mt l 2) := by rw [← Finset.mul_sum, hs2]
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_add_distrib,
      t1, t2, t3]
  rw [hg] at hb
  have hbb := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
  rw [hG]
  have e5 : (1 / (d : ℝ)) * ((1065 / 1000 : ℝ) * a * d + ((1065 / 1000 : ℝ) / a) * ((d : ℝ) * Variance.Pointwise.mt l 3)
        + (2 * (Real.log a - c) ^ 2) * ((d : ℝ) * Variance.Pointwise.mt l 2))
      = (1065 / 1000 : ℝ) * a + (1065 / 1000 : ℝ) * (Variance.Pointwise.mt l 3 / a) + 2 * Variance.Pointwise.mt l 2 * (Real.log a - c) ^ 2 := by
    field_simp
  rw [e5] at hbb
  exact hbb

/-- **Lemma P**: for `a > 0` and `√a m̃_{1/2} = s r`,
`d G ≤ 1.065 a + 14.605 m̃₃/a + 13.54 a (0.7 s + 0.35 r⁴)`. -/
theorem dG_le_P (a : ℝ) (ha : 0 < a) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (hsr : √a * mh l = s * r) :
    (d : ℝ) * Rqc.sqLogVar l ≤ (1065 / 1000 : ℝ) * a + (14605 / 1000 : ℝ) * (Variance.Pointwise.mt l 3 / a)
      + (1354 / 100 : ℝ) * (a * (7 / 10 * s + 7 / 20 * r ^ 4)) := by
  have h0 := dG_centred hpos hsum a ha
  have hcen := centring (Variance.Pointwise.mt l 2) (Variance.Pointwise.mt l 3) (mh l) a (Real.log d - Sent l) s r
    ha (mt_pos hpos hsum 2) (mh_pos hpos hsum) hs hr (mt_two_sq_le hpos hsum) (renyi_lower hpos hsum)
    (renyi_upper hpos hsum) hsr
  have hm3 := mt_pos hpos hsum 3
  have hdiv : 0 ≤ Variance.Pointwise.mt l 3 / a := by positivity
  have hT : 0 ≤ a * (7 / 10 * s + 7 / 20 * r ^ 4) := by positivity
  have hE : 100 * exp (-2) ≤ (1354 / 100 : ℝ) :=
    (mul_le_mul_of_nonneg_left exp_neg_two_le' (by norm_num)).trans (by norm_num)
  have h1 := mul_le_mul_of_nonneg_right hE (add_nonneg hdiv hT)
  linarith

end
end LogFree
