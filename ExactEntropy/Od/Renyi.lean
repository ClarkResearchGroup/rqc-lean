import ExactEntropy.Variance.Pointwise
import RqcLean.Analysis.Entropy

/-!
# Od: Rényi sandwich and the pointwise bound `d G ≤ K₁ a + K₂ m̃₃/a + K₃ a^{3/2} m̃_{1/2}`

`mh l = (1/d) ∑ √(d l i)`.  With `c = log d - Sent l`:
* `renyi_lower : -2 log (mh l) ≤ c`, `renyi_upper : c ≤ log (Variance.Pointwise.mt l 2)`;
* `dG_le_P : d G ≤ 1.065 a + 10.81 m̃₃/a + 8.67 a^{3/2} m̃_{1/2}` (note constants `8/e²`, `80/e²`, `64/e²`
  are implied; the `a`-coefficient is sharper, using `Pointwise.ysq_logsq_le`).
-/

open Rqc
open Real Finset

namespace Od

open Variance.Pointwise

section
variable {d : ℕ} {l : Fin d → ℝ}

/-- `m̃_{1/2} = (1/d) ∑ √(d l i)`. -/
noncomputable def mh (l : Fin d → ℝ) : ℝ := (1 / (d : ℝ)) * ∑ i, Real.sqrt ((d : ℝ) * l i)

variable (hpos : ∀ i, 0 < l i) (hsum : ∑ i, l i = 1)
include hpos hsum

theorem mh_pos : 0 < mh l := by
  have hd := Rqc.dim_pos_of_sum_eq_one hpos hsum
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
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
    have hs := Real.sqrt_pos.2 hd'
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

/-- `log² v ≤ 16 e⁻² √v` for `v ≥ 1`. -/
theorem log_sq_le_sqrt (v : ℝ) (hv : 1 ≤ v) :
    Real.log v ^ 2 ≤ 16 * exp (-2) * Real.sqrt v := by
  have h1 : 1 ≤ Real.sqrt v := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hv
  have h := log_sq_le (Real.sqrt v) h1
  rw [Real.log_sqrt (by linarith)] at h
  nlinarith [h]

theorem exp_neg_two_le' : exp (-2) ≤ (1 / 7.389 : ℝ) := by
  have h1 : (2718281828 / 1000000000 : ℝ) < exp 1 := by
    have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
  have h2 : exp 2 = exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
  have h3 : (7389 / 1000 : ℝ) < exp 2 := by rw [h2]; nlinarith
  rw [Real.exp_neg]
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  norm_num; linarith

/-- centring term, both sides. -/
theorem centring (m2 m3 mh a c : ℝ) (ha : 0 < a) (hm2 : 0 < m2) (hmh : 0 < mh)
    (h23 : m2 ^ 2 ≤ m3) (hlo : -2 * Real.log mh ≤ c) (hhi : c ≤ Real.log m2) :
    2 * m2 * (Real.log a - c) ^ 2
      ≤ 72 * exp (-2) * (m3 / a) + 64 * exp (-2) * (a * (Real.sqrt a * mh)) := by
  have hE : 0 < exp (-2) := exp_pos _
  have hm3 : 0 ≤ m3 := le_trans (sq_nonneg _) h23
  have hdiv : 0 ≤ m3 / a := by positivity
  have hw0 : 0 < Real.sqrt a * mh := by have := Real.sqrt_pos.2 ha; positivity
  have hnn2 : 0 ≤ 64 * exp (-2) * (a * (Real.sqrt a * mh)) := by positivity
  have hnn1 : 0 ≤ 72 * exp (-2) * (m3 / a) := by positivity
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
    have h3 := h1.trans (log_sq_le _ hw)
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * m2)
    have e : 2 * m2 * (4 * exp (-2) * (m2 / a)) = 8 * exp (-2) * (m2 ^ 2 / a) := by field_simp; ring
    have h5 : m2 ^ 2 / a ≤ m3 / a := div_le_div_of_nonneg_right h23 ha.le
    have := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 8 * exp (-2))
    nlinarith
  · set w := Real.sqrt a * mh with hwdef
    have hlw : Real.log w = Real.log a / 2 + Real.log mh := by
      rw [hwdef, Real.log_mul (Real.sqrt_pos.2 ha).ne' hmh.ne', Real.log_sqrt ha.le]
    have hup : Real.log a - c ≤ 2 * Real.log w := by rw [hlw]; linarith
    have hpos' : 0 < Real.log a - c := by linarith
    have hw1 : 1 < w := by
      have : 0 < Real.log w := by linarith
      exact (Real.log_pos_iff hw0.le).1 this
    have h1 : (Real.log a - c) ^ 2 ≤ (2 * Real.log w) ^ 2 := pow_le_pow_left₀ hpos'.le hup 2
    have h2 := log_sq_le_sqrt w hw1.le
    have h3 : (Real.log a - c) ^ 2 ≤ 64 * exp (-2) * Real.sqrt w := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * m2)
    set v := Real.sqrt w with hv
    have hv2 : v ^ 2 = w := Real.sq_sqrt hw0.le
    have hv0 : 0 ≤ v := Real.sqrt_nonneg _
    -- m2 v ≤ (m2²/a + a w)/2
    have key : m2 * v ≤ (m2 ^ 2 / a + a * w) / 2 := by
      have e : m2 ^ 2 / a + a * w - 2 * (m2 * v) = a * (m2 / a - v) ^ 2 := by
        rw [← hv2]; field_simp; ring
      have : 0 ≤ a * (m2 / a - v) ^ 2 := by positivity
      linarith
    have h5 : m2 ^ 2 / a ≤ m3 / a := div_le_div_of_nonneg_right h23 ha.le
    have e : 2 * m2 * (64 * exp (-2) * v) = 128 * exp (-2) * (m2 * v) := by ring
    have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 128 * exp (-2))
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 64 * exp (-2))
    nlinarith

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

/-- **Lemma P**: for `a > 0`,
`d G ≤ 1.065 a + 10.81 m̃₃/a + 8.67 a^{3/2} m̃_{1/2}`. -/
theorem dG_le_P (a : ℝ) (ha : 0 < a) :
    (d : ℝ) * Rqc.sqLogVar l ≤ (1065 / 1000 : ℝ) * a + (1081 / 100 : ℝ) * Variance.Pointwise.mt l 3 / a
      + (867 / 100 : ℝ) * a ^ (3 / 2 : ℝ) * mh l := by
  have h0 := dG_centred hpos hsum a ha
  have hlo := renyi_lower hpos hsum
  have hhi := renyi_upper hpos hsum
  have hcen := centring (Variance.Pointwise.mt l 2) (Variance.Pointwise.mt l 3) (mh l) a (Real.log d - Sent l) ha (mt_pos hpos hsum 2)
    (mh_pos hpos hsum) (mt_two_sq_le hpos hsum) hlo hhi
  have hm3 := mt_pos hpos hsum 3
  have hmh := mh_pos hpos hsum
  have hE := exp_neg_two_le'
  have hE0 : 0 < exp (-2) := exp_pos _
  have hrp : a ^ (3 / 2 : ℝ) = a * Real.sqrt a := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one]
  have hdiv : 0 ≤ Variance.Pointwise.mt l 3 / a := by positivity
  have hT : 0 ≤ a * (Real.sqrt a * mh l) := by have := Real.sqrt_nonneg a; positivity
  have e1 : a ^ (3 / 2 : ℝ) * mh l = a * (Real.sqrt a * mh l) := by rw [hrp]; ring
  have e2 : (1081 / 100 : ℝ) * Variance.Pointwise.mt l 3 / a = (1081 / 100 : ℝ) * (Variance.Pointwise.mt l 3 / a) := by ring
  have a1 := mul_le_mul_of_nonneg_right (by linarith : 72 * exp (-2) ≤ (9745 / 1000 : ℝ)) hdiv
  have a2 := mul_le_mul_of_nonneg_right (by linarith : 64 * exp (-2) ≤ (867 / 100 : ℝ)) hT
  rw [e2, mul_assoc, e1]
  nlinarith [h0, hcen, a1, a2]

end
end Od

#print axioms Od.renyi_lower
#print axioms Od.renyi_upper
#print axioms Od.dG_le_P
