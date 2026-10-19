import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Variance: pointwise bounds on the entropy gradient `G` (pure real analysis)

For `l : Fin d → ℝ` with `l i > 0`, `∑ l i = 1` (eigenvalues of the normalised state `ρ`), and `x_i = d · l i`:
* `Sent l = -∑ l i log (l i)`, `G l = ∑ (l i)^2 (log (l i) + S)^2`, `mt n l = (1/d) ∑ (d l i)^n`.
* `G_le_Gbar` (note Lemma `lem:Gmax`, second claim): for `d ≥ 2`,
  `G l ≤ (4/27) log²(d-1) + (log 2 / 2) log(d-1) + log² 2 + 4 e⁻²`.
* `dG_pointwise` (note Lemma `lem:pointwise`): for every `a > 0`,
  `d · G l ≤ 1.065 a + 2.148 · m̃₃ / a + 2 m̃₂ log² a`.
  Constant `1.065 ≥ 2κ₁` is obtained from `u² ≤ 1.065 cosh u` (Taylor polynomial of `cosh` of degree 10 plus
  an explicit polynomial certificate); `2.148 ≥ 1.065 + 8e⁻²` uses `e > 2.7182818283`.
-/

open Real Finset

namespace Variance
namespace Pointwise

/-! ### Scalar inequalities -/

/-- `u² ≤ 4 e⁻² eᵘ` for `u ≥ 0`. -/
theorem sq_le_four_exp (u : ℝ) (hu : 0 ≤ u) : u ^ 2 ≤ 4 * exp (-2) * exp u := by
  have h1 : u / 2 ≤ exp (u / 2 - 1) := by linarith [Real.add_one_le_exp (u / 2 - 1)]
  have h2 : (u / 2) ^ 2 ≤ (exp (u / 2 - 1)) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have h3 : (exp (u / 2 - 1)) ^ 2 = exp u * exp (-2) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  nlinarith

/-- `log² w ≤ 4 e⁻² w` for `w ≥ 1`. -/
theorem log_sq_le (w : ℝ) (hw : 1 ≤ w) : Real.log w ^ 2 ≤ 4 * exp (-2) * w := by
  have h := sq_le_four_exp (Real.log w) (Real.log_nonneg hw)
  rwa [Real.exp_log (by linarith)] at h

/-- polynomial certificate: `t ≤ 1.065 ∑_{k<6} t^k/(2k)!` for `t ≥ 0`. -/
theorem poly_cert (t : ℝ) (ht : 0 ≤ t) :
    t ≤ (1065 / 1000 : ℝ) * (1 + t / 2 + t ^ 2 / 24 + t ^ 3 / 720 + t ^ 4 / 40320 + t ^ 5 / 3628800) := by
  have key : (1065 / 1000 : ℝ) * (1 + t / 2 + t ^ 2 / 24 + t ^ 3 / 720 + t ^ 4 / 40320 + t ^ 5 / 3628800) - t
      = (t - 4265 / 1000) ^ 2 * (71 / 241920000 * t ^ 3 + 699563 / 24192000000 * t ^ 2
          + 5549616239 / 3225600000000 * t + 28316629810367 / 483840000000000)
        + (4647704566193 / 11059200000000000 * t + 8149300308677497 / 19353600000000000000) := by
    ring
  have : 0 ≤ (t - 4265 / 1000) ^ 2 * (71 / 241920000 * t ^ 3 + 699563 / 24192000000 * t ^ 2
          + 5549616239 / 3225600000000 * t + 28316629810367 / 483840000000000)
        + (4647704566193 / 11059200000000000 * t + 8149300308677497 / 19353600000000000000) := by
    positivity
  linarith

/-- `u² ≤ 1.065 cosh u`. -/
theorem sq_le_cosh (u : ℝ) : u ^ 2 ≤ (1065 / 1000 : ℝ) * Real.cosh u := by
  have hs := sum_le_hasSum (Finset.range 6) (fun i _ => by
      rw [pow_mul]; positivity) (Real.hasSum_cosh u)
  simp [Finset.sum_range_succ, Nat.factorial] at hs
  have hp := poly_cert (u ^ 2) (sq_nonneg u)
  have e2 : u ^ 2 ^ 2 = u ^ 4 := by ring
  nlinarith [hs, hp]

/-- `y² log² y ≤ 0.5325 (y + y³)` (`κ₁ ≤ 0.5325`). -/
theorem ysq_logsq_le (y : ℝ) (hy : 0 < y) :
    y ^ 2 * Real.log y ^ 2 ≤ (5325 / 10000 : ℝ) * (y + y ^ 3) := by
  have h := sq_le_cosh (Real.log y)
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hy] at h
  have h2 := mul_le_mul_of_nonneg_left h (sq_nonneg y)
  have e : y ^ 2 * ((1065 / 1000 : ℝ) * ((y + y⁻¹) / 2)) = (5325 / 10000 : ℝ) * (y + y ^ 3) := by
    field_simp; ring
  linarith [e]

/-- pointwise inequality with a free scale `a`. -/
theorem term_pw (x a c : ℝ) (hx : 0 < x) (ha : 0 < a) :
    x ^ 2 * (Real.log x - c) ^ 2
      ≤ (1065 / 1000 : ℝ) * (a * x + x ^ 3 / a) + 2 * (x ^ 2 * (Real.log a - c) ^ 2) := by
  have h := ysq_logsq_le (x / a) (div_pos hx ha)
  have hl : Real.log (x / a) = Real.log x - Real.log a := Real.log_div hx.ne' ha.ne'
  have h2 := mul_le_mul_of_nonneg_left h (sq_nonneg a)
  have e : a ^ 2 * ((5325 / 10000 : ℝ) * (x / a + (x / a) ^ 3)) = (5325 / 10000 : ℝ) * (a * x + x ^ 3 / a) := by
    field_simp
  have e2 : a ^ 2 * ((x / a) ^ 2 * Real.log (x / a) ^ 2) = x ^ 2 * (Real.log x - Real.log a) ^ 2 := by
    rw [hl]; field_simp
  have hsq : (Real.log x - c) ^ 2 ≤ 2 * (Real.log x - Real.log a) ^ 2 + 2 * (Real.log a - c) ^ 2 := by
    nlinarith [sq_nonneg (Real.log x - Real.log a - (Real.log a - c))]
  have := mul_le_mul_of_nonneg_left hsq (sq_nonneg x)
  nlinarith [e, e2, h2, this]

/-! ### Sums -/

/-- second-term estimate. -/
theorem second_term (m2 m3 a c : ℝ) (ha : 0 < a) (hm2 : 0 < m2) (hc0 : 0 ≤ c) (hc : c ≤ Real.log m2)
    (h23 : m2 ^ 2 ≤ m3) :
    2 * m2 * (Real.log a - c) ^ 2 ≤ 2 * m2 * Real.log a ^ 2 + 8 * exp (-2) * m3 / a := by
  have hm3 : 0 ≤ m3 := le_trans (sq_nonneg _) h23
  have hnn : 0 ≤ 8 * exp (-2) * m3 / a := by positivity
  rcases le_or_gt c (Real.log a) with h | h
  · have : (Real.log a - c) ^ 2 ≤ Real.log a ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * m2)
    linarith
  · set w := m2 / a with hw
    have hlw : Real.log w = Real.log m2 - Real.log a := Real.log_div hm2.ne' ha.ne'
    have hw0 : 0 < w := by positivity
    have hlwpos : 0 < Real.log w := by rw [hlw]; linarith
    have hw1 : 1 < w := (Real.log_pos_iff hw0.le).1 hlwpos
    have h1 : (Real.log a - c) ^ 2 ≤ Real.log w ^ 2 := by
      have : (Real.log a - c) ^ 2 = (c - Real.log a) ^ 2 := by ring
      rw [this]; apply pow_le_pow_left₀ (by linarith); rw [hlw]; linarith
    have h2 := log_sq_le w hw1.le
    have h3 : (Real.log a - c) ^ 2 ≤ 4 * exp (-2) * w := h1.trans h2
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * m2)
    have e : 2 * m2 * (4 * exp (-2) * w) = 8 * exp (-2) * m2 ^ 2 / a := by rw [hw]; field_simp; ring
    have h5 : 8 * exp (-2) * m2 ^ 2 / a ≤ 8 * exp (-2) * m3 / a := by
      apply div_le_div_of_nonneg_right _ ha.le
      have := mul_le_mul_of_nonneg_left h23 (by positivity : (0 : ℝ) ≤ 8 * exp (-2))
      linarith
    have : 0 ≤ 2 * m2 * Real.log a ^ 2 := by positivity
    linarith

theorem exp_neg_two_le : 8 * exp (-2) ≤ (1083 / 1000 : ℝ) := by
  have h1 : (2718281828 / 1000000000 : ℝ) < exp 1 := by
    have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
  have h2 : exp 2 = exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
  have h3 : (7387 / 1000 : ℝ) < exp 2 := by rw [h2]; nlinarith
  have h4 : exp (-2) = (exp 2)⁻¹ := Real.exp_neg 2
  rw [h4]
  have : (exp 2)⁻¹ ≤ (1083 / 8000 : ℝ) := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; linarith
  linarith


/-- Gibbs: `-ρ log ρ ≤ -ρ log r + (r - ρ)`. -/
theorem gibbs (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r) :
    -(ρ * Real.log ρ) ≤ -(ρ * Real.log r) + (r - ρ) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hr hρ)
  rw [Real.log_div hr.ne' hρ.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h hρ.le
  have e : ρ * (r / ρ - 1) = r - ρ := by field_simp
  nlinarith [e]

/-- term bound for `G`. -/
theorem term_le (ρ s : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hs : 0 ≤ s) :
    ρ ^ 2 * (Real.log ρ + s) ^ 2 ≤ 4 * exp (-2) * ρ + ρ ^ 2 * s ^ 2 := by
  have hlog : Real.log ρ ≤ 0 := Real.log_nonpos hρ.le hρ1
  have hnn : 0 ≤ 4 * exp (-2) * ρ := by positivity
  rcases lt_or_ge (Real.log ρ + s) 0 with h | h
  · set u := -(Real.log ρ + s) with hu
    have hu0 : 0 ≤ u := by linarith
    have hρe : ρ ≤ exp (-u) := by
      calc ρ = exp (Real.log ρ) := (Real.exp_log hρ).symm
        _ ≤ exp (-u) := Real.exp_le_exp.2 (by linarith)
    have h1 := sq_le_four_exp u hu0
    have h2 : ρ * u ^ 2 ≤ 4 * exp (-2) := by
      calc ρ * u ^ 2 ≤ exp (-u) * u ^ 2 := by gcongr
        _ ≤ exp (-u) * (4 * exp (-2) * exp u) := by gcongr
        _ = 4 * exp (-2) := by
          have : exp (-u) * exp u = 1 := by rw [← Real.exp_add]; simp
          calc _ = 4 * exp (-2) * (exp (-u) * exp u) := by ring
            _ = _ := by rw [this, mul_one]
    have e : (Real.log ρ + s) ^ 2 = u ^ 2 := by rw [hu]; ring
    rw [e]
    have : ρ ^ 2 * u ^ 2 = ρ * (ρ * u ^ 2) := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left h2 hρ.le, sq_nonneg (ρ * s)]
  · have h3 : (Real.log ρ + s) ^ 2 ≤ s ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left h3 (sq_nonneg ρ)
    linarith


section
variable {d : ℕ} (l : Fin d → ℝ)

/-- entropy `S = -∑ l log l`. -/
noncomputable def Sent : ℝ := -∑ i, l i * Real.log (l i)

/-- `G = ∑ l² (log l + S)²`. -/
noncomputable def G : ℝ := ∑ i, l i ^ 2 * (Real.log (l i) + Sent l) ^ 2

/-- `m̃_n = (1/d) ∑ (d l_i)^n`. -/
noncomputable def mt (n : ℕ) : ℝ := (1 / (d : ℝ)) * ∑ i, ((d : ℝ) * l i) ^ n

/-- the uniform bound of `lem:Gmax`. -/
noncomputable def Gbar (d : ℕ) : ℝ :=
  4 / 27 * Real.log ((d : ℝ) - 1) ^ 2 + Real.log 2 / 2 * Real.log ((d : ℝ) - 1) + Real.log 2 ^ 2
    + 4 * exp (-2)

variable {l}
variable (hpos : ∀ i, 0 < l i) (hsum : ∑ i, l i = 1)
include hpos hsum

theorem d_pos : 0 < d := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h; simp at hsum
  · exact h

theorem l_le_one (i : Fin d) : l i ≤ 1 := by
  have := Finset.single_le_sum (f := l) (fun j _ => (hpos j).le) (Finset.mem_univ i)
  linarith

theorem Sent_nonneg : 0 ≤ Sent l := by
  unfold Sent
  rw [neg_nonneg]
  apply Finset.sum_nonpos
  intro i _
  exact mul_nonpos_of_nonneg_of_nonpos (hpos i).le (Real.log_nonpos (hpos i).le (l_le_one hpos hsum i))

theorem Sent_le_log : Sent l ≤ Real.log d := by
  have hd := d_pos hpos hsum
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      -(l i * Real.log (l i)) ≤ -(l i * Real.log (1 / d)) + (1 / d - l i) :=
    fun i _ => gibbs _ _ (hpos i) (by positivity)
  have := Finset.sum_le_sum h
  have e1 : ∑ i, -(l i * Real.log (1 / (d : ℝ))) = -Real.log (1 / (d : ℝ)) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hsum, one_mul]
  have e2 : ∑ i, (1 / (d : ℝ) - l i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  rw [Finset.sum_add_distrib, e1, e2, Real.log_div one_ne_zero hd'.ne', Real.log_one,
    Finset.sum_neg_distrib] at this
  unfold Sent
  linarith

/-- Jensen: `-S ≤ log ∑ l²`. -/
theorem neg_Sent_le : -Sent l ≤ Real.log (∑ i, l i ^ 2) := by
  have h := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := Finset.univ) (w := l) (p := l)
    (fun i _ => (hpos i).le) hsum (fun i _ => Set.mem_Ioi.2 (hpos i))
  simp only [smul_eq_mul] at h
  unfold Sent
  rw [neg_neg]
  convert h using 2
  apply Finset.sum_congr rfl; intro i _; ring

/-- `G ≤ 4e⁻² + p S²` with `p` an upper bound for every `l i`. -/
theorem G_le_aux (p : ℝ) (hp : ∀ i, l i ≤ p) :
    G l ≤ 4 * exp (-2) + p * Sent l ^ 2 := by
  have hS := Sent_nonneg hpos hsum
  have h : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      l i ^ 2 * (Real.log (l i) + Sent l) ^ 2 ≤ 4 * exp (-2) * l i + p * l i * Sent l ^ 2 := by
    intro i _
    have := term_le (l i) (Sent l) (hpos i) (l_le_one hpos hsum i) hS
    have h2 : l i ^ 2 ≤ p * l i := by nlinarith [hp i, hpos i]
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (Sent l))]
  have := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, hsum] at this
  unfold G
  linarith

/-- entropy bound `S ≤ log 2 + (1-p) log(d-1)` where `p = l i₀`. -/
theorem Sent_le_max (hd : 2 ≤ d) (i0 : Fin d) :
    Sent l ≤ Real.log 2 + (1 - l i0) * Real.log ((d : ℝ) - 1) := by
  classical
  set p := l i0 with hp
  set q := 1 - p with hq
  have hsplit : ∑ i, l i = p + ∑ i ∈ Finset.univ.erase i0, l i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have hqs : ∑ i ∈ Finset.univ.erase i0, l i = q := by rw [hq]; linarith
  have hne : (Finset.univ.erase i0).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp; omega
  have hq0 : 0 < q := by
    rw [← hqs]; exact Finset.sum_pos (fun i _ => hpos i) hne
  have hcard : ((Finset.univ.erase i0).card : ℝ) = (d : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega)]; simp
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set r := q / ((d : ℝ) - 1) with hr
  have hr0 : 0 < r := by positivity
  have hsumr : ∑ i ∈ Finset.univ.erase i0, (-(l i * Real.log (l i))) ≤
      ∑ i ∈ Finset.univ.erase i0, (-(l i * Real.log r) + (r - l i)) :=
    Finset.sum_le_sum (fun i _ => gibbs _ _ (hpos i) hr0)
  have f1 : ∑ i ∈ Finset.univ.erase i0, -(l i * Real.log r) = -(q * Real.log r) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hqs]
  have f2 : ∑ i ∈ Finset.univ.erase i0, (r - l i) = ((d : ℝ) - 1) * r - q := by
    rw [Finset.sum_sub_distrib, hqs, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [Finset.sum_add_distrib, f1, f2] at hsumr
  have hrd : ((d : ℝ) - 1) * r = q := by rw [hr]; field_simp
  have hlogr : Real.log r = Real.log q - Real.log ((d : ℝ) - 1) := by
    rw [hr, Real.log_div hq0.ne' hd1.ne']
  have hSent : Sent l = -(p * Real.log p) + ∑ i ∈ Finset.univ.erase i0, (-(l i * Real.log (l i))) := by
    unfold Sent
    rw [← Finset.sum_neg_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have hp0 : 0 < p := hpos i0
  have hb1 := gibbs p (1 / 2) hp0 (by norm_num)
  have hb2 := gibbs q (1 / 2) hq0 (by norm_num)
  have hl2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [hl2] at hb1 hb2
  rw [hlogr] at hsumr
  have hpq : p + q = 1 := by rw [hq]; ring
  rw [hSent]
  nlinarith [hrd, hb1, hb2, hpq]

/-- **`lem:Gmax`, second claim**: `G ≤ Ḡ_d` for `d ≥ 2`. -/
theorem G_le_Gbar (hd : 2 ≤ d) : G l ≤ Gbar d := by
  classical
  have hd0 := d_pos hpos hsum
  have : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ l Finset.univ_nonempty
  have hmax : ∀ i, l i ≤ l i0 := fun i => hi0 i (Finset.mem_univ i)
  set p := l i0 with hp
  have hp0 : 0 < p := hpos i0
  have hp1 : p ≤ 1 := l_le_one hpos hsum i0
  have h1 := G_le_aux hpos hsum p hmax
  have hS0 := Sent_nonneg hpos hsum
  have hS1 := Sent_le_max hpos hsum hd i0
  have hdr : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ Real.log ((d : ℝ) - 1) := Real.log_nonneg (by linarith)
  have ha : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  set L := Real.log ((d : ℝ) - 1)
  set a := Real.log 2
  set q := 1 - p with hq
  have hq0 : 0 ≤ q := by rw [hq]; linarith
  have hS2 : Sent l ^ 2 ≤ (a + q * L) ^ 2 := by
    apply pow_le_pow_left₀ hS0; linarith
  have e1 : p * (a + q * L) ^ 2 = p * a ^ 2 + 2 * a * L * (p * q) + L ^ 2 * (p * q ^ 2) := by ring
  have b1 : p * a ^ 2 ≤ a ^ 2 := by nlinarith [sq_nonneg a]
  have b2 : p * q ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have b3 : p * q ^ 2 ≤ 4 / 27 := by
    have : 4 / 27 - p * q ^ 2 = (p - 1 / 3) ^ 2 * (4 / 3 - p) := by rw [hq]; ring
    nlinarith [mul_nonneg (sq_nonneg (p - 1 / 3)) (by linarith : 0 ≤ 4 / 3 - p)]
  have b2' : 2 * a * L * (p * q) ≤ a / 2 * L := by
    have := mul_le_mul_of_nonneg_left b2 (mul_nonneg ha hL)
    nlinarith
  have b3' : L ^ 2 * (p * q ^ 2) ≤ 4 / 27 * L ^ 2 := by
    have := mul_le_mul_of_nonneg_left b3 (sq_nonneg L)
    nlinarith
  have hpS := mul_le_mul_of_nonneg_left hS2 hp0.le
  unfold Gbar
  nlinarith [e1, b1, b2', b3', hpS, h1]

/-! ### The pointwise bound -/

theorem mt_one : mt l 1 = 1 := by
  have hd := d_pos hpos hsum
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold mt
  simp only [pow_one]
  rw [← Finset.mul_sum, hsum]; field_simp

theorem mt_pos (n : ℕ) : 0 < mt l n := by
  have hd := d_pos hpos hsum
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  unfold mt
  have : 0 < ∑ i, ((d : ℝ) * l i) ^ n :=
    Finset.sum_pos (fun i _ => by have := hpos i; positivity) Finset.univ_nonempty
  positivity

/-- Cauchy–Schwarz: `m̃₂² ≤ m̃₃` (using `m̃₁ = 1`). -/
theorem mt_two_sq_le : mt l 2 ^ 2 ≤ mt l 3 := by
  have hd := d_pos hpos hsum
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hx : ∀ i, 0 < (d : ℝ) * l i := fun i => by have := hpos i; positivity
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt ((d : ℝ) * l i))
    (fun i => (d : ℝ) * l i * Real.sqrt ((d : ℝ) * l i))
  have e1 : ∀ i, Real.sqrt ((d : ℝ) * l i) * ((d : ℝ) * l i * Real.sqrt ((d : ℝ) * l i))
      = ((d : ℝ) * l i) ^ 2 := fun i => by
    have := Real.mul_self_sqrt (hx i).le
    nlinarith [this]
  have e2 : ∀ i, Real.sqrt ((d : ℝ) * l i) ^ 2 = (d : ℝ) * l i := fun i => Real.sq_sqrt (hx i).le
  have e3 : ∀ i, ((d : ℝ) * l i * Real.sqrt ((d : ℝ) * l i)) ^ 2 = ((d : ℝ) * l i) ^ 3 := fun i => by
    rw [mul_pow, e2]; ring
  simp only [e1, e2, e3] at cs
  have h1 : ∑ i, (d : ℝ) * l i = d := by rw [← Finset.mul_sum, hsum, mul_one]
  rw [h1] at cs
  unfold mt
  have e1 : (1 / (d : ℝ) * ∑ i, ((d : ℝ) * l i) ^ 2) ^ 2 = (∑ i, ((d : ℝ) * l i) ^ 2) ^ 2 / (d : ℝ) ^ 2 := by
    field_simp
  have e2 : 1 / (d : ℝ) * ∑ i, ((d : ℝ) * l i) ^ 3 = ((d : ℝ) * ∑ i, ((d : ℝ) * l i) ^ 3) / (d : ℝ) ^ 2 := by
    field_simp
  rw [e1, e2]
  exact div_le_div_of_nonneg_right cs (by positivity)

/-- **`lem:pointwise`**: for every `a > 0`,
`d G ≤ 1.065 a + 2.148 m̃₃/a + 2 m̃₂ log² a`. -/
theorem dG_pointwise (a : ℝ) (ha : 0 < a) :
    (d : ℝ) * G l ≤ (1065 / 1000 : ℝ) * a + (2148 / 1000 : ℝ) * mt l 3 / a
      + 2 * mt l 2 * Real.log a ^ 2 := by
  have hd := d_pos hpos hsum
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set c := Real.log d - Sent l with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith [Sent_le_log hpos hsum]
  have hx : ∀ i, 0 < (d : ℝ) * l i := fun i => by have := hpos i; positivity
  have hm2e : mt l 2 = (d : ℝ) * ∑ i, l i ^ 2 := by
    unfold mt; rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; field_simp
  have hsq : 0 < ∑ i, l i ^ 2 := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact Finset.sum_pos (fun i _ => by have := hpos i; positivity) Finset.univ_nonempty
  have hcm : c ≤ Real.log (mt l 2) := by
    rw [hm2e, Real.log_mul hd'.ne' hsq.ne', hc]
    linarith [neg_Sent_le hpos hsum]
  -- rewrite dG in x-form
  have hG : (d : ℝ) * G l = (1 / (d : ℝ)) * ∑ i, ((d : ℝ) * l i) ^ 2 * (Real.log ((d : ℝ) * l i) - c) ^ 2 := by
    unfold G
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    have hl := hpos i
    rw [Real.log_mul hd'.ne' hl.ne', hc]
    field_simp; ring
  -- termwise
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => term_pw ((d : ℝ) * l i) a c (hx i) ha)
  have hs1 : ∑ i, (d : ℝ) * l i = d := by rw [← Finset.mul_sum, hsum, mul_one]
  have hs3 : ∑ i, ((d : ℝ) * l i) ^ 3 = (d : ℝ) * mt l 3 := by
    unfold mt; field_simp
  have hs2 : ∑ i, ((d : ℝ) * l i) ^ 2 = (d : ℝ) * mt l 2 := by
    unfold mt; field_simp
  have hg : ∑ i, ((1065 / 1000 : ℝ) * (a * ((d : ℝ) * l i) + ((d : ℝ) * l i) ^ 3 / a)
        + 2 * (((d : ℝ) * l i) ^ 2 * (Real.log a - c) ^ 2))
      = (1065 / 1000 : ℝ) * a * d + ((1065 / 1000 : ℝ) / a) * ((d : ℝ) * mt l 3)
        + (2 * (Real.log a - c) ^ 2) * ((d : ℝ) * mt l 2) := by
    have : ∀ i, (1065 / 1000 : ℝ) * (a * ((d : ℝ) * l i) + ((d : ℝ) * l i) ^ 3 / a)
        + 2 * (((d : ℝ) * l i) ^ 2 * (Real.log a - c) ^ 2)
        = ((1065 / 1000 : ℝ) * a) * ((d : ℝ) * l i) + ((1065 / 1000 : ℝ) / a) * ((d : ℝ) * l i) ^ 3
          + (2 * (Real.log a - c) ^ 2) * ((d : ℝ) * l i) ^ 2 := fun i => by ring
    have t1 : ∑ i, ((1065 / 1000 : ℝ) * a) * ((d : ℝ) * l i) = ((1065 / 1000 : ℝ) * a) * d := by
      rw [← Finset.mul_sum, hs1]
    have t2 : ∑ i, ((1065 / 1000 : ℝ) / a) * ((d : ℝ) * l i) ^ 3
        = ((1065 / 1000 : ℝ) / a) * ((d : ℝ) * mt l 3) := by rw [← Finset.mul_sum, hs3]
    have t3 : ∑ i, (2 * (Real.log a - c) ^ 2) * ((d : ℝ) * l i) ^ 2
        = (2 * (Real.log a - c) ^ 2) * ((d : ℝ) * mt l 2) := by rw [← Finset.mul_sum, hs2]
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_add_distrib,
      t1, t2, t3]
  rw [hg] at hb
  have hsec := second_term (mt l 2) (mt l 3) a c ha (mt_pos hpos hsum 2) hc0 hcm (mt_two_sq_le hpos hsum)
  have hm3 := mt_pos hpos hsum 3
  have hexp := exp_neg_two_le
  have hdiv : 0 ≤ mt l 3 / a := by positivity
  have e8 : 8 * exp (-2) * mt l 3 / a = 8 * exp (-2) * (mt l 3 / a) := by ring
  have e21 : (2148 / 1000 : ℝ) * mt l 3 / a = (2148 / 1000 : ℝ) * (mt l 3 / a) := by ring
  have hbb := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
  rw [hG]
  have e5 : (1 / (d : ℝ)) * ((1065 / 1000 : ℝ) * a * d + ((1065 / 1000 : ℝ) / a) * ((d : ℝ) * mt l 3)
        + (2 * (Real.log a - c) ^ 2) * ((d : ℝ) * mt l 2))
      = (1065 / 1000 : ℝ) * a + (1065 / 1000 : ℝ) * (mt l 3 / a) + 2 * mt l 2 * (Real.log a - c) ^ 2 := by
    field_simp
  rw [e5] at hbb
  have := mul_le_mul_of_nonneg_right hexp hdiv
  linarith [hbb, hsec, hexp, hdiv, e8, e21, this]

end
end Pointwise
end Variance

#print axioms Variance.Pointwise.G_le_Gbar
#print axioms Variance.Pointwise.dG_pointwise
