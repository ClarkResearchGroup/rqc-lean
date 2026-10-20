import ExactEntropy.Rate3.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import RqcLean.Analysis.Sums
import RqcLean.Analysis.EulerMaclaurin

/-!
# Rate note 3, §3: the elementary sums (l. 163–173) and the `q`-part identity of §4 (l. 185–186)

For `0 < ξ ≤ 1/8`, `0 < λ ≤ 1`, `N ∈ ℕ`:
(S1) `ξΣ_{j=1}^N e^{−λξj} ≤ 1/λ`; (S2) `ξ²Σ j e^{−λξj} ≤ 1/λ²`; (S3) `Σ_{j=2}^{d−1} 1/j ≤ log d`;
(S4) `ξ²Σ e^{−λξj}/j ≤ L_λ = (1/64)log(1/(1 − e^{−λ/8}))` (monotonicity of `ξ² log(1/(1−e^{−λξ}))` on
`(0, 1/8]`: derivative `ξ(2log(1/(1−e^{−b})) − b/(e^b−1)) > 0`, `b = λξ ≤ 1/8`; `Σ_j yʲ/j = −log(1−y)`).
Weights: `W_m ≤ 1/(m−1)`, `W_m x_m ≤ ξ`, `W_m(m−1) ≤ 1`, `Σ_{m=3}^d W_m ≤ log d`.
`Phi_q_identity`: `Σ_{m=2}^d W_m z_m x_m σ_m = (τ/d²)Σ_{j=1}^{d−1}(d−j)(dj−2)/(d²−4)e^{−τj/d}`.
Templates: `Rate.cc_sum_mul_exp_le`, `Rqc.sum_exp_neg_le`, `Rate.cc_reindex`, `Rate.cc_sum_inv_sub_one`.
-/

open Real Finset

noncomputable section

namespace Rate3

/-! ## Helper lemmas -/

/-- reordering a sum along the bijection `m ↦ m − 1` from `Icc p b` to `Icc q (b-1)`
(`p = q + 1`, `b ≥ 1`). -/
private theorem rate3_shift_sum {p q b : ℕ} (hpq : p = q + 1) (hb : 1 ≤ b) (f : ℕ → ℝ) :
    ∑ m ∈ Icc p b, f (m - 1) = ∑ j ∈ Icc q (b - 1), f j := by
  subst hpq
  apply Finset.sum_bij' (fun m (_ : m ∈ Icc (q + 1) b) => m - 1)
    (fun j (_ : j ∈ Icc q (b - 1)) => j + 1)
  · intro m hm; simp only [mem_Icc] at hm ⊢; omega
  · intro j hj; simp only [mem_Icc] at hj ⊢; omega
  · intro m hm; simp only [mem_Icc] at hm; omega
  · intro j hj; simp only [mem_Icc] at hj; omega
  · intro m _; rfl

/-- `H D ≤ 1 + log D` (telescoping `log(n+1) − log n ≥ 1/(n+1)` via `one_sub_inv_le_log_of_pos`). -/
private theorem rate3_H_le (D : ℕ) : Rqc.EulerMaclaurin.H D ≤ 1 + Real.log D := by
  induction D with
  | zero => simp [Rqc.EulerMaclaurin.H]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0; norm_num [Rqc.EulerMaclaurin.H, Finset.sum_Icc_succ_top]
    · have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hnpos
      have hnpos' : (0:ℝ) < (n:ℝ) := by linarith
      have hx : (0:ℝ) < ((n:ℝ) + 1) / n := by positivity
      have hlog := Real.one_sub_inv_le_log_of_pos hx
      rw [inv_div] at hlog
      have hdiv : (1:ℝ) - (n:ℝ) / ((n:ℝ) + 1) = 1 / ((n:ℝ) + 1) := by
        field_simp
        ring
      rw [hdiv, Real.log_div (by linarith) (by linarith)] at hlog
      rw [Rate.cc_H_succ n]
      push_cast
      linarith [ih, hlog]

/-- `H D = 1 + Σ_{j=2}^D 1/j` for `D ≥ 1`. -/
private theorem rate3_H_split (D : ℕ) (hD : 1 ≤ D) :
    Rqc.EulerMaclaurin.H D = 1 + ∑ j ∈ Icc 2 D, (1:ℝ) / j := by
  induction D with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0; norm_num [Rqc.EulerMaclaurin.H]
    · rw [Rate.cc_H_succ n, ih hnpos, Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1)]
      push_cast
      ring

/-- `sinh x ≥ x` for `x ≥ 0` unfolded: `b ≤ e^{b/2} − e^{−b/2}`. -/
private theorem rate3_sinh_ge (b : ℝ) (hb : 0 ≤ b) : b ≤ exp (b / 2) - exp (-(b / 2)) := by
  have h := Real.self_le_sinh_iff.2 (show (0:ℝ) ≤ b / 2 by linarith)
  have h2 := Real.sinh_eq (b / 2)
  linarith

/-- `b² e^{−b} ≤ (1 − e^{−b})²` for `b > 0` (from `b ≤ 2 sinh(b/2)`). -/
private theorem rate3_sq_mul_exp_le_one (b : ℝ) (hb : 0 < b) :
    b ^ 2 * exp (-b) ≤ (1 - exp (-b)) ^ 2 := by
  set E := exp (b / 2) - exp (-(b / 2)) with hEdef
  have hs : b ≤ E := rate3_sinh_ge b hb.le
  have hsq : b ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ hb.le hs 2
  have e1 : exp (b / 2) * exp (b / 2) = exp b := by
    rw [← exp_add, show b / 2 + b / 2 = b by ring]
  have e2 : exp (-(b / 2)) * exp (-(b / 2)) = exp (-b) := by
    rw [← exp_add, show -(b / 2) + -(b / 2) = -b by ring]
  have e3 : exp (b / 2) * exp (-(b / 2)) = 1 := by
    rw [← exp_add, show b / 2 + -(b / 2) = 0 by ring, exp_zero]
  have hEE : E ^ 2 = exp b - 2 + exp (-b) := by
    have hexpand : E ^ 2 = exp (b / 2) * exp (b / 2) - 2 * (exp (b / 2) * exp (-(b / 2)))
        + exp (-(b / 2)) * exp (-(b / 2)) := by rw [hEdef]; ring
    rw [hexpand, e1, e2, e3]; ring
  have key : b ^ 2 ≤ exp b - 2 + exp (-b) := hEE ▸ hsq
  have hcomb : exp b * exp (-b) = 1 := by rw [← exp_add]; simp
  have expand : (exp b - 2 + exp (-b)) * exp (-b) = 1 - 2 * exp (-b) + exp (-b) ^ 2 := by
    have e : (exp b - 2 + exp (-b)) * exp (-b)
        = exp b * exp (-b) - 2 * exp (-b) + exp (-b) * exp (-b) := by ring
    rw [e, hcomb]; ring
  calc b ^ 2 * exp (-b) ≤ (exp b - 2 + exp (-b)) * exp (-b) :=
        mul_le_mul_of_nonneg_right key (exp_pos _).le
    _ = 1 - 2 * exp (-b) + exp (-b) ^ 2 := expand
    _ = (1 - exp (-b)) ^ 2 := by ring

/-- `(1−x)² Σ_{j=1}^N j xʲ = x − (N+1)x^{N+1} + N x^{N+2}` (finite geometric-derivative sum). -/
private theorem rate3_sum_j_pow_identity (x : ℝ) (N : ℕ) :
    (1 - x) ^ 2 * ∑ j ∈ Icc 1 N, (j : ℝ) * x ^ j
      = x - ((N : ℝ) + 1) * x ^ (N + 1) + (N : ℝ) * x ^ (N + 2) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast
    ring

/-- `Σ_{j=1}^N j xʲ ≤ x/(1−x)²` for `0 < x < 1`. -/
private theorem rate3_sum_j_pow_le (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (N : ℕ) :
    ∑ j ∈ Icc 1 N, (j : ℝ) * x ^ j ≤ x / (1 - x) ^ 2 := by
  have h1x : 0 < 1 - x := by linarith
  have hid := rate3_sum_j_pow_identity x N
  have hpow : (0:ℝ) < x ^ (N + 1) := pow_pos hx0 _
  have hNx : (N:ℝ) * x ≤ (N:ℝ) + 1 := by
    have h : (N:ℝ) * x ≤ (N:ℝ) * 1 := mul_le_mul_of_nonneg_left hx1.le (Nat.cast_nonneg N)
    rw [mul_one] at h; linarith
  have hle : x - ((N:ℝ) + 1) * x ^ (N + 1) + (N:ℝ) * x ^ (N + 2) ≤ x := by
    have e : (N:ℝ) * x ^ (N + 2) = (N:ℝ) * x * x ^ (N + 1) := by rw [pow_succ]; ring
    have step : (N:ℝ) * x * x ^ (N + 1) ≤ ((N:ℝ) + 1) * x ^ (N + 1) :=
      mul_le_mul_of_nonneg_right hNx hpow.le
    linarith [e, step]
  have hfinal : (∑ j ∈ Icc 1 N, (j:ℝ) * x ^ j) * (1 - x) ^ 2 ≤ x := by
    rw [mul_comm]; linarith [hid, hle]
  rw [le_div_iff₀ (by positivity : (0:ℝ) < (1 - x) ^ 2)]
  exact hfinal

/-! ## The elementary sums -/

theorem sum_S1 {ξ l : ℝ} (hξ : 0 < ξ) (hξ8 : ξ ≤ 1 / 8) (hl : 0 < l) (hl1 : l ≤ 1) (N : ℕ) :
    ξ * ∑ j ∈ Icc 1 N, exp (-(l * ξ * j)) ≤ 1 / l := by
  have hb : 0 < l * ξ := mul_pos hl hξ
  have h := Rqc.sum_exp_neg_le (l * ξ) hb N
  calc ξ * ∑ j ∈ Icc 1 N, exp (-(l * ξ * (j:ℝ)))
      ≤ ξ * (1 / (l * ξ)) := mul_le_mul_of_nonneg_left h hξ.le
    _ = 1 / l := by field_simp

theorem sum_S2 {ξ l : ℝ} (hξ : 0 < ξ) (hξ8 : ξ ≤ 1 / 8) (hl : 0 < l) (hl1 : l ≤ 1) (N : ℕ) :
    ξ ^ 2 * ∑ j ∈ Icc 1 N, (j : ℝ) * exp (-(l * ξ * j)) ≤ 1 / l ^ 2 := by
  set b := l * ξ with hbdef
  have hb : 0 < b := mul_pos hl hξ
  set x := exp (-b) with hxdef
  have hx0 : 0 < x := exp_pos _
  have hx1 : x < 1 := by rw [hxdef, exp_lt_one_iff]; linarith
  have heq : ∀ j : ℕ, exp (-(l * ξ * (j:ℝ))) = x ^ j := by
    intro j
    rw [hxdef, ← Real.exp_nat_mul]
    congr 1
    rw [← hbdef]; ring
  have hsum_eq : ∑ j ∈ Icc 1 N, (j:ℝ) * exp (-(l * ξ * (j:ℝ)))
      = ∑ j ∈ Icc 1 N, (j:ℝ) * x ^ j :=
    Finset.sum_congr rfl fun j _ => by rw [heq]
  rw [hsum_eq]
  have hSle := rate3_sum_j_pow_le x hx0 hx1 N
  have hkey : b ^ 2 * x ≤ (1 - x) ^ 2 := by rw [hxdef]; exact rate3_sq_mul_exp_le_one b hb
  have hb2 : (0:ℝ) < b ^ 2 := by positivity
  have h1xpos : (0:ℝ) < 1 - x := by linarith
  have h1x2 : (0:ℝ) < (1 - x) ^ 2 := by positivity
  have hfrac : x / (1 - x) ^ 2 ≤ 1 / b ^ 2 := by
    rw [div_le_div_iff₀ h1x2 hb2]
    nlinarith [hkey]
  calc ξ ^ 2 * ∑ j ∈ Icc 1 N, (j:ℝ) * x ^ j
      ≤ ξ ^ 2 * (x / (1 - x) ^ 2) := mul_le_mul_of_nonneg_left hSle (by positivity)
    _ ≤ ξ ^ 2 * (1 / b ^ 2) := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = 1 / l ^ 2 := by rw [hbdef]; field_simp

theorem sum_S3 (d : ℕ) (hd : 2 ≤ d) : ∑ j ∈ Icc 2 (d - 1), (1 : ℝ) / j ≤ Real.log d := by
  have hD1 : 1 ≤ d - 1 := by omega
  have hsplit := rate3_H_split (d - 1) hD1
  have hHle := rate3_H_le (d - 1)
  have hd1pos : (0:ℝ) < ((d - 1 : ℕ) : ℝ) := by
    have : 0 < d - 1 := by omega
    exact_mod_cast this
  have hd1led : ((d - 1 : ℕ) : ℝ) ≤ (d:ℝ) := by
    have : d - 1 ≤ d := by omega
    exact_mod_cast this
  have hlog_mono := Real.log_le_log hd1pos hd1led
  linarith [hsplit, hHle, hlog_mono]

/-- monotonicity fact behind (S4): `2 log(1/(1−e^{−b})) ≥ b/(e^b−1)` for `0 < b ≤ 1/8`. -/
private theorem rate3_S4_deriv_nonneg {b : ℝ} (hb0 : 0 < b) (hb8 : b ≤ 1 / 8) :
    b / (exp b - 1) ≤ 2 * Real.log (1 / (1 - exp (-b))) := by
  have hb1 : b / (exp b - 1) ≤ 1 := by
    have h1 : b + 1 ≤ exp b := Real.add_one_le_exp b
    have h2 : (0:ℝ) < exp b - 1 := by linarith
    rw [div_le_one h2]; linarith
  have hexp8 : (7:ℝ) / 8 ≤ exp (-(1/8) : ℝ) := by
    have := Real.add_one_le_exp (-(1/8) : ℝ); linarith
  have hyb : exp (-(1/8) : ℝ) ≤ exp (-b) := by
    apply Real.exp_le_exp.2; linarith
  have hy8 : (1:ℝ) - exp (-(1/8) : ℝ) ≤ 1/8 := by linarith
  have hybpos : (0:ℝ) < 1 - exp (-b) := by
    have : exp (-b) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hinv : (8:ℝ) ≤ 1 / (1 - exp (-b)) := by
    rw [le_div_iff₀ hybpos]
    nlinarith [hyb, hy8]
  have hlog8 : Real.log 8 ≤ Real.log (1 / (1 - exp (-b))) :=
    Real.log_le_log (by norm_num) hinv
  have hexphalf : exp (1/2 : ℝ) ≤ 2 := by
    have h1 : (1:ℝ)/2 ≤ exp (-(1/2) : ℝ) := by
      have := Real.add_one_le_exp (-(1/2) : ℝ); linarith
    have h2 : exp (1/2 : ℝ) * exp (-(1/2) : ℝ) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (-(1/2) : ℝ), h1, h2]
  have hloghalf : (1/2 : ℝ) ≤ Real.log 8 := by
    have h8 : exp (Real.log 8) = 8 := Real.exp_log (by norm_num)
    have hchain : exp (1/2 : ℝ) ≤ exp (Real.log 8) := by rw [h8]; linarith
    exact Real.exp_le_exp.1 hchain
  linarith [hb1, hlog8, hloghalf]

/-- `ψ(t) = t² · (−log(1−e^{−t}))` is monotone on `(0, 1/8]` (Lemma behind (S4)). -/
private theorem rate3_psi_mono {b c : ℝ} (hb0 : 0 < b) (hbc : b ≤ c) (hc8 : c ≤ 1 / 8) :
    b ^ 2 * (-Real.log (1 - exp (-b))) ≤ c ^ 2 * (-Real.log (1 - exp (-c))) := by
  set ψ : ℝ → ℝ := fun t => t ^ 2 * (-Real.log (1 - exp (-t))) with hψdef
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt ψ
      (2 * t * (-Real.log (1 - exp (-t))) - t ^ 2 * (1 / (exp t - 1))) t := by
    intro t ht0
    have h1subpos : (0:ℝ) < 1 - exp (-t) := by
      have : exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      linarith
    have hlin : HasDerivAt (fun s : ℝ => -s) (-1 : ℝ) t := (hasDerivAt_id t).neg
    have hexpneg : HasDerivAt (fun s : ℝ => exp (-s)) (exp (-t) * (-1)) t := hlin.exp
    have h1sub : HasDerivAt (fun s : ℝ => 1 - exp (-s)) (0 - exp (-t) * (-1)) t :=
      (hasDerivAt_const t (1:ℝ)).sub hexpneg
    have hlog : HasDerivAt (fun s : ℝ => Real.log (1 - exp (-s)))
        ((0 - exp (-t) * (-1)) / (1 - exp (-t))) t := h1sub.log h1subpos.ne'
    have hG : HasDerivAt (fun s : ℝ => -Real.log (1 - exp (-s)))
        (-((0 - exp (-t) * (-1)) / (1 - exp (-t)))) t := hlog.neg
    have hexpm1 : (0:ℝ) < exp t - 1 := by
      have : (1:ℝ) < exp t := Real.one_lt_exp_iff.2 ht0
      linarith
    have hconv : -((0 - exp (-t) * (-1)) / (1 - exp (-t))) = -(1 / (exp t - 1)) := by
      have hcomb : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
      congr 1
      rw [div_eq_div_iff h1subpos.ne' hexpm1.ne']
      nlinarith [hcomb]
    rw [hconv] at hG
    have hsqderiv : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      have h := hasDerivAt_pow 2 t
      norm_num at h
      exact h
    have hmul := hsqderiv.mul hG
    have hgoal : ψ = fun s => s ^ 2 * (-Real.log (1 - exp (-s))) := hψdef
    rw [hgoal]
    convert hmul using 1
    ring
  have hcont : ContinuousOn ψ (Set.Ioc (0:ℝ) (1/8)) :=
    fun t ht => (hderiv t ht.1).continuousAt.continuousWithinAt
  have hmono : MonotoneOn ψ (Set.Ioc (0:ℝ) (1/8)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc (0:ℝ) (1/8)) hcont
    · intro t ht
      rw [interior_Ioc] at ht
      exact (hderiv t ht.1).hasDerivWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      exact rate3_S4_deriv_nonneg_to_psi t ht.1 ht.2.le
  have hbmem : b ∈ Set.Ioc (0:ℝ) (1/8) := ⟨hb0, hbc.trans hc8⟩
  have hcmem : c ∈ Set.Ioc (0:ℝ) (1/8) := ⟨lt_of_lt_of_le hb0 hbc, hc8⟩
  exact hmono hbmem hcmem hbc
where
  rate3_S4_deriv_nonneg_to_psi (t : ℝ) (ht0 : 0 < t) (ht8 : t ≤ 1 / 8) :
      0 ≤ 2 * t * (-Real.log (1 - exp (-t))) - t ^ 2 * (1 / (exp t - 1)) := by
    have hkey := rate3_S4_deriv_nonneg ht0 ht8
    have hlog_eq : Real.log (1 / (1 - exp (-t))) = -Real.log (1 - exp (-t)) := by
      rw [one_div, Real.log_inv]
    rw [hlog_eq] at hkey
    have hmul : t * (t / (exp t - 1)) ≤ t * (2 * (-Real.log (1 - exp (-t)))) :=
      mul_le_mul_of_nonneg_left hkey ht0.le
    have heq1 : t * (t / (exp t - 1)) = t ^ 2 * (1 / (exp t - 1)) := by ring
    rw [heq1] at hmul
    linarith [hmul]

theorem sum_S4 {ξ l : ℝ} (hξ : 0 < ξ) (hξ8 : ξ ≤ 1 / 8) (hl : 0 < l) (hl1 : l ≤ 1) (N : ℕ) :
    ξ ^ 2 * ∑ j ∈ Icc 1 N, exp (-(l * ξ * j)) / j
      ≤ 1 / 64 * Real.log (1 / (1 - exp (-(l / 8)))) := by
  set b := l * ξ with hbdef
  have hb0 : 0 < b := mul_pos hl hξ
  set c := l / 8 with hcdef
  have hc0 : 0 < c := by rw [hcdef]; linarith
  have hc8 : c ≤ 1 / 8 := by rw [hcdef]; nlinarith
  have hbc : b ≤ c := by rw [hbdef, hcdef]; nlinarith
  set x := exp (-b) with hxdef
  have hxabs : |x| < 1 := by
    rw [hxdef, abs_of_pos (exp_pos _), exp_lt_one_iff]; linarith
  have hsum := Real.hasSum_pow_div_log_of_abs_lt_one hxabs
  -- reindex `HasSum (fun n => x^(n+1)/(n+1)) (-log(1-x))` into `k ↦ exp(-(b*k))/k`
  have hsum' : HasSum (fun k : ℕ => exp (-(b * (k:ℝ))) / (k : ℝ)) (-Real.log (1 - x)) := by
    set F : ℕ → ℝ := fun k => exp (-(b * (k:ℝ))) / (k:ℝ) with hFdef
    have hFshift : HasSum (fun n : ℕ => F (n+1)) (-Real.log (1 - x)) := by
      have heq : (fun n : ℕ => F (n+1)) = fun n : ℕ => x ^ (n+1) / ((n:ℝ)+1) := by
        funext n
        have hp : x ^ (n+1) = exp (-(b * ((n:ℝ)+1))) := by
          rw [hxdef, ← Real.exp_nat_mul]
          push_cast
          congr 1
          ring
        simp only [hFdef]
        push_cast
        rw [← hp]
      rw [heq]
      exact hsum
    have hF0 : F 0 = 0 := by simp [hFdef]
    have hiff := (hasSum_nat_add_iff (f := F) 1).mp hFshift
    simpa [hF0, Finset.sum_range_one] using hiff
  have hnonneg : ∀ j ∉ Icc 1 N, (0:ℝ) ≤ exp (-(b * (j:ℝ))) / (j:ℝ) := by
    intro j _
    positivity
  have hple : ∑ j ∈ Icc 1 N, exp (-(b * (j:ℝ))) / (j:ℝ) ≤ -Real.log (1 - x) :=
    sum_le_hasSum (Icc 1 N) hnonneg hsum'
  have heqsum : ∑ j ∈ Icc 1 N, exp (-(l * ξ * (j:ℝ))) / (j:ℝ)
      = ∑ j ∈ Icc 1 N, exp (-(b * (j:ℝ))) / (j:ℝ) := by
    rw [hbdef]
  rw [heqsum]
  have hpsi := rate3_psi_mono hb0 hbc hc8
  have hxi2A_le : ξ ^ 2 * (∑ j ∈ Icc 1 N, exp (-(b * (j:ℝ))) / (j:ℝ))
      ≤ ξ ^ 2 * (-Real.log (1 - x)) :=
    mul_le_mul_of_nonneg_left hple (by positivity)
  refine hxi2A_le.trans ?_
  have hl2 : (0:ℝ) < l ^ 2 := by positivity
  have hxi2 : ξ ^ 2 * (-Real.log (1 - x)) = (b ^ 2 * (-Real.log (1 - x))) / l ^ 2 := by
    rw [hbdef]; field_simp
  have hlogeq2 : Real.log (1 / (1 - exp (-c))) = -Real.log (1 - exp (-c)) := by
    rw [one_div, Real.log_inv]
  have h64 : (1/64 : ℝ) * Real.log (1 / (1 - exp (-(l/8)))) = (c ^ 2 * (-Real.log (1 - exp (-c)))) / l ^ 2 := by
    rw [← hcdef, hlogeq2, hcdef]; field_simp; ring
  rw [hxi2, h64]
  exact div_le_div_of_nonneg_right hpsi hl2.le

theorem Wm_facts (d m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d) (τ : ℝ) (hτ : 0 ≤ τ) :
    0 ≤ Rate.Wm d m ∧ Rate.Wm d m ≤ 1 / ((m : ℝ) - 1) ∧ Rate.Wm d m * xm d τ m ≤ τ / d
      ∧ Rate.Wm d m * ((m : ℝ) - 1) ≤ 1 := by
  have hm2 : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hmd' : (m:ℝ) ≤ (d:ℝ) := by exact_mod_cast hmd
  have hd2 : (2:ℝ) ≤ (d:ℝ) := le_trans hm2 hmd'
  have hm1pos : (0:ℝ) < (m:ℝ) - 1 := by linarith
  have hdpos : (0:ℝ) < (d:ℝ) := by linarith
  have hnum_nonneg : (0:ℝ) ≤ (d:ℝ) - m + 1 := by linarith
  have hnum_le : (d:ℝ) - m + 1 ≤ d := by linarith
  have hW_eq : Rate.Wm d m = ((d:ℝ) - m + 1) / ((d:ℝ) * ((m:ℝ) - 1)) := rfl
  have hW4 : Rate.Wm d m * ((m:ℝ) - 1) = ((d:ℝ) - m + 1) / d := by
    rw [hW_eq]; field_simp
  have hW2 : Rate.Wm d m ≤ 1 / ((m:ℝ) - 1) := by
    rw [hW_eq, div_le_div_iff₀ (mul_pos hdpos hm1pos) hm1pos]
    nlinarith
  have hW3eq : Rate.Wm d m * xm d τ m = τ * (((d:ℝ) - m + 1) / d) / d := by
    rw [hW_eq]; unfold xm; field_simp
  refine ⟨div_nonneg hnum_nonneg (mul_pos hdpos hm1pos).le, hW2, ?_, ?_⟩
  · rw [hW3eq]
    have h5 : ((d:ℝ) - m + 1) / d ≤ 1 := by rw [div_le_one hdpos]; linarith
    have h6 : τ * (((d:ℝ) - m + 1) / d) ≤ τ * 1 := mul_le_mul_of_nonneg_left h5 hτ
    rw [mul_one] at h6
    exact div_le_div_of_nonneg_right h6 hdpos.le
  · rw [hW4, div_le_one hdpos]; linarith

theorem sum_Wm_le_log (d : ℕ) (hd : 3 ≤ d) : ∑ m ∈ Icc 3 d, Rate.Wm d m ≤ Real.log d := by
  have hdR : (0:ℝ) < (d:ℝ) := by
    have : (0:ℕ) < d := by omega
    exact_mod_cast this
  have hterm : ∀ m ∈ Icc 3 d, Rate.Wm d m = (fun j : ℕ => (1:ℝ) / (j:ℝ) - 1 / (d:ℝ)) (m - 1) := by
    intro m hm
    simp only [mem_Icc] at hm
    have hm3 : (3:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm.1
    have hm1 : 1 ≤ m := by omega
    have hcast : ((m - 1 : ℕ):ℝ) = (m:ℝ) - 1 := by
      rw [Nat.cast_sub hm1]; norm_num
    have hm1pos : (0:ℝ) < (m:ℝ) - 1 := by linarith
    show Rate.Wm d m = (1:ℝ) / ((m-1:ℕ):ℝ) - 1 / (d:ℝ)
    rw [hcast]
    unfold Rate.Wm
    field_simp [hm1pos.ne', hdR.ne']
    ring
  rw [Finset.sum_congr rfl hterm,
      rate3_shift_sum (p := 3) (q := 2) (by norm_num) (by omega : 1 ≤ d)
        (fun j : ℕ => (1:ℝ) / (j:ℝ) - 1 / (d:ℝ))]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
  have hcardeq : (d - 1 + 1 - 2 : ℕ) = d - 2 := by omega
  rw [hcardeq]
  have hcardR : ((d - 2 : ℕ) : ℝ) = (d:ℝ) - 2 := by
    have h2 : (2:ℕ) ≤ d := by omega
    rw [Nat.cast_sub h2]; norm_num
  rw [nsmul_eq_mul, hcardR]
  have hS3 := sum_S3 d (by omega)
  have hnn : (0:ℝ) ≤ ((d:ℝ) - 2) / d := by
    apply div_nonneg _ hdR.le
    have : (2:ℝ) ≤ (d:ℝ) := by
      have : (2:ℕ) ≤ d := by omega
      exact_mod_cast this
    linarith
  have hh : ((d:ℝ) - 2) * (1/(d:ℝ)) = ((d:ℝ) - 2) / d := by ring
  rw [hh]
  linarith [hS3, hnn]

/-- the `q_s`-part of the mean channel is `Φ`'s bulk term (reindex `j = m − 1`) -/
theorem Phi_q_identity (d : ℕ) (hd : 3 ≤ d) (τ : ℝ) :
    ∑ m ∈ Icc 2 d, Rate.Wm d m * Rate.zB d τ m * xm d τ m * sig d m
      = τ / (d : ℝ) ^ 2 * ∑ j ∈ Icc 1 (d - 1),
          ((d : ℝ) - j) * (((d : ℝ) * j - 2) / ((d : ℝ) ^ 2 - 4)) * exp (-τ * j / d) := by
  have hdR : (0:ℝ) < (d:ℝ) := by
    have : (0:ℕ) < d := by omega
    exact_mod_cast this
  have hd24 : (0:ℝ) < (d:ℝ) ^ 2 - 4 := by
    have : (3:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    nlinarith
  have hterm : ∀ m ∈ Icc 2 d, Rate.Wm d m * Rate.zB d τ m * xm d τ m * sig d m
      = (fun j : ℕ => τ / (d:ℝ)^2 * (((d:ℝ) - j) * (((d:ℝ) * j - 2) / ((d:ℝ)^2 - 4))
          * exp (-τ * j / d))) (m - 1) := by
    intro m hm
    simp only [mem_Icc] at hm
    have hm2 : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm.1
    have hm1pos : (0:ℝ) < (m:ℝ) - 1 := by linarith
    have hcast : ((m - 1 : ℕ):ℝ) = (m:ℝ) - 1 := by
      have h1m : 1 ≤ m := by omega
      rw [Nat.cast_sub h1m]; norm_num
    simp only
    rw [hcast]
    unfold Rate.Wm Rate.zB xm sig
    field_simp [hdR.ne', hm1pos.ne', hd24.ne']
    ring
  rw [Finset.sum_congr rfl hterm,
      rate3_shift_sum (p := 2) (q := 1) (by norm_num) (by omega : 1 ≤ d)
        (fun j : ℕ => τ / (d:ℝ)^2 * (((d:ℝ) - j) * (((d:ℝ) * j - 2) / ((d:ℝ)^2 - 4))
          * exp (-τ * j / d)))]
  rw [← Finset.mul_sum]

end Rate3
