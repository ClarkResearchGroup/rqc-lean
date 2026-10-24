import Noisy.NoiseFloorProof
import RqcLean.Matrix.TracePower

/-!
# Theorem N(1) for an arbitrary deterministic start

Proof of `NoisyStatement.TheoremN1start` and `NoisyStatement.TheoremN1startExplicit`:

* `WyFrom_eq`: `E (tr X_t)² = (tr Y)² W_t`, `E[d tr X_t² − (tr X_t)²] = (tr Y)² ŷ_t` for the chain started at `Y`
  (from `SN_succ`, i.e. Theorem P, which holds for any start);
* `master_sets`: Markov for `N(X_t)` and Chebyshev for `tr X_t − tr Y`, stated for the union of the two "bad"
  events (this form is reused by the restart argument for N(2));
* `event_incl`: on the complement of the Chebyshev event, `log d − S ≥ log(1+u)` forces `N ≥ u (1−s)² (tr Y)²`;
* `WyFrom_bounds`: the real recursion bounds `ŷ_t ≤ (ȳ + p^t y₀) e^Γ`, `W_t ≤ e^Γ`, `Γ = ε (t ȳ + y₀/(1−p))`.

Headline labels: `NoisyStatement.theoremN1start`, `NoisyStatement.theoremN1startExplicit` (the file-to-label table is in `Noisy/Proof.lean`).
-/

open Matrix MeasureTheory Rqc
open scoped ComplexOrder

noncomputable section

namespace NoisyStatement

open ExactEntropyStatement (U haar pathMeasure)

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-! ## Moments from an arbitrary start -/

theorem WyFrom_eq (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (hL : (Lst K).trace.re = d)
    {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y.IsHermitian) (hτ : Y.trace.re ≠ 0) :
    ∀ t : ℕ, Ek K t (fun Z => Z.trace ^ 2) Y = ((Y.trace.re ^ 2 * (WyFrom K (yInit Y) t).1 : ℝ) : ℂ)
      ∧ (d : ℂ) * Ek K t (fun Z => (Z * Z).trace) Y - Ek K t (fun Z => Z.trace ^ 2) Y
          = ((Y.trace.re ^ 2 * (WyFrom K (yInit Y) t).2 : ℝ) : ℂ)
  | 0 => by
    have h1 : Y.trace = ((Y.trace.re : ℝ) : ℂ) := trace_eq_ofReal hY
    have h2 : (Y * Y).trace = (((Y * Y).trace.re : ℝ) : ℂ) :=
      trace_eq_ofReal (mul_self_isHermitian hY)
    simp only [Ek_zero, WyFrom]
    have hy : Y.trace.re ^ 2 * yInit Y = d * (Y * Y).trace.re - Y.trace.re ^ 2 := by
      unfold yInit
      have : Y.trace.re ^ 2 ≠ 0 := pow_ne_zero 2 hτ
      field_simp
    constructor
    · conv_lhs => rw [h1]
      push_cast; ring
    · rw [hy]
      conv_lhs => rw [h2, h1]
      push_cast; ring
  | t + 1 => by
    obtain ⟨e1, e2⟩ := SN_succ K hd hL t Y
    obtain ⟨i1, i2⟩ := WyFrom_eq K hd hL hY hτ t
    rw [e2, e1, i2, i1]
    simp only [WyFrom]
    push_cast
    constructor <;> ring

theorem chain_isHermitian (K : ι → Matrix (Fin d) (Fin d) ℂ) (t : ℕ) (X : Matrix (Fin d) (Fin d) ℂ)
    (V : Fin t → UG d) (hX : X.IsHermitian) : (chain K t X V).IsHermitian := by
  rw [chain_eq_chain]
  exact Chain.chain_mem (A := {Y : Matrix (Fin d) (Fin d) ℂ | Y.IsHermitian})
    (fun g _ hy => effStep_isHermitian K g hy) hX t V

theorem continuous_chain_start (K : ι → Matrix (Fin d) (Fin d) ℂ) (t : ℕ) (Y : Matrix (Fin d) (Fin d) ℂ) :
    Continuous fun V : Fin t → UG d => chain K t Y V :=
  (continuous_chain K t).comp (continuous_const.prodMk continuous_id)

/-- the three integrals for the chain started at `Y`: `E tr X_t = tr Y`, `E (tr X_t)² = (tr Y)² W_t`,
`E N(X_t) = (tr Y)² ŷ_t` -/
theorem integrals_start (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (hL : (Lst K).trace.re = d)
    {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y.IsHermitian) (hτ : Y.trace.re ≠ 0) (t : ℕ) :
    ∫ V, (chain K t Y V).trace.re ∂(pathMeasure t) = Y.trace.re
    ∧ ∫ V, (chain K t Y V).trace.re ^ 2 ∂(pathMeasure t) = Y.trace.re ^ 2 * (WyFrom K (yInit Y) t).1
    ∧ ∫ V, (d * (chain K t Y V * chain K t Y V).trace.re - (chain K t Y V).trace.re ^ 2) ∂(pathMeasure t)
        = Y.trace.re ^ 2 * (WyFrom K (yInit Y) t).2 := by
  have hdC := natCast_ne_zero_of_two_le hd
  have hherm : ∀ V : Fin t → UG d, (chain K t Y V).IsHermitian := fun V => chain_isHermitian K t Y V hY
  obtain ⟨hW, hyh⟩ := WyFrom_eq K hd hL hY hτ t
  refine ⟨?_, ?_, ?_⟩
  · have := integral_chain_real K (fun Z => Z.trace.re) (fun Z => Z.trace)
      continuous_id.matrix_trace t Y (fun V => (trace_eq_ofReal (hherm V)).symm)
    rw [this, Ek_trace K hd, trace_Lst_eq K hL, div_self hdC, one_pow, one_mul]
  · have := integral_chain_real K (fun Z => Z.trace.re ^ 2) (fun Z => Z.trace ^ 2)
      (continuous_id.matrix_trace.pow 2) t Y (fun V => trace_re_sq_ofReal (hherm V))
    rw [this, hW, Complex.ofReal_re]
  · have := integral_chain_real K (fun Z => d * (Z * Z).trace.re - Z.trace.re ^ 2)
      (fun Z => (d : ℂ) * (Z * Z).trace - Z.trace ^ 2)
      ((continuous_const.mul (continuous_id.matrix_mul continuous_id).matrix_trace).sub
        (continuous_id.matrix_trace.pow 2)) t Y (fun V => by
        rw [Complex.ofReal_sub, Complex.ofReal_mul, trace_re_sq_ofReal (hherm V),
          ← trace_eq_ofReal (mul_self_isHermitian (hherm V))]
        push_cast; ring)
    rw [this]
    have e : (fun Z : Matrix (Fin d) (Fin d) ℂ => (d : ℂ) * (Z * Z).trace - Z.trace ^ 2)
        = fun Z => (-1 : ℂ) * Z.trace ^ 2 + (d : ℂ) * (Z * Z).trace := by funext Z; ring
    rw [e, Ek_lin2 K hd, show (-1 : ℂ) * Ek K t (fun Z => Z.trace ^ 2) Y
        + (d : ℂ) * Ek K t (fun Z => (Z * Z).trace) Y
        = (d : ℂ) * Ek K t (fun Z => (Z * Z).trace) Y - Ek K t (fun Z => Z.trace ^ 2) Y by ring, hyh,
      Complex.ofReal_re]

/-! ## Markov + Chebyshev for the union of the two bad events -/

theorem master_sets (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (hL : (Lst K).trace.re = d)
    {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y.IsHermitian) (hτ : 0 < Y.trace.re) (t : ℕ) {s u : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hu : 0 < u) :
    (pathMeasure t).real
        ({V | u * (1 - s) ^ 2 * Y.trace.re ^ 2
            ≤ d * (chain K t Y V * chain K t Y V).trace.re - (chain K t Y V).trace.re ^ 2}
          ∪ {V | s ^ 2 * Y.trace.re ^ 2 ≤ ((chain K t Y V).trace.re - Y.trace.re) ^ 2})
      ≤ (WyFrom K (yInit Y) t).2 / ((1 - s) ^ 2 * u) + ((WyFrom K (yInit Y) t).1 - 1) / s ^ 2 := by
  obtain ⟨i1, i2, i3⟩ := integrals_start K hd hL hY hτ.ne' t
  set P := pathMeasure (d := d) t with hP
  set τ := Y.trace.re with hτdef
  set X : (Fin t → UG d) → Matrix (Fin d) (Fin d) ℂ := fun V => chain K t Y V with hX
  have hherm : ∀ V, (X V).IsHermitian := fun V => chain_isHermitian K t Y V hY
  have hXc : Continuous X := continuous_chain_start K t Y
  have hcont_tr : Continuous fun V => (X V).trace.re :=
    Complex.continuous_re.comp hXc.matrix_trace
  have hcont_q : Continuous fun V => (X V * X V).trace.re :=
    Complex.continuous_re.comp (hXc.matrix_mul hXc).matrix_trace
  have hint : ∀ g : (Fin t → UG d) → ℝ, Continuous g → Integrable g P := fun g hg =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set Nf : (Fin t → UG d) → ℝ := fun V => d * (X V * X V).trace.re - (X V).trace.re ^ 2 with hNfdef
  have hNf0 : ∀ V, 0 ≤ Nf V := fun V => by
    have := N_nonneg_re (hherm V); simp only [hNfdef]; linarith
  have hNfc : Continuous Nf := (continuous_const.mul hcont_q).sub (hcont_tr.pow 2)
  have hE2 : ∫ V, ((X V).trace.re - τ) ^ 2 ∂P = τ ^ 2 * ((WyFrom K (yInit Y) t).1 - 1) := by
    have e : (fun V => ((X V).trace.re - τ) ^ 2)
        = fun V => ((X V).trace.re ^ 2 - 2 * τ * (X V).trace.re) + τ ^ 2 := by funext V; ring
    have hi2 : Integrable (fun V => (X V).trace.re ^ 2) P := hint _ (hcont_tr.pow 2)
    have hi1 : Integrable (fun V => 2 * τ * (X V).trace.re) P := (hint _ hcont_tr).const_mul _
    have hi3 : Integrable (fun V => (X V).trace.re ^ 2 - 2 * τ * (X V).trace.re) P := hi2.sub hi1
    rw [e, integral_add hi3 (integrable_const _), integral_sub hi2 hi1, integral_const_mul]
    simp only [hX]
    rw [i2, i1]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  set c := u * (1 - s) ^ 2 * τ ^ 2 with hc
  have h1s : 0 < 1 - s := by linarith
  have hcpos : 0 < c := by positivity
  have hM1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hNf0) (hint _ hNfc) c
  have hM2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun V => sq_nonneg ((X V).trace.re - τ))
    (hint _ ((hcont_tr.sub continuous_const).pow 2)) (s ^ 2 * τ ^ 2)
  have hENf : ∫ V, Nf V ∂P = τ ^ 2 * (WyFrom K (yInit Y) t).2 := i3
  rw [hENf] at hM1
  rw [hE2] at hM2
  have hτ2 : 0 < τ ^ 2 := by positivity
  calc P.real ({V | c ≤ Nf V} ∪ {V | s ^ 2 * τ ^ 2 ≤ ((X V).trace.re - τ) ^ 2})
      ≤ P.real {V | c ≤ Nf V} + P.real {V | s ^ 2 * τ ^ 2 ≤ ((X V).trace.re - τ) ^ 2} :=
        measureReal_union_le _ _
    _ ≤ (WyFrom K (yInit Y) t).2 / ((1 - s) ^ 2 * u) + ((WyFrom K (yInit Y) t).1 - 1) / s ^ 2 := by
        gcongr
        · rw [le_div_iff₀ (by positivity)]
          have e : c * P.real {V | c ≤ Nf V}
              = (P.real {V | c ≤ Nf V} * ((1 - s) ^ 2 * u)) * τ ^ 2 := by
            rw [hc]; ring
          rw [e, mul_comm (τ ^ 2) _] at hM1
          exact le_of_mul_le_mul_right hM1 hτ2
        · rw [le_div_iff₀ (by positivity)]
          have e : s ^ 2 * τ ^ 2 * P.real {V | s ^ 2 * τ ^ 2 ≤ ((X V).trace.re - τ) ^ 2}
              = (P.real {V | s ^ 2 * τ ^ 2 ≤ ((X V).trace.re - τ) ^ 2} * s ^ 2) * τ ^ 2 := by ring
          rw [e, mul_comm (τ ^ 2) _] at hM2
          exact le_of_mul_le_mul_right hM2 hτ2

/-! ## Inclusion of events -/

/-- if `log d − S(X/tr X) ≥ log(1+u)` then either `N(X) ≥ u (1−s)² τ²` or `|tr X − τ| ≥ s τ` -/
theorem event_incl {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosSemidef) {τ s u : ℝ} (hτ : 0 < τ)
    (hs0 : 0 < s) (hs1 : s < 1) (hu : 0 < u) (hd : 0 < d)
    (hE : Real.log (1 + u) ≤ Real.log d - vNE X) :
    u * (1 - s) ^ 2 * τ ^ 2 ≤ d * (X * X).trace.re - X.trace.re ^ 2
      ∨ s ^ 2 * τ ^ 2 ≤ (X.trace.re - τ) ^ 2 := by
  by_cases hB : s ^ 2 * τ ^ 2 ≤ (X.trace.re - τ) ^ 2
  · exact Or.inr hB
  · left
    replace hB := not_le.mp hB
    have hsτ : 0 ≤ s * τ := by positivity
    have habs : |X.trace.re - τ| < s * τ := by
      have : (X.trace.re - τ) ^ 2 < (s * τ) ^ 2 := by rw [mul_pow]; exact hB
      exact abs_lt.mpr (abs_lt_of_sq_lt_sq' this hsτ)
    have hlow : (1 - s) * τ < X.trace.re := by linarith [(abs_lt.mp habs).1]
    have h1s : 0 < 1 - s := by linarith
    have hT : 0 < X.trace.re := lt_trans (by positivity) hlow
    have hent := log_d_sub_vNE_le hX hT hd
    have hle : Real.log (1 + u) ≤ Real.log (d * (X * X).trace.re / X.trace.re ^ 2) := le_trans hE hent
    have hq : 0 < d * (X * X).trace.re / X.trace.re ^ 2 := by
      have h1 := N_nonneg_re hX.1
      have : 0 < X.trace.re ^ 2 := by positivity
      apply div_pos _ this
      nlinarith
    have h1u : 1 + u ≤ d * (X * X).trace.re / X.trace.re ^ 2 :=
      (Real.log_le_log_iff (by linarith) hq).mp hle
    rw [le_div_iff₀ (by positivity)] at h1u
    have hsq : ((1 - s) * τ) ^ 2 ≤ X.trace.re ^ 2 := pow_le_pow_left₀ (by positivity) hlow.le 2
    nlinarith [mul_le_mul_of_nonneg_left hsq hu.le]

/-! ## Theorem N(1), arbitrary start -/

theorem theoremN1start : TheoremN1start := by
  intro d hd ι _ K hL Y hY hτ t
  have hd0 : 0 < d := by omega
  obtain ⟨i1, i2, i3⟩ := integrals_start K hd hL hY.1 hτ.ne' t
  set τ := Y.trace.re with hτdef
  have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ.ne'
  refine ⟨?_, ?_, ?_⟩
  · have e : (fun V => ((chain K t Y V).trace.re / τ) ^ 2)
        = fun V => (1 / τ ^ 2) * (chain K t Y V).trace.re ^ 2 := by funext V; ring
    rw [e, integral_const_mul, i2]
    field_simp
  · have e : (fun V => (d * (chain K t Y V * chain K t Y V).trace.re - (chain K t Y V).trace.re ^ 2) / τ ^ 2)
        = fun V => (1 / τ ^ 2) * (d * (chain K t Y V * chain K t Y V).trace.re
            - (chain K t Y V).trace.re ^ 2) := by funext V; ring
    rw [e, integral_const_mul, i3]
    field_simp
  · intro s u hs0 hs1 hu
    refine le_trans (measureReal_mono ?_) (master_sets K hd hL hY.1 hτ t hs0 hs1 hu)
    intro V hV
    exact event_incl (chain_posSemidef K t Y V hY) hτ hs0 hs1 hu hd0 hV

/-! ## The recursion bounds and the explicit form -/

theorem phat_le_purity (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (hp : purity K ≤ 1) :
    phat K ≤ purity K := by
  unfold phat
  rw [div_le_iff₀ (real_sq_sub_one_pos hd)]
  nlinarith [vS_nonneg K, vF_nonneg K]

/-- the real recursion bounds: `h_t ≤ (ȳ + p^t y₀) W_t`, `W_t ≤ e^Γ`, `Γ = ε (t ȳ + y₀/(1−p))`, `ȳ = v/(1−p)` -/
theorem rec_bounds_real {ε v ph p y₀ : ℝ} (W h : ℕ → ℝ) (heps : 0 ≤ ε) (hv : 0 ≤ v) (hph : ph ≤ p)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hy0 : 0 ≤ y₀) (hW0 : W 0 = 1) (hh0' : h 0 = y₀)
    (hWs : ∀ t, W (t + 1) = W t + ε * h t) (hhs : ∀ t, h (t + 1) = v * W t + ph * h t)
    (hh0 : ∀ t, 0 ≤ h t) (t : ℕ) :
    W t ≤ Real.exp (ε * (t * (v / (1 - p)) + y₀ / (1 - p)))
    ∧ h t ≤ (v / (1 - p) + p ^ t * y₀) * Real.exp (ε * (t * (v / (1 - p)) + y₀ / (1 - p))) := by
  have h1p : 0 < 1 - p := by linarith
  set yb := v / (1 - p) with hyb
  have hyb0 : 0 ≤ yb := div_nonneg hv h1p.le
  have hvy : v = yb * (1 - p) := by rw [hyb]; field_simp
  have hW1 : ∀ t, 1 ≤ W t := by
    intro t
    induction t with
    | zero => rw [hW0]
    | succ t ih => rw [hWs]; nlinarith [hh0 t]
  have hy : ∀ t, h t ≤ (yb * (1 - p ^ t) + p ^ t * y₀) * W t := by
    intro t
    induction t with
    | zero => rw [hW0, hh0']; simp
    | succ t ih =>
      have hc : 0 ≤ yb * (1 - p ^ (t + 1)) + p ^ (t + 1) * y₀ := by
        have : p ^ (t + 1) ≤ 1 := pow_le_one₀ hp0 hp1.le
        have : 0 ≤ p ^ (t + 1) := pow_nonneg hp0 _
        nlinarith
      have hWle : W t ≤ W (t + 1) := by rw [hWs]; nlinarith [hh0 t]
      calc h (t + 1) = v * W t + ph * h t := hhs t
        _ ≤ v * W t + p * h t := by nlinarith [hh0 t]
        _ ≤ v * W t + p * ((yb * (1 - p ^ t) + p ^ t * y₀) * W t) := by nlinarith
        _ = (yb * (1 - p ^ (t + 1)) + p ^ (t + 1) * y₀) * W t := by rw [hvy, pow_succ]; ring
        _ ≤ (yb * (1 - p ^ (t + 1)) + p ^ (t + 1) * y₀) * W (t + 1) :=
            mul_le_mul_of_nonneg_left hWle hc
  have hy' : ∀ t, h t ≤ (yb + p ^ t * y₀) * W t := by
    intro t
    have hpt : 0 ≤ p ^ t := pow_nonneg hp0 t
    have hW0 : 0 ≤ W t := le_trans zero_le_one (hW1 t)
    calc h t ≤ (yb * (1 - p ^ t) + p ^ t * y₀) * W t := hy t
      _ ≤ (yb + p ^ t * y₀) * W t := by
          apply mul_le_mul_of_nonneg_right _ hW0; nlinarith
  have key : ∀ t : ℕ, ε * (t * yb + y₀ * (1 - p ^ t) / (1 - p)) + ε * (yb + p ^ t * y₀)
      = ε * (((t + 1 : ℕ) : ℝ) * yb + y₀ * (1 - p ^ (t + 1)) / (1 - p)) := by
    intro t
    push_cast
    field_simp
    ring
  have hW : ∀ t : ℕ, W t ≤ Real.exp (ε * (t * yb + y₀ * (1 - p ^ t) / (1 - p))) := by
    intro t
    induction t with
    | zero => rw [hW0]; simp
    | succ t ih =>
      have hpt : 0 ≤ p ^ t := pow_nonneg hp0 t
      have hc : 0 ≤ yb + p ^ t * y₀ := add_nonneg hyb0 (mul_nonneg hpt hy0)
      have hc' : 0 ≤ 1 + ε * (yb + p ^ t * y₀) := add_nonneg zero_le_one (mul_nonneg heps hc)
      rw [← key t, Real.exp_add, hWs]
      calc W t + ε * h t ≤ W t * (1 + ε * (yb + p ^ t * y₀)) := by nlinarith [hy' t]
        _ ≤ _ := by
            apply mul_le_mul ih _ hc' (Real.exp_pos _).le
            linarith [Real.add_one_le_exp (ε * (yb + p ^ t * y₀))]
  have hG : ε * (t * yb + y₀ * (1 - p ^ t) / (1 - p)) ≤ ε * (t * yb + y₀ / (1 - p)) := by
    apply mul_le_mul_of_nonneg_left _ heps
    have : y₀ * (1 - p ^ t) ≤ y₀ := by nlinarith [pow_nonneg hp0 t]
    gcongr
  have hWG : W t ≤ Real.exp (ε * (t * yb + y₀ / (1 - p))) := (hW t).trans (Real.exp_le_exp.mpr hG)
  refine ⟨hWG, ?_⟩
  have hpt : 0 ≤ p ^ t := pow_nonneg hp0 t
  calc h t ≤ (yb + p ^ t * y₀) * W t := hy' t
    _ ≤ _ := mul_le_mul_of_nonneg_left hWG (add_nonneg hyb0 (mul_nonneg hpt hy0))

/-- `ŷ_t ≤ (ȳ + p^t y₀) e^Γ`, `W_t ≤ e^Γ`, `Γ = ε (t ȳ + y₀/(1−p))`, given `ŷ_t ≥ 0` for all `t` -/
theorem WyFrom_bounds (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (hp1 : purity K < 1) {y₀ : ℝ}
    (hy0 : 0 ≤ y₀) (hpos : ∀ t, 0 ≤ (WyFrom K y₀ t).2) (t : ℕ) :
    (WyFrom K y₀ t).1 ≤ Real.exp (epsK K * (t * yBar K + y₀ / (1 - purity K)))
    ∧ (WyFrom K y₀ t).2
        ≤ (yBar K + purity K ^ t * y₀) * Real.exp (epsK K * (t * yBar K + y₀ / (1 - purity K))) :=
  rec_bounds_real (fun t => (WyFrom K y₀ t).1) (fun t => (WyFrom K y₀ t).2) (epsK_nonneg K hd)
    (vS_nonneg K) (phat_le_purity K hd hp1.le) (purity_nonneg K) hp1 hy0 rfl rfl (fun _ => rfl)
    (fun _ => rfl) hpos t

/-- `tr Y² ≤ (tr Y)²` for `Y ⪰ 0` -/
theorem trace_mul_self_le_sq {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y.PosSemidef) :
    (Y * Y).trace.re ≤ Y.trace.re ^ 2 := by
  have h1 := (Rqc.trace_pow_eq_sum hY.1 1).symm
  have h2 := (Rqc.trace_pow_eq_sum hY.1 2).symm
  simp only [pow_one] at h1
  rw [sq Y] at h2
  rw [← h1, ← h2]
  have hl0 : ∀ i, 0 ≤ hY.1.eigenvalues i := hY.eigenvalues_nonneg
  rw [sq (∑ i, _), Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hl0 j) (Finset.mem_univ i)) (hl0 i)

theorem yInit_nonneg {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y.IsHermitian) : 0 ≤ yInit Y := by
  unfold yInit
  have := N_nonneg_re hY
  exact div_nonneg (by linarith) (sq_nonneg _)

theorem yInit_le {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y.PosSemidef) (hτ : 0 < Y.trace.re) :
    yInit Y ≤ d - 1 := by
  unfold yInit
  rw [div_le_iff₀ (by positivity)]
  have := trace_mul_self_le_sq hY
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

theorem WyFrom_snd_nonneg (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (hL : (Lst K).trace.re = d)
    {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y.IsHermitian) (hτ : 0 < Y.trace.re) (t : ℕ) :
    0 ≤ (WyFrom K (yInit Y) t).2 := by
  obtain ⟨-, -, i3⟩ := integrals_start K hd hL hY hτ.ne' t
  have h0 : 0 ≤ Y.trace.re ^ 2 * (WyFrom K (yInit Y) t).2 := by
    rw [← i3]
    exact integral_nonneg fun V => sub_nonneg.mpr (N_nonneg_re (chain_isHermitian K t Y V hY))
  have hτ2 : 0 < Y.trace.re ^ 2 := by positivity
  nlinarith

theorem theoremN1startExplicit : TheoremN1startExplicit := by
  intro d hd ι _ K hL hp1 Y hY hτ
  refine ⟨yInit_nonneg hY.1, yInit_le hY hτ, ?_⟩
  intro t s u hs0 hs1 hu
  have hmain := (theoremN1start d hd ι K hL Y hY hτ t).2.2 s u hs0 hs1 hu
  obtain ⟨hWb, hyb⟩ := WyFrom_bounds K hd hp1 (yInit_nonneg hY.1)
    (WyFrom_snd_nonneg K hd hL hY.1 hτ) t
  have h1s : 0 < 1 - s := by linarith
  refine hmain.trans ?_
  gcongr

end NoisyStatement
