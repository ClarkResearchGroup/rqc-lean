import ExactEntropy.Rate4.LogZStep
import ExactEntropy.Rate.Zeta4Moment
import RqcLean.Probability.Integrable
import RqcLean.Probability.Path
import RqcLean.Spectral.PowerSums

/-!
# Rate note 4, Lemma 3.2 (l. 197–227): the fourth moment of `log Z`

Drift/martingale split in the Lean idiom of `Rate/Zeta4Moment.lean` (no filtration: recursion on `t` peeling the
oldest coordinate, `Rqc.integral_pi_cons`, `Rate.Z_cons`, `Rate.Z_zero`):
`drift (t+1) (cons u V) = drift t V + a(X_t V)`, `mart (t+1) (cons u V) = mart t V + (ℓ(u, X_t V) − a(X_t V))`,
so `log Z_t = drift_t + mart_t` (`logZ_eq`), `|drift_t| ≤ c₀ t κ/d` (`abs_drift_le`), and with
`v = (κ/d)/(1−ε)²`, `b = 2ε/(1−ε)`:
* `mart_sq_step`/`mart_sq_le`: `E mart_t² ≤ t v`;
* `quartic_step`: `(m + D)⁴ ≤ m⁴ + 4m³D + (8m² + 3b²)D²` for `|D| ≤ b`
  (`4mD³ ≤ (2m² + 2D²)D²`, `D⁴ ≤ b²D²`); so `E mart_{t+1}⁴ ≤ E mart_t⁴ + (8 E mart_t² + 3b²) v`
  (`mart_four_step`) and `E mart_t⁴ ≤ 4(tv)² + 3b²(tv)` (`mart_four_le`).
  **Deviation**: the note (l. 216–222) keeps `4bv E|e|` and gets `(13/3)W² + (7/3)b²W`; the AM–GM inside the step
  gives `4W² + 3b²W`, which is as good for `ε ≤ 1/33`, `x ≤ 1/8` (0.0722 vs 0.0779).
* `pow4_add_le`: `(a + m)⁴ ≤ 2m⁴ + 125a⁴` (replaces Minkowski in `L⁴`);
* `logZ_four_le`: under `d ≥ 16`, `ε ≤ 1/33`, `τ ≤ d/8`: `E(log Z_t)⁴ ≤ 2·0.0723 + 125·(0.532/8)⁴ ≤ 0.15`
  (`notes/rate4_formal_checks/constants.py`). **Deviation**: a constant in place of `L(τ)⁴` (`L ≤ 0.595`).
-/

open MeasureTheory Matrix Rqc

noncomputable section

namespace Rate4

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- the drift part `A_t = Σ a(X_s)` of `log Z_t` -/
def drift : (t : ℕ) → (Fin t → UG d) → ℝ
  | 0, _ => 0
  | t + 1, U => drift t (Fin.tail U) + aell B (Walk.X B t (Fin.tail U))

/-- the martingale part `M_t = Σ (ℓ_s − a_s)` of `log Z_t` -/
def mart : (t : ℕ) → (Fin t → UG d) → ℝ
  | 0, _ => 0
  | t + 1, U => mart t (Fin.tail U)
      + (ell B (U 0) (Walk.X B t (Fin.tail U)) - aell B (Walk.X B t (Fin.tail U)))

theorem drift_cons (t : ℕ) (u : UG d) (V : Fin t → UG d) :
    drift B (t + 1) (Fin.cons u V) = drift B t V + aell B (Walk.X B t V) := by
  simp only [drift, Fin.tail_cons]

theorem mart_cons (t : ℕ) (u : UG d) (V : Fin t → UG d) :
    mart B (t + 1) (Fin.cons u V) = mart B t V + (ell B u (Walk.X B t V) - aell B (Walk.X B t V)) := by
  simp only [mart, Fin.tail_cons, Fin.cons_zero]

/-- `log Z_t = drift_t + mart_t` -/
theorem logZ_eq (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (U : Fin t → UG d) :
    Real.log (Walk.Z B t U) = drift B t U + mart B t U := by
  -- induction on `t`; step: `U = cons u V`, `Z_{t+1} = Z_t (1 + ξ)`, `log` of a product
  revert U
  induction t with
  | zero =>
    intro U
    rw [Rate.Z_zero B hd U, Real.log_one]
    simp only [drift, mart, add_zero]
  | succ t ih =>
    intro U
    obtain ⟨u, V, rfl⟩ : ∃ u V, U = Fin.cons u V := ⟨U 0, Fin.tail U, (Fin.cons_self_tail U).symm⟩
    rw [Rate.Z_cons B hd hB t u V, Real.log_mul (Fluct.Z_pos B hd hB t V).ne'
      (one_add_xi_pos B hd hB t V u).ne', ih V, drift_cons, mart_cons]
    have hl : ell B u (Walk.X B t V) = Real.log (1 + Rate.xi B u (Walk.X B t V)) := rfl
    rw [hl]
    ring

/-- `|A_t| ≤ t (κ/d)/(2(1−ε)²)` surely -/
theorem abs_drift_le (hd : 4 ≤ d) (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) < 1) (t : ℕ) (U : Fin t → UG d) :
    |drift B t U|
      ≤ t * (Rqc.PowerSums.κ d (Setting.stepC B) / d / (2 * (1 - Rqc.PowerSums.ε (Setting.stepC B)) ^ 2)) := by
  -- induction; step: `−c ≤ a ≤ 0` (`aell_ge`, `aell_nonpos`)
  have hd0 : 0 < d := by omega
  revert U
  induction t with
  | zero => intro U; simp [drift]
  | succ t ih =>
    intro U
    obtain ⟨u, V, rfl⟩ : ∃ u V, U = Fin.cons u V := ⟨U 0, Fin.tail U, (Fin.cons_self_tail U).symm⟩
    rw [drift_cons]
    have h1 := aell_nonpos B hd0 hB htr hε t V
    have h2 := aell_ge B hd hB htr hε t V
    have h3 := abs_le.1 (ih V)
    rw [abs_le]
    push_cast
    constructor <;> nlinarith

/-- `Fin.tail` is continuous -/
theorem logz_continuous_tail (t : ℕ) : Continuous (fun U : Fin (t + 1) → UG d => Fin.tail U) :=
  continuous_pi fun i => continuous_apply i.succ

theorem continuous_mart (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) : Continuous (mart B t) := by
  -- induction; `mart_{t+1} U = mart_t (tail U) + ℓ(U 0, X_t(tail U)) − a(X_t (tail U))`
  induction t with
  | zero =>
    have h : mart B 0 = fun _ => 0 := funext fun _ => rfl
    rw [h]; exact continuous_const
  | succ t ih =>
    have htail := logz_continuous_tail (d := d) t
    have hpair : Continuous (fun U : Fin (t + 1) → UG d => (U 0, Fin.tail U)) :=
      (continuous_apply 0).prodMk htail
    have hl : Continuous (fun U : Fin (t + 1) → UG d => ell B (U 0) (Walk.X B t (Fin.tail U))) := by
      have h0 := (continuous_ell_X B hd hB t).comp hpair
      exact h0
    have ha : Continuous (fun U : Fin (t + 1) → UG d => aell B (Walk.X B t (Fin.tail U))) := by
      have h0 := (continuous_aell_X B hd hB t).comp htail
      exact h0
    have hm : Continuous (fun U : Fin (t + 1) → UG d => mart B t (Fin.tail U)) := by
      have h0 := ih.comp htail
      exact h0
    have heq : mart B (t + 1) = fun U => mart B t (Fin.tail U)
        + (ell B (U 0) (Walk.X B t (Fin.tail U)) - aell B (Walk.X B t (Fin.tail U))) :=
      funext fun _ => rfl
    rw [heq]
    exact hm.add (hl.sub ha)

theorem continuous_drift (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) : Continuous (drift B t) := by
  induction t with
  | zero =>
    have h : drift B 0 = fun _ => 0 := funext fun _ => rfl
    rw [h]; exact continuous_const
  | succ t ih =>
    have htail := logz_continuous_tail (d := d) t
    have ha : Continuous (fun U : Fin (t + 1) → UG d => aell B (Walk.X B t (Fin.tail U))) := by
      have h0 := (continuous_aell_X B hd hB t).comp htail
      exact h0
    have hm : Continuous (fun U : Fin (t + 1) → UG d => drift B t (Fin.tail U)) := by
      have h0 := ih.comp htail
      exact h0
    have heq : drift B (t + 1) = fun U => drift B t (Fin.tail U) + aell B (Walk.X B t (Fin.tail U)) :=
      funext fun _ => rfl
    rw [heq]
    exact hm.add ha

/-- `(m + D)⁴ ≤ m⁴ + 4m³D + (8m² + 3b²)D²` for `|D| ≤ b` -/
theorem quartic_step (m D b : ℝ) (hD : |D| ≤ b) :
    (m + D) ^ 4 ≤ m ^ 4 + 4 * m ^ 3 * D + (8 * m ^ 2 + 3 * b ^ 2) * D ^ 2 := by
  -- `(m+D)⁴ = m⁴ + 4m³D + 6m²D² + 4mD³ + D⁴`, `4mD³ ≤ 2m²D² + 2D⁴`, `D⁴ ≤ b²D²`
  have hD2 : D ^ 2 ≤ b ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg D) hD 2
    rwa [sq_abs] at this
  nlinarith [mul_nonneg (sq_nonneg D) (sq_nonneg (m - D)), mul_le_mul_of_nonneg_left hD2 (sq_nonneg D)]

/-- `(a + m)⁴ ≤ 2m⁴ + 125a⁴` -/
theorem pow4_add_le (a m : ℝ) : (a + m) ^ 4 ≤ 2 * m ^ 4 + 125 * a ^ 4 := by
  -- `(a+m)² ≤ (5/4)m² + 5a²` (i.e. `(m/2 − 2a)² ≥ 0`), applied twice
  have h1 : (a + m) ^ 2 ≤ 5 / 4 * m ^ 2 + 5 * a ^ 2 := by nlinarith [sq_nonneg (m / 2 - 2 * a)]
  have h2 : (5 / 4 * m ^ 2 + 5 * a ^ 2) ^ 2 ≤ 5 / 4 * (5 / 4 * m ^ 2) ^ 2 + 5 * (5 * a ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (5 / 4 * m ^ 2 / 2 - 2 * (5 * a ^ 2))]
  have h3 : ((a + m) ^ 2) ^ 2 ≤ (5 / 4 * m ^ 2 + 5 * a ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h4 : (a + m) ^ 4 = ((a + m) ^ 2) ^ 2 := by ring
  nlinarith [pow_nonneg (sq_nonneg m) 2]

/-- a centred increment has mean zero -/
theorem logz_int_centred {g : UG d → ℝ} (hg : Continuous g) {a : ℝ} (ha : ∫ u, g u ∂haarU = a) :
    ∫ u, (g u - a) ∂haarU = 0 := by
  rw [integral_sub (Rqc.integrable_of_continuous haarU hg) (integrable_const a), integral_const, ha]
  simp

/-- `∫ (m + Δ)² = m² + ∫ Δ²` for a centred `Δ` -/
theorem logz_int_sq {g : UG d → ℝ} (hg : Continuous g) {a : ℝ} (ha : ∫ u, g u ∂haarU = a) (m : ℝ) :
    ∫ u, (m + (g u - a)) ^ 2 ∂haarU = m ^ 2 + ∫ u, (g u - a) ^ 2 ∂haarU := by
  have hD : Continuous fun u => g u - a := hg.sub continuous_const
  have h1 : Integrable (fun u => 2 * m * (g u - a)) haarU :=
    (Rqc.integrable_of_continuous haarU hD).const_mul _
  have h2 : Integrable (fun u => (g u - a) ^ 2) haarU :=
    Rqc.integrable_of_continuous haarU (hD.pow 2)
  have h01 : Integrable (fun u => m ^ 2 + 2 * m * (g u - a)) haarU := (integrable_const _).add h1
  have hexp : (fun u => (m + (g u - a)) ^ 2)
      = fun u => (m ^ 2 + 2 * m * (g u - a)) + (g u - a) ^ 2 := by
    funext u; ring
  rw [hexp, integral_add h01 h2, integral_add (integrable_const _) h1, integral_const_mul,
    logz_int_centred hg ha]
  simp

/-- `∫ (m + Δ)⁴ ≤ m⁴ + (8m² + 3b²) ∫ Δ²` for a centred `Δ`, `|Δ| ≤ b` -/
theorem logz_int_four {g : UG d → ℝ} (hg : Continuous g) {a : ℝ} (ha : ∫ u, g u ∂haarU = a)
    (m b : ℝ) (hb : ∀ u, |g u - a| ≤ b) :
    ∫ u, (m + (g u - a)) ^ 4 ∂haarU ≤ m ^ 4 + (8 * m ^ 2 + 3 * b ^ 2) * ∫ u, (g u - a) ^ 2 ∂haarU := by
  have hD : Continuous fun u => g u - a := hg.sub continuous_const
  have h0 : Integrable (fun u => (m + (g u - a)) ^ 4) haarU :=
    Rqc.integrable_of_continuous haarU ((continuous_const.add hD).pow 4)
  have h1 : Integrable (fun u => 4 * m ^ 3 * (g u - a)) haarU :=
    (Rqc.integrable_of_continuous haarU hD).const_mul _
  have h2 : Integrable (fun u => (8 * m ^ 2 + 3 * b ^ 2) * (g u - a) ^ 2) haarU :=
    (Rqc.integrable_of_continuous haarU (hD.pow 2)).const_mul _
  have h01 : Integrable (fun u => m ^ 4 + 4 * m ^ 3 * (g u - a)) haarU := (integrable_const _).add h1
  have h012 : Integrable (fun u => m ^ 4 + 4 * m ^ 3 * (g u - a)
      + (8 * m ^ 2 + 3 * b ^ 2) * (g u - a) ^ 2) haarU := h01.add h2
  have hmono := integral_mono h0 h012 (fun u => quartic_step m (g u - a) b (hb u))
  rw [integral_add h01 h2, integral_add (integrable_const _) h1,
    integral_const_mul, integral_const_mul, logz_int_centred hg ha] at hmono
  simpa using hmono

theorem logz_kappa_nonneg (hd : 2 ≤ d) : 0 ≤ Rqc.PowerSums.κ d (Setting.stepC B) := by
  unfold Rqc.PowerSums.κ Rqc.PowerSums.p
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_nonneg (mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => sq_nonneg _)) (by nlinarith)

theorem logz_eps_nonneg : 0 ≤ Rqc.PowerSums.ε (Setting.stepC B) := by
  unfold Rqc.PowerSums.ε; exact norm_nonneg _

theorem mart_sq_step (hd : 4 ≤ d) (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) < 1) (t : ℕ) :
    ∫ U, mart B (t + 1) U ^ 2 ∂Walk.P (t + 1)
      ≤ ∫ V, mart B t V ^ 2 ∂Walk.P t
        + Rqc.PowerSums.κ d (Setting.stepC B) / d / (1 - Rqc.PowerSums.ε (Setting.stepC B)) ^ 2 := by
  -- Fubini (`Rqc.integral_pi_cons`), inner: `∫_u (m + Δ)² = m² + ∫Δ² ≤ m² + v`, then integrate in `V`
  have hd0 : 0 < d := by omega
  have hf : Continuous (fun U : Fin (t + 1) → UG d => mart B (t + 1) U ^ 2) :=
    (continuous_mart B hd0 hB (t + 1)).pow 2
  rw [show ∫ U, mart B (t + 1) U ^ 2 ∂Walk.P (t + 1)
      = ∫ V, ∫ u, mart B (t + 1) (Fin.cons u V) ^ 2 ∂haarU ∂Walk.P t from
    integral_pi_cons haarU t (integrable_of_continuous _ hf)]
  have hinner : ∀ V : Fin t → UG d, ∫ u, mart B (t + 1) (Fin.cons u V) ^ 2 ∂haarU
      ≤ mart B t V ^ 2
        + Rqc.PowerSums.κ d (Setting.stepC B) / d / (1 - Rqc.PowerSums.ε (Setting.stepC B)) ^ 2 := by
    intro V
    simp_rw [mart_cons]
    rw [logz_int_sq (lzs_continuous_ell_u B hd0 hB t V) (a := aell B (Walk.X B t V)) rfl (mart B t V)]
    have := integral_Delta_sq_le B hd hB htr hε t V
    linarith
  have hm := continuous_mart B hd0 hB t
  have hm2 : Integrable (fun V => mart B t V ^ 2) (Walk.P t) :=
    Rqc.integrable_of_continuous _ (hm.pow 2)
  have hG : Integrable (fun V => mart B t V ^ 2
      + Rqc.PowerSums.κ d (Setting.stepC B) / d / (1 - Rqc.PowerSums.ε (Setting.stepC B)) ^ 2) (Walk.P t) :=
    hm2.add (integrable_const _)
  calc _ ≤ ∫ V, (mart B t V ^ 2
        + Rqc.PowerSums.κ d (Setting.stepC B) / d / (1 - Rqc.PowerSums.ε (Setting.stepC B)) ^ 2) ∂Walk.P t :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun V => integral_nonneg fun u => sq_nonneg _) hG
          (Filter.Eventually.of_forall hinner)
    _ = _ := by
        rw [integral_add hm2 (integrable_const _), integral_const]
        simp

theorem mart_sq_le (hd : 4 ≤ d) (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) < 1) (t : ℕ) :
    ∫ U, mart B t U ^ 2 ∂Walk.P t
      ≤ t * (Rqc.PowerSums.κ d (Setting.stepC B) / d / (1 - Rqc.PowerSums.ε (Setting.stepC B)) ^ 2) := by
  induction t with
  | zero => simp [mart]
  | succ t ih =>
    have h := mart_sq_step B hd hB htr hε t
    push_cast
    linarith

theorem mart_four_step (hd : 4 ≤ d) (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) < 1) (t : ℕ) :
    ∫ U, mart B (t + 1) U ^ 4 ∂Walk.P (t + 1)
      ≤ ∫ V, mart B t V ^ 4 ∂Walk.P t
        + (8 * ∫ V, mart B t V ^ 2 ∂Walk.P t
            + 3 * (2 * Rqc.PowerSums.ε (Setting.stepC B) / (1 - Rqc.PowerSums.ε (Setting.stepC B))) ^ 2)
          * (Rqc.PowerSums.κ d (Setting.stepC B) / d / (1 - Rqc.PowerSums.ε (Setting.stepC B)) ^ 2) := by
  -- Fubini; inner: `∫_u (m + Δ)⁴ ≤ m⁴ + (8m² + 3b²)∫Δ² ≤ m⁴ + (8m² + 3b²) v` (`|Δ| ≤ b`)
  have hd0 : 0 < d := by omega
  have hε1 : 0 < 1 - Rqc.PowerSums.ε (Setting.stepC B) := by linarith
  have hf : Continuous (fun U : Fin (t + 1) → UG d => mart B (t + 1) U ^ 4) :=
    (continuous_mart B hd0 hB (t + 1)).pow 4
  rw [show ∫ U, mart B (t + 1) U ^ 4 ∂Walk.P (t + 1)
      = ∫ V, ∫ u, mart B (t + 1) (Fin.cons u V) ^ 4 ∂haarU ∂Walk.P t from
    integral_pi_cons haarU t (integrable_of_continuous _ hf)]
  have hinner : ∀ V : Fin t → UG d, ∫ u, mart B (t + 1) (Fin.cons u V) ^ 4 ∂haarU
      ≤ mart B t V ^ 4
        + (8 * mart B t V ^ 2
            + 3 * (2 * Rqc.PowerSums.ε (Setting.stepC B) / (1 - Rqc.PowerSums.ε (Setting.stepC B))) ^ 2)
          * (Rqc.PowerSums.κ d (Setting.stepC B) / d / (1 - Rqc.PowerSums.ε (Setting.stepC B)) ^ 2) := by
    intro V
    simp_rw [mart_cons]
    have hb : ∀ u, |ell B u (Walk.X B t V) - aell B (Walk.X B t V)|
        ≤ 2 * Rqc.PowerSums.ε (Setting.stepC B) / (1 - Rqc.PowerSums.ε (Setting.stepC B)) := by
      intro u
      have h1 := abs_le.1 (ell_abs_le B hd0 hB hε t V u)
      have h2 := abs_le.1 (abs_aell_le B hd0 hB hε t V)
      have h3 : 2 * Rqc.PowerSums.ε (Setting.stepC B) / (1 - Rqc.PowerSums.ε (Setting.stepC B))
          = 2 * (Rqc.PowerSums.ε (Setting.stepC B) / (1 - Rqc.PowerSums.ε (Setting.stepC B))) := by ring
      rw [abs_le, h3]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h4 := logz_int_four (lzs_continuous_ell_u B hd0 hB t V) (a := aell B (Walk.X B t V)) rfl
      (mart B t V) _ hb
    have hD := integral_Delta_sq_le B hd hB htr hε t V
    have hc : 0 ≤ 8 * mart B t V ^ 2
        + 3 * (2 * Rqc.PowerSums.ε (Setting.stepC B) / (1 - Rqc.PowerSums.ε (Setting.stepC B))) ^ 2 := by
      positivity
    have := mul_le_mul_of_nonneg_left hD hc
    linarith
  have hm := continuous_mart B hd0 hB t
  have hm2 : Integrable (fun V => mart B t V ^ 2) (Walk.P t) :=
    Rqc.integrable_of_continuous _ (hm.pow 2)
  have hm4 : Integrable (fun V => mart B t V ^ 4) (Walk.P t) :=
    Rqc.integrable_of_continuous _ (hm.pow 4)
  set v := Rqc.PowerSums.κ d (Setting.stepC B) / d / (1 - Rqc.PowerSums.ε (Setting.stepC B)) ^ 2 with hv
  set β := 3 * (2 * Rqc.PowerSums.ε (Setting.stepC B) / (1 - Rqc.PowerSums.ε (Setting.stepC B))) ^ 2 with hβ
  have hA : Integrable (fun V => 8 * v * mart B t V ^ 2 + β * v) (Walk.P t) :=
    (hm2.const_mul _).add (integrable_const _)
  have hG : Integrable (fun V => mart B t V ^ 4 + (8 * mart B t V ^ 2 + β) * v) (Walk.P t) := by
    have h := hm4.add hA
    refine h.congr (Filter.Eventually.of_forall fun V => ?_)
    simp only [Pi.add_apply]; ring
  calc _ ≤ ∫ V, (mart B t V ^ 4 + (8 * mart B t V ^ 2 + β) * v) ∂Walk.P t :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun V => integral_nonneg fun u => Even.pow_nonneg ⟨2, rfl⟩ _)
          hG (Filter.Eventually.of_forall hinner)
    _ = ∫ V, (mart B t V ^ 4 + (8 * v * mart B t V ^ 2 + β * v)) ∂Walk.P t := by
        congr 1; funext V; ring
    _ = _ := by
        rw [integral_add hm4 hA, integral_add (hm2.const_mul _) (integrable_const _),
          integral_const_mul, integral_const]
        simp only [probReal_univ, smul_eq_mul, one_mul]
        ring

/-- `E M_t⁴ ≤ 4W² + 3b²W`, `W = t(κ/d)/(1−ε)²`, `b = 2ε/(1−ε)` -/
theorem mart_four_le (hd : 4 ≤ d) (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) < 1) (t : ℕ) :
    ∫ U, mart B t U ^ 4 ∂Walk.P t
      ≤ 4 * (t * (Rqc.PowerSums.κ d (Setting.stepC B) / d / (1 - Rqc.PowerSums.ε (Setting.stepC B)) ^ 2)) ^ 2
        + 3 * (2 * Rqc.PowerSums.ε (Setting.stepC B) / (1 - Rqc.PowerSums.ε (Setting.stepC B))) ^ 2
          * (t * (Rqc.PowerSums.κ d (Setting.stepC B) / d / (1 - Rqc.PowerSums.ε (Setting.stepC B)) ^ 2)) := by
  -- induction: `4(tv)² + 3b²tv + (8tv + 3b²)v ≤ 4((t+1)v)² + 3b²(t+1)v`
  have hv0 : 0 ≤ Rqc.PowerSums.κ d (Setting.stepC B) / d / (1 - Rqc.PowerSums.ε (Setting.stepC B)) ^ 2 := by
    have := logz_kappa_nonneg B (by omega)
    positivity
  induction t with
  | zero => simp [mart]
  | succ t ih =>
    have h := mart_four_step B hd hB htr hε t
    have h2 := mart_sq_le B hd hB htr hε t
    generalize Rqc.PowerSums.κ d (Setting.stepC B) / d / (1 - Rqc.PowerSums.ε (Setting.stepC B)) ^ 2 = v
      at h h2 ih hv0 ⊢
    generalize (2 * Rqc.PowerSums.ε (Setting.stepC B) / (1 - Rqc.PowerSums.ε (Setting.stepC B))) ^ 2 = β
      at h ih ⊢
    generalize ∫ U, mart B t U ^ 4 ∂Walk.P t = E4 at h ih
    generalize ∫ U, mart B t U ^ 2 ∂Walk.P t = E2 at h h2
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h2 hv0, sq_nonneg v]

/-- **Lemma 3.2** (Lean form): `E(log Z_t)⁴ ≤ 0.15` for `d ≥ 16`, `ε ≤ 1/33`, `τ ≤ d/8` -/
theorem logZ_four_le (hd : 16 ≤ d) (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (t : ℕ)
    (hτd : Rqc.PowerSums.κ d (Setting.stepC B) * t ≤ (d : ℝ) / 8) :
    ∫ U, Real.log (Walk.Z B t U) ^ 4 ∂Walk.P t ≤ 0.15 := by
  -- `log Z = A + M`, `(A + M)⁴ ≤ 2M⁴ + 125A⁴`, `A⁴ ≤ (W/2)⁴`, `E M⁴ ≤ 4W² + 3b²W`,
  -- `W ≤ (1/8)(33/32)²`, `b² ≤ 1/256`
  have hd4 : 4 ≤ d := by omega
  have hd0 : 0 < d := by omega
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hε0 := logz_eps_nonneg B
  have hε1 : Rqc.PowerSums.ε (Setting.stepC B) < 1 := by linarith
  have hκ0 := logz_kappa_nonneg B (by omega)
  have hm := continuous_mart B hd0 hB t
  have hdr := continuous_drift B hd0 hB t
  have hlog : (fun U => Real.log (Walk.Z B t U) ^ 4) = fun U => (drift B t U + mart B t U) ^ 4 :=
    funext fun U => by rw [logZ_eq B hd0 hB t U]
  rw [hlog]
  have hI : Integrable (fun U => (drift B t U + mart B t U) ^ 4) (Walk.P t) :=
    Rqc.integrable_of_continuous _ ((hdr.add hm).pow 4)
  have hm4 : Integrable (fun U => mart B t U ^ 4) (Walk.P t) :=
    Rqc.integrable_of_continuous _ (hm.pow 4)
  have hA4 : Integrable (fun U => drift B t U ^ 4) (Walk.P t) :=
    Rqc.integrable_of_continuous _ (hdr.pow 4)
  have hG : Integrable (fun U => 2 * mart B t U ^ 4 + 125 * drift B t U ^ 4) (Walk.P t) :=
    (hm4.const_mul 2).add (hA4.const_mul 125)
  have hstep1 := integral_mono hI hG (fun U => pow4_add_le (drift B t U) (mart B t U))
  rw [integral_add (hm4.const_mul 2) (hA4.const_mul 125), integral_const_mul,
    integral_const_mul] at hstep1
  -- drift
  set W := (t : ℝ) * (Rqc.PowerSums.κ d (Setting.stepC B) / d / (1 - Rqc.PowerSums.ε (Setting.stepC B)) ^ 2)
    with hW
  have hcW : (t : ℝ) * (Rqc.PowerSums.κ d (Setting.stepC B) / d / (2 * (1 - Rqc.PowerSums.ε (Setting.stepC B)) ^ 2))
      = W / 2 := by rw [hW, mul_comm (2 : ℝ), ← div_div]; ring
  have hdb : ∀ U, drift B t U ^ 4 ≤ (W / 2) ^ 4 := fun U => by
    have h := abs_drift_le B hd4 hB htr hε1 t U
    rw [hcW] at h
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h 4
    rwa [← abs_pow, abs_of_nonneg (by positivity)] at h4
  have hA := integral_mono hA4 (integrable_const ((W / 2) ^ 4)) hdb
  rw [integral_const] at hA
  simp only [probReal_univ, smul_eq_mul, one_mul] at hA
  -- martingale
  have hM := mart_four_le B hd4 hB htr hε1 t
  rw [← hW] at hM
  -- numerics
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hx : (t : ℝ) * (Rqc.PowerSums.κ d (Setting.stepC B) / d) ≤ 1 / 8 := by
    rw [show (t : ℝ) * (Rqc.PowerSums.κ d (Setting.stepC B) / d) = Rqc.PowerSums.κ d (Setting.stepC B) * t / d
      by ring, div_le_iff₀ (by linarith)]
    linarith
  have hinv : 1 / (1 - Rqc.PowerSums.ε (Setting.stepC B)) ^ 2 ≤ (33 / 32) ^ 2 := by
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  have hWle : W ≤ 1089 / 8192 := by
    have hW' : W = (t : ℝ) * (Rqc.PowerSums.κ d (Setting.stepC B) / d)
        * (1 / (1 - Rqc.PowerSums.ε (Setting.stepC B)) ^ 2) := by rw [hW]; ring
    rw [hW']
    calc _ ≤ (1 / 8 : ℝ) * (33 / 32) ^ 2 :=
          mul_le_mul hx hinv (by positivity) (by norm_num)
      _ = 1089 / 8192 := by norm_num
  have hb : 2 * Rqc.PowerSums.ε (Setting.stepC B) / (1 - Rqc.PowerSums.ε (Setting.stepC B)) ≤ 1 / 16 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hb0 : 0 ≤ 2 * Rqc.PowerSums.ε (Setting.stepC B) / (1 - Rqc.PowerSums.ε (Setting.stepC B)) :=
    div_nonneg (by linarith) (by linarith)
  have hβ : (2 * Rqc.PowerSums.ε (Setting.stepC B) / (1 - Rqc.PowerSums.ε (Setting.stepC B))) ^ 2 ≤ 1 / 256 := by
    have := pow_le_pow_left₀ hb0 hb 2
    norm_num at this ⊢; linarith
  have hβ0 := sq_nonneg (2 * Rqc.PowerSums.ε (Setting.stepC B) / (1 - Rqc.PowerSums.ε (Setting.stepC B)))
  generalize (2 * Rqc.PowerSums.ε (Setting.stepC B) / (1 - Rqc.PowerSums.ε (Setting.stepC B))) ^ 2 = β
    at hM hβ hβ0
  have hW2 : W ^ 2 ≤ (1089 / 8192) ^ 2 := pow_le_pow_left₀ hW0 hWle 2
  have hW4 : (W / 2) ^ 4 ≤ (1089 / 16384) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  have hβW : β * W ≤ 1 / 256 * (1089 / 8192) := mul_le_mul hβ hWle hW0 (by norm_num)
  norm_num at hW2 hW4 hβW ⊢
  nlinarith

end Rate4
